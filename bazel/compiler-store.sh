#!/bin/bash
# Fetches or publishes a bootstrapped Rattle compiler in the shared store, as rattle/build/rattle.
#
#   bazel/compiler-store.sh fetch [KEY]   fetches the compiler for KEY (by default, this tree's); exits 3 if none
#   bazel/compiler-store.sh latest        fetches the compiler that main published last
#   bazel/compiler-store.sh latest-key    prints the key of the compiler that main published last
#   bazel/compiler-store.sh latest-logic  prints the logic key of the compiler that main published last, if it has one
#   bazel/compiler-store.sh publish SOURCE  uploads rattle/build/rattle under this tree's key (CI on main only);
#                                         SOURCE says how it was built: bootstrapped (from AnTT) or rebuilt
#
# Main's results in the Bazel cache hold only for the compiler that made them, and a new compiler starts
# with none. So CI on main also says which compilers' results it has cached, for pull requests to choose
# one whose proofs need no new check:
#
#   bazel/compiler-store.sh filling KEY   main has started checking every proof with KEY (CI on main only)
#   bazel/compiler-store.sh warm KEY      main has cached them all, so KEY is warm (CI on main only)
#   bazel/compiler-store.sh unfill KEY    main stopped without caching them (CI on main only)
#   bazel/compiler-store.sh is-warm KEY   exits 0 if KEY is warm, and 1 if not
#   bazel/compiler-store.sh warm-for LOGIC  prints the key of the newest warm compiler with that logic key, if any
#   bazel/compiler-store.sh wait KEY [MINUTES]  returns once KEY is warm, or once main isn't filling the cache
#                                         for it, or MINUTES (by default 240) after main started
#
# It uses gcloud, signed in as someone who may read the bucket. A fetched compiler is trusted:
# it was built by CI on main, and nothing here checks it again.
set -euo pipefail

root=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
bucket=$(sed -nE 's|^common:cache --remote_cache=https://storage.googleapis.com/([^/]+)/.*|\1|p' "$root/bazel/shared.bazelrc")
store=gs://$bucket/compiler
# The tests of the CI scripts fetch elsewhere.
binary=${COMPILER_STORE_BINARY:-$root/rattle/build/rattle}

fetch() {
  local key=$1 tmp
  if ! gcloud storage ls "$store/$key/rattle" > /dev/null 2>&1; then
    echo "No compiler is stored for key $key" >&2
    return 3
  fi
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' RETURN
  gcloud storage cp --quiet "$store/$key/rattle" "$store/$key/rattle.sha256" "$tmp/"
  (cd "$tmp" && sha256sum --check --quiet rattle.sha256)
  install -D -m 755 "$tmp/rattle" "$binary"
  echo "Fetched the compiler for key $key into rattle/build/rattle"
}

# put OBJECT TEXT
put() {
  local tmp
  tmp=$(mktemp)
  printf '%s\n' "$2" > "$tmp"
  gcloud storage cp --quiet "$tmp" "$1"
  rm -f "$tmp"
}

is_warm() {
  gcloud storage ls "$store/$1/warm" > /dev/null 2>&1
}

stored() {
  gcloud storage ls "$store/$1/rattle" > /dev/null 2>&1 || { echo "error: no compiler is stored for key $1" >&2; exit 1; }
}

wait_for() {
  local key=$1 limit=$2 started minutes
  while true; do
    if is_warm "$key"; then
      echo "Main has cached the proofs of compiler $key"
      return 0
    fi
    if ! started=$(gcloud storage cat "$store/$key/filling" 2> /dev/null); then
      echo "Main isn't checking the proofs with compiler $key, so this job checks those it needs"
      return 0
    fi
    minutes=$((($(date +%s) - started) / 60))
    if ((minutes >= limit)); then
      echo "::warning title=Main's cache isn't ready::Main started checking the proofs with compiler $key $minutes minutes ago and hasn't finished, so this job checks them itself"
      return 0
    fi
    echo "Main started checking every proof with compiler $key $minutes minutes ago. Waiting for its results rather than checking them all a second time."
    sleep "${COMPILER_STORE_POLL_SECONDS:-60}"
  done
}

case ${1:-} in
  fetch) fetch "${2:-$("$root/bazel/compiler-key.sh")}" ;;
  latest) fetch "$(gcloud storage cat "$store/latest")" ;;
  latest-key) gcloud storage cat "$store/latest" ;;
  filling)
    key=${2:?usage: compiler-store.sh filling KEY}
    stored "$key"
    put "$store/$key/filling" "$(date +%s)"
    echo "Pull requests that use compiler $key wait for this job's results"
    ;;
  warm)
    key=${2:?usage: compiler-store.sh warm KEY}
    stored "$key"
    is_warm "$key" || put "$store/$key/warm" "$(date -u +%FT%TZ) ${GITHUB_SERVER_URL:-}/${GITHUB_REPOSITORY:-}/actions/runs/${GITHUB_RUN_ID:-local}"
    gcloud storage rm --quiet "$store/$key/filling" > /dev/null 2>&1 || true
    logic=$(gcloud storage cat "$store/$key/logic-key" 2> /dev/null || true)
    if [[ -z $logic ]]; then
      echo "Compiler $key is warm, but it has no logic key, so pull requests won't choose it for one"
      exit 0
    fi
    put "$store/warm/$logic" "$key"
    echo "Compiler $key is warm: pull requests with logic key $logic may use it"
    ;;
  unfill)
    key=${2:?usage: compiler-store.sh unfill KEY}
    gcloud storage rm --quiet "$store/$key/filling" > /dev/null 2>&1 || true
    ;;
  is-warm) is_warm "${2:?usage: compiler-store.sh is-warm KEY}" ;;
  warm-for) gcloud storage cat "$store/warm/${2:?usage: compiler-store.sh warm-for LOGIC}" 2> /dev/null || true ;;
  wait) wait_for "${2:?usage: compiler-store.sh wait KEY [MINUTES]}" "${3:-240}" ;;
  latest-logic)
    latest=$(gcloud storage cat "$store/latest")
    gcloud storage cat "$store/$latest/logic-key" 2> /dev/null || true
    ;;
  publish)
    key=$("$root/bazel/compiler-key.sh")
    source=${2:?usage: compiler-store.sh publish bootstrapped|rebuilt}
    [[ -x $binary ]] || { echo "error: no compiler at rattle/build/rattle" >&2; exit 1; }
    tmp=$(mktemp -d)
    trap 'rm -rf "$tmp"' EXIT
    cp "$binary" "$tmp/rattle"
    (cd "$tmp" && sha256sum rattle > rattle.sha256)
    "$root/bazel/compiler-key.sh" --logic > "$tmp/logic-key"
    printf '{"key": "%s", "source": "%s", "commit": "%s", "run": "%s", "built": "%s"}\n' "$key" "$source" "$(git -C "$root" rev-parse HEAD)" \
      "${GITHUB_SERVER_URL:-}/${GITHUB_REPOSITORY:-}/actions/runs/${GITHUB_RUN_ID:-local}" "$(date -u +%FT%TZ)" > "$tmp/provenance.json"
    # Another compiler under this key, which a full bootstrap can replace, has other results in the Bazel cache.
    if stored_sum=$(gcloud storage cat "$store/$key/rattle.sha256" 2> /dev/null) && [[ $stored_sum != "$(< "$tmp/rattle.sha256")" ]]; then
      gcloud storage rm --quiet "$store/$key/warm" > /dev/null 2>&1 || true
    fi
    gcloud storage cp --quiet "$tmp/rattle" "$tmp/rattle.sha256" "$tmp/logic-key" "$tmp/provenance.json" "$store/$key/"
    echo "$key" > "$tmp/latest"
    gcloud storage cp --quiet "$tmp/latest" "$store/latest"
    echo "Published the compiler for key $key"
    ;;
  *) sed -n '2,23p' "$0" | sed 's/^# \{0,1\}//' >&2; exit 2 ;;
esac
