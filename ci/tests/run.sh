#!/bin/bash
# Tests of ci/changes.sh, ci/owners.py, how ci/compiler.sh and bazel/compiler-store.sh choose a warm compiler,
# the cache of a rebuild's slow steps (rattle/bootstrap/steps.sh's cached), and ci/pr_cache.py.
set -euo pipefail

ci=$(cd "$(dirname "$0")/.." && pwd)
failed=0
expect() {
  local name=$1 want=$2 got=$3
  if [[ $got != "$want" ]]; then
    echo "FAIL $name"$'\n'"  want: ${want//$'\n'/ }"$'\n'"  got:  ${got//$'\n'/ }" >&2
    failed=1
  fi
}

on() { "$ci/changes.sh" "$@" | sed -n 's/=true$//p' | tr '\n' ' ' | sed 's/ $//'; }

expect "chip-model alone" "chip-model" "$(printf 'chip-model/framework/lean/A.lean\n' | on)"
expect "antt reaches rattle, chip-model and poc" "rattle chip-model poc" "$(printf 'antt/lib/x.antt\n' | on)"
expect "rattle reaches poc" "rattle poc" "$(printf 'rattle/compiler/backend/x.rt\n' | on)"
expect "docs and owners reach nothing" "" "$(printf 'docs/ci.md\nowners/ws3-chips.toml\nREADME.md\n' | on)"
expect "ci/compiler.sh reaches rattle and poc" "rattle poc" "$(printf 'ci/compiler.sh\n' | on)"
expect "owners.py reaches nothing" "" "$(printf 'ci/owners.py\n' | on)"
expect "workflow edits reach every area" "rattle chip-model validation reqproof poc" "$(printf '.github/workflows/ci.yml\n' | on)"
expect "--all" "rattle chip-model validation reqproof poc" "$(on --all < /dev/null)"
expect "no changes" "" "$(on < /dev/null)"
expect "a path with spaces" "reqproof" "$(printf 'reqproof/a b.ts\n' | on)"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/ci" "$tmp/owners" "$tmp/.github"
cp "$ci/owners.py" "$tmp/ci/"
write() { cat > "$tmp/owners/$1.toml"; }
run_owners() { python3 "$tmp/ci/owners.py" "$@" 2>&1 && echo "exit 0" || echo "exit $?"; }

write a <<'TOML'
stream = "a"
reviewers = ["@x"]
default = true
paths = ["/top/"]
trusted = ["/top/deep/"]
TOML
write b <<'TOML'
stream = "b"
reviewers = ["@y"]
paths = ["/top/deep/er/", "/other/"]
TOML
run_owners > /dev/null
expect "owners: specific paths come last" "* @x /top/ @x /other/ @y /top/deep/ @x /top/deep/er/ @y" \
  "$(grep -v '^#' "$tmp/.github/CODEOWNERS" | grep . | tr '\n' ' ' | sed 's/ $//')"
expect "owners: --check passes when current" "exit 0" "$(run_owners --check)"
echo "# edited" >> "$tmp/.github/CODEOWNERS"
expect "owners: --check fails when stale" "exit 1" "$(run_owners --check | tail -1)"

write b <<'TOML'
stream = "b"
reviewers = ["@y"]
paths = ["/top/"]
TOML
expect "owners: a path claimed twice" "error: /top/ is claimed by both a and b" "$(run_owners | head -1)"

write b <<'TOML'
stream = "c"
reviewers = ["@y"]
paths = ["/b/"]
TOML
expect "owners: stream must match the file name" "error: b.toml: stream is 'c', but the file name says 'b'" "$(run_owners | head -1)"

write b <<'TOML'
stream = "b"
reviewers = ["@y"]
paths = ["/b/"]
trusted = ["/elsewhere/"]
TOML
expect "owners: trusted paths lie inside the stream's paths" "error: b.toml: trusted path /elsewhere/ is outside the stream's paths" "$(run_owners | head -1)"

write b <<'TOML'
stream = "b"
reviewers = ["@y"]
default = true
paths = ["/b/"]
TOML
expect "owners: one default" "error: exactly one owners file must say default = true, not 2" "$(run_owners | head -1)"

# A gcloud that keeps the bucket in a folder.
root=$(cd "$ci/.." && pwd)
bucket=$(sed -nE 's|^common:cache --remote_cache=https://storage.googleapis.com/([^/]+)/.*|\1|p' "$root/bazel/shared.bazelrc")
gcs=$tmp/gcs
mkdir -p "$tmp/bin" "$gcs"
cat > "$tmp/bin/gcloud" <<SH
#!/bin/bash
set -euo pipefail
local() { echo "$gcs/\${1#gs://$bucket/}"; }
[[ \$1 == auth ]] && { echo ci@example.com; exit 0; }
shift
command=\$1
shift
args=()
for arg in "\$@"; do [[ \$arg == --* ]] || args+=("\$arg"); done
case \$command in
  ls) [[ -e \$(local "\${args[0]}") ]] ;;
  cat) cat "\$(local "\${args[0]}")" ;;
  rm) rm "\$(local "\${args[0]}")" ;;
  cp)
    destination=\${args[-1]}
    unset 'args[-1]'
    for source in "\${args[@]}"; do
      [[ \$source == gs://* ]] && source=\$(local "\$source")
      if [[ \$destination == gs://* ]]; then
        target=\$(local "\$destination")
        [[ \$destination == */ ]] && target=\$target\$(basename "\$source")
      else
        target=\$destination/\$(basename "\$source")
      fi
      mkdir -p "\$(dirname "\$target")"
      cp "\$source" "\$target"
    done
    ;;
esac
SH
chmod +x "$tmp/bin/gcloud"
store() { PATH=$tmp/bin:$PATH COMPILER_STORE_BINARY=$tmp/rattle COMPILER_STORE_POLL_SECONDS=0 "$root/bazel/compiler-store.sh" "$@" 2>&1; }
# stored KEY LOGIC puts a compiler in the bucket.
stored() {
  mkdir -p "$gcs/compiler/$1"
  echo "compiler $1" > "$gcs/compiler/$1/rattle"
  (cd "$gcs/compiler/$1" && sha256sum rattle > rattle.sha256)
  echo "$2" > "$gcs/compiler/$1/logic-key"
}
outputs() { grep -E '^(source|compiler)=' "$tmp/output" | tr '\n' ' ' | sed 's/ $//'; }
choose() {
  : > "$tmp/output"
  PATH=$tmp/bin:$PATH COMPILER_STORE_BINARY=$tmp/rattle GITHUB_OUTPUT=$tmp/output "$ci/compiler.sh" pr > /dev/null 2>&1 || echo "compiler.sh failed" >> "$tmp/output"
  outputs
}

key=$("$root/bazel/compiler-key.sh")
logic=$("$root/bazel/compiler-key.sh" --logic)
stored old "$logic"
stored other other-logic
expect "store: nothing is warm at first" "" "$(store warm-for "$logic")"
expect "store: is-warm fails when cold" "1" "$(store is-warm old > /dev/null; echo $?)"
expect "store: without a filling job, wait returns at once" "Main isn't checking the proofs with compiler old, so this job checks those it needs" "$(store wait old)"
store filling old > /dev/null
expect "store: a stale fill stops the wait" "warning" "$(store wait old 0 | grep -o warning)"
store unfill old
expect "store: unfill removes the marker" "no" "$([[ -e $gcs/compiler/old/filling ]] && echo yes || echo no)"
store filling old > /dev/null
store warm old > /dev/null
expect "store: warm points the logic at the compiler" "old" "$(store warm-for "$logic")"
expect "store: warm ends the fill" "no" "$([[ -e $gcs/compiler/old/filling ]] && echo yes || echo no)"
expect "store: a warm compiler ends the wait" "Main has cached the proofs of compiler old" "$(store wait old)"
expect "store: warm needs a stored compiler" "error: no compiler is stored for key missing" "$(store warm missing)"

expect "compiler.sh: a pull request takes the warm compiler with its logic" "source=warm compiler=old" "$(choose)"
expect "compiler.sh: the warm compiler is the one fetched" "compiler old" "$(cat "$tmp/rattle")"
stored "$key" "$logic"
expect "compiler.sh: a cold compiler of its own loses to a warm one" "source=warm compiler=old" "$(choose)"
store warm "$key" > /dev/null
expect "compiler.sh: a warm compiler of its own wins" "source=stored compiler=$key" "$(choose)"
rm "$gcs/compiler/$key/warm" "$gcs/compiler/warm/$logic"
expect "compiler.sh: with nothing warm, its own stored compiler" "source=stored compiler=$key" "$(choose)"
rm -r "${gcs:?}/compiler/$key"
store warm other > /dev/null
echo old > "$gcs/compiler/latest"
expect "compiler.sh: else main's last one, when the logic is the same" "source=main compiler=old" "$(choose)"
stored "$key" "$logic"
store warm old > /dev/null
: > "$tmp/output"
PATH=$tmp/bin:$PATH COMPILER_STORE_BINARY=$tmp/rattle GITHUB_OUTPUT=$tmp/output REBUILD_COMPILER=true "$ci/compiler.sh" pr > /dev/null 2>&1 || true
expect "compiler.sh: rebuild-compiler skips warm compilers" "source=stored compiler=$key" "$(outputs)"

# This rustup says that a build from source began, and stops it there.
printf '#!/bin/bash\necho source=bootstrap-began >> "$GITHUB_OUTPUT"\nexit 1\n' > "$tmp/bin/rustup"
chmod +x "$tmp/bin/rustup"
for mode in pr main; do
  : > "$tmp/output"
  PATH=$tmp/bin:$PATH COMPILER_STORE_BINARY=$tmp/rattle GITHUB_OUTPUT=$tmp/output FULL_BOOTSTRAP=true "$ci/compiler.sh" "$mode" > /dev/null 2>&1 || true
  expect "compiler.sh $mode: a full bootstrap takes no stored compiler" "source=bootstrap-began" "$(outputs)"
done
rm "$tmp/bin/rustup"

store warm "$key" > /dev/null
echo "compiler $key" > "$tmp/rattle"
chmod +x "$tmp/rattle"
store publish bootstrapped > /dev/null
expect "store: publishing the same compiler again keeps it warm" "yes" "$([[ -e $gcs/compiler/$key/warm ]] && echo yes || echo no)"
echo "another compiler" > "$tmp/rattle"
store publish bootstrapped > /dev/null
expect "store: publishing another compiler under a key makes it cold" "no" "$([[ -e $gcs/compiler/$key/warm ]] && echo yes || echo no)"

# A cache that keeps its files in a folder, and a step that counts its runs.
cat > "$tmp/bin/bootstrap-cache" <<SH
#!/bin/bash
set -euo pipefail
case \$1 in
  get) [[ -f $tmp/cache/\$2/\$3 ]] || exit 3; install -D "$tmp/cache/\$2/\$3" "\$4" ;;
  put) install -D "\$4" "$tmp/cache/\$2/\$3" ;;
esac
SH
chmod +x "$tmp/bin/bootstrap-cache"
# shellcheck disable=SC2329
fake_build() { echo run >> "$tmp/runs"; echo "built $1" > "$tmp/out/image"; }
# shellcheck source=/dev/null
in_steps() { (cd "$root/rattle" && source bootstrap/steps.sh && "$@") > /dev/null 2>&1; }
runs() { cat "$tmp/runs" 2> /dev/null | wc -l | tr -d ' '; }
mkdir -p "$tmp/out"
export -f fake_build
export tmp

in_steps cached image "$tmp/out/image" abc fake_build one
expect "cached: without a cache it builds" "1" "$(runs)"
expect "cached: without a cache it stores nothing" "no" "$([[ -e $tmp/cache ]] && echo yes || echo no)"
BOOTSTRAP_CACHE=$tmp/bin/bootstrap-cache in_steps cached image "$tmp/out/image" abc fake_build two
expect "cached: a miss builds" "2" "$(runs)"
expect "cached: a miss stores nothing unless asked" "no" "$([[ -e $tmp/cache/image/abc ]] && echo yes || echo no)"
BOOTSTRAP_CACHE=$tmp/bin/bootstrap-cache BOOTSTRAP_CACHE_PUT=true in_steps cached image "$tmp/out/image" abc fake_build three
expect "cached: main stores what it built" "built three" "$(cat "$tmp/cache/image/abc")"
rm "$tmp/out/image"
BOOTSTRAP_CACHE=$tmp/bin/bootstrap-cache in_steps cached image "$tmp/out/image" abc fake_build four
expect "cached: a hit doesn't build" "3" "$(runs)"
expect "cached: a hit writes the output" "built three" "$(cat "$tmp/out/image")"
BOOTSTRAP_CACHE=$tmp/bin/bootstrap-cache in_steps cached image "$tmp/out/image" "" fake_build five
expect "cached: an empty key builds" "4" "$(runs)"
# shellcheck source=/dev/null
expect "cache_key: nothing without a cache" "" "$(cd "$root/rattle" && source bootstrap/steps.sh && cache_key antt)"

# ci/pr_cache.py against a stand-in for Cloud Storage. Each server writes its port once it listens.
serve() { # PORT_FILE COMMAND..
  "${@:2}" > /dev/null 2>&1 &
  pids+=($!)
  for _ in $(seq 1 50); do [[ -s $1 ]] && break; sleep 0.1; done
  cat "$1"
}
pids=()
trap 'kill "${pids[@]}" 2> /dev/null || true; wait 2> /dev/null || true; rm -rf "$tmp"' EXIT
gcs_port=$(serve "$tmp/gcs.port" python3 -I "$ci/tests/fake_gcs.py" "$tmp/gcs" "$tmp/gcs.port")
pr_port() { serve "$tmp/pr$1.port" env PR_CACHE_STORAGE="http://127.0.0.1:$gcs_port" python3 -I "$ci/pr_cache.py" serve "$1" "$tmp/pr$1.port"; }
seven=$(pr_port 7)
eight=$(pr_port 8)
hash() { printf '%064d' "$1"; }
code() { curl -s -o /dev/null -w '%{http_code}' "$@"; }
mkdir -p "$tmp/gcs/$bucket/bazel/cas"
echo main > "$tmp/gcs/$bucket/bazel/cas/$(hash 1)"
expect "pr_cache: reads main's entries" "main" "$(curl -sf "http://127.0.0.1:$seven/cas/$(hash 1)")"
expect "pr_cache: a missing entry is 404" "404" "$(code "http://127.0.0.1:$seven/ac/$(hash 2)")"
expect "pr_cache: other paths are refused" "400" "$(code "http://127.0.0.1:$seven/../bazel/cas/$(hash 1)")"
expect "pr_cache: stores an entry" "200" "$(code -X PUT --data-binary own "http://127.0.0.1:$seven/ac/$(hash 2)")"
expect "pr_cache: stores it in the pull request's space only" "own no" \
  "$(cat "$tmp/gcs/$bucket/bazel-pr/7/ac/$(hash 2)") $([[ -e $tmp/gcs/$bucket/bazel/ac/$(hash 2) ]] && echo yes || echo no)"
expect "pr_cache: reads its own entries" "own" "$(curl -sf "http://127.0.0.1:$seven/ac/$(hash 2)")"
expect "pr_cache: another pull request doesn't see them" "404" "$(code "http://127.0.0.1:$eight/ac/$(hash 2)")"
code -X PUT --data-binary newer "http://127.0.0.1:$seven/cas/$(hash 1)" > /dev/null
expect "pr_cache: its own entry comes before main's" "newer main" \
  "$(curl -sf "http://127.0.0.1:$seven/cas/$(hash 1)") $(cat "$tmp/gcs/$bucket/bazel/cas/$(hash 1)")"
expect "pr_cache: HEAD" "200" "$(code -I "http://127.0.0.1:$eight/cas/$(hash 1)")"
expect "pr_cache: a chunked upload" "chunked" "$(
  printf chunked | curl -s -X PUT -H 'Transfer-Encoding: chunked' --data-binary @- "http://127.0.0.1:$eight/cas/$(hash 3)" > /dev/null
  curl -sf "http://127.0.0.1:$eight/cas/$(hash 3)"
)"

[[ $failed == 0 ]] && echo "ci/tests: all passed"
exit "$failed"
