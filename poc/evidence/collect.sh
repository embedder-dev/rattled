#!/bin/bash
# Fills an evidence bundle for a showcase from a build on this machine, then writes its report.
#
#   collect.sh CONFIG BUNDLE [BAZEL FLAGS..]
#
# CONFIG is the showcase's claims file (h5-monitor.toml). Each step runs only if what it needs is
# there, and records its own exit status, so a failure is evidence too. Bench records aren't
# collected here: the report reads the ones committed where CONFIG's [bench] says, and any copied
# into BUNDLE/bench/ (README.md says where).
# Set COLLECT_MOMENTS=0 to skip the demo moments, which rebuild copies of the module.
set -uo pipefail

usage="usage: collect.sh CONFIG BUNDLE [BAZEL FLAGS..]"
config=$(cd "$(dirname "${1:?$usage}")" && pwd)/$(basename "$1")
mkdir -p "${2:?$usage}"
bundle=$(cd "$2" && pwd)
shift 2
here=$(cd "$(dirname "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
config_field() {
  python3 -I -c '
import sys, tomllib
config = tomllib.load(open(sys.argv[1], "rb"))
if sys.argv[2] == "moments":
    for moment in config.get("moment", []):
        print(moment["id"], moment["script"])
else:
    print(config[sys.argv[2]])
' "$config" "$1"
}
showcase=$root/$(config_field showcase)
compiler=$root/rattle/build/rattle
# Outputs of an earlier collection would read as this one's, so they go. Bench records stay.
rm -rf "$bundle"/{meta.json,proof,differential,moments,review}
mkdir -p "$bundle"/{proof/axioms,proof/chips,differential,moments,review,bench/replay,bench/latency}
log() { echo "collect: $*" >&2; }

# What was built, and with what.
compiler_key=$("$root/bazel/compiler-key.sh" 2> /dev/null || true)
provenance=${RATTLE_PROVENANCE:-}
if [[ -z $provenance && -n $compiler_key ]] && command -v gcloud > /dev/null; then
  bucket=$(sed -nE 's|^common:cache --remote_cache=https://storage.googleapis.com/([^/]+)/.*|\1|p' "$root/bazel/shared.bazelrc")
  provenance=$(mktemp)
  gcloud storage cat "gs://$bucket/compiler/$compiler_key/provenance.json" > "$provenance" 2> /dev/null || : > "$provenance"
fi
python3 -I - "$bundle/meta.json" "$root" "$compiler" "$compiler_key" "${provenance:-}" "$@" << 'PY'
import hashlib, json, os, platform, subprocess, sys
from datetime import datetime, timezone
out, root, binary, key, provenance = sys.argv[1:6]
flags = sys.argv[6:]
sha = hashlib.sha256(open(binary, "rb").read()).hexdigest() if os.path.exists(binary) else None
def run(*args):
    try:
        return subprocess.run(args, cwd=root, capture_output=True, text=True).stdout.strip() or None
    except OSError:
        return None
compiler = {"sha256": sha or None, "key": key or None}
try:
    stored = json.load(open(provenance)) if provenance else {}
    compiler.update({"source": stored.get("source"), "commit": stored.get("commit"), "run": stored.get("run")})
except (OSError, ValueError):
    pass
json.dump({
    "commit": run("git", "rev-parse", "HEAD"),
    "dirty": bool(run("git", "status", "--porcelain", "--untracked-files=no")),
    "collected": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    "compiler": compiler,
    "rustc": run("rustc", "--version"),
    "bazel": run("bazel", "--version"),
    "bazel_flags": flags,
    "host": f"{platform.system()} {platform.machine()}",
}, open(out, "w"), indent=2)
PY

proved=0
if [[ ! -x $compiler ]]; then
  log "no Rattle compiler in rattle/build/rattle: the proof, the differential and the moments are missing"
elif [[ ! -f $showcase/MODULE.bazel ]]; then
  log "$showcase has no MODULE.bazel yet: the proof is missing"
else
  log "bazel build //... in $showcase"
  (cd "$showcase" && bazel build "$@" //...) > "$bundle/proof/build.log" 2>&1
  echo $? > "$bundle/proof/build.exit"
  if [[ $(cat "$bundle/proof/build.exit") == 0 ]]; then
    proved=1
    # A verdict's files are the last successful build's, so they're only taken after one. A chip image is
    # built for the chip's configuration, outside bazel-bin, so cquery names the files that this build wrote.
    (cd "$showcase" && bazel cquery "$@" //... --output=files) > "$bundle/proof/outputs.txt" 2> "$bundle/proof/cquery.log" || true
    chips=()
    while IFS= read -r file; do
      name=${file#*/bin/}
      case $file in
        *.verdict.axioms) cp "$showcase/$file" "$bundle/proof/axioms/${name//\//__}" ;;
        *.verdict.chip)
          cp "$showcase/$file" "$bundle/proof/chips/${name//\//__}"
          chips+=("$showcase/$file")
          ;;
      esac
    done < "$bundle/proof/outputs.txt"
    python3 -I - "$bundle/proof/images.json" ${chips[@]+"${chips[@]}"} << 'PY'
import hashlib, json, os, sys
out, verdicts = sys.argv[1], sys.argv[2:]
images = {}
for verdict in verdicts:
    hex_file = verdict.removesuffix(".verdict.chip") + ".hex"
    if os.path.exists(hex_file):
        images[hex_file.split("/bin/", 1)[1]] = hashlib.sha256(open(hex_file, "rb").read()).hexdigest()
json.dump(images, open(out, "w"), indent=2)
PY
  fi
fi

if [[ $proved == 1 && -x $showcase/rust/gen.sh && -f $showcase/vectors/gen.py ]]; then
  log "differential: the proved host binary against rustc's build of the stripped source"
  (cd "$showcase" && rust/gen.sh && cd rust && cargo build --release --quiet) > "$bundle/differential/rustc.log" 2>&1
  python3 -I - "$showcase" "$bundle/differential/x86.json" << 'PY'
import hashlib, json, subprocess, sys
showcase, out = sys.argv[1:3]
seed, count = 42, 100000
corpus = subprocess.run([sys.executable, "-I", f"{showcase}/vectors/gen.py", str(seed), str(count)], capture_output=True, check=True).stdout
proved = subprocess.run([f"{showcase}/bazel-bin/host/host"], input=corpus, capture_output=True).stdout.decode().split("\n")
rustc = subprocess.run([f"{showcase}/rust/target/release/runner"], input=corpus, capture_output=True).stdout.decode().split("\n")
proved = [line for line in proved if line]
rustc = [line for line in rustc if line]
mismatches = [i for i, (a, b) in enumerate(zip(proved, rustc)) if a != b] + ([-1] if len(proved) != len(rustc) else [])
json.dump({"corpus": f"vectors/gen.py {seed} {count}", "corpus_sha256": hashlib.sha256(corpus).hexdigest(),
           "steps": len(proved), "mismatches": len(mismatches), "first_mismatches": mismatches[:10]},
          open(out, "w"), indent=2)
PY
fi

if [[ -x $compiler && ${COLLECT_MOMENTS:-1} != 0 ]]; then
  while read -r id script; do
    if [[ -n $id && -x $showcase/$script ]]; then
      log "moment ($id): $script"
      "$showcase/$script" "$@" > "$bundle/moments/$id.log" 2>&1
      echo $? > "$bundle/moments/$id.exit"
    fi
  done < <(config_field moments)
fi

store=$showcase
while [[ $store != "$root" && ! -d $store/.reqproof ]]; do store=$(dirname "$store"); done
if [[ -d $store/.reqproof ]] && command -v bun > /dev/null; then
  log "reqproof verify in $store"
  (cd "$store" && bun "$root/reqproof/src/cli.ts" verify --json) > "$bundle/review/verify.json" 2> "$bundle/review/verify.log"
  echo $? > "$bundle/review/verify.exit"
fi

python3 -I "$here/report.py" "$config" "$bundle"
