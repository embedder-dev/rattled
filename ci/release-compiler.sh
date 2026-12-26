#!/bin/bash
# Puts main's compiler in a draft release, tagged compiler-KEY, for machines that can reach
# GitHub but not the shared store. Draft releases are visible only to people with write access.
#
#   KEY=… LOGIC=… SOURCE=stored|rebuilt|bootstrapped ci/release-compiler.sh PATH/TO/rattle
#
# Needs gh, signed in with permission to write releases (GH_TOKEN, GH_REPO). Does nothing if the release exists.
set -euo pipefail

binary=${1:?usage: ci/release-compiler.sh PATH/TO/rattle}
: "${KEY:?}" "${LOGIC:?}" "${SOURCE:?}"
tag=compiler-$KEY
commit=${GITHUB_SHA:-$(git rev-parse HEAD)}

if grep -qx "$tag" <<< "$(gh api "repos/{owner}/{repo}/releases?per_page=100" --jq '.[].tag_name')"; then
  echo "A release for $tag exists already"
  exit 0
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$binary" "$tmp/rattle"
chmod 755 "$tmp/rattle"
(cd "$tmp" && sha256sum rattle > rattle.sha256)
echo "$LOGIC" > "$tmp/logic-key"
printf '{"key": "%s", "source": "%s", "commit": "%s", "run": "%s", "built": "%s"}\n' "$KEY" "$SOURCE" "$commit" \
  "${GITHUB_SERVER_URL:-}/${GITHUB_REPOSITORY:-}/actions/runs/${GITHUB_RUN_ID:-local}" "$(date -u +%FT%TZ)" > "$tmp/provenance.json"

gh release create "$tag" --draft --target "$commit" --title "Rattle compiler $KEY (main ${commit:0:9})" \
  --notes "Logic key $LOGIC, $SOURCE. sha256 $(cut -d' ' -f1 "$tmp/rattle.sha256")" \
  "$tmp/rattle" "$tmp/rattle.sha256" "$tmp/logic-key" "$tmp/provenance.json"
echo "::notice title=Compiler release::$tag, sha256 $(cut -d' ' -f1 "$tmp/rattle.sha256")"
