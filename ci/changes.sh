#!/bin/bash
# Prints AREA=true or AREA=false for each area in ci/areas, given the changed paths on stdin, one per line.
# With --all, every area is true. The output can go straight to $GITHUB_OUTPUT.
set -euo pipefail

areas_file=${AREAS_FILE:-$(dirname "$0")/areas}
declare -A on=()
names=()
patterns=()
while read -r area pattern; do
  [[ -z $area || $area == \#* ]] && continue
  [[ $area == all ]] || [[ -v on[$area] ]] || { names+=("$area"); on[$area]=false; }
  patterns+=("$area $pattern")
done < "$areas_file"

if [[ ${1:-} == --all ]]; then
  for area in "${names[@]}"; do on[$area]=true; done
else
  while IFS= read -r path; do
    [[ -z $path ]] && continue
    for entry in "${patterns[@]}"; do
      area=${entry%% *} pattern=${entry#* }
      # shellcheck disable=SC2053
      [[ $path == $pattern ]] || continue
      if [[ $area == all ]]; then
        for name in "${names[@]}"; do on[$name]=true; done
      else
        on[$area]=true
      fi
    done
  done
fi

for area in "${names[@]}"; do echo "$area=${on[$area]}"; done
