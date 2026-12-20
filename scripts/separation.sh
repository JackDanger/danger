#!/bin/bash
set -uo pipefail

here=$(dirname "$(realpath "$0")")
root=$(dirname "$here")
danger="$root/danger"
backends=(${BACKENDS:-rustc rattle llvm})
failures=0

for example in "$root"/examples/*.dg; do
  name=$(basename "$example" .dg)
  while IFS= read -r line; do
    variants=$(sed -E 's/^expect \[([^]]*)\].*/\1/' <<< "$line" | tr -d ' ')
    verdict=$(sed -E 's/^expect \[[^]]*\] => ([^;]*);.*/\1/' <<< "$line")
    [ "$verdict" = pass ] && continue
    flags=()
    IFS=, read -ra chosen <<< "$variants"
    for variant in "${chosen[@]}"; do [ -n "$variant" ] && flags+=(--variant "$variant"); done
    accepted=()
    for backend in "${backends[@]}"; do
      if timeout 1800 "$danger" build "$example" "${flags[@]}" --backend "$backend" > /dev/null 2>&1; then
        accepted+=("$backend")
      else
        echo "$name [$variants]: $backend REFUSED to compile it"
        failures=$((failures + 1))
      fi
    done
    found=$(timeout 1800 "$danger" check "$example" "${flags[@]}" 2>&1 | grep -E "^[A-Z][A-Z ]+(VIOLATED|FAILED|DEADLOCK|LEAK)|^OVERFLOW" -m1)
    if [ -n "$found" ]; then
      echo "$name [$variants]: compiled by ${accepted[*]}; danger check: $found"
    else
      echo "$name [$variants]: danger check found NOTHING, expected $verdict"
      failures=$((failures + 1))
    fi
  done < <(grep -E '^(#\[slow\] )?expect ' "$example" | sed -E 's/^#\[slow\] //')
done
exit $((failures > 0))
