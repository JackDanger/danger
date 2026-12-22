#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# report.sh PROFILE COPY [ROWS]: sums a profile from `perf record` by source function, for each of its events.
#
# COPY is what `frames` printed, and has to be the file that ran. With ROWS as `stacks`, this prints
# each event's inlined stacks instead, outermost first, with their counts.
set -euo pipefail
[ $# -ge 2 ] || { echo "usage: report.sh PROFILE COPY [ROWS|stacks]" >&2; exit 2; }

profile=$1 copy=$(realpath "$2") rows=${3:-25}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LC_ALL=C DEBUGINFOD_URLS=

HEX='function hex(text, at, number) {
  sub(/^0x/, "", text)
  for (at = 1; at <= length(text); at++) number = 16 * number + index("123456789abcdef", substr(text, at, 1))
  return number
}'

# Prints an event, a count and a place, which is an address in the copy or another file's name.
samples() {
  readelf --segments --wide "$copy" | awk '$1 == "LOAD" { print $2, $3, $5 }' > "$work/segments"
  perf script --input "$profile" --hide-call-graph --fields period,event,ip,dso,dsoff | COPY=$copy awk "$HEX"'
    NR == FNR { start[NR] = hex($1); address[NR] = hex($2); size[NR] = hex($3); next }
    {
      file = substr($0, index($0, "(") + 1)
      offset = match(file, /\+0x[0-9a-f]+\)$/) ? hex(substr(file, RSTART + 1, RLENGTH - 2)) : 0
      sub(/(\+0x[0-9a-f]+)?\)$/, "", file)

      place = "(" file ")"
      if (file == ENVIRON["COPY"])
        for (n in start)
          if (start[n] <= offset && offset < start[n] + size[n]) place = sprintf("0x%x", address[n] + offset - start[n])
      sub(/:$/, "", $2)
      counts[$2 "\t" place] += $1
    }
    END { for (key in counts) printf "%s\t%.0f\n", key, counts[key] }' "$work/segments" -
}

# Adds each place's stack.
with_stacks() {
  cut -f 2 "$work/samples" | grep ^0x | sort -u > "$work/addresses" ||
    { echo "report.sh: $profile has no sample in $copy" >&2; exit 1; }

  llvm-addr2line --exe "$copy" --addresses --functions --inlines < "$work/addresses" | awk -F '\t' '
    NR == FNR && /^0x/ { place = $0; line = 0; next }
    NR == FNR { if (line++ % 2 == 0) { sub(/#[0-9a-f]+$/, ""); stack[place] = $0 (line > 1 ? ";" stack[place] : "") }; next }
    { print $0 "\t" ($2 in stack ? stack[$2] : $2) }' - "$work/samples"
}

# Prints an event, a table's title, a share and a row's name.
shares() {
  awk -F '\t' "$HEX"'
    function add(table, row) { sums[$1 "\t" table "\t" row] += $3 }
    {
      totals[$1] += $3
      depth = split($4, stack, ";")
      add("1. By its own code", stack[depth])

      split("", seen)
      for (at = 1; at <= depth; at++) if (!seen[stack[at]]++) add("2. With what is inlined into it", stack[at])

      for (at = depth; at > 1 && stack[at] ~ /^(core|os|access|heap|global|alloc|std)::/; at--);
      add("3. With the library code that it inlines", stack[at])
      if (at < depth) add("4. By inlined call of the library", stack[at] " > " stack[at + 1])

      crate = stack[1]
      if (!sub(/::.*/, "", crate)) next
      add("5. By crate, with the size of the 64-byte lines that have samples", crate)
      if (!is_sampled[$1, int(hex($2) / 64)]++) lines[$1, crate]++
    }
    END {
      for (key in sums) {
        split(key, part, "\t")
        size = part[2] ~ /^5/ ? sprintf(" (%.0f KiB)", lines[part[1], part[3]] / 16) : ""
        printf "%s\t%s\t%.2f\t%s\n", part[1], part[2], 100 * sums[key] / totals[part[1]], part[3] size
      }
    }'
}

samples > "$work/samples"
with_stacks > "$work/stacks"

if [ "$rows" = stacks ]; then
  awk -F '\t' '{ sums[$1 ";" $4] += $3 } END { for (key in sums) printf "%s %.0f\n", key, sums[key] }' "$work/stacks" | sort
  exit
fi
shares < "$work/stacks" | sort -t $'\t' -k 1,2 -k 3,3nr | awk -F '\t' -v rows="$rows" '
  !shown[$1, $2]++ { printf "\n%s: %s\n", $1, $2 }
  shown[$1, $2] <= rows + 0 { printf "%7.2f%%  %s\n", $3, $4 }'
