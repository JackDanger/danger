#!/usr/bin/env bash
set -euo pipefail

usage="usage: scripts/release-wrap.sh

Checks that a release build wraps on overflow as \`rustc -O\` does: tests/release_wrap.rs overflows
integer sum, product and * at every width, and is built with a verdict by Rattle O3 and by LLVM in
release on the build host, against the release proof kit. Each run's output must equal the
\`rustc -O\` build's. DANGER_BUILD_HOST is the build host's shell, as in \`danger build\`."
[ $# -eq 0 ] || { echo "$usage" >&2; exit 2; }

root="$(dirname "$(dirname "$(realpath "${BASH_SOURCE[0]}")")")"
host=${DANGER_BUILD_HOST:-"ssh -o BatchMode=yes diligence \"pct exec 222 -- su - builder -c 'bash -s'\""}
work=$(mktemp -d)
trap 'find "$work" -type f -delete; find "$work" -depth -type d -empty -delete' EXIT

rustc --edition 2021 -O -C overflow-checks=off -C debug-assertions=off -o "$work/release_wrap" "$root/tests/release_wrap.rs"
"$work/release_wrap" > "$work/expected"

{
  printf '%s\n' 'set -euo pipefail' 'dir=$(mktemp -d "$HOME/dg/build/release-wrap.XXXXXX")' \
    "trap 'find \"\$dir\" -type f -delete; find \"\$dir\" -depth -type d -empty -delete' EXIT"
  printf '%s\n' "cat > \"\$dir/rattle-verdict.sh\" <<'END_OF_TEXT'"
  cat "$root/scripts/rattle-verdict.sh"
  printf '%s\n' END_OF_TEXT "cat > \"\$dir/release_wrap.rs\" <<'END_OF_TEXT'"
  cat "$root/tests/release_wrap.rs"
  printf '%s\n' END_OF_TEXT
  printf '%s\n' 'for backend in -O3 --llvm; do' \
    '  bash "$dir/rattle-verdict.sh" "$backend" --release "$dir/release_wrap.rs" "$dir/release_wrap$backend" >&2' \
    '  echo "== $backend"' '  "$dir/release_wrap$backend" || echo "exit status $?"' 'done'
} | timeout 1200 sh -c "$host" > "$work/runs" || true

status=0
for backend in -O3 --llvm; do
  sed -n "/^== $backend\$/,/^== /p" "$work/runs" | { grep -v '^== ' || true; } > "$work/got$backend"
  if diff -u "$work/expected" "$work/got$backend"; then
    echo "release-wrap: the $backend release build prints what rustc -O's prints"
  else
    echo "release-wrap: the $backend release build differs from rustc -O's" >&2
    status=1
  fi
done
exit $status
