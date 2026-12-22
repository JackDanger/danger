#!/usr/bin/env bash
set -euo pipefail

usage="usage: scripts/programs.sh [--fork DIR] [--ref REF]

Builds every single-file Rust program Danger has, with rustc -O, Rattle O3 and the LLVM back end,
runs each build on the build host, and writes corpus/programs.md: which programs build on every back
end and print the same standard output and exit status as the rustc build.

The programs are bench/*.rs, the fork's tools/mir-llvm/tests/programs/*.rs, and each test of the
fork whose src/ holds only main.rs and whose BUILD.bazel depends only on the standard library,
outside tests/errors. The fork is read at REF (default fork/danger) in DIR (default
\$RATTLE_CHECKOUT), a clone of the fork. DANGER_BUILD_HOST is the build host's shell, as in
\`danger build\`, and the runs take DANGER_LIMIT there (default timeout)."

root="$(dirname "$(dirname "$(realpath "${BASH_SOURCE[0]}")")")"
source "$root/scripts/build-host.sh"
fork=${RATTLE_CHECKOUT:-} ref=fork/danger
while [ $# -gt 0 ]; do
  case $1 in
    --fork) fork=$2; shift 2 ;;
    --ref) ref=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) echo "$usage" >&2; exit 2 ;;
  esac
done
[ -n "$fork" ] || { echo "error: programs.sh reads the fork's tests from a clone of it: pass --fork DIR or set RATTLE_CHECKOUT" >&2; exit 2; }

work="$root/target/programs"
mkdir -p "$work"
find "$work" -mindepth 1 -delete
mkdir -p "$work/send/programs"
cp "$root/scripts/rattle-build.sh" "$work/send/"
for file in "$root"/bench/*.rs; do
  cp "$file" "$work/send/programs/bench-$(basename "$file")"
done
files=$(git -C "$fork" ls-tree -r --name-only "$ref" -- rattle/tests rattle/tools/mir-llvm/tests)
for file in $(grep -E '^rattle/tools/mir-llvm/tests/programs/[^/]+\.rs$' <<< "$files"); do
  git -C "$fork" show "$ref:$file" > "$work/send/programs/mir-llvm-$(basename "$file")"
done
for file in $(grep -E '^rattle/tests/.*/src/main\.rs$' <<< "$files" | grep -v '^rattle/tests/errors/'); do
  folder=${file%/src/main.rs}
  [ "$(grep -c "^$folder/src/" <<< "$files")" -eq 1 ] || continue
  build=$(git -C "$fork" show "$ref:$folder/BUILD.bazel" 2> /dev/null) || continue
  dependencies=$(grep -oE '"//[^"]*"|"@[^"]*"' <<< "$build" | grep -v '"//library/std"' | grep -v '"//tests:defs.bzl"' || true)
  [ -z "$dependencies" ] || continue
  name=${folder#rattle/tests/}
  git -C "$fork" show "$ref:$file" > "$work/send/programs/test-${name//\//-}.rs"
done
count=$(ls "$work/send/programs" | wc -l)
echo "$count programs" >&2

remote=$(cat <<EOF
set -uo pipefail
mkdir -p "$remote_root"
dir=\$(mktemp -d "$remote_root/programs.XXXXXX")
base64 -d << 'PAYLOAD' | tar -C "\$dir" -xz
$(tar -C "$work/send" -cz . | base64)
PAYLOAD
run_one() {
  local file=\$1 name base out
  base=\$(basename "\$file" .rs)
  name=\${base//-/_}
  out=\$dir/out/\$base
  mkdir -p "\$out"
  cp "\$file" "\$out/\$name.rs"
  local status_rustc=build status_o3=build status_llvm=build
  if timeout 300 rustc -O --edition 2021 -o "\$out/rustc" "\$out/\$name.rs" > "\$out/rustc.build" 2>&1; then
    timeout 60 "\$out/rustc" < /dev/null > "\$out/rustc.out" 2> /dev/null; status_rustc=\$?
  fi
  if timeout 600 bash "\$dir/rattle-build.sh" --backend rattle-o3 --release "\$out/\$name.rs" "\$out/o3" > "\$out/o3.build" 2>&1; then
    timeout 60 "\$out/o3" < /dev/null > "\$out/o3.out" 2> /dev/null; status_o3=\$?
  fi
  if timeout 600 bash "\$dir/rattle-build.sh" --backend llvm --release "\$out/\$name.rs" "\$out/llvm" > "\$out/llvm.build" 2>&1; then
    timeout 60 "\$out/llvm" < /dev/null > "\$out/llvm.out" 2> /dev/null; status_llvm=\$?
  fi
  same() { [ "\$status_rustc" != build ] && [ "\$1" = "\$status_rustc" ] && cmp -s "\$out/rustc.out" "\$out/\$2.out" && echo same || echo differs; }
  local o3=\$status_o3 llvm=\$status_llvm
  [ "\$o3" = build ] || o3=\$(same "\$status_o3" o3)
  [ "\$llvm" = build ] || llvm=\$(same "\$status_llvm" llvm)
  local reason=
  [ "\$status_o3" != build ] || reason=\$(grep -m1 '^error' "\$out/o3.build" | cut -c1-140)
  [ -n "\$reason" ] || [ "\$status_llvm" != build ] || reason=\$(grep -m1 -i 'error' "\$out/llvm.build" | cut -c1-140)
  [ "\$status_rustc" != build ] || reason="rustc: \$(grep -m1 '^error' "\$out/rustc.build" | cut -c1-120)"
  printf '%s\t%s\t%s\t%s\t%s\n' "\$base" "\$status_rustc" "\$o3" "\$llvm" "\$reason"
}
export -f run_one
export dir
mkdir -p "\$dir/out"
\${DANGER_LIMIT:-timeout} 120m bash -c 'for file in "\$dir"/programs/*.rs; do run_one "\$file"; done'
find "\$dir" -delete
EOF
)
printf '%s\n' "$remote" | timeout 7500 sh -c "$host" > "$work/results.tsv" 2> "$work/run.log" ||
  { echo "the run failed:" >&2; tail -20 "$work/run.log" >&2; exit 1; }

total=$(wc -l < "$work/results.tsv")
rustc_ok=$(awk -F'\t' '$2 != "build"' "$work/results.tsv" | wc -l)
o3_same=$(awk -F'\t' '$3 == "same"' "$work/results.tsv" | wc -l)
llvm_same=$(awk -F'\t' '$4 == "same"' "$work/results.tsv" | wc -l)
all_same=$(awk -F'\t' '$3 == "same" && $4 == "same"' "$work/results.tsv" | wc -l)
percent() { awk -v a="$1" -v b="$2" 'BEGIN { printf "%.1f%%", b ? 100 * a / b : 0 }'; }
{
  echo "# Single-file programs on rustc, Rattle O3 and LLVM"
  echo
  echo "\`scripts/programs.sh\` writes this page; do not edit it by hand. Each program is built with"
  echo "\`rustc -O\` (edition 2021), Rattle O3 and the LLVM back end (\`scripts/rattle-build.sh --release\`, unproved"
  echo "builds with the fork's trusted compiler), run with no input, and compared with the rustc build's"
  echo "standard output and exit status."
  echo
  echo "**$all_same of $total programs ($(percent "$all_same" "$total")) build and run identically on all three.**"
  echo "rustc builds $rustc_ok; Rattle O3 matches it on $o3_same, LLVM on $llvm_same."
  echo
  echo "| Program | rustc exit | Rattle O3 | LLVM | First error |"
  echo "|---|---|---|---|---|"
  sort "$work/results.tsv" | awk -F'\t' '{ gsub(/\|/, "\\|", $5); printf "| %s | %s | %s | %s | %s |\n", $1, $2, $3, $4, $5 }'
} > "$root/corpus/programs.md"
sed -n '/^\*\*/,/^rustc/p' "$root/corpus/programs.md"
