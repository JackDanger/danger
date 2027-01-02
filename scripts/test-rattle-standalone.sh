#!/usr/bin/env bash
# Check the Linux host protocol without a real compiler, proof kit or LLVM.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(realpath "$(mktemp -d)")
trap 'find "$work" -depth -delete' EXIT
trap 'cat "$work/log" "$work/steps" >&2' ERR
export RATTLE_SOURCES="$work/Rattle sources" RATTLE="$work/compiler" MIR_CACHE="$work/cache"
export RATTLE_PROOFS_ROOT="$work/proofs" MIR_LLVM="$work/mir" CLANG="$work/missing"
export RATTLE_VERDICT_SCOPED=1 STEPS="$work/steps"
unset RATTLE_PROOFS RATTLE_LIBRARY
kit="$RATTLE_PROOFS_ROOT/current-release"
src="$work/sample project"
mkdir -p "$kit/src" "$MIR_LLVM" "$RATTLE_SOURCES/library/core/src" \
  "$src/proofs/Impls" "$src/specs" "$src/lemmas" "$src/src"
touch "$RATTLE_SOURCES/library/core/src/lib.rt" "$src"/src/lib.{rs,rt}
touch "$src"/proofs/{Lib,Impls,Impls/Traits}.antt "$src"/specs/Lib.antt "$src"/lemmas/Math.antt
echo logic > "$kit/logic.list"
echo linux > "$kit/linux_logic.list"
# A program's record names these by their hashes.
mkdir -p "$kit/bazel" "$kit/library/core"
touch "$kit/bazel/logic.hashes" "$kit/library/core/core.contracts"

cat > "$MIR_LLVM/library.sh" <<'SH'
#!/usr/bin/env bash
set -eu
while [[ $1 != --output ]]; do shift; done
for crate in core std; do
  mkdir -p "$2/$crate"
  touch "$2/$crate/$crate".{rti,rtc,rtm}
done
SH

cat > "$RATTLE" <<'SH'
#!/usr/bin/env bash
set -eu
action=$1
shift
if [[ $action == --help ]]; then echo '--library-crates'; exit 0; fi
echo "$action" >> "$STEPS"
printf '%s\n' "$@" > "$STEPS.$action"
if [[ $action == contracts || $action == theorem || $action == typing ]]; then
  [[ $PWD == */current-release/src && $0 == */current-release/rattle ]]
fi
while (( $# )); do
  case $1 in
    --output) echo "$action" > "$2" ;;
    --interface|--codegen-interface)
      [[ $action != interface && $action != mir || -f $2 ]] ;;
    --contracts) [[ $2 != */sample.contracts || -s $2 ]] ;;
  esac
  shift
done
if [[ $action == "$FAIL" ]]; then echo "rejected $action" >&2; exit 1; fi
SH
chmod +x "$RATTLE" "$MIR_LLVM/library.sh"
cp "$RATTLE" "$kit/rattle"
run() {
  local script=$1 fail=$2 expected=$3 status=0
  shift 3
  : > "$STEPS"
  : > "$work/result"
  FAIL="$fail" bash "$here/rattle-$script.sh" --crate-name sample --release --feature abc \
    "$@" "$work/result" > "$work/log" 2>&1 || status=$?
  [[ $status == "$expected" ]]
  if (( expected )); then
    [[ ! -s $work/result ]]
    [[ -z $fail ]] || grep -q "rejected $fail" "$work/log"
  fi
}
build=(--lib --edition 2024 "$src/src/lib.rs")
for backend in rattle rattle-o3 llvm; do
  run build '' 0 --backend "$backend" "${build[@]}"
  printf 'compiled\n' | cmp - "$work/result"
  [[ $(paste -sd, "$STEPS") == interface,mir ]]
  for step in interface mir; do
    grep -qx 'sample/2024' "$STEPS.$step"
    grep -qx 'sample/abc' "$STEPS.$step"
    grep -qx -- '--no-debug-assertions' "$STEPS.$step"
  done
done
for step in interface mir; do run build "$step" 1 --backend rattle "${build[@]}"; done
run build '' 2 --backend llvm --target-cpu native "${build[@]}"
[[ ! -s $STEPS ]]

prove=(--lib --crate-dir "$src" "$src/src/lib.rt")
run verdict '' 0 --llvm --target aarch64 "${prove[@]}"
printf 'compiled\n' | cmp - "$work/result"
[[ $(paste -sd, "$STEPS") == contracts,theorem,typing ]]
grep -Fqx "danger: checked sample contracts, theorem and MIR typing with kit current-release" "$work/log"
grep -Fqx "Lib.antt=$src/specs/Lib.antt" "$STEPS.contracts"
grep -Fqx "Lemmas/Math.antt=$src/lemmas/Math.antt" "$STEPS.contracts"
for f in Impls Impls/Traits; do
  grep -Fqx "../proofs/$f.antt=$src/proofs/$f.antt" "$STEPS.contracts"
  grep -Fqx "$f.antt=$src/proofs/$f.antt" "$STEPS.theorem"
done
grep -Fqx "Lib.antt=$src/proofs/Lib.antt" "$STEPS.theorem"
grep -q '/sample.contracts$' "$STEPS.theorem"
[[ $(cat "$STEPS.typing") != */sample.contracts* ]]
for step in contracts theorem typing; do run verdict "$step" 1 "${prove[@]}"; done
run verdict '' 2 --llvm --target-cpu native "${prove[@]}"
[[ ! -s $STEPS ]]
run verdict '' 0 "${build[@]}"
for step in contracts theorem; do
  grep -q '^Lib.antt=.*/Lib.antt$' "$STEPS.$step"
  grep -qx 'sample/2024' "$STEPS.$step"
done

# Programs still need a link verdict with fallback disabled.
run verdict '' 0 --crate-dir "$src" "$src/src/lib.rt"
[[ $(paste -sd, "$STEPS") == bodies,theorem,verdict && $(cat "$work/result") == verdict ]]
grep -qx -- '--no-fallback' "$STEPS.verdict"
grep -qx -- '--spec' "$STEPS.theorem"
grep -Fqx "Lib.antt=$src/specs/Lib.antt" "$STEPS.theorem"
grep -Fqx "Lib.antt=$src/proofs/Lib.antt" "$STEPS.theorem"
