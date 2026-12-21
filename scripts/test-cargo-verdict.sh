#!/usr/bin/env bash
# Linux host test. A fake kit checks which Rattle steps the CLI requests and
# what the user sees. This test exercises proof routing, not proof validity.
set -euo pipefail
helper="$(cd "$(dirname "$0")" && pwd)/cargo-verdict.sh"
work=$(mktemp -d)
trap 'find "$work" -depth -delete' EXIT
trap 'cat "$work/log" "$work/steps" >&2' ERR
export RATTLE_PROOFS="$work/kit" MIR_LLVM="$work/mir" STEPS="$work/steps"
mkdir -p "$RATTLE_PROOFS/src" "$MIR_LLVM/runtime"
for crate in core os access global alloc heap std; do
  mkdir -p "$RATTLE_PROOFS/src/library/$crate/src"
  echo src > "$RATTLE_PROOFS/src/library/$crate/src/lib.rt"
done
echo logic > "$RATTLE_PROOFS/logic.list"
echo linux > "$RATTLE_PROOFS/linux_logic.list"
printf 'dep\tlib.rs\t-\napp\tmain.rs\tdep\n' > "$work/crates.tsv"
: > "$work/options.txt"
cat > "$RATTLE_PROOFS/rattle" <<'SH'
#!/usr/bin/env bash
set -eu
action=$1
shift
while (( $# )); do
  case $1 in
    --crate-name) crate=$2 ;;
    --output) output=$2 ;;
    --no-fallback) strict=yes ;;
    --unproved) unproved=yes ;;
    core=library/core/src/lib.rt) library=yes ;;
    --no-debug-assertions) [[ $2 != core ]] || release=yes ;;
    -O3) optimized=yes ;;
  esac
  shift
done
echo "$crate $action" >> "$STEPS"
echo "$action" > "$output"
case $action in
  verdict) [[ ${strict:-} == yes ]] ;;
  build)
    [[ ${unproved:-} == yes && ${library:-} == yes && ${optimized:-} == yes && ${release:-} == yes ]]
    echo 'note: this build checks no proof' >&2 ;;
esac
if [[ $FAIL == "$crate $action" ]]; then
  echo "rejected $crate $action" >&2
  exit "$CODE"
fi
SH
chmod +x "$RATTLE_PROOFS/rattle"
run() {
  local expected=$1 failure=$2 code=$3 status=0
  shift 3
  : > "$STEPS"
  rm -f "$work/out"
  FAIL="$failure" CODE="$code" bash "$helper" --backend rattle-o3 "$@" "$work" "$work/out" > "$work/log" 2>&1 || status=$?
  [[ $status == "$expected" ]]
  if (( expected )); then
    [[ ! -e $work/out && $(cat "$work/log") != *"whole-program safety verdict"* ]]
  fi
}

run 0 '' 0 --check
grep -q 'crate proofs only' "$work/log"
[[ $(cat "$work/out") == compiled && $(tail -1 "$STEPS") == 'app typing' ]]
run 0 '' 0 --trust-deps
grep -q 'whole-program safety verdict' "$work/log"
[[ $(cat "$work/out") == verdict && $(tail -1 "$STEPS") == 'app verdict' ]]
run 1 'app verdict' 1 --trust-deps
grep -q 'rejected app verdict' "$work/log"
run 1 'app typing' 1 --check --trust-deps
grep -q 'MIR typing' "$work/log"
run 1 'dep contracts' 1
grep -q 'rejected dep contracts' "$work/log"
run 0 'dep contracts' 1 --trust-deps --check
grep -q 'trusted boundary: dep' "$work/log"
[[ ! -e $work/verdict-out/dep.contracts && $(tail -1 "$STEPS") == 'app typing' ]]
run 0 'dep theorem' 1 --trust-deps --release
grep -q 'trusted boundary: dep' "$work/log"
grep -q 'app typing' "$STEPS"
grep -q 'without a whole-program verdict' "$work/log"
grep -q 'note: this build checks no proof' "$work/log"
[[ $(cat "$work/out") == build && $(cat "$STEPS") != *'app verdict'* ]]
run 1 'dep theorem' 137 --trust-deps
grep -q 'status 137' "$work/log"
run 1 'app theorem' 1 --trust-deps
grep -q 'root crate .* failed' "$work/log"

# Refuse an incompatible runtime before sending any requests to the compiler.
echo 'old runtime' > "$MIR_LLVM/runtime/runtime.c"
run 1 '' 0 --backend llvm --target aarch64
grep -q 'AArch64 runtime' "$work/log"
[[ ! -s $STEPS ]]
