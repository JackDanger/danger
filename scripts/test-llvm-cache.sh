#!/usr/bin/env bash
# Run the real Clang and LLD on a small IR fixture. A cache hit restores
# just the executable, so a fresh staging directory has no program object.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'find "$work" -depth -delete' EXIT
cd "$work"
cp "$root/rattle/rattle/tools/mir-llvm/compile.sh" .
mkdir -p runtime/{compiler-rt,musl/include}
touch runtime/compiler-rt/empty.c runtime/musl/empty.c
cat >runtime/runtime.c <<'C'
extern int program(void);
volatile int output;
void _start(void) { output = program(); }
C
export MIR_LLVM="$work/emit" MIR_LLVM_CACHE_FILE="$work/build cache/example"
cat >emit <<'SH'
#!/usr/bin/env bash
while [[ $1 != --output ]]; do shift; done
printf 'target triple = "x86_64-unknown-linux-gnu"\ndefine i32 @program() { ret i32 %d }\n' "${VALUE:-42}" > "$2"
SH
chmod +x emit
unset CPU
build() {
  local stage=$1 expect=$2
  shift 2
  mkdir "$stage"
  ./compile.sh --output "$stage/bin" "$@"
  [[ -x $stage/bin ]]
  if [[ $expect == miss ]]; then
    [[ -s $stage/bin.o ]]
  else
    [[ ! -e $stage/bin.o ]]
  fi
}
args=(--crate example source.rtm)
build first miss "${args[@]}"
build 'second run' hit "${args[@]}"
cmp first/bin 'second run/bin'
printf 'damaged' >>"$MIR_LLVM_CACHE_FILE"
build repaired miss "${args[@]}"
cmp first/bin repaired/bin
VALUE=43 build changed miss "${args[@]}"
if cmp -s first/bin changed/bin; then exit 1; fi
VALUE=43 build new_cpu miss --target-cpu x86-64 "${args[@]}"
VALUE=43 build no_lto miss --target-cpu x86-64 --no-lto "${args[@]}"
echo 'int extra(void) { return 23; }' >runtime/musl/empty.c
VALUE=43 build new_runtime miss --target-cpu x86-64 --no-lto "${args[@]}"
VALUE=43 build same_runtime hit --target-cpu x86-64 --no-lto "${args[@]}"
VALUE=43 build checked miss --target-cpu x86-64 --no-lto --verified verdict --sha256 unused
VALUE=43 build unchanged hit --target-cpu x86-64 --no-lto "${args[@]}"

# A verdict always compiles its verified MIR again, including x86-64-v3 O3
# builds. It must neither read nor replace the ordinary executable cache.
build ordinary_v3 miss --target-cpu x86-64-v3 "${args[@]}"
DANGER_JOBS=1 build proved_v3 miss --target-cpu x86-64-v3 --verified verdict --sha256 unused
DANGER_JOBS=4 build proved_again miss --target-cpu x86-64-v3 --verified verdict --sha256 unused
cmp proved_v3/bin proved_again/bin
cmp proved_v3/bin.runtime.o proved_again/bin.runtime.o
cmp proved_v3/bin.empty.o proved_again/bin.empty.o
cmp proved_v3/bin.musl-empty.o proved_again/bin.musl-empty.o
build ordinary_again hit --target-cpu x86-64-v3 "${args[@]}"
build opt_changed miss --target-cpu x86-64-v3 --opt 2 "${args[@]}"
build opt_repeated hit --target-cpu x86-64-v3 --opt 2 "${args[@]}"
cp compile.sh compile.new
echo '# revised compiler driver' >> compile.new
mv compile.new compile.sh
build driver_changed miss --target-cpu x86-64-v3 --opt 2 "${args[@]}"
build driver_repeated hit --target-cpu x86-64-v3 --opt 2 "${args[@]}"

# Two programs sharing the last-build slot cannot mix a key and a payload.
VALUE=42 build concurrent_a miss "${args[@]}" & a=$!
VALUE=43 build concurrent_b miss "${args[@]}" & b=$!
wait "$a"
wait "$b"
if cmp -s concurrent_a/bin concurrent_b/bin; then exit 1; fi
./compile.sh --output final "${args[@]}"
cmp concurrent_a/bin final

# Exercise LLVM's reduction preference and fallback with real bitcode.
# The fixture names a byte iterator specialization but deliberately omits
# any Rust source. Keep the symbols externally reachable during pre-link.
cat >>emit <<'SH'
cat fixture.ll >> "$2"
SH
cat >fixture.ll <<'IR'
define internal i64 @"core::iter::filtering::impl-Filter-I-P::count<NonNull,core::slice::iter::Iter<Bool>,predicate>"(ptr %p) {
  ret i64 0
}
declare i64 @llvm.vector.reduce.add.v32i64(<32 x i64>)
define i64 @sum_bytes(ptr %p) {
  %a = load <32 x i8>, ptr %p, align 1
  %b = zext <32 x i8> %a to <32 x i64>
  %c = call i64 @llvm.vector.reduce.add.v32i64(<32 x i64> %b)
  ret i64 %c
}
IR
if [[ -z ${CLANG:-} ]]; then
  for candidate in clang-19 clang-20 clang-18 clang; do
    if command -v "$candidate" >/dev/null; then CLANG=$candidate; break; fi
  done
fi
export REAL_CLANG=$CLANG
cat >trace <<'SH'
#!/bin/bash
case " $* " in
  *" -prefer-inloop-reductions=true "*) echo packed >>log ;;
  *" -c "*.ll" -o "*) echo ordinary >>log ;;
esac
exec "$REAL_CLANG" "$@"
SH
chmod +x trace
check_passes() {
  local stage=$1 expected=$2
  shift 2
  : >log
  CLANG="$work/trace" build "$stage" miss --target-cpu x86-64-v3 "$@"
  [[ $(paste -sd, log) == "$expected" ]]
}
proof=(--verified verdict --sha256 unused)
check_passes packed packed "${proof[@]}"
check_passes unverified ordinary "${args[@]}"
check_passes feature ordinary "${proof[@]}" --target-feature -avx2
check_passes lower_opt ordinary "${proof[@]}" --opt 2
check_passes direct ordinary "${proof[@]}" --no-lto
cp fixture.ll bytes.ll
cat >>fixture.ll <<'IR'
declare i64 @llvm.vector.reduce.add.v16i64(<16 x i64>)
define i64 @sum_tail(ptr %p) {
  %a = load <16 x i8>, ptr %p, align 1
  %b = zext <16 x i8> %a to <16 x i64>
  %c = call i64 @llvm.vector.reduce.add.v16i64(<16 x i64> %b)
  ret i64 %c
}
IR
check_passes tail packed,ordinary "${proof[@]}"
cp bytes.ll fixture.ll
cat >>fixture.ll <<'IR'
declare i64 @llvm.vector.reduce.add.v4i64(<4 x i64>)
define i64 @sum_words(ptr %p) {
  %a = load <4 x i64>, ptr %p, align 1
  %b = call i64 @llvm.vector.reduce.add.v4i64(<4 x i64> %a)
  ret i64 %b
}
IR
check_passes mixed packed,ordinary "${proof[@]}"
# The name alone is insufficient. With no visible reduction the second
# pass compiles with the normal pre-link flags.
sed -i '/^declare/,$d' fixture.ll
check_passes no_reduction packed,ordinary "${proof[@]}"

/bin/bash "$root/scripts/test-llvm-runtime.sh"
