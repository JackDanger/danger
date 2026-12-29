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
build proved_v3 miss --target-cpu x86-64-v3 --verified verdict --sha256 unused
build proved_again miss --target-cpu x86-64-v3 --verified verdict --sha256 unused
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
