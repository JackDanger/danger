#!/usr/bin/env bash
# Verify host-side per-crate compilation caching and --hosted native linking
# in scripts/cargo-build.sh using lightweight mock rattle/mir-llvm/clang tools.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
work=$(cd "$(mktemp -d)" && pwd -P)
trap 'find "$work" -depth -delete' EXIT

mkdir -p "$work/scripts" "$work/bin" "$work/mir-llvm/target/release" "$work/sources/library" "$work/cache"
cp "$root/scripts/cargo-build.sh" "$root/scripts/rattle-library.sh" "$root/scripts/link-image.sh" "$work/scripts/"
chmod +x "$work/scripts/cargo-build.sh"

# Minimal library sources so rattle-library.sh computes a deterministic library key.
for c in core os access heap global alloc std; do
  mkdir -p "$work/sources/library/$c/src"
  printf 'pub fn %s_lib() {}\n' "$c" > "$work/sources/library/$c/src/lib.rt"
done

log="$work/rattle.log"
link_log="$work/link.log"

cat > "$work/bin/rattle" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
if [ "${1:-}" = --help ]; then
  echo "rattle mock --library-crates --target TARGET --panic STRATEGY"
  exit 0
fi
cmd=$1
shift
crate= out= codegen= export_out= panic=
while [ $# -gt 0 ]; do
  case $1 in
    --crate-name) crate=$2; shift 2 ;;
    --output) out=$2; shift 2 ;;
    --codegen-output) codegen=$2; shift 2 ;;
    --export-output) export_out=$2; shift 2 ;;
    --panic) panic=$2; shift 2 ;;
    *) shift ;;
  esac
done
printf '%s %s\n' "$cmd" "$crate" >> "$MOCK_LOG"
case $cmd in
  interface)
    printf 'rti:%s\n' "$crate" > "$out"
    printf 'rtc:%s\n' "$crate" > "$codegen"
    ;;
  bodies)
    printf 'bodies:%s\n' "$crate" > "$out"
    printf 'rtg:%s\n' "$crate" > "$export_out"
    ;;
  mir)
    printf 'rtm:%s\n' "$crate" > "$out"
    printf 'inline:%s\n' "$crate" > "$out.inline"
    printf 'refs:%s\n' "$crate" > "$out.references"
    [ "$panic" != unwind ] || printf 'unwind:%s\n' "$crate" > "$out.unwind"
    ;;
  *)
    echo "unexpected command: $cmd" >&2
    exit 1
    ;;
esac
SH
chmod +x "$work/bin/rattle"

cat > "$work/mir-llvm/target/release/mir-llvm" <<'SH'
#!/usr/bin/env bash
exit 0
SH
chmod +x "$work/mir-llvm/target/release/mir-llvm"

cat > "$work/mir-llvm/compile.sh" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
out= hosted=0
args=("$@")
while [ $# -gt 0 ]; do
  case $1 in
    --output) out=$2; shift 2 ;;
    --hosted) hosted=1; shift ;;
    *) shift ;;
  esac
done
printf 'compile.sh hosted=%s args=%s\n' "$hosted" "${args[*]}" >> "$MOCK_LINK_LOG"
for arg in "${args[@]}"; do
  case $arg in
    *.rtm)
      [ -f "$arg" ] || { echo "missing rtm $arg" >&2; exit 1; }
      [ -f "$arg.inline" ] || { echo "missing sidecar $arg.inline" >&2; exit 1; }
      ;;
  esac
done
printf 'artifact\n' > "$out"
chmod +x "$out"
SH
chmod +x "$work/mir-llvm/compile.sh"

cat > "$work/bin/clang" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
out=
args=("$@")
while [ $# -gt 0 ]; do
  case $1 in
    -o) out=$2; shift 2 ;;
    *) shift ;;
  esac
done
printf 'clang %s\n' "${args[*]}" >> "$MOCK_LINK_LOG"
printf 'linked-binary\n' > "$out"
chmod +x "$out"
SH
chmod +x "$work/bin/clang"

export RATTLE="$work/bin/rattle"
export RATTLE_SOURCES="$work/sources"
export MIR_LLVM="$work/mir-llvm"
export MIR_CACHE="$work/cache"
export CLANG="$work/bin/clang"
export LLD="$work/bin/clang"
export MOCK_LOG="$log"
export MOCK_LINK_LOG="$link_log"
export DANGER_LLVM_CACHE=off

make_stage() {
  local stage=$1 dep_src=$2 app_src=$3 dep_feat=${4:-} app_feat=${5:-}
  rm -rf "$stage"
  mkdir -p "$stage/units/dep/src" "$stage/units/app/src"
  printf '%s\n' "$dep_src" > "$stage/units/dep/src/lib.rs"
  printf '%s\n' "$app_src" > "$stage/units/app/src/main.rs"
  printf 'dep\tunits/dep/src/lib.rs\t-\napp\tunits/app/src/main.rs\tdep\n' > "$stage/crates.tsv"
  {
    printf -- '--edition\ndep/2021\n'
    printf -- '--env\ndep/CARGO_MANIFEST_DIR=@DIR@/units/dep\n'
    [ -z "$dep_feat" ] || printf -- '--feature\ndep/%s\n' "$dep_feat"
    printf -- '--edition\napp/2021\n'
    printf -- '--env\napp/CARGO_MANIFEST_DIR=@DIR@/units/app\n'
    [ -z "$app_feat" ] || printf -- '--feature\napp/%s\n' "$app_feat"
  } > "$stage/options.txt"
}

run_build() {
  local stage=$1 out=$2
  shift 2
  : > "$log"
  : > "$link_log"
  bash "$work/scripts/cargo-build.sh" --backend llvm --target x86_64 "$@" "$stage" "$out"
}

# 1. Cold build compiles both dep and app (plus standard library once).
make_stage "$work/stage1" 'pub fn v() -> i32 { 1 }' 'fn main() { dep::v(); }'
run_build "$work/stage1" "$work/out1"
grep -qx 'interface dep' "$log"
grep -qx 'mir dep' "$log"
grep -qx 'interface app' "$log"
grep -qx 'mir app' "$log"
[ -x "$work/out1" ]

# 2. Second build in a different staging directory hits cache for both crates!
make_stage "$work/stage2" 'pub fn v() -> i32 { 1 }' 'fn main() { dep::v(); }'
run_build "$work/stage2" "$work/out2"
[ ! -s "$log" ] || { echo "expected 0 rattle invocations on warm cache, got:"; cat "$log"; exit 1; }
[ -f "$work/stage2/out/dep.rtm.inline" ]
[ -f "$work/stage2/out/dep.rtm.references" ]

# 3. Changing only app (source or app-only feature) keeps dep cached!
make_stage "$work/stage3" 'pub fn v() -> i32 { 1 }' 'fn main() { let _ = dep::v() + 1; }' '' 'extra'
run_build "$work/stage3" "$work/out3"
if grep -q ' dep$' "$log"; then
  echo "dep should have been served from cache:"; cat "$log"; exit 1
fi
grep -qx 'interface app' "$log"
grep -qx 'mir app' "$log"

# 4. Changing dep invalidates BOTH dep and app!
make_stage "$work/stage4" 'pub fn v() -> i32 { 2 }' 'fn main() { let _ = dep::v() + 1; }' '' 'extra'
run_build "$work/stage4" "$work/out4"
grep -qx 'interface dep' "$log"
grep -qx 'mir dep' "$log"
grep -qx 'interface app' "$log"
grep -qx 'mir app' "$log"

# 5. --check mode caches .bodies/.rtg independently from mir mode.
make_stage "$work/stage5" 'pub fn v() -> i32 { 2 }' 'fn main() { let _ = dep::v() + 1; }' '' 'extra'
run_build "$work/stage5" "$work/out5" --check
grep -qx 'bodies dep' "$log"
grep -qx 'bodies app' "$log"
[ "$(cat "$work/out5")" = compiled ]

make_stage "$work/stage6" 'pub fn v() -> i32 { 2 }' 'fn main() { let _ = dep::v() + 1; }' '' 'extra'
run_build "$work/stage6" "$work/out6" --check
[ ! -s "$log" ] || { echo "expected 0 rattle invocations on warm --check cache, got:"; cat "$log"; exit 1; }

# 6. DANGER_CARGO_CACHE=off bypasses the cache completely.
make_stage "$work/stage7" 'pub fn v() -> i32 { 2 }' 'fn main() { let _ = dep::v() + 1; }' '' 'extra'
DANGER_CARGO_CACHE=off run_build "$work/stage7" "$work/out7"
grep -qx 'interface dep' "$log"
grep -qx 'mir app' "$log"

# 7. Hosted native-links.txt path invokes compile.sh --hosted and links with clang.
make_stage "$work/stage8" 'pub fn v() -> i32 { 2 }' 'fn main() { let _ = dep::v() + 1; }' '' 'extra'
mkdir -p "$work/stage8/native"
printf 'fake-archive' > "$work/stage8/native/libfoo.a"
printf '@DIR@/native/libfoo.a\n-lz\n' > "$work/stage8/native-links.txt"
run_build "$work/stage8" "$work/out8"
[ ! -s "$log" ] || { echo "expected warm cache for hosted link test:"; cat "$log"; exit 1; }
grep -q 'compile.sh hosted=1 ' "$link_log"
grep -q "clang --target=x86_64-unknown-linux-gnu -fuse-ld=lld -O3 $work/stage8/out/app.hosted.o -Wl,--start-group $work/stage8/native/libfoo.a -lz -Wl,--end-group -lpthread -ldl -lm -o $work/out8" "$link_log"
[ "$(cat "$work/out8")" = linked-binary ]

# 8. An unwinding build marks every crate, shares nothing with an aborting one and unwinds in LLVM.
make_stage "$work/stage9" 'pub fn v() -> i32 { 2 }' 'fn main() { let _ = dep::v() + 1; }' '' 'extra'
run_build "$work/stage9" "$work/out9" --panic-unwind-all
grep -qx 'mir dep' "$log"
grep -qx 'mir app' "$log"
grep -q '^#!\[panic(unwind)\] pub fn v' "$work/stage9/units/dep/src/lib.rs"
grep -q '^#!\[panic(unwind)\] fn main' "$work/stage9/units/app/src/main.rs"
grep -q 'args=--unwind-as-rust ' "$link_log"

# 9. A program with native links unwinds too, through its crates' own unsafe code.
make_stage "$work/stage10" 'pub fn v() -> i32 { 2 }' 'fn main() { dep::v(); }'
printf -- '-lz\n' > "$work/stage10/native-links.txt"
: > "$link_log"
run_build "$work/stage10" "$work/out10" --panic-unwind-all
grep -q -- '--hosted --unwind-as-rust ' "$link_log"

echo "test-cargo-cache.sh: ok"
