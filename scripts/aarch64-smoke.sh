#!/usr/bin/env bash
set -euo pipefail

usage="usage: scripts/aarch64-smoke.sh ARCHIVE [--x86-rattle COMPILER]

Smoke-tests the AArch64 archive that scripts/release.sh wrote, as docs/aarch64-host.md, \"Checks\",
describes. On x86-64 it runs the archive's executables under qemu-aarch64, with
QEMU_LD_PREFIX for the glibc that danger and mir-llvm link (default /usr/aarch64-linux-gnu); on
AArch64 it runs them directly. It unpacks ARCHIVE into a fresh folder and checks that:
  1. rattle runs and has --danger-model and --explore;
  2. with --x86-rattle, rattle mir writes the same MIR on both compilers for peterson.dg's model;
  3. danger-fork check finds mutual_exclusion violated in peterson.dg with the variant bug, and
     ends INCOMPLETE without it;
  4. both LLVM builds run peterson.dg and target cfg selects ARM64 Linux on each backend;
  5. danger check fails peterson.dg with the variant bug and passes it without.
An llvm build needs clang-19 and ld.lld for AArch64 on the host. Step 5 runs this host's cargo."

archive= x86_rattle=
while [ $# -gt 0 ]; do
  case $1 in
    --x86-rattle) [ $# -ge 2 ] || { echo "error: --x86-rattle takes a path" >&2; exit 2; }; x86_rattle=$(realpath "$2"); shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    -*) echo "error: unknown option \`$1\`" >&2; echo "$usage" >&2; exit 2 ;;
    *) [ -z "$archive" ] || { echo "$usage" >&2; exit 2; }; archive=$(realpath "$1"); shift ;;
  esac
done
[ -n "$archive" ] && [ -f "$archive" ] || { echo "$usage" >&2; exit 2; }

fail() { echo "aarch64-smoke.sh: $*" >&2; exit 1; }
case $(uname -m) in
  aarch64) run=() ;;
  x86_64)
    command -v qemu-aarch64 > /dev/null || fail "needs qemu-aarch64 on PATH; install qemu-user"
    export QEMU_LD_PREFIX=${QEMU_LD_PREFIX:-/usr/aarch64-linux-gnu}
    [ -d "$QEMU_LD_PREFIX" ] || fail "no AArch64 glibc at $QEMU_LD_PREFIX; install libc6-arm64-cross or set QEMU_LD_PREFIX"
    run=(qemu-aarch64)
    [ -n "$(ls /proc/sys/fs/binfmt_misc/qemu-aarch64 2> /dev/null)" ] \
      || fail "danger-fork and danger start AArch64 executables themselves, which needs binfmt_misc to know qemu-aarch64; install qemu-user-binfmt"
    ;;
  *) fail "runs on x86-64 or AArch64, not $(uname -m)" ;;
esac

trial=$(mktemp -d "${TMPDIR:-/tmp}/danger-aarch64-smoke.XXXXXX")
cleanup() {
  find "$trial" -type d -exec chmod u+w {} + 2> /dev/null || true
  find "$trial" -mindepth 1 \( -type f -o -type l \) -delete
  find "$trial" -depth -type d -empty -delete
}
trap cleanup EXIT
tar -C "$trial" -xzf "$archive"
top=$(find "$trial" -mindepth 1 -maxdepth 1 -type d -name 'danger-*' | head -1)
[ -n "$top" ] || fail "$archive holds no danger-VERSION/ folder"
toolchain=$top/lib/danger/toolchain
rattle=$toolchain/bin/rattle
example=$top/lib/danger/examples/peterson.dg
export DANGER_TARGET_DIR=$trial/cache
unset DANGER_HOME DANGER_TOOLCHAIN DANGER_BUILD_HOST

file -L "$rattle" | grep -q 'ARM aarch64' || fail "$rattle is not an AArch64 executable"
help=$("${run[@]}" "$rattle" --help 2>&1 || true)
for option in --danger-model --explore; do
  grep -q -- "$option" <<< "$help" || fail "the AArch64 rattle has no $option"
done
echo "aarch64-smoke.sh: 1. rattle runs" >&2

if [ -n "$x86_rattle" ]; then
  library=$toolchain/mir/$(sha256sum < "$rattle" | cut -c1-16)/debug
  crates=(core os access heap global alloc std)
  interfaces=()
  for crate in "${crates[@]}"; do
    interfaces+=(--interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc")
  done
  for compiler in aarch64 x86; do
    if [ $compiler = aarch64 ]; then lower=("${run[@]}" "$rattle"); else lower=("$x86_rattle"); fi
    "${lower[@]}" mir --danger-model --library-crates "$(IFS=,; echo "${crates[*]}")" --crate-name peterson \
      "${interfaces[@]}" --edition peterson/2021 --output "$trial/peterson.$compiler.rtm" "$example"
  done
  cmp -s "$trial/peterson.aarch64.rtm" "$trial/peterson.x86.rtm" \
    || fail "the AArch64 and x86-64 compilers wrote different MIR for peterson.dg's model"
  echo "aarch64-smoke.sh: 2. both compilers write the same MIR" >&2
fi

fork=$top/bin/danger-fork
export DANGER_FORK_TARGET=aarch64
if "$fork" check "$example" --variant bug > "$trial/fork-bug.log" 2>&1; then
  fail "danger-fork passed peterson.dg with the variant bug; see the log above"
fi
grep -q 'mutual_exclusion' "$trial/fork-bug.log" || { cat "$trial/fork-bug.log" >&2; fail "danger-fork did not report mutual_exclusion violated"; }
"$fork" check "$example" > "$trial/fork-pass.log" 2>&1 || true
grep -q 'INCOMPLETE' "$trial/fork-pass.log" || { cat "$trial/fork-pass.log" >&2; fail "danger-fork did not end INCOMPLETE on peterson.dg"; }
echo "aarch64-smoke.sh: 3. danger-fork check fails the bug and bounds the fix" >&2

built=$("$fork" build "$example" --backend llvm --output "$trial/peterson-fork" 2> "$trial/fork-build.log") \
  || { cat "$trial/fork-build.log" >&2; fail "danger-fork could not build peterson.dg"; }
"${run[@]}" "$built" > /dev/null || fail "the danger-fork build of peterson.dg exited nonzero"
danger=$top/bin/danger
built=$("${run[@]}" "$danger" build "$example" --backend llvm --target aarch64 2> "$trial/build.log") \
  || { cat "$trial/build.log" >&2; fail "danger build --backend llvm could not build peterson.dg"; }
"${run[@]}" "$built" > /dev/null || fail "the danger build of peterson.dg exited nonzero"
# An ELF header alone cannot catch a front end that expanded the x86 branch.
cat > "$trial/platform.rs" <<'RS'
fn main() {
    #[cfg(all(target_arch = "aarch64", target_os = "linux", target_vendor = "unknown",
              target_env = "gnu", target_feature = "neon", not(target_feature = "sse2")))]
    println!("arm-linux");
}
RS
for backend in rattle rattle-o3 llvm; do
  "${run[@]}" "$danger" build "$trial/platform.rs" --backend "$backend" --target aarch64 \
    --unproved -o "$trial/platform" > "$trial/platform.log" 2>&1 \
    || { cat "$trial/platform.log" >&2; fail "$backend did not build platform.rs"; }
  [[ $("${run[@]}" "$trial/platform") == arm-linux ]] || fail "$backend selected the wrong cfg"
done
echo "aarch64-smoke.sh: 4. both builds run and all backends select ARM64 Linux" >&2

if "${run[@]}" "$danger" check "$example" --variant bug > "$trial/bug.log" 2>&1; then
  fail "danger passed peterson.dg with the variant bug"
fi
grep -q '^INVARIANT VIOLATED: `mutual_exclusion`' "$trial/bug.log" || { cat "$trial/bug.log" >&2; fail "danger check did not violate mutual_exclusion"; }
"${run[@]}" "$danger" check "$example" > "$trial/pass.log" 2>&1 || { cat "$trial/pass.log" >&2; fail "danger check did not pass peterson.dg"; }
echo "aarch64-smoke.sh: 5. danger check fails the bug and passes the fix" >&2
echo "aarch64-smoke.sh: $archive passes" >&2
