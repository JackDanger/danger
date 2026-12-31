#!/usr/bin/env bash
# Linux host test. Exercise the same helper that the CLI sends over stdin.
set -euo pipefail
helper="$(cd "$(dirname "$0")" && pwd)/rattle-library.sh"
work=$(mktemp -d)
trap 'find "$work" -depth -delete' EXIT
sources="$work/My Rattle"
rattle="$sources/compiler"
fork_root=$work
mir_llvm="$work/mir-llvm"
bazel_library="$sources/bazel-bin/library"
build_mode=debug
MIR_CACHE="$work/MIR"
panic_options=()
unset check unwinds danger_model RATTLE_LIBRARY
mkdir -p "$sources/library/core/src" "$bazel_library/core" "$bazel_library/std" "$mir_llvm"
echo source > "$sources/library/core/src/lib.rt"
echo stale > "$bazel_library/core/core.rti"
echo stale > "$bazel_library/std/std.rti"
cat > "$rattle" <<'SH'
#!/usr/bin/env bash
set -eu
if [[ $1 == --help ]]; then
  echo '--library-crates --target TARGET'
  exit 0
fi
step=$1
shift
echo "$step $*" >> "$0.steps"
while (( $# )); do
  case "$1" in
    --output|--codegen-output) echo "$step" > "$2"; shift ;;
    --interface|--codegen-interface) [[ -s $2 ]] || exit 7; shift ;;
    *.rtb|*.rtg) [[ -s $1 ]] || exit 7 ;;
  esac
  shift
done
SH
cat > "$mir_llvm/library.sh" <<'SH'
#!/usr/bin/env bash
set -eu
while (( $# > 0 )); do
  case "$1" in
    --library) [[ ! -f $2/core/core.rti ]] || exit 7 ;;
    --output) mkdir -p "$2/std"; echo ok > "$2/std/std.rtm" ;;
  esac
  shift 2
done
SH
chmod +x "$rattle" "$mir_llvm/library.sh"
(
  backend=rattle-o3
  build_mode=release
  source "$helper"
  # The back end's library is built once, and never taken from an unrelated Bazel build.
  [[ $rattle_lib == "$MIR_CACHE"/*/release-rattle-o3-x86_64 ]]
  [[ ${named[0]} == "core=$rattle_lib/core/core.rti" ]]
  for crate in core std; do
    # An O3 or ARM64 build reads the library's bodies as well as its x86-64 code.
    for ext in rti rtc rtb rtg rts; do [[ -s $rattle_lib/$crate/$crate.$ext ]]; done
  done
  [[ $(grep -c '^object -O3 .*--no-debug-assertions' "$rattle.steps") == 7 ]]
  [[ ${#lib_flags[@]} == 14 && ${#target_flags[@]} == 0 ]]
  built=$(wc -l < "$rattle.steps")
  source "$helper"
  [[ $(wc -l < "$rattle.steps") == "$built" ]]
  [[ -z $(find "$MIR_CACHE" -name '*.lock' -print -quit) ]]
)
(
  backend=rattle
  target=aarch64
  uname() { echo Darwin; }
  source "$helper"
  [[ ${target_flags[*]} == '--target arm64-macos' ]]
  [[ $rattle_lib == "$MIR_CACHE"/*/debug-rattle-aarch64 ]]
  # LLVM makes native programs there too.
  backend=llvm
  source "$helper"
  [[ ${target_flags[*]} == '--target arm64-macos' ]]
  uname() { echo Linux; }
  source "$helper"
  [[ ${target_flags[*]} == '--target aarch64-linux' ]]
)
key() (
  backend=
  source "$helper"
  [[ -s "$library/std/std.rtm" ]]
  printf '%s' "$library"
)
first=$(key)
[[ $first == "$(key)" ]]
echo changed >> "$sources/library/core/src/lib.rt"
second=$(key)
[[ $first != "$second" ]]
echo changed > "$sources/library/core/src/other file.rt"
third=$(key)
[[ $second != "$third" ]]
mv "$sources/library/core/src/other file.rt" "$sources/library/core/src/renamed.rt"
fourth=$(key)
[[ $third != "$fourth" ]]
echo '# new compiler' >> "$rattle"
[[ $fourth != "$(key)" ]]
# A binary-only release kit uses the existing compiler-only key.
(
  sources="$work/empty"
  bazel_library="$work/absent"
  mir_llvm="$work/absent"
  cached="$MIR_CACHE/$(sha256sum < "$rattle" | cut -c1-16)/debug"
  mkdir -p "$cached/std"
  echo prebuilt > "$cached/std/std.rtm"
  [[ $(key) == "$cached" ]]
)

# Both the standalone fallback and mir-llvm/library.sh must use the
# same panic mode for every interface and MIR, even in paths with spaces.
cat > "$rattle" <<'FAKE'
#!/usr/bin/env bash
set -eu
if [[ $1 == --help ]]; then
  echo '--library-crates --panic unwind|abort'
  exit 0
fi
shift
panic=abort
codegen=
while (( $# > 1 )); do
  case "$1" in
    --panic) panic=$2 ;;
    --output) output=$2 ;;
    --codegen-output) codegen=$2 ;;
    --interface|--codegen-interface) [[ -s $2 ]] || exit 7 ;;
    --crate-name) crate=$2 ;;
    --library-crates) ;;
    *) exit 8 ;;
  esac
  shift 2
done
[[ $panic == unwind ]] || exit 9
[[ $crate != "${FAIL_CRATE:-}" ]] || exit 10
echo "$panic" > "$output"
[[ -z $codegen ]] || echo "$panic" > "$codegen"
FAKE
(
  mir_llvm="$work/absent"
  unwinds=1
  panic_options=(--panic unwind)
  library=$(key)
  [[ $library == */debug-unwind && $(cat "$library/std/std.rtm") == unwind ]]
)
writer="$(dirname "$helper")/../rattle/rattle/tools/mir-llvm/library.sh"
if [[ -x $writer ]]; then
  out="$work/MIR with spaces/debug-unwind"
  write_library() {
    "$writer" --rattle "$rattle" --sources "$sources" --library "$bazel_library" \
      --mode debug --panic unwind --output "$out"
  }
  if FAIL_CRATE=alloc write_library; then exit 11; fi
  [[ ! -d $out && -z $(find "$work/MIR with spaces" -mindepth 1 -print -quit) ]]
  write_library & first_writer=$!
  write_library
  wait "$first_writer"
  [[ $(cat "$out/std/std.rtm") == unwind ]]
  [[ -z $(find "$work/MIR with spaces" -name 'debug-unwind.*' -print -quit) ]]
  # A MIR-only cache cannot stand in for the native reference compiler.
  if "$writer" --rattle "$rattle" --sources "$sources" --mode debug --native --output "$out" \
      > "$work/native.log" 2>&1; then exit 12; fi
  grep -q 'separate --output' "$work/native.log"
  cat > "$rattle" <<'FAKE'
#!/usr/bin/env bash
set -eu
step=$1
shift
while (( $# )); do
  case "$1" in
    --output|--codegen-output|--export-output) echo "$step" > "$2"; shift ;;
    --interface|--codegen-interface) [[ -s $2 ]]; shift ;;
    *.rtb) [[ -s $1 ]] ;;
  esac
  shift
done
FAKE
  for mode in debug release; do
    out="$work/MIR with spaces/$mode"
    "$writer" --rattle "$rattle" --sources "$sources" --mode "$mode" --native --output "$out"
    for crate in core std; do
      for ext in rti rtc rtb rtg rtm baseline.rto rto rts; do
        [[ -s $out/$crate/$crate.$ext ]]
      done
    done
  done
fi
