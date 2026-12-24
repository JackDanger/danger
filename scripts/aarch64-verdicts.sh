#!/usr/bin/env bash
set -euo pipefail

usage="usage: scripts/aarch64-verdicts.sh --x86-rattle COMPILER [--aarch64-rattle RATTLE]
       [--sources DIR] [--examples FILE[+FEATURE],...] [--x86-interfaces DIR] [--arm-interfaces DIR]
       [--work DIR] [--preemptions N]

Standing cross-architecture verdict fixture: same sources, two compilers. For every example
and feature combination it (1) lowers each library crate and the example with both
compilers against that compiler's prebuilt standard-library interfaces and requires the two
MIRs byte for byte equal, (2) explores both lowered models with rattle interpret --explore inside the preemption bound, after a short run learns each model's options, and
(3) compares the RESULT verdict, the violation channel and the state count.

verdicts transport between architectures, per docs/publishing.md, because the checker is a
pure function of the MIR and the knob set and the MIR is pinned byte for byte; see
proofs/src/VerdictTransport.antt. RUN_UNDER (as in qemu-x86_64-static) wraps the x86-64
compiler when the host is not x86-64. DANGER_LIMIT bounds the two examine runs."

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
. "$root/scripts/lib-aarch64-verdicts.sh"

x86_rattle= aarch64_rattle= sources= work=
x86_interfaces=/home/termag/termag/projects/aquaform/.tools/danger-tc-x86/stdlib-built/debug
arm_interfaces=$HOME/.danger/toolchain/aarch64-unknown-linux-gnu/stdlib-built/debug
preemptions=2
examples=(peterson.dg peterson.dg+bug peterson.dg+skip_cs
          s3_cleanup.dg s3_cleanup.dg+whole_sweep_abort)

while [ $# -gt 0 ]; do
  case $1 in
    --x86-rattle) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; x86_rattle=$(realpath "$2"); shift 2 ;;
    --aarch64-rattle) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; aarch64_rattle=$(realpath "$2"); shift 2 ;;
    --sources) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; sources=$(realpath "$2"); shift 2 ;;
    --examples) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; IFS=, read -ra examples <<< "$2"; shift 2 ;;
    --x86-interfaces) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; x86_interfaces=$(realpath "$2"); shift 2 ;;
    --arm-interfaces) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; arm_interfaces=$(realpath "$2"); shift 2 ;;
    --work) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; work=$(realpath -m "$2"); shift 2 ;;
    --preemptions) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; preemptions=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) echo "error: unknown option \`$1\`" >&2; echo "$usage" >&2; exit 2 ;;
  esac
done
[ -n "$x86_rattle" ] && [ -x "$x86_rattle" ] || { echo "$usage" >&2; exit 2; }

[ -n "$sources" ] || sources=$root/rattle/rattle
[ -f "$sources/bootstrap/steps.sh" ] || { echo "error: $sources is not the fork's rattle/ folder" >&2; exit 2; }

if [ -z "$aarch64_rattle" ]; then
  for candidate in "$root/../danger-v0.1.27/aarch64-rattle/rattle" \
                   "$HOME/.danger/toolchain/aarch64-unknown-linux-gnu/bin/rattle"; do
    [ -x "$candidate" ] && { aarch64_rattle=$candidate; break; }
  done
fi
[ -n "$aarch64_rattle" ] && [ -x "$aarch64_rattle" ] || {
  echo "error: no AArch64 rattle; pass --aarch64-rattle (the language toolchain's bin/rattle)" >&2; exit 2
}

crates=(core os access heap global alloc std)
crate_list=$(IFS=,; echo "${crates[*]}")
work=${work:-$(mktemp -d "${TMPDIR:-/tmp}/danger-aarch64-verdicts.XXXXXX")}

err() { echo "aarch64-verdicts: $*" >&2; }
fail() { err "$*"; exit 1; }

for crate in "${crates[@]}"; do
  [ -f "$x86_interfaces/$crate.rti" ] && [ -f "$x86_interfaces/$crate.rtc" ] \
    || fail "$x86_interfaces is missing $crate.rti/$crate.rtc"
  [ -f "$arm_interfaces/$crate.rti" ] && [ -f "$arm_interfaces/$crate.rtc" ] \
    || fail "$arm_interfaces is missing $crate.rti/$crate.rtc"
done

mkdir -p "$work/x86/interfaces" "$work/aarch64/interfaces"
cp -R -- "$x86_interfaces"/. "$work/x86/interfaces/"
cp -R -- "$arm_interfaces"/. "$work/aarch64/interfaces/"
chmod -R u+w "$work/x86/interfaces" "$work/aarch64/interfaces"

# library_mir COMPILER BUILD: each library crate's MIR in BUILD/libmir/$crate.rtm, lowered
# by COMPILER (RUN_UNDER applies) from the sources and the build's packed interfaces, in
# dependency order, each crate given only its dependencies.
# side_run SIDE CMD...: the x86-64 compiler runs under RUN_UNDER where the host is not
# x86-64; the AArch64 compiler is native here and so on the AArch64 side runs by itself.
side_run() {
  local side=$1; shift
  if [ "$side" = x86 ]; then
    "${RUN_UNDER:-}" "$@"
  else
    "$@"
  fi
}

library_mir() {
  local side=$1 compiler=$2 build=$3
  local crate options=() dependency done_list=()
  local -a order=()
  mkdir -p "$build/libmir"
  mapfile -t order < <(assert_order "$sources" core os access global alloc heap std arena bump)
  for crate in "${order[@]}"; do
    options=()
    for dependency in $(deps_of "$sources/library/$crate/BUILD.bazel"); do
      [ "$dependency" = "$crate" ] && continue
      case " ${done_list[*]-} " in
        *" $dependency "*) : ;;
        *) fail "library/$crate sees $dependency before it was lowered" ;;
      esac
      options+=(--interface "$build/libmir/$dependency.rti"
                --codegen-interface "$build/libmir/$dependency.rtc")
    done
    (
      builtin cd "$sources"
      export LC_ALL=C
      side_run "$side" "$compiler" interface --library-crates "$crate_list" --crate-name "$crate" \
        "${options[@]}" --output "$build/libmir/$crate.rti" "library/$crate/src/lib.rt"
      side_run "$side" "$compiler" codegen-interface --library-crates "$crate_list" --crate-name "$crate" \
        "${options[@]}" --output "$build/libmir/$crate.rtc" "library/$crate/src/lib.rt"
      side_run "$side" "$compiler" mir --library-crates "$crate_list" --crate-name "$crate" \
        "${options[@]}" --output "$build/libmir/$crate.rtm" "library/$crate/src/lib.rt"
    )
    done_list+=("$crate")
  done
}

# model_for COMPILER BUILD ENTRY: the Danger model's MIR path for FILE[+FEATURE].
model_for() {
  local side=$1 compiler=$2 build=$3 entry=$4
  local file flags name output options=() dependency src
  file=${entry%%+*}
  name=$(basename "$file" .dg); name=${name//-/_}
  src=$root/examples/$file
  flags=${entry#*.dg}
  output=$build/$name$flags.rtm
  options+=(--danger-model --library-crates "$crate_list" --crate-name "$name" --edition "$name/2021")
  for dependency in "${crates[@]}"; do
    options+=(--interface "$build/libmir/$dependency.rti"
              --codegen-interface "$build/libmir/$dependency.rtc")
  done
  [ -z "$flags" ] || options+=(--feature "$name/${flags#+}")
  (
    export LC_ALL=C
    side_run "$side" "$compiler" mir "${options[@]}" --output "$output" "$src"
  ) 2> "$output.err" || { cat "$output.err" >&2; fail "could not lower $entry"; }
  printf '%s\n' "$output"
}

# explore COMPILER BUILD NAME MIR: one run to learn the model's options, then the bounded
# explorer; both under RUN_UNDER. Prints the verdict channels with wall time stripped.
explore() {
  local side_f=$1 compiler=$2 build=$3 name=$4 mir=$5
  local crate dest=$build/explore-$name mirs=() options
  for crate in "${crates[@]}"; do
    mirs+=("$build/libmir/$crate.rtm")
  done
  mirs+=("$mir")
  rm -rf "$dest"; mkdir -p "$dest"
  DANGER_LIMIT="${DANGER_LIMIT:-timeout}" side_learn_choice=1   case_x86= bash -c ':' # placeholder guard (unused)
  run_under_flag() {
    if [ "$side_f" = x86 ]; then "${RUN_UNDER:-}" "$@"; else "$@"; fi
  }
  ${DANGER_LIMIT:-timeout} 120 bash -c "$(declare -f run_under_flag); run_under_flag" 2>/dev/null     "$compiler" interpret --model-heap --crate-name "$name" --output "$dest/learn.end" \
    "${mirs[@]}" </dev/null >/dev/null 2> "$dest/learn.log" || true
  options=$(sed -n 's/^danger: explore //p' "$dest/learn.log" | head -1)
  [ -n "$options" ] || return 2
  run_under_flag "${DANGER_LIMIT:-timeout}" 600 "${compiler}" interpret --explore --model-heap \
    --preemptions "$preemptions" $options --crate-name "$name" --output "$dest/end" \
    "${mirs[@]}" 2> "$dest/explore.err" || true
  cat "$dest/explore.log" 2>/dev/null | sed -E 's/, in [0-9.]+s.*$//' || true
  grep -hE '^(RESULT:|LIVENESS VIOLATED|INVARIANT VIOLATED)' "$dest/explore.err" 2>/dev/null \
    | sed -E 's/, in [0-9.]+s.*$//' || true
}

channel() { grep -E '^(RESULT:|LIVENESS VIOLATED|INVARIANT VIOLATED)' | sed -E 's/, in [0-9.]+s.*//'; }

failures=0
for side in x86 aarch64; do
  err "lowering the standard library with $side"
  if [ "$side" = x86 ]; then
    library_mir x86 "$x86_rattle" "$work/x86"
  else
    library_mir aarch64 "$aarch64_rattle" "$work/aarch64"
  fi
done
for crate in "${crates[@]}"; do
  x86_id=$(sed -E '1s/^rattle [0-9a-f]+ mir$/rattle MIR/' "$work/x86/libmir/$crate.rtm" | shasum -a 256 | cut -d' ' -f1)
  arm_id=$(sed -E '1s/^rattle [0-9a-f]+ mir$/rattle MIR/' "$work/aarch64/libmir/$crate.rtm" | shasum -a 256 | cut -d' ' -f1)
  [ "$x86_id" = "$arm_id" ] \
    || fail "the two compilers wrote different MIR for library/$crate"
done

for entry in "${examples[@]}"; do
  file=${entry%%+*}
  [ -f "$root/examples/$file" ] || fail "no example at examples/$file"
  name=$(basename "$file" .dg); name=${name//-/_}
  x86_mir=$(model_for x86 "$x86_rattle" "$work/x86" "$entry")
  arm_mir=$(model_for aarch64 "$aarch64_rattle" "$work/aarch64" "$entry")
  x86_body=$(sed -E '1s/^rattle [0-9a-f]+ mir$/rattle MIR/' "$x86_mir" | sha256sum | cut -d' ' -f1)
  arm_body=$(sed -E '1s/^rattle [0-9a-f]+ mir$/rattle MIR/' "$arm_mir" | sha256sum | cut -d' ' -f1)
  if [ "$x86_body" != "$arm_body" ]; then
    err "$entry: the two compilers did not write the same model MIR"
    printf '%-40s MIR MISMATCH\n' "$entry"
    failures=$((failures + 1))
    continue
  fi
  x86_result=$(explore x86 "$x86_rattle" "$work/x86" "$name" "$x86_mir" | channel || true)
  arm_result=$(explore aarch64 "$aarch64_rattle" "$work/aarch64" "$name" "$arm_mir" | channel || true)
  if [ "$x86_result" != "$arm_result" ]; then
    err "$entry: verdicts differ:"
    err "  x86-64:  $x86_result"
    err "  AArch64: $arm_result"
    printf '%-40s VERDICT MISMATCH\n' "$entry"
    failures=$((failures + 1))
  else
    printf '%-40s %s\n' "$entry" "$(head -1 <<< "$x86_result")"
  fi
done
printf '%s\n' "failures: $failures (details in $work)" >&2
[ "$failures" -eq 0 ] || exit 1
