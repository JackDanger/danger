#!/bin/bash
set -euo pipefail

usage="usage: library.sh --rattle COMPILER --sources RATTLE_DIR [--library BAZEL_BIN_LIBRARY] --mode debug|release [--target TARGET] [--panic unwind | --native] --output DIR

Writes the standard library into DIR/CRATE/, in the files that \`rattle build\` and compile.sh read:
each crate's interface, objects and MIR, with the MIR's .references beside it. In debug mode the
crates' Bazel outputs are copied, leaving out the proofs, and only the MIR is written. In release mode every crate is
built again without debug assertions, as Rust builds its release standard library, so that its
integer overflow wraps. With --panic unwind, or when BAZEL_BIN_LIBRARY has no interfaces, as when the
compiler reads another interface format than Bazel's, every crate's interface and MIR are written
again, and with --panic unwind the facts that \`mir-llvm emit --unwind\` reads beside each MIR; no
objects by default. --target, as \`rattle\` takes it, is for a library that is built here and not copied. With --native, also prepare both native Rattle backends from source if needed.
DIR appears whole or not at all, so a finished DIR can be reused."
rattle= sources= library= mode= output= target= panic=abort native=false
while [ $# -gt 0 ]; do
  case $1 in
    --rattle) rattle=$2; shift 2 ;;
    --sources) sources=$2; shift 2 ;;
    --library) library=$2; shift 2 ;;
    --mode) mode=$2; shift 2 ;;
    --output) output=$2; shift 2 ;;
    --panic) panic=$2; shift 2 ;;
    --target) target=$2; shift 2 ;;
    --native) native=true; shift ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) echo "$usage" >&2; exit 2 ;;
  esac
done
[ -n "$rattle" ] && [ -n "$sources" ] && [ -n "$output" ] || { echo "$usage" >&2; exit 2; }
case $mode in debug|release) ;; *) echo "$usage" >&2; exit 2 ;; esac
case $panic in abort|unwind) ;; *) echo "$usage" >&2; exit 2 ;; esac
if [[ $native == true && $panic == unwind ]]; then echo "$usage" >&2; exit 2; fi
check_output() {
  [[ -d $output ]] || return 1
  if [[ $native == true && ( ! -f $output/std/std.rtb || ! -f $output/std/std.rts ) ]]; then
    echo "$output has only MIR. Use a separate --output for --native." >&2
    exit 1
  fi
}
if [[ -d $output ]]; then check_output; exit 0; fi

crates=(core os access heap global alloc std)
built_extensions=(rti rtc rtb rtg rto baseline.rto rts)
crate_list=$(IFS=,; echo "${crates[*]}")
have_library=false
if [[ -z $target && -n $library && -e $library/core/core.rti ]]; then have_library=true; fi
if [[ $native == true && $mode == debug && $have_library == true ]]; then
  for crate in "${crates[@]}"; do
    for extension in "${built_extensions[@]}"; do
      if [[ ! -f $library/$crate/$crate.$extension ]]; then have_library=false; fi
    done
  done
fi
deps_of() {
  case "$1" in
    core) echo "" ;;
    os) echo "core" ;;
    access) echo "core os" ;;
    heap) echo "core access os" ;;
    global) echo "core" ;;
    alloc) echo "core global" ;;
    std) echo "core access alloc global heap os" ;;
    *) echo "unknown library crate $1" >&2; return 1 ;;
  esac
}
mkdir -p "$(dirname -- "$output")"
building=$(mktemp -d "$output.XXXXXXXX")
# Compilation can fail, or another process can publish the same cache
# entry first. Only the process that created this directory cleans it.
trap 'if [[ -d $building ]]; then find "$building" -depth -delete; fi' EXIT

step() {
  local crate=$1 step=$2 extension=$3
  shift 3
  local mode_options=()
  [ "$mode" = release ] && mode_options=(--no-debug-assertions "$crate")
  [ "$panic" = unwind ] && mode_options+=(--panic unwind)
  [ -n "$target" ] && mode_options+=(--target "$target")
  "$rattle" "$step" --crate-name "$crate" --library-crates "$crate_list" \
    ${mode_options[@]+"${mode_options[@]}"} \
    --output "$building/$crate/$crate.$extension" "$@"
}

for crate in "${crates[@]}"; do
  mkdir -p "$building/$crate"
  root=$sources/library/$crate/src/lib.rt
  lower_crates=$(deps_of "$crate")
  if [[ $panic == unwind || ( $have_library == false && $native == false ) ]]; then
    interfaces=()
    for lower in $lower_crates; do
      interfaces+=(--interface "$building/$lower/$lower.rti" --codegen-interface "$building/$lower/$lower.rtc")
    done
    step "$crate" interface rti ${interfaces[@]+"${interfaces[@]}"} --codegen-output "$building/$crate/$crate.rtc" "$root"
  elif [[ $mode == debug && $have_library == true ]]; then
    for extension in "${built_extensions[@]}"; do
      [ ! -e "$library/$crate/$crate.$extension" ] || cp -L -- "$library/$crate/$crate.$extension" "$building/$crate/"
    done
  else
    interfaces=()
    codegen_interfaces=()
    bodies_below=()
    for lower in $lower_crates; do
      interfaces+=(--interface "$building/$lower/$lower.rti")
      codegen_interfaces+=(--codegen-interface "$building/$lower/$lower.rtc")
      bodies_below+=("$building/$lower/$lower.rtb")
    done
    step "$crate" interface rti ${interfaces[@]+"${interfaces[@]}"} ${codegen_interfaces[@]+"${codegen_interfaces[@]}"} \
      --codegen-output "$building/$crate/$crate.rtc" "$root"
    step "$crate" bodies rtb ${interfaces[@]+"${interfaces[@]}"} ${codegen_interfaces[@]+"${codegen_interfaces[@]}"} \
      --export-output "$building/$crate/$crate.rtg" "$root"
    step "$crate" object baseline.rto --baseline ${interfaces[@]+"${interfaces[@]}"} ${codegen_interfaces[@]+"${codegen_interfaces[@]}"} "$root"
    step "$crate" object rto "$building/$crate/$crate.rtb" ${bodies_below[@]+"${bodies_below[@]}"} -O3
    ln -s "$crate.rto" "$building/$crate/$crate.rts"
  fi
  mir_interfaces=()
  for lower in $lower_crates; do
    mir_interfaces+=(--interface "$building/$lower/$lower.rti" --codegen-interface "$building/$lower/$lower.rtc")
  done
  step "$crate" mir rtm ${mir_interfaces[@]+"${mir_interfaces[@]}"} "$root"
done
if mv -T -- "$building" "$output" 2>/dev/null; then
  :
else
  # Atomic publish on systems without GNU mv -T (e.g. macOS): mkdir is atomic on POSIX.
  lock="$output.lock"
  while ! mkdir "$lock" 2>/dev/null; do
    [[ -d $output ]] && break
    sleep 0.05
  done
  if [[ ! -d $output ]]; then
    mv -- "$building" "$output" 2>/dev/null || true
  fi
  rmdir "$lock" 2>/dev/null || true
fi
# A competing writer may have published a MIR-only directory first.
check_output
