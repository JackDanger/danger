#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# run.sh BASE OUT [t1 t2 t3]: the M1 ladder of PLAN.md section 2, built by stage0 with backend-a64.
#
# Each test is core plus one crate, built by bootstrap/stage0-cache.sh on the base WORK BASE (one made
# for core with any backend, such as scratch/P0/base-core) into OUT/<test>, and then run here:
#   t1  fn main() -> u8 { 42 }                                  exit 42
#   t2  add9 with 9 arguments, fib(20) % 256, a struct by address exit 200 (1, 2, 3 name the part)
#   t3  #[system_call = "write"] hello to fd 1; write(99) = -9   exit 42 and stdout "hello\n"
# t3's crate is named os, because the front end allows #[system_call] only in core, alloc, os and std.
# Each must also be a Mach-O arm64 file that `codesign -v` accepts.
#
# IMAGE_ONLY=1 stops at the images, OUT/<test>/image, which any machine can make. IMAGES=DIR takes DIR/<test>/image
# instead of running stage0, and BASE isn't used.
#
# A stage0 run is a heavy job, so each takes the build lock /Volumes/StorSSD/rattle/.buildlock (LOCK=
# names another, LOCK=none takes none). JOBS defaults to 4. Use an ANTT_CACHE_DIR of its own for
# backend-a64 runs: stage0's step modules are all named Build.*, and an x86 run elaborates them again.
set -uo pipefail
[ $# -ge 2 ] || { echo "usage: run.sh BASE OUT [t1 t2 t3]" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
base=$1 out=$2
shift 2
tests=("$@")
[ ${#tests[@]} -gt 0 ] || tests=(t1 t2 t3)
mkdir -p "$out" && out=$(cd "$out" && pwd)
lock=${LOCK:-/Volumes/StorSSD/rattle/.buildlock}
failed=0
[ "${IMAGE_ONLY:-}" = 1 ] && made=image || made=program
[ -n "${IMAGES:-}" ] && step=link || step=stage0

for t in "${tests[@]}"; do
  case $t in
    t1) crate=app want=42 stdout= ;;
    t2) crate=app want=200 stdout= ;;
    t3) crate=os want=42 stdout='hello' ;;
    *) echo "run.sh: no test $t" >&2; exit 2 ;;
  esac
  rm -rf "$out/$t" && mkdir -p "$out/$t"
  printf 'core %s\n%s %s\n' "$repo/library/core/src/lib.rt" "$crate" "$here/$t/main.rt" > "$out/$t/crates"
  if [ "$lock" != none ]; then until mkdir "$lock" 2>/dev/null; do sleep 20; done; fi
  start=$(date +%s)
  if [ -n "${IMAGES:-}" ]; then
    LINK_DIR="$out/$t/link" bash "$repo/bootstrap/backend-a64/container/link.sh" "$IMAGES/$t/image" "$out/$t/program" 2> "$out/$t/build.err"
  else
  JOBS=${JOBS:-4} BACKEND=backend-a64 SKIP_BACKEND_PROOF=1 WORK="$out/$t/work" \
    bash "$repo/bootstrap/stage0-cache.sh" "$base" "$out/$t/crates" "$out/$t/$made" > "$out/$t/build.out" 2> "$out/$t/build.err"
  fi
  status=$?
  [ "$lock" = none ] || rmdir "$lock"
  echo "$t: $step status $status in $(($(date +%s) - start)) s"
  if [ $status != 0 ]; then
    grep -v '^skipped ' "$out/$t/build.err" | tail -5
    failed=1
    continue
  fi
  [ "${IMAGE_ONLY:-}" != 1 ] || continue
  verdict=pass
  file "$out/$t/program" | grep -q 'Mach-O 64-bit executable arm64' || verdict=fail
  codesign -v "$out/$t/program" 2> /dev/null || verdict=fail
  "$out/$t/program" > "$out/$t/stdout"
  code=$?
  [ $code = "$want" ] || verdict=fail
  [ "$(cat "$out/$t/stdout")" = "$stdout" ] || verdict=fail
  echo "$t: $verdict: exit $code (want $want), stdout $(od -An -c "$out/$t/stdout" | tr -s ' ' | head -c 60)," \
    "$(file -b "$out/$t/program" | cut -d, -f1), codesign $(codesign -v "$out/$t/program" 2>&1 && echo ok)"
  [ $verdict = pass ] || failed=1
done
exit $failed
