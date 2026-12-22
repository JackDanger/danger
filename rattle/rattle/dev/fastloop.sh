#!/bin/bash
# Copyright 2026 Jack Danger
# SPDX-License-Identifier: Apache-2.0

set -euo pipefail
shopt -s inherit_errexit

usage() {
  cat << 'EOF2'
usage: dev/fastloop.sh COMPILER

Builds a dev compiler from this checkout with a trusted COMPILER, as build/fast/rattle.

It is stage 3 of bootstrap.sh alone: no prover, no O3 and no comparison of stages. As in Bazel's
dev build, a crate's object takes its own bodies and the exports of the crates below it. A step runs
again only when the contents of its inputs or the compiler changed, so after an edit it redoes only
what the edit reaches, and crates of one depth in the graph compile together. JOBS caps how many
steps run at once; it defaults to the number of processors.

Bazel's rules run it in place of build/rattle with --//bazel:rattle=//build/fast:dev, and
dev/smoke.sh checks it without Bazel.

Nothing checks what it makes. Iterate with it; prove with ./bootstrap.sh before you push.
EOF2
}

case ${1:-} in -h | --help) usage; exit 0 ;; esac
[ $# -eq 1 ] || { usage >&2; exit 2; }
given=$(realpath "$1")
cd "$(dirname "$0")/.."
source bootstrap/steps.sh

out=build/fast
keys=$out/keys
mkdir -p "$keys"
jobs=${JOBS:-$(nproc)}
compiler_sum=$(sha256sum < "$given")

if [ ! -x build/cargo/release/antt ]; then
  build_antt --config profile.release.lto=false --config profile.release.codegen-units=16
fi
[ -d build/mounts ] || bootstrap/mounts/generate.sh
generate_sources

sum() {
  { printf '%s\n' "$compiler_sum"; for word; do
      if [ -f "$word" ]; then sha256sum < "$word"; else printf '%s\n' "$word"; fi
    done; } | sha256sum | cut -d ' ' -f 1
}

fresh() {
  [ -f "$keys/$1" ] && [ "$(cat "$keys/$1")" = "$2" ]
}

crate_files() {
  find "$(dirname "$(root "$1")")" "${1%:*}/specs" -type f 2> /dev/null | sort
}

dependency_files() {
  local dependency
  for dependency in $(dependencies "$1"); do
    echo "$out/$(name "$dependency").interface" "$out/$(name "$dependency").codegen-interface"
  done
}

front() {
  local own=$out/$(name "$1") key
  key=$(sum front "$1" $(crate_files "$1") $(dependency_files "$1"))
  fresh "$(name "$1").front" "$key" && [ -f "$own.bodies" ] && [ -f "$own.codegen-interface" ] && return
  rm -f "$keys/$(name "$1").front"
  source_step "$given" "$out" "$1" bodies --export-output "$own.rtg" &
  source_step "$given" "$out" "$1" interface --codegen-output "$own.rtc"
  wait $!
  ln -f "$own.rtc" "$own.codegen-interface"
  echo "$key" > "$keys/$(name "$1").front"
  echo "  $(name "$1")"
}

exports_below() {
  local below
  for below in $(crates "$1" | sed '$d'); do
    echo "$out/$(name "$below").rtg"
  done
}

back() {
  local own=$out/$(name "$1") key
  key=$(sum back "$own.bodies" $(exports_below "$1"))
  fresh "$(name "$1").back" "$key" && [ -f "$own.object" ] && return
  rm -f "$keys/$(name "$1").back"
  step "$given" "$out" "$1" object "$own.bodies" $(exports_below "$1") 2>&1 | sed '/no theorem covers it/d' >&2
  echo "$key" > "$keys/$(name "$1").back"
}

run_all() {
  local function=$1 crate job jobs_running=() failed=0
  shift
  for crate; do
    if [ ${#jobs_running[@]} -ge "$jobs" ]; then
      wait "${jobs_running[0]}" || failed=1
      jobs_running=("${jobs_running[@]:1}")
    fi
    "$function" "$crate" &
    jobs_running+=($!)
  done
  for job in "${jobs_running[@]}"; do wait "$job" || failed=1; done
  return $failed
}

all=$(crates compiler/cli/rattle)
declare -A depth
for crate in $all; do
  above_all=0
  for dependency in $(dependencies "$crate"); do
    above_all=$((depth[$dependency] + 1 > above_all ? depth[$dependency] + 1 : above_all))
  done
  depth[$crate]=$above_all
done

start=$SECONDS
echo "Front"
for level in $(printf '%s\n' "${depth[@]}" | sort -n -u); do
  run_all front $(for crate in $all; do [ "${depth[$crate]}" -ne "$level" ] || echo "$crate"; done)
done
phase=$SECONDS
echo "Objects (front took $((phase - start)) seconds)"
run_all back $all

shims_key=$(sum shims $(crate_files compiler/antt) $(dependency_files compiler/antt))
if ! fresh antt.shims "$shims_key" || [ ! -f "$out/antt.shims" ]; then
  source_step "$given" "$out" compiler/antt shims
  echo "$shims_key" > "$keys/antt.shims"
fi
objects=$(for crate in $all; do echo "$out/$(name "$crate").object"; done)
imports_key=$(sum imports $objects)
if ! fresh rattle.imports "$imports_key" || [ ! -f "$out/rattle.imports" ]; then
  step "$given" "$out" rattle imports $objects
  echo "$imports_key" > "$keys/rattle.imports"
fi

echo "Image (objects took $((SECONDS - phase)) seconds)"
phase=$SECONDS
image_key=$(cat "$out/antt.shims" "$out/rattle.imports" | sha256sum | cut -d ' ' -f 1)
newer_source=
if [ -f "$image" ]; then
  newer_source=$(find ../antt bootstrap/image compiler/antt-facade -type f -newer "$image" -print -quit)
fi
if [ -f "$image" ] && [ -z "$newer_source" ] && [ -f "$keys/image" ] && [ "$(cat "$keys/image")" = "$image_key" ]; then
  echo "  unchanged"
else
  rm -f "$keys/image"
  mkdir -p build/stage2
  for file in antt.shims rattle.imports; do
    cmp -s "$out/$file" "build/stage2/$file" || install -m 644 "$out/$file" "build/stage2/$file"
  done
  build_image --config profile.release.lto=false --config profile.release.codegen-units=16 > "$out/image.log" 2>&1 || { cat "$out/image.log" >&2; exit 1; }
  echo "$image_key" > "$keys/image"
fi

echo "Link (image took $((SECONDS - phase)) seconds)"
phase=$SECONDS
step "$given" "$out" rattle link --unproved --image $image $objects
require_plain_files "$out/rattle.link"
mv --no-target-directory "$out/rattle.link" "$out/rattle"
chmod +x "$out/rattle"
cat > "$out/BUILD.bazel" << 'EOF2'
genrule(
    name = "dev",
    srcs = ["rattle"],
    outs = ["dev_rattle"],
    cmd = "cp $< $@",
    executable = True,
    visibility = ["//visibility:public"],
)
EOF2
echo "build/fast/rattle is a dev compiler that no theorem covers, made in $((SECONDS - start)) seconds."
