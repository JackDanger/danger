#!/usr/bin/env bash
set -uo pipefail

usage="usage: danger-fork check FILE.dg [--variant NAME]... [--preemptions N] [--max-states N] [--unbounded]
       danger-fork build FILE.dg [--variant NAME]... [--backend rattle|rattle-o3|llvm] [--release] [--output PATH]

The fork path: the Rattle fork reads the .dg file itself, with no Rust in between. It is where
Danger is going, and it is not finished; docs/rattle-fork.md says what it lowers today.

check  lowers FILE.dg as its model with \`rattle mir --danger-model\`, runs it once to learn the
       explorer options its invariants, properties and fairness ask for, and explores it with
       \`rattle interpret --explore\`. The search is bounded by default: it explores runs with at most
       --preemptions switches away from a thread that could go on (default 2). A bug within the bound
       is a FAIL with a trace; a program with none ends INCOMPLETE, never PASS, because runs past the
       bound were not explored. --unbounded drops the bound, which can take far longer. Refinement,
       specs and strong fairness are not ported yet; \`danger check\` has them.
build  compiles FILE.dg to a native executable for this machine with the fork's own back end
       (rattle, the default on x86-64; rattle-o3), which emits x86-64 only, or through LLVM (llvm,
       the default and the only one on AArch64, which needs clang-19 and ld.lld). The build is unproved:
       a verdict on the fork path waits for the Danger dialect, so use \`danger build --release\`
       for one.

The toolchain is the one install.sh unpacked, for x86-64 or AArch64 Linux.
  DANGER_FORK_TARGET the processor that build builds for and the toolchain runs on, x86_64 or
                    aarch64 (default this machine's; another needs qemu-user's binfmt_misc)
  DANGER_TOOLCHAIN  the toolchain (default: lib/danger/toolchain beside this script's bin/)
  DANGER_TARGET_DIR where models and builds go (default \$XDG_CACHE_HOME/danger or ~/.cache/danger)"

command=${1:-}
case $command in
  check|build) shift ;;
  -h|--help|help) echo "$usage"; exit 0 ;;
  '') echo "error: no command given: use check or build" >&2; echo "$usage" >&2; exit 2 ;;
  *) echo "error: unknown command \`$command\`: use check or build" >&2; echo "$usage" >&2; exit 2 ;;
esac
[ $# -gt 0 ] || { echo "error: \`danger-fork $command\` needs a .dg file" >&2; exit 2; }
source_file=$1
shift
[[ $source_file == *.dg ]] || { echo "error: $source_file is not a .dg file" >&2; exit 2; }
[ -r "$source_file" ] || { echo "error: cannot read $source_file" >&2; exit 2; }

host_target=${DANGER_FORK_TARGET:-$(uname -m)}
case $host_target in
  x86_64) backend=rattle ;;
  aarch64) backend=llvm ;;
  *) echo "error: the fork's toolchain runs on x86-64 and AArch64 Linux, not $host_target; use \`danger check\`" >&2; exit 2 ;;
esac
variants=() preemptions=2 max_states= release= output=
while [ $# -gt 0 ]; do
  case $1 in
    --variant) [ $# -ge 2 ] || { echo "error: --variant takes a name" >&2; exit 2; }; variants+=("$2"); shift 2 ;;
    --preemptions) [ $# -ge 2 ] || { echo "error: --preemptions takes a number" >&2; exit 2; }; preemptions=$2; shift 2 ;;
    --max-states) [ $# -ge 2 ] || { echo "error: --max-states takes a number" >&2; exit 2; }; max_states=$2; shift 2 ;;
    --unbounded) preemptions=; shift ;;
    --backend) [ $# -ge 2 ] || { echo "error: --backend takes a name" >&2; exit 2; }; backend=$2; shift 2 ;;
    --release) release=1; shift ;;
    --output) [ $# -ge 2 ] || { echo "error: --output takes a path" >&2; exit 2; }; output=$2; shift 2 ;;
    *) echo "error: unknown option \`$1\` for \`danger-fork $command\`" >&2; echo "$usage" >&2; exit 2 ;;
  esac
done

here=$(dirname "$(realpath "${BASH_SOURCE[0]}")")
toolchain=${DANGER_TOOLCHAIN:-}
if [ -z "$toolchain" ]; then
  for candidate in "$here/../lib/danger/toolchain" "$here/../toolchain"; do
    [ -x "$candidate/bin/rattle" ] && { toolchain=$(realpath "$candidate"); break; }
  done
fi
[ -n "$toolchain" ] && [ -x "$toolchain/bin/rattle" ] || {
  echo "error: no fork toolchain found. Install it with install.sh, or set DANGER_TOOLCHAIN to its lib/danger/toolchain." >&2
  exit 2
}
rattle=$toolchain/bin/rattle
mode=debug
[ -n "$release" ] && mode=release
library=$toolchain/mir/$(sha256sum < "$rattle" | cut -c1-16)/$mode
[ -d "$library/core" ] || { echo "error: the toolchain has no $mode library at $library; reinstall it with install.sh" >&2; exit 2; }

name=$(basename "$source_file" .dg)
name=${name//-/_}
work=${DANGER_TARGET_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/danger}/fork/$name
mkdir -p "$work"
crates=(core os access heap global alloc std)
crate_list=$(IFS=,; echo "${crates[*]}")
features=()
for variant in "${variants[@]}"; do features+=(--feature "$name/$variant"); done

if [ "$command" = build ]; then
  case $backend in rattle|rattle-o3|llvm) ;; *) echo "error: no back end \`$backend\`: use rattle, rattle-o3 or llvm" >&2; exit 2 ;; esac
  [ "$backend" = llvm ] || [ "$host_target" = x86_64 ] || { echo "error: the $backend back end emits x86-64 only; on $host_target use --backend llvm" >&2; exit 2; }
  label=$name
  for variant in "${variants[@]}"; do label+="+$variant"; done
  output=${output:-$work/$label-$backend${release:+-release}}
  build_options=(--backend "$backend" --target "$host_target")
  [ -n "$release" ] && build_options+=(--release)
  for variant in "${variants[@]}"; do build_options+=(--feature "$variant"); done
  RATTLE=$rattle RATTLE_SOURCES=$toolchain/rattle RATTLE_LIBRARY=$toolchain/no-bazel-library MIR_LLVM=$toolchain/mir-llvm \
    MIR_CACHE=$toolchain/mir bash "$toolchain/scripts/rattle-build.sh" "${build_options[@]}" "$source_file" "$output" || {
    echo "error: the fork could not build $source_file; its messages above name the line in the .dg file" >&2
    exit 1
  }
  echo "$output"
  exit 0
fi

interfaces=()
mirs=()
for crate in "${crates[@]}"; do
  interfaces+=(--interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc")
  mirs+=("$library/$crate/$crate.rtm")
done
model=$work/$name.rtm
"$rattle" mir --danger-model --library-crates "$crate_list" --crate-name "$name" "${interfaces[@]}" "${features[@]}" \
  --edition "$name/2021" --output "$model" "$source_file" || {
  echo "error: the fork could not lower $source_file as a model; its messages above name the line in the .dg file" >&2
  exit 1
}
timeout 120 "$rattle" interpret --model-heap --crate-name "$name" --output "$work/$name.end" "${mirs[@]}" "$model" \
  > /dev/null 2> "$work/start.log" < /dev/null
options=$(sed -n 's/^danger: explore //p' "$work/start.log" | head -1)
[ -n "$options" ] || { echo "error: missing MIR model options, refusing to skip properties" >&2; exit 1; }
read -ra explore_options <<< "$options"
bound=()
[ -n "$preemptions" ] && bound=(--preemptions "$preemptions")
[ -z "$max_states" ] || bound+=(--max-states "$max_states")
echo "danger-fork: exploring $name${variants[*]:+ with ${variants[*]}}${preemptions:+ within $preemptions preemptions}${max_states:+ up to $max_states states}" >&2
"$rattle" interpret --explore --model-heap ${bound[@]+"${bound[@]}"} "${explore_options[@]}" \
  --crate-name "$name" --output "$work/$name.end" "${mirs[@]}" "$model" < /dev/null
