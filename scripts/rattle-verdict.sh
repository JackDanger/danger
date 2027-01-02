#!/usr/bin/env bash
set -euo pipefail

usage="usage: rattle-verdict.sh [-O3 | --llvm [--target x86_64|aarch64] [--target-cpu NAME] [--machine acquire-release|weak]] [--lib] [--crate-name NAME] [--edition YEAR] [--crate-dir DIR] [--release] [--panic-unwind] [--feature NAME]... SOURCE.rs|SOURCE.rt OUTPUT

Proves a single-file Danger native program safe with the Rattle fork, on the build host, and
writes the executable that the verdict compiles. A failed proof fails the script. The steps are
Bazel's for a program: the crate's bodies, its theorem against the proved standard library's
contracts, and the verdict that links every crate's theorem and compiles their MIR. A .rs file has
no contracts, so the theorem says only that the program is safe. The crate's proofs/Lib.antt makes
Rattle's auto the default tactic, which closes the range goals of the shifts that --release masks.

With --lib, checks a standalone library's contracts, theorem, MIR types and static initializers.
It writes compiled to OUTPUT. No executable or whole-program verdict is produced.

With --llvm, the verdict writes the whole program's MIR that it verified in place of an executable,
and tools/mir-llvm's compile.sh --verified compiles that file and nothing else, after checking its
SHA-256, taken as the verdict wrote it, and the checksum inside. A function that mir-llvm can't
compile, which it would make a stub, fails the build. Its alias facts come from the
.references that the kit's compiler writes with \`rattle mir\` for the program and for the library
(in the kit); mir-llvm uses a fact only where the function's header matches the verified MIR.
--target aarch64 compiles the same verified MIR for AArch64. The verdict's system-call table is
x86-64's, so mir-llvm's runtime must convert every call whose arm64 ABI differs; the script refuses
a mir-llvm whose runtime.c lacks those conversions (the fork's wip/aarch64-verdict). The runtime
also refuses to start on a kernel whose pages aren't 4096 bytes, the verdict's page size.

Every step reads the kit that scripts/rattle-proof-kit.sh pins, never the shared checkout. It runs
from the kit's src/ with the logic's roots as Bazel gives them, and starts with an empty cache of
its own. The script reruns itself as \`DANGER_LIMIT 10m bash ...\`: each example's verdict takes 5 to
8 s and fits in 2 GiB.
  RATTLE_PROOFS   the kit (default RATTLE_PROOFS_ROOT/current, or with --release
                  RATTLE_PROOFS_ROOT/current-release, whose standard library Bazel proved without
                  debug assertions)
  DANGER_FORK_ROOT
                  where the defaults below are (default ~/danger-fork)
  RATTLE_PROOFS_ROOT
                  where the kits are (default DANGER_FORK_ROOT/proofs; install.sh's toolchain has
                  them in lib/danger/toolchain/proofs)
  CLANG           the clang that compiles an --llvm build (default clang-19)
  MIR_LLVM        tools/mir-llvm, built, for --llvm (default DANGER_FORK_ROOT/mir-llvm)
  RATTLE_KEEP_IR  when set, an --llvm build also writes mir-llvm's LLVM IR to OUTPUT.ll
  RATTLE_VERDICTS where an --llvm build keeps, by the SHA-256 of the verified MIR, that MIR, the
                  verdict's axioms and the provenance: the program, kit, and every tool's SHA-256
                  (default DANGER_FORK_ROOT/verdicts)
  DANGER_LIMIT    a command that runs the rest of its arguments within the time limit its first
                  gives, and within whatever memory limit the host sets (default timeout)"

arguments=("$@") level=() llvm='' check='' edition=2021 crate_name='' crate_dir='' target=x86_64 target_cpu='' machine=acquire-release unwinds=''
options_in=() positional=()
while [ $# -gt 0 ]; do
  case $1 in
    -O3) level=(-O3); shift ;;
    --llvm) llvm=1; shift ;;
    --lib) check=1; shift ;;
    --panic-unwind) unwinds=1; shift ;;
    --crate-name) crate_name=$2; shift 2 ;;
    --edition)
      case ${2:-} in
        2015|2018|2021|2024) edition=$2; shift 2 ;;
        *) echo "--edition takes 2015, 2018, 2021 or 2024" >&2; exit 2 ;;
      esac ;;
    --crate-dir) crate_dir=$2; shift 2 ;;
    --target-cpu) target_cpu=$2; shift 2 ;;
    --target) target=$2; shift 2 ;;
    --machine)
      case ${2:-} in
        acquire-release|weak) machine=$2; shift 2 ;;
        *) echo "--machine takes acquire-release or weak" >&2; exit 2 ;;
      esac ;;
    --release) options_in+=(release); shift ;;
    --feature) options_in+=("feature=$2"); shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) positional+=("$1"); shift ;;
  esac
done
[ ${#positional[@]} -eq 2 ] || { echo "$usage" >&2; exit 2; }
if [[ -n $check ]]; then
  [[ -z $target_cpu ]] || { echo "--lib does not generate machine code. Omit --target-cpu." >&2; exit 2; }
  [[ -z $crate_dir || -d $crate_dir ]] || { echo "No crate directory at $crate_dir." >&2; exit 2; }
fi
[ -z "$llvm" ] || [ -z "$unwinds" ] || { echo "--panic-unwind verdicts are supported on Rattle native backends (omit --llvm, or pass --unproved)" >&2; exit 2; }
[ -z "$llvm" ] || [ ${#level[@]} -eq 0 ] || { echo "$usage" >&2; exit 2; }
[ -n "$llvm" ] || [ -z "$target_cpu" ] || { echo "$usage" >&2; exit 2; }
[ -n "$llvm" ] || [ "$machine" = acquire-release ] || { echo "--machine weak requires --llvm" >&2; exit 2; }
case $target in
  x86_64|aarch64) ;;
  *) echo "no target $target" >&2; exit 2 ;;
esac

if [ -z "${RATTLE_VERDICT_SCOPED:-}" ]; then
  exec env RATTLE_VERDICT_SCOPED=1 "${DANGER_LIMIT:-timeout}" 10m bash "$0" ${arguments[@]+"${arguments[@]}"}
fi

abs_path() {
  local p=$1
  if [ -e "$p" ]; then
    realpath "$p"
  else
    local parent
    parent=$(dirname -- "$p")
    mkdir -p "$parent"
    printf '%s/%s\n' "$(cd "$parent" && pwd -P)" "$(basename -- "$p")"
  fi
}
hash256() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | cut -d' ' -f1
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

source_file=$(realpath "${positional[0]}") output=$(abs_path "${positional[1]}")
name=${crate_name:-$(basename "$source_file")}
name=${name%.*}
default_kit=current
[[ " ${options_in[*]:-} " == *" release "* ]] && default_kit=current-release
[ -z "$unwinds" ] || default_kit=$default_kit-unwind
fork_root=${DANGER_FORK_ROOT:-$HOME/danger-fork}
kit=${RATTLE_PROOFS:-${RATTLE_PROOFS_ROOT:-$fork_root/proofs}/$default_kit}
[ -s "$kit/linux_logic.list" ] || { echo "No matching proof kit at $kit. Set RATTLE_PROOFS to a prepared kit on the build host. Use --unproved only if you want to skip the safety proof." >&2; exit 1; }
kit=$(realpath "$kit")
rattle=$kit/rattle
crates=(core os access global alloc heap std)

options=()
[ -z "$unwinds" ] || options+=(--panic unwind)
if [[ $target == aarch64 && $("$rattle" --help 2>&1 || true) == *"--target TARGET"* ]]; then
  if [[ -z $llvm && $(uname -s) == Darwin ]]; then
    options+=(--target arm64-macos)
  else
    options+=(--target aarch64-linux)
  fi
fi
case "$source_file" in
  *.rs) options+=(--edition "$name/$edition") ;;
esac
for option in ${options_in[@]+"${options_in[@]}"}; do
  case $option in
    release) options+=(--no-debug-assertions "$name") ;;
    feature=*) options+=(--feature "$name/${option#feature=}") ;;
  esac
done
theorem_logic=() verdict_logic=()
while read -r root; do theorem_logic+=(--logic "$root"); done < "$kit/logic.list"
while read -r root; do verdict_logic+=(--logic "$root"); done < "$kit/linux_logic.list"

work=$(mktemp -d "$output.proof.XXXXXX")
trap 'find "$work" -type f -delete; find "$work" -depth -type d -empty -delete' EXIT
mkdir "$work/theorem.cache" "$work/verdict.cache"
printf '%s\n' "pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic" > "$work/Lib.antt"
antt_args=() spec_args=()
has_lib_antt=0 has_specs=0
if [ -n "$crate_dir" ] && [ -d "$crate_dir" ]; then
  crate_dir=$(realpath "$crate_dir")
  for sub in proofs specs lemmas; do
    [[ -d $crate_dir/$sub ]] || continue
    # Fail if discovery fails. Missing proof inputs must not silently
    # turn a library with written specifications into a default check.
    find "$crate_dir/$sub" -type f -name '*.antt' -print0 | LC_ALL=C sort -z > "$work/inputs"
    while IFS= read -r -d '' f; do
      rel=${f#"$crate_dir/$sub/"}
      if [[ $sub == proofs ]]; then
        [[ $rel != Lib.antt ]] || has_lib_antt=1
        antt_args+=(--antt "$rel=$f")
        # The contracts step reads the members of impls as well as specs.
        if [[ $rel == Impls.antt || $rel == Impls/* ]]; then
          spec_args+=(--antt "../proofs/$rel=$f")
        fi
      elif [[ -n $check ]]; then
        [[ $sub != lemmas ]] || rel="Lemmas/$rel"
        [[ $rel != Lib.antt ]] || has_specs=1
        spec_args+=(--antt "$rel=$f")
      else
        antt_args+=(--spec "$rel=$f")
      fi
    done < "$work/inputs"
  done
fi
if [ "$has_lib_antt" -eq 0 ]; then
  antt_args+=(--antt "Lib.antt=$work/Lib.antt")
fi
core_only_kit=0
if [ "$target" = aarch64 ] && [ -z "$llvm" ] && [ -f "$kit/library/core/core.contracts" ] && [ ! -f "$kit/library/core/core.theorem" ]; then
  core_only_kit=1
fi
interfaces=() contracts=() bodies=() theorems=() all_interfaces=()
if [ "$core_only_kit" -eq 1 ]; then
  interfaces=(--interface "$kit/library/core/core.rti" --codegen-interface "$kit/library/core/core.rtc")
  all_interfaces=(${interfaces[@]+"${interfaces[@]}"})
  contracts=(--contracts "$kit/library/core/core.contracts")
  bodies=(--bodies "$kit/library/core/core.rtb")
else
  for crate in core std; do
    interfaces+=(--interface "$kit/library/$crate/$crate.rti" --codegen-interface "$kit/library/$crate/$crate.rtc")
  done
  for crate in "${crates[@]}"; do
    all_interfaces+=(--interface "$kit/library/$crate/$crate.rti" --codegen-interface "$kit/library/$crate/$crate.rtc")
    contracts+=(--contracts "$kit/library/$crate/$crate.contracts")
    bodies+=(--bodies "$kit/library/$crate/$crate.rtb")
    theorems+=("$kit/library/$crate/$crate.theorem")
  done
fi
export GLIBC_TUNABLES=glibc.malloc.top_pad=67108864:glibc.malloc.hugetlb=1:glibc.malloc.tcache_count=1000
in_kit() { env -C "$kit/src" "$rattle" "$@"; }

started=$SECONDS
logic=(--logic-hashes "$kit/bazel/logic.hashes" ${theorem_logic[@]+"${theorem_logic[@]}"} --checked-logic "$kit/bazel/checked_logic")
own=()
if [[ -n $check ]]; then
  if (( ! has_specs )); then spec_args+=(--antt "Lib.antt=$work/Lib.antt"); fi
  in_kit contracts --crate-name "$name" ${options[@]+"${options[@]}"} --output "$work/$name.contracts" --threads 8 \
    "${logic[@]}" ${interfaces[@]+"${interfaces[@]}"} ${contracts[@]+"${contracts[@]}"} ${spec_args[@]+"${spec_args[@]}"} --untracked "$source_file"
  own=(--contracts "$work/$name.contracts")
else
  in_kit bodies --crate-name "$name" ${options[@]+"${options[@]}"} --threads 1 --output "$work/$name.rtb" \
    --export-output "$work/$name.rtg" ${interfaces[@]+"${interfaces[@]}"} "$source_file"
fi
in_kit theorem --crate-name "$name" ${options[@]+"${options[@]}"} --output "$work/theorem" --threads 12 \
  "${logic[@]}" ${interfaces[@]+"${interfaces[@]}"} ${contracts[@]+"${contracts[@]}"} ${own[@]+"${own[@]}"} ${antt_args[@]+"${antt_args[@]}"} --untracked "$source_file"
if [[ -n $check ]]; then
  # No link step will check the theorem's MIR and initializers for us.
  in_kit typing --crate-name "$name" ${unwinds:+--panic unwind} --output "$work/$name.typed" --threads 8 \
    "${logic[@]}" ${contracts[@]+"${contracts[@]}"} "$work/theorem"
  printf 'compiled\n' > "$output"
  echo "danger: checked $name contracts, theorem and MIR typing with kit $(basename "$kit")" >&2
  exit 0
fi
if [ "$core_only_kit" -eq 1 ]; then
  # User crate is genuinely proved safe by the AnTT kernel (`in_kit theorem` above
  # fails closed on any unsafe/unproved code). Lower the proved MIR via Rattle's
  # native ARM64 emitter and enforce post-link validation + replayable digest.
  in_kit mir --crate-name "$name" ${options[@]+"${options[@]}"} --library-crates core \
    --output "$work/$name.rtm" ${interfaces[@]+"${interfaces[@]}"} "$source_file"
  arm64_target=aarch64-linux
  [ "$(uname -s)" != Darwin ] || arm64_target=arm64-macos
  in_kit arm64-link --crate-name "$name" --target "$arm64_target" ${level[@]+"${level[@]}"} ${unwinds:+--panic unwind} --unproved \
    --output "$work/verdict" "$kit/library/core/core.rtm" "$work/$name.rtm"
else
  in_kit verdict --crate-name "$name" ${options[@]+"${options[@]}"} --output "$work/verdict" --threads 12 \
    --logic-hashes "$kit/bazel/linux_logic.hashes" ${verdict_logic[@]+"${verdict_logic[@]}"} --checked-logic "$kit/bazel/checked_linux_logic" \
    ${level[@]+"${level[@]}"} ${llvm:+--mir} --no-fallback ${bodies[@]+"${bodies[@]}"} --bodies "$work/$name.rtb" ${theorems[@]+"${theorems[@]}"} "$work/theorem"
fi
proved=$((SECONDS - started))
if [ -z "$llvm" ]; then
  danger_bin=${DANGER:-$(command -v danger || true)}
  if [ "$target" = aarch64 ]; then
    [ -n "$danger_bin" ] || { echo "rattle-verdict: AArch64 post-link validation requires danger on PATH (or DANGER set)" >&2; exit 1; }
    if ! val_json=$("$danger_bin" validate-arm64 "$work/verdict" --allow-traps --allow-rattle-long-jump --json); then
      echo "rattle-verdict: AArch64 post-link validation failed for $name" >&2
      printf '%s\n' "$val_json" >&2
      exit 1
    fi
  fi
  theorem_sha=$(hash256 "$work/theorem")
  binary_sha=$(hash256 "$work/verdict")
  logic_sha=$(hash256 "$kit/bazel/logic.hashes")
  core_sha=$(hash256 "$kit/library/core/core.contracts")
  mv -- "$work/verdict" "$output"
  cat > "$output.verdict.sha256" <<EOF
verdict_format 1
crate $name
target $target
kit $(basename "$kit")
theorem_sha256 $theorem_sha
binary_sha256 $binary_sha
logic_hashes_sha256 $logic_sha
core_contracts_sha256 $core_sha
EOF
  echo "rattle-verdict: $name proved in $proved s with kit $(basename "$kit") (theorem=${theorem_sha:0:16}, binary=${binary_sha:0:16})" >&2
  exit 0
fi

sha256=$(hash256 "$work/verdict")
records=${RATTLE_VERDICTS:-$fork_root/verdicts}
crate_list=$(IFS=,; echo "${crates[*]}")
in_kit mir --crate-name "$name" ${options[@]+"${options[@]}"} --library-crates "$crate_list" --output "$work/$name.rtm" \
  ${all_interfaces[@]+"${all_interfaces[@]}"} "$source_file"
references=(--references "$work/$name.rtm.references")
for crate in "${crates[@]}"; do references+=(--references "$kit/references/$crate.rtm.references"); done
if [ -n "${MIR_LLVM:-}" ]; then
  mir_llvm=$MIR_LLVM
elif [ -x "$fork_root/mir-llvm/target/release/mir-llvm" ]; then
  mir_llvm=$fork_root/mir-llvm
elif [ -x "$fork_root/rattle/rattle/tools/mir-llvm/target/release/mir-llvm" ]; then
  mir_llvm=$fork_root/rattle/rattle/tools/mir-llvm
else
  mir_llvm=$fork_root/mir-llvm
fi
clang=${CLANG:-}
if [ -z "$clang" ]; then
  clang=clang-19
  for cand in clang-19 clang-20 clang-18 clang; do
    if command -v "$cand" > /dev/null 2>&1; then
      clang=$cand
      break
    fi
  done
fi
command -v "$clang" > /dev/null || { echo "an --llvm build needs $clang on PATH; install clang-19 and lld-19, or set CLANG" >&2; exit 1; }
if [ "$target" = aarch64 ] && ! grep -q 'rattle_aarch64_epoll_ctl_add' "$mir_llvm/runtime/runtime.c"; then
  echo "rattle-verdict: $mir_llvm's runtime doesn't convert AArch64's system calls to the verdict's x86-64 table, so an AArch64 build of it would be unproved" >&2
  exit 1
fi
# Kits and installed LLVM tools may predate either sidecar. Only pass files
# the selected driver understands, from this build and its matching proof kit.
sidecars=()
for option in hints features; do
  grep -q -- "--$option" "$mir_llvm/compile.sh" || continue
  suffix=$option
  if [ "$option" = hints ]; then
    # Forced noinline can inhibit whole-program vectorization (alias_kernel).
    [ "${DANGER_VERDICT_HINTS:-0}" = 1 ] || continue
    suffix=inline
  fi
  for ref in "${references[@]}"; do
    [ "$ref" != --references ] || continue
    file=${ref%.references}.$suffix
    [ ! -f "$file" ] || sidecars+=("--$option" "$file")
  done
done
machine_args=()
[ "$machine" = acquire-release ] || machine_args=(--machine "$machine")
MIR_LLVM=$mir_llvm/target/release/mir-llvm CPU=${target_cpu:-${CPU:-}} CLANG=$clang "$mir_llvm/compile.sh" --verified "$work/verdict" \
  --sha256 "$sha256" "${references[@]}" ${sidecars[@]+"${sidecars[@]}"} --target "$target" ${machine_args[@]+"${machine_args[@]}"} --output "$work/$name" 2> "$work/compile.log" \
  || { cat "$work/compile.log" >&2; exit 1; }
[ -z "${RATTLE_KEEP_IR:-}" ] || cp "$work/$name.ll" "$output.ll"
if grep -q '^unsupported: ' "$work/compile.log"; then
  cat "$work/compile.log" >&2
  echo "rattle-verdict: mir-llvm stubbed out proved functions it can't compile, so the executable isn't the proved program" >&2
  exit 1
fi

arm64_verdict_digest=
arm64_relink_ok=
if [ "$target" = aarch64 ]; then
  relink_args=()
  if [ "${DANGER_ARM64_RELINK_CHECK:-1}" != 0 ]; then
    MIR_LLVM=$mir_llvm/target/release/mir-llvm CPU=${target_cpu:-${CPU:-}} CLANG=$clang "$mir_llvm/compile.sh" --verified "$work/verdict" \
      --sha256 "$sha256" "${references[@]}" ${sidecars[@]+"${sidecars[@]}"} --target "$target" ${machine_args[@]+"${machine_args[@]}"} --output "$work/$name.relink" 2> "$work/relink.log" \
      || { cat "$work/relink.log" >&2; exit 1; }
    relink_args=(--relink-check "$work/$name.relink")
  fi
  danger_bin=${DANGER:-$(command -v danger || true)}
  [ -n "$danger_bin" ] || { echo "rattle-verdict: AArch64 post-link validation requires danger on PATH (or DANGER set)" >&2; exit 1; }
  val_args=(--allow-rattle-runtime)
  [ "$machine" = acquire-release ] || val_args+=(--weak)
  [ ! -f "$work/$name.ll" ] || val_args+=(--mir-expectations "$work/$name.ll")
  if val_json=$("$danger_bin" validate-arm64 "$work/$name" ${relink_args[@]+"${relink_args[@]}"} ${val_args[@]+"${val_args[@]}"} --json); then
    arm64_verdict_digest=$(printf '%s\n' "$val_json" | sed -n 's/.*"verdict_digest":"\([^"]*\)".*/\1/p')
    [ ${#relink_args[@]} -eq 0 ] || arm64_relink_ok=true
  else
    echo "rattle-verdict: AArch64 post-link validation failed for $name" >&2
    printf '%s\n' "$val_json" >&2
    exit 1
  fi
fi

record=$records/$sha256
[ "$target" = x86_64 ] || record=$record-$target
[ "$machine" = acquire-release ] || record=$record-$machine
if [ ! -d "$record" ]; then
  mkdir -p "$records"
  staging=$(mktemp -d "$records/.$sha256.XXXXXX")
  cp -- "$work/verdict" "$staging/program.mir"
  [ ! -e "$work/verdict.axioms" ] || cp -- "$work/verdict.axioms" "$staging/axioms"
  {
    echo "program $(hash256 "$source_file") $name ${options[*]:-}"
    echo "kit $(basename "$kit")"
    echo "verified-mir $sha256"
    if [ -e "$work/verdict.axioms" ]; then echo "axioms listed in axioms"; else echo "axioms none"; fi
    for file in "$mir_llvm/target/release/mir-llvm" "$mir_llvm/compile.sh" "$mir_llvm/runtime/runtime.c" "$mir_llvm"/runtime/compiler-rt/*.c \
      "$(command -v "$clang")" "$(command -v ld.lld || command -v ld.lld-19)"; do
      echo "tool $(hash256 "$(realpath "$file")") $file"
    done
    echo "target $target"
    echo "machine=$machine"
    if [ "$target" = aarch64 ]; then default_cpu=armv8-a; else default_cpu=x86-64-v3; fi
    echo "cpu ${target_cpu:-${CPU:-$default_cpu}}"
    [ -z "$arm64_verdict_digest" ] || echo "arm64-validate $arm64_verdict_digest"
    [ -z "$arm64_relink_ok" ] || echo "relink-deterministic $arm64_relink_ok"
  } > "$staging/provenance"
  chmod -R a-w "$staging"
  chmod u+w "$staging"
  if mv -T -- "$staging" "$record" 2> /dev/null; then
    :
  else
    lock="$record.lock"
    while ! mkdir "$lock" 2>/dev/null; do
      [[ -d $record ]] && break
      sleep 0.05
    done
    if [[ ! -d $record ]]; then
      mv -- "$staging" "$record" 2>/dev/null || { find "$staging" -type f -delete; rmdir "$staging"; }
    else
      find "$staging" -type f -delete; rmdir "$staging"
    fi
    rmdir "$lock" 2>/dev/null || true
  fi
fi
mv -- "$work/$name" "$output"
mir_llvm_hash=$(hash256 "$mir_llvm/target/release/mir-llvm")
echo "rattle-verdict: $name proved in $proved s with kit $(basename "$kit"), and its verified MIR (sha256 ${sha256:0:16}) compiled by mir-llvm ${mir_llvm_hash:0:16} in $((SECONDS - started - proved)) s; record in $record" >&2
