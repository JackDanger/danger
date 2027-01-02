#!/usr/bin/env bash
set -euo pipefail

usage="usage: cargo-verdict.sh --backend rattle|rattle-o3|llvm [--target x86_64|aarch64] [--release] [--target-cpu NAME] [--machine acquire-release|weak] [--panic-unwind] [--trust-deps] [--check] DIR OUTPUT

Checks Cargo crates in dependency order with a matching Rattle proof kit.
  A successful binary build gets a whole-program verdict by default.
  --check stops after the crate proofs. No executable is linked.
  --trust-deps allows dependency proofs to fail. If any fail, lists those
    dependencies and links without a whole-program verdict. The root crate
    must still prove. A compiler crash still fails the build.

  RATTLE_PROOFS, RATTLE_PROOFS_ROOT, DANGER_FORK_ROOT, CLANG and MIR_LLVM
  select the proof kit and tools as in rattle-verdict.sh"

backend= target=x86_64 release= target_cpu= machine=acquire-release trust_deps= check= unwinds= positional=()
while [ $# -gt 0 ]; do
  case $1 in
    --backend) backend=$2; shift 2 ;;
    --target) target=$2; shift 2 ;;
    --release) release=1; shift ;;
    --target-cpu) target_cpu=$2; shift 2 ;;
    --machine)
      case ${2:-} in
        acquire-release|weak) machine=$2; shift 2 ;;
        *) echo "--machine takes acquire-release or weak" >&2; exit 2 ;;
      esac ;;
    --panic-unwind) unwinds=1; shift ;;
    --panic-unwind-all) echo "--panic-unwind-all uses --unwind-as-rust and cannot carry a verdict; pass --unproved or use #![panic(unwind)]" >&2; exit 2 ;;
    --trust-deps) trust_deps=1; shift ;;
    --check) check=1; shift ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) positional+=("$1"); shift ;;
  esac
done
[ ${#positional[@]} -eq 2 ] && [ -n "$backend" ] || { echo "$usage" >&2; exit 2; }
if [ -n "$unwinds" ] && [ -n "$check" ]; then
  echo "--panic-unwind verdicts are for whole programs, not --check" >&2
  exit 2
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
# The proof compiler runs from the kit. Resolve inputs before changing cwd.
dir=$(realpath "${positional[0]}") output=$(abs_path "${positional[1]}")
case $backend in
  rattle|rattle-o3|llvm) ;;
  *) echo "$usage" >&2; exit 2 ;;
esac
if [ -n "$unwinds" ] && [ "$backend" = llvm ]; then
  echo "--panic-unwind verdicts are supported on --backend rattle and --backend rattle-o3 (pass --unproved for llvm)" >&2
  exit 2
fi
case $target in
  x86_64|aarch64) ;;
  *) echo "no target $target" >&2; exit 2 ;;
esac

default_kit=current
[ -z "$release" ] || default_kit=current-release
[ -z "$unwinds" ] || default_kit=$default_kit-unwind
fork_root=${DANGER_FORK_ROOT:-$HOME/danger-fork}
kit=${RATTLE_PROOFS:-${RATTLE_PROOFS_ROOT:-$fork_root/proofs}/$default_kit}
[ -s "$kit/linux_logic.list" ] || {
  echo "No matching proof kit at $kit. Set RATTLE_PROOFS to a prepared kit on the build host. Use --unproved only if you want to skip the safety proof." >&2
  exit 1
}
kit=$(realpath "$kit")
resolve_mir_llvm() {
  if [ -n "${MIR_LLVM:-}" ]; then
    echo "$MIR_LLVM"
  elif [ -x "$fork_root/mir-llvm/target/release/mir-llvm" ]; then
    echo "$fork_root/mir-llvm"
  elif [ -x "$fork_root/rattle/rattle/tools/mir-llvm/target/release/mir-llvm" ]; then
    echo "$fork_root/rattle/rattle/tools/mir-llvm"
  else
    echo "$fork_root/mir-llvm"
  fi
}
resolve_clang() {
  if [ -n "${CLANG:-}" ]; then
    echo "$CLANG"
    return
  fi
  for cand in clang-19 clang-20 clang-18 clang; do
    if command -v "$cand" > /dev/null 2>&1; then
      echo "$cand"
      return
    fi
  done
  echo clang-19
}
if [ "$target" = aarch64 ] && [ "$backend" = llvm ] && [ -z "$check" ]; then
  mir_llvm=$(resolve_mir_llvm)
  if ! grep -q 'rattle_aarch64_epoll_ctl_add' "$mir_llvm/runtime/runtime.c"; then
    echo "cargo-verdict: the AArch64 runtime needs the system-call conversions for the x86-64 proof. Update MIR_LLVM on the build host." >&2
    exit 1
  fi
fi
rattle=$kit/rattle
crates=(core os access global alloc heap std)
crate_list=$(IFS=,; echo "${crates[*]}")

theorem_logic=() verdict_logic=()
while read -r root; do theorem_logic+=(--logic "$root"); done < "$kit/logic.list"
while read -r root; do verdict_logic+=(--logic "$root"); done < "$kit/linux_logic.list"

options=()
[ -z "$unwinds" ] || options+=(--panic unwind)
if [[ $target == aarch64 && $("$rattle" --help 2>&1 || true) == *"--target TARGET"* ]]; then
  if [ "$backend" != llvm ] && [ "$(uname -s)" = Darwin ]; then
    options+=(--target arm64-macos)
  else
    options+=(--target aarch64-linux)
  fi
fi
while IFS= read -r word; do [ -z "$word" ] || options+=("${word//@DIR@/$dir}"); done < "$dir/options.txt"
names=() roots=() below=()
while IFS=$'\t' read -r name root deps; do
  names+=("$name"); roots+=("$dir/$root"); below+=("$deps")
done < "$dir/crates.tsv"
[ ${#names[@]} -gt 0 ] || { echo "$dir/crates.tsv lists no crate" >&2; exit 2; }
last=$((${#names[@]} - 1))
program=${names[$last]}

out=$dir/verdict-out
mkdir -p "$out"
printf '%s\n' "pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic" > "$out/Lib.antt"

base_interfaces=() base_contracts=() base_bodies=() base_theorems=() all_base_interfaces=()
for crate in core std; do
  base_interfaces+=(--interface "$kit/library/$crate/$crate.rti" --codegen-interface "$kit/library/$crate/$crate.rtc")
done
for crate in "${crates[@]}"; do
  all_base_interfaces+=(--interface "$kit/library/$crate/$crate.rti" --codegen-interface "$kit/library/$crate/$crate.rtc")
  base_contracts+=(--contracts "$kit/library/$crate/$crate.contracts")
  base_bodies+=(--bodies "$kit/library/$crate/$crate.rtb")
  base_theorems+=("$kit/library/$crate/$crate.theorem")
done

export GLIBC_TUNABLES=glibc.malloc.top_pad=67108864:glibc.malloc.hugetlb=1:glibc.malloc.tcache_count=1000
in_kit() { env -C "$kit/src" "$rattle" "$@"; }

proved_crates=()
trusted_boundary=()
dep_bodies=(${base_bodies[@]+"${base_bodies[@]}"})
dep_theorems=(${base_theorems[@]+"${base_theorems[@]}"})
started=$SECONDS

for i in "${!names[@]}"; do
  name=${names[$i]} root=${roots[$i]}
  interfaces=(${base_interfaces[@]+"${base_interfaces[@]}"})
  contracts=(${base_contracts[@]+"${base_contracts[@]}"})
  if [ "${below[$i]}" != - ]; then
    IFS=, read -r -a deps <<< "${below[$i]}"
    for dep in ${deps[@]+"${deps[@]}"}; do
      interfaces+=(--interface "$out/$dep.rti" --codegen-interface "$out/$dep.rtc")
      if [ -f "$out/$dep.contracts" ]; then
        contracts+=(--contracts "$out/$dep.contracts")
      fi
    done
  fi
  if [ "$i" -lt "$last" ]; then
    in_kit interface --crate-name "$name" ${options[@]+"${options[@]}"} --library-crates "$crate_list" \
      --output "$out/$name.rti" --codegen-output "$out/$name.rtc" ${interfaces[@]+"${interfaces[@]}"} "$root"
    in_kit bodies --crate-name "$name" ${options[@]+"${options[@]}"} --threads 1 \
      --output "$out/$name.rtb" --export-output "$out/$name.rtg" ${interfaces[@]+"${interfaces[@]}"} "$root"
    dep_bodies+=(--bodies "$out/$name.rtb")
    proof_status=0
    proof_log="$out/$name.contracts.log"
    in_kit contracts --crate-name "$name" ${options[@]+"${options[@]}"} --output "$out/$name.contracts" --threads 8 \
      --logic-hashes "$kit/bazel/logic.hashes" ${theorem_logic[@]+"${theorem_logic[@]}"} --checked-logic "$kit/bazel/checked_logic" \
      ${interfaces[@]+"${interfaces[@]}"} ${contracts[@]+"${contracts[@]}"} --antt "Lib.antt=$out/Lib.antt" --untracked "$root" \
      > "$proof_log" 2>&1 || proof_status=$?
    if [ "$proof_status" -eq 0 ]; then
      proof_log="$out/$name.theorem.log"
      in_kit theorem --crate-name "$name" ${options[@]+"${options[@]}"} --output "$out/$name.theorem" --threads 8 \
        --logic-hashes "$kit/bazel/logic.hashes" ${theorem_logic[@]+"${theorem_logic[@]}"} --checked-logic "$kit/bazel/checked_logic" \
        ${interfaces[@]+"${interfaces[@]}"} ${contracts[@]+"${contracts[@]}"} --contracts "$out/$name.contracts" \
        --antt "Lib.antt=$out/Lib.antt" --untracked "$root" \
        > "$proof_log" 2>&1 || proof_status=$?
    else
      # A failed contracts pass may have left an incomplete file.
      rm -f -- "$out/$name.contracts"
    fi
    if [ "$proof_status" -eq 0 ]; then
      proved_crates+=("$name")
      dep_theorems+=("$out/$name.theorem")
    elif [ -n "$trust_deps" ] && [ "$proof_status" -eq 1 ]; then
      trusted_boundary+=("$name")
    else
      echo "cargo-verdict: dependency crate \`$name\` failed its antt safety proof:" >&2
      cat "$proof_log" >&2
      if [ "$proof_status" -eq 1 ]; then
        echo "  --trust-deps accepts this dependency without a proof and skips the whole-program verdict. --unproved skips all proofs." >&2
      else
        echo "  The proof tool exited with status $proof_status. Check the build host." >&2
      fi
      exit 1
    fi
  else
    # Root crate: MUST prove cleanly — never bypassed by --trust-deps.
    in_kit bodies --crate-name "$name" ${options[@]+"${options[@]}"} --threads 1 \
      --output "$out/$name.rtb" --export-output "$out/$name.rtg" ${interfaces[@]+"${interfaces[@]}"} "$root"
    dep_bodies+=(--bodies "$out/$name.rtb")
    if ! in_kit theorem --crate-name "$name" ${options[@]+"${options[@]}"} --output "$out/$name.theorem" --threads 12 \
      --logic-hashes "$kit/bazel/logic.hashes" ${theorem_logic[@]+"${theorem_logic[@]}"} --checked-logic "$kit/bazel/checked_logic" \
      ${interfaces[@]+"${interfaces[@]}"} ${contracts[@]+"${contracts[@]}"} --antt "Lib.antt=$out/Lib.antt" --untracked "$root"; then
      echo "cargo-verdict: root crate \`$name\` failed its antt safety proof." >&2
      exit 1
    fi
    proved_crates+=("$name")
    dep_theorems+=("$out/$name.theorem")
  fi
done

# A link verdict checks MIR types and initial values. Without it, follow
# Rattle's standalone library pipeline and check the theorems explicitly.
if [ -n "$check" ] || [ "${#trusted_boundary[@]}" -gt 0 ]; then
  all_contracts=(${base_contracts[@]+"${base_contracts[@]}"})
  for name in "${names[@]}"; do
    is_proved=
    for p in ${proved_crates[@]+"${proved_crates[@]}"}; do
      if [[ $p == "$name" ]]; then is_proved=1; break; fi
    done
    if [[ -n $is_proved ]]; then
      in_kit typing --crate-name "$name" ${unwinds:+--panic unwind} --output "$out/$name.typed" --threads 8 \
        --logic-hashes "$kit/bazel/logic.hashes" ${theorem_logic[@]+"${theorem_logic[@]}"} --checked-logic "$kit/bazel/checked_logic" \
        ${all_contracts[@]+"${all_contracts[@]}"} "$out/$name.theorem" || {
          echo "cargo-verdict: MIR typing or static initialization failed for $name." >&2
          exit 1
        }
    fi
    if [[ -f $out/$name.contracts ]]; then
      all_contracts+=(--contracts "$out/$name.contracts")
    fi
  done
fi

proved=$((SECONDS - started))
proved_list="core, os, access, global, alloc, heap, std"
for crate in ${proved_crates[@]+"${proved_crates[@]}"}; do proved_list+=", $crate"; done
boundary_list=none
if [ "${#trusted_boundary[@]}" -gt 0 ]; then
  boundary_list=$(IFS=,; echo "${trusted_boundary[*]}")
  boundary_list=${boundary_list//,/, }
fi
report() {
  echo "danger: $backend $program • $1 ($proved s, kit $(basename "$kit"))" >&2
  echo "  proved crates:    $proved_list" >&2
  echo "  trusted boundary: $boundary_list" >&2
}

if [ -n "$check" ]; then
  report "crate proofs only, no executable linked"
  echo compiled > "$output"
  exit 0
fi

if [ "${#trusted_boundary[@]}" -eq 0 ]; then
  level=()
  llvm=
  case $backend in
    rattle) ;;
    rattle-o3) level=(-O3) ;;
    llvm) llvm=1 ;;
    *) echo "$usage" >&2; exit 2 ;;
  esac
  in_kit verdict --crate-name "$program" ${options[@]+"${options[@]}"} --output "$out/verdict" --threads 12 \
    --logic-hashes "$kit/bazel/linux_logic.hashes" ${verdict_logic[@]+"${verdict_logic[@]}"} --checked-logic "$kit/bazel/checked_linux_logic" \
    ${level[@]+"${level[@]}"} ${llvm:+--mir} --no-fallback ${dep_bodies[@]+"${dep_bodies[@]}"} ${dep_theorems[@]+"${dep_theorems[@]}"}
  proved=$((SECONDS - started))
  if [ -z "$llvm" ]; then
    if [ "$target" = aarch64 ]; then
      danger_bin=${DANGER:-$(command -v danger || true)}
      [ -n "$danger_bin" ] || { echo "cargo-verdict: AArch64 post-link validation requires danger on PATH (or DANGER set)" >&2; exit 1; }
      if ! val_json=$("$danger_bin" validate-arm64 "$out/verdict" --allow-traps --allow-rattle-long-jump --json); then
        echo "cargo-verdict: AArch64 post-link validation failed for $program" >&2
        printf '%s\n' "$val_json" >&2
        exit 1
      fi
    fi
    mv -- "$out/verdict" "$output"
    report "whole-program safety verdict"
    exit 0
  fi

  sha256=$(hash256 "$out/verdict")
  mir_llvm=$(resolve_mir_llvm)
  clang=$(resolve_clang)
  command -v "$clang" > /dev/null || { echo "an --llvm build needs $clang on PATH" >&2; exit 1; }
  references=()
  for crate in "${crates[@]}"; do references+=(--references "$kit/references/$crate.rtm.references"); done
  for i in "${!names[@]}"; do
    name=${names[$i]} root=${roots[$i]}
    all_ifaces=("${all_base_interfaces[@]}")
    if [ "${below[$i]}" != - ]; then
      IFS=, read -r -a deps <<< "${below[$i]}"
      for dep in "${deps[@]}"; do all_ifaces+=(--interface "$out/$dep.rti" --codegen-interface "$out/$dep.rtc"); done
    fi
    in_kit mir --crate-name "$name" ${options[@]+"${options[@]}"} --library-crates "$crate_list" \
      --output "$out/$name.rtm" ${all_ifaces[@]+"${all_ifaces[@]}"} "$root"
    references+=(--references "$out/$name.rtm.references")
  done
  machine_args=()
  [ "$machine" = acquire-release ] || machine_args=(--machine "$machine")
  MIR_LLVM=$mir_llvm/target/release/mir-llvm CPU=${target_cpu:-${CPU:-}} CLANG=$clang \
    "$mir_llvm/compile.sh" --verified "$out/verdict" --sha256 "$sha256" "${references[@]}" \
    --target "$target" ${machine_args[@]+"${machine_args[@]}"} --output "$out/$program" 2> "$out/compile.log" \
    || { cat "$out/compile.log" >&2; exit 1; }
  if grep -q '^unsupported: ' "$out/compile.log"; then
    cat "$out/compile.log" >&2
    echo "cargo-verdict: mir-llvm stubbed out proved functions it can't compile" >&2
    exit 1
  fi
  arm64_verdict_digest=
  arm64_relink_ok=
  if [ "$target" = aarch64 ]; then
    relink_args=()
    if [ "${DANGER_ARM64_RELINK_CHECK:-1}" != 0 ]; then
      MIR_LLVM=$mir_llvm/target/release/mir-llvm CPU=${target_cpu:-${CPU:-}} CLANG=$clang \
        "$mir_llvm/compile.sh" --verified "$out/verdict" --sha256 "$sha256" "${references[@]}" \
        --target "$target" ${machine_args[@]+"${machine_args[@]}"} --output "$out/$program.relink" 2> "$out/relink.log" \
        || { cat "$out/relink.log" >&2; exit 1; }
      relink_args=(--relink-check "$out/$program.relink")
    fi
    danger_bin=${DANGER:-$(command -v danger || true)}
    [ -n "$danger_bin" ] || { echo "cargo-verdict: AArch64 post-link validation requires danger on PATH (or DANGER set)" >&2; exit 1; }
    val_args=(--allow-rattle-runtime)
    [ "$machine" = acquire-release ] || val_args+=(--weak)
    [ ! -f "$out/$program.ll" ] || val_args+=(--mir-expectations "$out/$program.ll")
    if val_json=$("$danger_bin" validate-arm64 "$out/$program" ${relink_args[@]+"${relink_args[@]}"} ${val_args[@]+"${val_args[@]}"} --json); then
      arm64_verdict_digest=$(printf '%s\n' "$val_json" | sed -n 's/.*"verdict_digest":"\([^"]*\)".*/\1/p')
      [ ${#relink_args[@]} -eq 0 ] || arm64_relink_ok=true
    else
      echo "cargo-verdict: AArch64 post-link validation failed for $program" >&2
      printf '%s\n' "$val_json" >&2
      exit 1
    fi
  fi
  mv -- "$out/$program" "$output"
  report "whole-program safety verdict"
  echo "  verified MIR:     sha256 ${sha256:0:16} (compiled by mir-llvm --verified, machine=$machine)" >&2
  [ -z "$arm64_verdict_digest" ] || echo "  arm64-validate:   ${arm64_verdict_digest:0:16} (relink=${arm64_relink_ok:-unchecked})" >&2
  exit 0
fi

report "root crate proved with trusted dependencies"
echo "  Linking without a whole-program verdict because the listed dependencies are unproved." >&2

# The kit includes matching sources and theorem inputs. It doesn't carry
# the .rts files and unverified objects that a prebuilt Rattle link needs.
for crate in "${crates[@]}"; do
  [[ -s $kit/src/library/$crate/src/lib.rt ]] || {
    echo "cargo-verdict: --trust-deps needs the $crate sources in $kit/src/library. Update the proof kit on the build host." >&2
    exit 1
  }
done
case $backend in
  rattle|rattle-o3)
    named=() inputs=() optimize=()
    for crate in "${crates[@]}"; do
      deps=$(deps_of "$crate")
      deps=${deps// /,}
      named+=("$crate=library/$crate/src/lib.rt${deps:+,$deps}")
      [[ -z $release ]] || optimize+=(--no-debug-assertions "$crate")
    done
    for i in "${!names[@]}"; do
      deps=core,std
      [ "${below[$i]}" = - ] || deps+=",${below[$i]}"
      inputs+=("${names[$i]}=${roots[$i]},$deps")
    done
    [ "$backend" = rattle-o3 ] && optimize+=(-O3)
    in_kit build --unproved ${optimize[@]+"${optimize[@]}"} ${options[@]+"${options[@]}"} --crate-name "$program" --output "$output" \
      --library-crates "$crate_list" "${named[@]}" "${inputs[@]}"
    exit 0 ;;
  llvm)
    mir_llvm=$(resolve_mir_llvm)
    clang=$(resolve_clang)
    command -v "$clang" > /dev/null || { echo "the llvm back end needs $clang on PATH" >&2; exit 1; }
    build_mode=debug
    [ -n "$release" ] && build_mode=release
    kit_mir=$(abs_path "${MIR_CACHE:-$fork_root/mir}/kit-$(basename "$kit")/$build_mode")
    if [ ! -s "$kit_mir/std.rtm" ]; then
      # A concurrent link must see either the complete kit or a cache miss.
      mkdir -p "$(dirname "$kit_mir")"
      (
        temporary=$(mktemp -d "$kit_mir.XXXXXX")
        trap 'if [[ -d $temporary ]]; then find "$temporary" -depth -delete; fi' EXIT
        for c in "${crates[@]}"; do
          lib_ifaces=()
          for b in $(deps_of "$c"); do
            lib_ifaces+=(--interface "$kit/library/$b/$b.rti" --codegen-interface "$kit/library/$b/$b.rtc")
          done
          lib_flags=()
          [ -z "$release" ] || lib_flags=(--no-debug-assertions "$c")
          in_kit mir --library-crates "$crate_list" --crate-name "$c" ${lib_flags[@]+"${lib_flags[@]}"} ${lib_ifaces[@]+"${lib_ifaces[@]}"} \
            --output "$temporary/$c.rtm" "$kit/src/library/$c/src/lib.rt"
        done
        if mv -T -- "$temporary" "$kit_mir" 2>/dev/null; then
          :
        else
          lock="$kit_mir.lock"
          while ! mkdir "$lock" 2>/dev/null; do
            [[ -s $kit_mir/std.rtm ]] && break
            sleep 0.05
          done
          if [[ ! -d $kit_mir ]]; then
            mv -- "$temporary" "$kit_mir" 2>/dev/null || true
          fi
          rmdir "$lock" 2>/dev/null || true
        fi
        [[ -s $kit_mir/std.rtm ]]
      )
    fi
    library_mir=()
    for crate in "${crates[@]}"; do library_mir+=("$kit_mir/$crate.rtm"); done
    mirs=()
    for i in "${!names[@]}"; do
      name=${names[$i]} root=${roots[$i]}
      all_ifaces=("${all_base_interfaces[@]}")
      if [ "${below[$i]}" != - ]; then
        IFS=, read -r -a deps <<< "${below[$i]}"
        for dep in "${deps[@]}"; do all_ifaces+=(--interface "$out/$dep.rti" --codegen-interface "$out/$dep.rtc"); done
      fi
      in_kit mir --crate-name "$name" ${options[@]+"${options[@]}"} --library-crates "$crate_list" \
        --output "$out/$name.rtm" ${all_ifaces[@]+"${all_ifaces[@]}"} "$root"
      mirs+=("$out/$name.rtm")
    done
    machine_args=()
    [ "$machine" = acquire-release ] || machine_args=(--machine "$machine")
    MIR_LLVM=$mir_llvm/target/release/mir-llvm CPU=${target_cpu:-${CPU:-}} CLANG=$clang \
      "$mir_llvm/compile.sh" --crate "$program" --target "$target" ${machine_args[@]+"${machine_args[@]}"} \
      --output "$output" "${library_mir[@]}" "${mirs[@]}" ;;
esac
