#!/usr/bin/env bash
# Sourced by CLI-generated build scripts. Keep a public Rattle checkout
# usable without Bazel outputs, a proof kit, or the fork's LLVM tools.
crates=(core os access heap global alloc std)
crate_list=$(IFS=,; echo "${crates[*]}")
# A model prints its property and fairness options before spawning workers.
# Probe with a single scripted step, regardless of any exploration budget.
# Never silently explore with missing properties after a failed probe.
danger_model_options() {
  local run=$1 err=$2 options
  options=$(sed -n '/^danger: explore /{s/^danger: explore //;p;q;}' "$run" "$err") || return 1
  if [[ -z $options ]]; then
    echo "danger: the MIR startup probe did not report model options. Stopping before exploration to preserve the requested properties." >&2
    head -c 2048 "$err" >&2
    return 1
  fi
  printf '%s\n' "$options"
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
if command -v sha256sum >/dev/null 2>&1; then
  hash256_cmd=(sha256sum)
elif command -v shasum >/dev/null 2>&1; then
  hash256_cmd=(shasum -a 256)
else
  echo "Need sha256sum or shasum on PATH." >&2
  exit 1
fi
rattle_help=$("$rattle" --help 2>&1 || true)
# Application expansion, interfaces and MIR all need the target at the
# point where cfg removes source.
target_flags=()
if [[ ${target:-x86_64} == aarch64 ]]; then
  if [[ $rattle_help == *"--target TARGET"* ]]; then
    target_flags=(--target aarch64-linux)
    if [[ $(uname -s) == Darwin ]]; then
      target_flags=(--target arm64-macos)
    fi
  elif [[ ${backend:-} == rattle* ]]; then
    echo "This Rattle compiler lacks --target. Install a newer compiler for ARM64." >&2
    exit 2
  fi
elif [[ ${target:-x86_64} == riscv64 && ${backend:-} == llvm ]]; then
  if [[ $rattle_help != *riscv64-linux* ]]; then
    echo "This Rattle compiler lacks --target riscv64-linux. Install a newer one." >&2
    exit 2
  fi
  target_flags=(--target riscv64-linux)
elif [[ ${target:-x86_64} != x86_64 ]]; then
  echo "Unknown target $target. Choose x86_64 or aarch64, or riscv64 with the llvm back end." >&2
  exit 2
fi
if [[ $rattle_help != *--library-crates* ]]; then
  echo "Cannot run the Rattle compiler. Check RATTLE and the architecture of the build host." >&2
  exit 1
fi
if [[ -n ${danger_model:-} && $rattle_help != *--danger-model* ]]; then
  echo "This Rattle compiler cannot lower .dg models. For a standalone .dg file omit --explorer mir. For a Cargo model configure the Danger fork." >&2
  exit 2
fi
if [[ -n ${unwinds:-} && $rattle_help != *"--panic "* ]]; then
  echo "This Rattle compiler lacks --panic unwind. Use the compiler and library in the Danger checkout for unwind models." >&2
  exit 2
fi
require_sources() {
  if [[ ! -f $sources/library/core/src/lib.rt ]]; then
    echo "No Rattle standard library at $sources/library. Set RATTLE_SOURCES to the rattle/ directory of the matching checkout." >&2
    exit 1
  fi
}

# Source inputs can go straight to rattle build. No prebuilt .rti files
# needed, and no standard-library MIR for a build that won't interpret it.
named=()
lib_flags=()
# A checkout can have an unrelated Bazel build (e.g. after changing
# compilers). Never infer interface compatibility from file existence.
from_sources=
if [[ -z ${RATTLE_LIBRARY:-} && -f $sources/library/core/src/lib.rt ]]; then
  from_sources=1
fi
compute_toolchain_key() {
  local cache_root=${MIR_CACHE:-$fork_root/mir}/toolchain-keys
  local stamp_raw= stamp=
  if stamp_raw=$({
    stat -c '%i:%Y:%Z:%s' "$rattle" 2>/dev/null || return 1
    LC_ALL=C find -L "$sources/library" -type f \( -name '*.rt' -o -name '*.rs' \) -printf '%P:%i:%T@:%C@:%s\n' 2>/dev/null | LC_ALL=C sort || return 1
  }) && [[ -n $stamp_raw ]]; then
    stamp=$(printf '%s\n' "$stamp_raw" | "${hash256_cmd[@]}" | cut -c1-16)
    if [[ -n $stamp && -s $cache_root/$stamp ]]; then
      cat "$cache_root/$stamp"
      return 0
    fi
  fi
  local key
  key=$(
    {
      "${hash256_cmd[@]}" < "$rattle"
      cd "$sources/library"
      LC_ALL=C find -L . -type f \( -name '*.rt' -o -name '*.rs' \) -print0 |
        LC_ALL=C sort -z | xargs -0 "${hash256_cmd[@]}"
    } | "${hash256_cmd[@]}" | cut -c1-16
  )
  if [[ -n $stamp ]]; then
    mkdir -p "$cache_root" 2>/dev/null || true
    printf '%s\n' "$key" > "$cache_root/$stamp.tmp.$$" 2>/dev/null &&
      mv -f "$cache_root/$stamp.tmp.$$" "$cache_root/$stamp" 2>/dev/null || true
  fi
  printf '%s\n' "$key"
}
dir_is_ready() {
  local f
  for f in "$@"; do
    [[ -s $f ]] || return 1
  done
  return 0
}
publish_dir_atomic() {
  local src=$1 dst=$2
  shift 2
  if [[ -d $dst ]] && ! dir_is_ready "$@"; then
    local stale="$dst.stale.$$"
    mv "$dst" "$stale" 2>/dev/null || true
    if [[ -d $stale ]]; then find "$stale" -depth -delete 2>/dev/null || true; fi
  fi
  if mv -T "$src" "$dst" 2>/dev/null; then
    return 0
  fi
  local lock="$dst.lock" waited=0
  while ! mkdir "$lock" 2>/dev/null; do
    if dir_is_ready "$@"; then return 0; fi
    if [[ -f $lock/pid ]]; then
      local owner
      owner=$(cat "$lock/pid" 2>/dev/null || true)
      if [[ -n $owner ]] && ! kill -0 "$owner" 2>/dev/null; then
        rm -f "$lock/pid" 2>/dev/null || true
        rmdir "$lock" 2>/dev/null || true
        continue
      fi
    fi
    waited=$((waited + 1))
    if [[ $waited -ge 200 ]]; then
      rm -f "$lock/pid" 2>/dev/null || true
      rmdir "$lock" 2>/dev/null || true
      waited=0
      continue
    fi
    sleep 0.05
  done
  printf '%s\n' "$$" > "$lock/pid" 2>/dev/null || true
  if ! dir_is_ready "$@"; then
    if [[ -d $dst ]]; then
      local stale="$dst.stale.$$"
      mv "$dst" "$stale" 2>/dev/null || true
      if [[ -d $stale ]]; then find "$stale" -depth -delete 2>/dev/null || true; fi
    fi
    mv "$src" "$dst" 2>/dev/null || true
  fi
  rm -f "$lock/pid" 2>/dev/null || true
  rmdir "$lock" 2>/dev/null || true
}
if [[ ${backend:-} == rattle* && -z ${check:-} && -n $from_sources ]]; then
  require_sources
  toolchain=$(compute_toolchain_key)
  rattle_lib=${MIR_CACHE:-$fork_root/mir}/$toolchain/$build_mode-${backend}-${target:-x86_64}
  if [[ -n ${unwinds:-} ]]; then
    rattle_lib=$rattle_lib-unwind
    if [[ -n ${unwinds_all:-} ]]; then rattle_lib=$rattle_lib-all; fi
  fi
  rattle_lib_ready=()
  if [[ ${target:-x86_64} == aarch64 ]]; then
    rattle_lib_ready=("$rattle_lib/std/std.rtb")
    [[ -z ${unwinds:-} ]] || rattle_lib_ready+=("$rattle_lib/std/std.rtb.unwind")
  else
    rattle_lib_ready=("$rattle_lib/std/std.rts")
    [[ -z ${unwinds:-} ]] || rattle_lib_ready+=("$rattle_lib/std/std.rtb.unwind" "$rattle_lib/std/std.rtg.unwind")
  fi
  if ! dir_is_ready "${rattle_lib_ready[@]}"; then
    mkdir -p "$(dirname -- "$rattle_lib")"
    (
      tmp=$(mktemp -d "$rattle_lib.XXXXXX")
      trap 'if [[ -d $tmp ]]; then find "$tmp" -depth -delete; fi' EXIT
      opt_flags=()
      [[ ${backend:-} != rattle-o3 ]] || opt_flags=(-O3)
      for c in "${crates[@]}"; do
        mkdir -p "$tmp/$c"
        flags=(--library-crates "$crate_list" --crate-name "$c" ${target_flags[@]+"${target_flags[@]}"})
        if [[ -n ${unwinds:-} ]]; then flags+=(--panic unwind); fi
        [[ $build_mode != release ]] || flags+=(--no-debug-assertions "$c")
        exports=()
        dep_bodies=()
        for b in $(deps_of "$c"); do
          flags+=(--interface "$tmp/$b/$b.rti" --codegen-interface "$tmp/$b/$b.rtc")
          exports+=("$tmp/$b/$b.rtg")
          dep_bodies+=("$tmp/$b/$b.rtb")
        done
        lib_root="$sources/library/$c/src/lib.rt"
        "$rattle" interface "${flags[@]}" --output "$tmp/$c/$c.rti" --codegen-output "$tmp/$c/$c.rtc" "$lib_root"
        "$rattle" bodies "${flags[@]}" --output "$tmp/$c/$c.rtb" "$lib_root"
        if [[ ${target:-x86_64} != aarch64 ]]; then
          "$rattle" export "${flags[@]}" --output "$tmp/$c/$c.rtg" "$tmp/$c/$c.rtb"
          if [[ -n ${unwinds:-} && -f $tmp/$c/$c.rtb.unwind && ! -f $tmp/$c/$c.rtg.unwind ]]; then
            cp -- "$tmp/$c/$c.rtb.unwind" "$tmp/$c/$c.rtg.unwind"
          fi
          obj_unwind=()
          if [[ -n ${unwinds_all:-} ]]; then obj_unwind=(--unwind-as-rust); fi
          if [[ ${backend:-} == rattle-o3 ]]; then
            obj_deps=(${dep_bodies[@]+"${dep_bodies[@]}"})
          else
            obj_deps=(${exports[@]+"${exports[@]}"})
          fi
          "$rattle" object ${opt_flags[@]+"${opt_flags[@]}"} ${obj_unwind[@]+"${obj_unwind[@]}"} "${flags[@]}" --output "$tmp/$c/$c.rts" "$tmp/$c/$c.rtb" ${obj_deps[@]+"${obj_deps[@]}"}
        fi
      done
      publish_dir_atomic "$tmp" "$rattle_lib" "${rattle_lib_ready[@]}"
      dir_is_ready "${rattle_lib_ready[@]}"
    )
  fi
  for crate in "${crates[@]}"; do
    deps=$(deps_of "$crate")
    deps=${deps// /,}
    named+=("$crate=$rattle_lib/$crate/$crate.rti${deps:+,$deps}")
    [[ $build_mode != release ]] || lib_flags+=(--no-debug-assertions "$crate")
  done
  return 0
fi

# Build into a new directory, then publish it atomically. Concurrent
# invocations can never use a partially prepared standard library.
if [[ -n $from_sources ]]; then
  # Names matter as well as bytes. Sort relative names for reproducible keys
  # across source checkouts, including paths with spaces.
  toolchain=$(compute_toolchain_key)
else
  # Preserve the key installed by prebuilt proof kits without sources.
  toolchain_inputs=("$rattle")
  [[ ! -e $bazel_library/std/std.rti ]] || toolchain_inputs+=("$bazel_library/std/std.rti")
  toolchain=$(cat "${toolchain_inputs[@]}" | "${hash256_cmd[@]}" | cut -c1-16)
fi
library=${MIR_CACHE:-$fork_root/mir}/$toolchain/$build_mode
if [[ -n ${unwinds:-} ]]; then library=$library-unwind; fi
# A prebuilt library was built for x86-64, and serves the other targets too.
library_target=()
if [[ -n $from_sources && ${#target_flags[@]} -gt 0 ]]; then
  library=$library-${target_flags[1]}
  library_target=("${target_flags[@]}")
fi
library_ready=("$library/std/std.rtm")
[[ -z ${unwinds:-} ]] || library_ready+=("$library/std/std.rtm.unwind")
# A prebuilt kit can legitimately have no checkout or library source.
if ! dir_is_ready "${library_ready[@]}"; then require_sources; fi
if [[ -n $from_sources ]]; then
  # library.sh generates all interfaces when no Bazel library is supplied.
  bazel_library="$library/no-bazel-library"
fi
if [[ -x $mir_llvm/library.sh ]] && { [[ ${#library_target[@]} -eq 0 ]] || grep -q -- '--target' "$mir_llvm/library.sh"; }; then
  lib_err=$(mktemp "${TMPDIR:-/tmp}/danger-lib-err.XXXXXX")
  if ! "$mir_llvm/library.sh" --rattle "$rattle" --sources "$sources" --library "$bazel_library" \
    --mode "$build_mode" ${library_target[@]+"${library_target[@]}"} ${panic_options[@]+"${panic_options[@]}"} --output "$library" 2>"$lib_err"; then
    cat "$lib_err" >&2
    if grep -q "library/core/" "$lib_err" && grep -Eq "unknown attribute|dst_form" "$lib_err"; then
      echo "hint: the installed Rattle compiler ($rattle) lags $sources/library/core (missing #[dst_form] or newer core attributes). Refresh the toolchain with scripts/build-toolchain.sh or set RATTLE and RATTLE_SOURCES to matching versions." >&2
    fi
    rm -f "$lib_err"
    exit 1
  fi
  cat "$lib_err" >&2
  rm -f "$lib_err"
elif ! dir_is_ready "${library_ready[@]}"; then
  mkdir -p "$(dirname -- "$library")"
  (
    tmp=$(mktemp -d "$library.XXXXXX")
    trap 'if [[ -d $tmp ]]; then find "$tmp" -depth -delete; fi' EXIT
    for c in "${crates[@]}"; do
      mkdir -p "$tmp/$c"
      flags=(--library-crates "$crate_list" --crate-name "$c")
      flags+=(${library_target[@]+"${library_target[@]}"})
      if [[ -n ${unwinds:-} ]]; then flags+=(--panic unwind); fi
      [[ $build_mode != release ]] || flags+=(--no-debug-assertions "$c")
      for b in $(deps_of "$c"); do
        flags+=(--interface "$tmp/$b/$b.rti" --codegen-interface "$tmp/$b/$b.rtc")
      done
      lib_root="$sources/library/$c/src/lib.rt"
      "$rattle" interface "${flags[@]}" --output "$tmp/$c/$c.rti" --codegen-output "$tmp/$c/$c.rtc" "$lib_root"
      "$rattle" mir "${flags[@]}" --output "$tmp/$c/$c.rtm" "$lib_root"
    done
    publish_dir_atomic "$tmp" "$library" "${library_ready[@]}"
    dir_is_ready "${library_ready[@]}" || { echo "$rattle built no complete library in $library, which needs ${library_ready[*]}" >&2; exit 1; }
  )
fi
for crate in "${crates[@]}"; do named+=("$crate=$library/$crate/$crate.rti"); done
