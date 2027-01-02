#!/usr/bin/env bash
set -euo pipefail

usage="usage: cargo-build.sh --backend rattle|rattle-o3|llvm [--target x86_64|aarch64] [--release] [--target-cpu NAME] [--panic-unwind | --panic-unwind-all] [--check] DIR OUTPUT

Builds a Cargo package that \`danger build\` prepared, with the Rattle fork, on the build host.
DIR holds:
  crates.tsv   a line for each crate, each after its dependencies: its name, its root relative to
               DIR, and its dependencies' names, comma-separated, or -. The last is the program.
  options.txt  the fork's options for every crate, one word a line; @DIR@ stands for DIR
  units/       the crates' sources, their procedural macros expanded
With --panic-unwind, a panic unwinds through the crates whose root says #![panic(unwind)],
and with --panic-unwind-all through every crate, as Cargo's do (rattle, rattle-o3, or llvm;
linking native C libraries with unwinding requires --backend llvm).
With --release, the crates and the standard library are built without debug assertions. With
--check, each crate is compiled through its bodies, nothing is linked, and OUTPUT says compiled.
  RATTLE, RATTLE_SOURCES, RATTLE_LIBRARY, MIR_LLVM and MIR_CACHE as in rattle-build.sh"

backend= target=x86_64 release= target_cpu= check= unwinds= unwinds_all= positional=()
while [ $# -gt 0 ]; do
  case $1 in
    --backend) backend=$2; shift 2 ;;
    --target) target=$2; shift 2 ;;
    --release) release=1; shift ;;
    --target-cpu) target_cpu=$2; shift 2 ;;
    --check) check=1; shift ;;
    --panic-unwind) unwinds=1; shift ;;
    --panic-unwind-all) unwinds=1 unwinds_all=1; shift ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) positional+=("$1"); shift ;;
  esac
done
[ ${#positional[@]} -eq 2 ] && [ -n "$backend" ] || { echo "$usage" >&2; exit 2; }
if [ -n "$unwinds" ] && [ -n "$check" ]; then
  echo "--panic-unwind is for programs, not --check" >&2
  exit 2
fi
dir=$(cd -- "${positional[0]}" && pwd -P) output=${positional[1]}
build_mode=debug
[ -n "$release" ] && build_mode=release

fork_root=${DANGER_FORK_ROOT:-$HOME/danger-fork}
rattle=${RATTLE:-$fork_root/rattle/rattle/build/rattle}
sources=${RATTLE_SOURCES:-$fork_root/rattle/rattle}
bazel_library=${RATTLE_LIBRARY:-$sources/bazel-bin/library}
if [ -n "${MIR_LLVM:-}" ]; then
  mir_llvm=$MIR_LLVM
elif [ -x "$fork_root/mir-llvm/target/release/mir-llvm" ]; then
  mir_llvm=$fork_root/mir-llvm
elif [ -x "$sources/tools/mir-llvm/target/release/mir-llvm" ]; then
  mir_llvm=$sources/tools/mir-llvm
else
  mir_llvm=$fork_root/mir-llvm
fi
source "$(dirname -- "${BASH_SOURCE[0]}")/link-image.sh"
choose_clang
[ -x "$rattle" ] || { echo "no Rattle compiler at $rattle. Set RATTLE on the build host." >&2; exit 1; }
if [ -d "$sources/library" ]; then
  rattle_help=$("$rattle" --help 2>&1 || true)
  if grep -q '^usage: rattle ' <<< "$rattle_help"; then
    if ! grep -q -- '--cfg' <<< "$rattle_help"; then
      echo "error: Rattle binary at $rattle is older than RATTLE_SOURCES=$sources (missing --cfg). Rebuild or run \`danger toolchain install\`." >&2
      exit 1
    fi
    if [ -f "$sources/library/core/src/panicking.rt" ] && grep -q 'cfg(panic =' "$sources/library/core/src/panicking.rt" && ! grep -q -- '--panic' <<< "$rattle_help"; then
      echo "error: Rattle binary at $rattle is out of sync with $sources/library/core/src/panicking.rt (missing --panic / cfg(panic = ...)). Rebuild or run \`danger toolchain install\`." >&2
      exit 1
    fi
  fi
fi
if [ "$backend" = llvm ] && [ -z "$check" ]; then
  lld=${LLD:-}
  for cand in ld.lld ld.lld-19 ld.lld-20 ld.lld-18; do
    if [ -z "$lld" ] && command -v "$cand" > /dev/null 2>&1; then lld=$cand; fi
  done
  if [ "$(uname -s)" = Darwin ] && [ "$target" = aarch64 ]; then
    if ! command -v "$clang" > /dev/null; then
      echo "the llvm back end on macOS ARM64 needs clang on PATH (install Xcode Command Line Tools or set CLANG)." >&2
      exit 1
    fi
  elif ! command -v "$clang" > /dev/null || [ -z "$lld" ]; then
    echo "the llvm back end needs clang-19 and ld.lld on PATH. On Debian or Ubuntu run: sudo apt install clang-19 lld-19 llvm-19 (an older release gets them from https://apt.llvm.org). Or set CLANG and LLD." >&2
    exit 1
  fi
  [ -x "$mir_llvm/target/release/mir-llvm" ] || { echo "no mir-llvm at $mir_llvm/target/release/mir-llvm. Run scripts/build-toolchain.sh or set MIR_LLVM to the built tools/mir-llvm directory on the build host." >&2; exit 1; }
fi
panic_options=() unwind_options=() rattle_unwind_options=()
if [ -n "$unwinds" ]; then
  panic_options=(--panic unwind) unwind_options=(--unwind)
  if [ -n "$unwinds_all" ]; then
    unwind_options=(--unwind-as-rust)
    rattle_unwind_options=(--unwind-as-rust)
  fi
fi
source "$(dirname -- "${BASH_SOURCE[0]}")/rattle-library.sh"

options=(${target_flags[@]+"${target_flags[@]}"} ${panic_options[@]+"${panic_options[@]}"})
raw_options=()
while IFS= read -r word; do
  [ -z "$word" ] || { raw_options+=("$word"); options+=("${word//@DIR@/$dir}"); }
done < "$dir/options.txt"
names=() roots=() below=()
while IFS=$'\t' read -r name root deps; do
  names+=("$name"); roots+=("$dir/$root"); below+=("$deps")
done < "$dir/crates.tsv"
[ ${#names[@]} -gt 0 ] || { echo "$dir/crates.tsv lists no crate" >&2; exit 2; }
program=${names[${#names[@]}-1]}
mark_unwind_root() {
  local root=$1
  rm -f -- "$root.unwind"
  if command -v python3 >/dev/null 2>&1; then
    python3 -I - "$root" <<'PY'
import sys

def skip_ws_and_comments(text, i):
    n = len(text)
    while i < n:
        if text[i].isspace():
            i += 1
        elif text.startswith("//", i):
            nl = text.find("\n", i)
            i = n if nl == -1 else nl + 1
        elif text.startswith("/*", i):
            i += 2
            depth = 1
            while i < n and depth > 0:
                if text.startswith("/*", i):
                    i += 2
                    depth += 1
                elif text.startswith("*/", i):
                    i += 2
                    depth -= 1
                else:
                    i += 1
            if depth > 0:
                return n
        else:
            break
    return i

def is_shebang(text):
    if not text.startswith("#!"):
        return False
    j = skip_ws_and_comments(text, 2)
    return not (j < len(text) and text[j] == "[")

def find_attr_end(text, open_idx):
    n = len(text)
    i = open_idx + 1
    depth = 1
    while i < n and depth > 0:
        c = text[i]
        if c == "[":
            depth += 1
            i += 1
        elif c == "]":
            depth -= 1
            i += 1
        elif text.startswith("//", i):
            nl = text.find("\n", i)
            i = n if nl == -1 else nl + 1
        elif text.startswith("/*", i):
            i += 2
            cd = 1
            while i < n and cd > 0:
                if text.startswith("/*", i):
                    i += 2
                    cd += 1
                elif text.startswith("*/", i):
                    i += 2
                    cd -= 1
                else:
                    i += 1
        elif c == '"':
            i += 1
            while i < n:
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        elif c == "'":
            i += 1
            if i < n and text[i] == "\\":
                i += 2
                if i < n and text[i] == "'":
                    i += 1
            elif i + 1 < n and text[i + 1] == "'":
                i += 2
        elif c in ("r", "b"):
            k = i + 1
            if c == "b" and k < n and text[k] == "r":
                k += 1
            if c == "r" or (k < n and text[k - 1] == "r"):
                hashes = 0
                while k < n and text[k] == "#":
                    hashes += 1
                    k += 1
                if k < n and text[k] == '"':
                    end_pat = '"' + ("#" * hashes)
                    pos = text.find(end_pat, k + 1)
                    i = n if pos == -1 else pos + len(end_pat)
                    continue
            i += 1
        else:
            i += 1
    return i if depth == 0 else -1

path = sys.argv[1]
raw = open(path, "rb").read()
bom = b"\xef\xbb\xbf" if raw.startswith(b"\xef\xbb\xbf") else b""
text = raw[len(bom):].decode("utf-8", errors="surrogateescape")
n = len(text)
i = 0
shebang_end = 0
if is_shebang(text):
    nl = text.find("\n")
    shebang_end = n if nl == -1 else nl + 1
    i = shebang_end
found = False
while i < n:
    i = skip_ws_and_comments(text, i)
    if text.startswith("#!", i):
        b = skip_ws_and_comments(text, i + 2)
        if b < n and text[b] == "[":
            end = find_attr_end(text, b)
            if end == -1:
                break
            inner = text[b + 1:end - 1].strip()
            j = skip_ws_and_comments(inner, 0)
            if inner.startswith("panic", j):
                k = skip_ws_and_comments(inner, j + 5)
                if k < len(inner) and inner[k] == "(":
                    k = skip_ws_and_comments(inner, k + 1)
                    if inner.startswith("unwind", k):
                        k = skip_ws_and_comments(inner, k + 6)
                        if k < len(inner) and inner[k] == ")":
                            k = skip_ws_and_comments(inner, k + 1)
                            if k == len(inner):
                                found = True
                                break
            i = end
            continue
    break
if not found:
    if shebang_end:
        sep = "" if text[shebang_end - 1] == "\n" else "\n"
        out = bom + (text[:shebang_end] + sep + "#![panic(unwind)] " + text[shebang_end:]).encode("utf-8", errors="surrogateescape")
    else:
        out = bom + ("#![panic(unwind)] " + text).encode("utf-8", errors="surrogateescape")
    open(path + ".unwind", "wb").write(out)
PY
    if [ -f "$root.unwind" ]; then
      mv -f "$root.unwind" "$root"
    fi
    return 0
  fi
  if awk '
    BEGIN { found = 0; bom = "\xef\xbb\xbf" }
    NR == 1 {
      if (substr($0, 1, 3) == bom) $0 = substr($0, 4)
      if ($0 ~ /^#![ \t]*[^\[ \t]/) next
    }
    /^[ \t]*$/ { next }
    /^[ \t]*\/\/!/ { next }
    /^[ \t]*#![ \t]*\[[ \t]*panic[ \t]*\([ \t]*unwind[ \t]*\)[ \t]*\]/ { found = 1; exit }
    /^[ \t]*#![ \t]*\[/ { next }
    { exit }
    END { exit(found ? 0 : 1) }
  ' "$root"; then
    return 0
  fi
  awk '
    BEGIN { done = 0; bom = "\xef\xbb\xbf" }
    NR == 1 {
      prefix = ""
      line = $0
      if (substr(line, 1, 3) == bom) { prefix = bom; line = substr(line, 4) }
      if (line ~ /^#![ \t]*[^\[ \t]/) { print prefix line; print "#![panic(unwind)] "; done = 1; next }
      print prefix "#![panic(unwind)] " line; done = 1; next
    }
    { print }
    END { if (!done) print "#![panic(unwind)] " }
  ' "$root" > "$root.unwind"
  mv -f "$root.unwind" "$root"
}
if [ -n "$unwinds_all" ]; then
  for root in "${roots[@]}"; do mark_unwind_root "$root"; done
fi
quiet() { grep -v '^note: this build checks no proof' >&2 || true; }

hosted_rattle() {
  # Build scripts linked C libraries, which only the system linker and libc can start. Rattle
  # compiles each crate to an object, \`rattle imports\` gives the program's main and foreign
  # references, the system linker makes that and the libraries an image, and \`rattle link\` adds
  # the Rattle code to the image, as Bazel's rattle_binary does with cc_deps.
  [ "$target" = x86_64 ] || { echo "a Rattle build that links native libraries needs --target x86_64" >&2; exit 2; }
  choose_image_linker || exit 1
  require_sources
  local std_key std_dir stage c deps dep rtg below i name root
  std_key=$(
    {
      "${hash256_cmd[@]}" < "$rattle"
      cd "$sources/library"
      LC_ALL=C find . -type f \( -name '*.rt' -o -name '*.rs' \) -print0 | LC_ALL=C sort -z | xargs -0 "${hash256_cmd[@]}"
    } | "${hash256_cmd[@]}" | cut -c1-16
  )
  std_dir=${MIR_CACHE:-$fork_root/mir}/stdlib-built/$std_key-$build_mode
  if [ ! -f "$std_dir/.complete" ]; then
    mkdir -p "$(dirname -- "$std_dir")"
    stage=$(mktemp -d "$std_dir.XXXXXX")
    for c in "${crates[@]}"; do
      flags=(--library-crates "$crate_list" --crate-name "$c")
      [ "$build_mode" != release ] || flags+=(--no-debug-assertions "$c")
      rtg=()
      for dep in $(deps_of "$c"); do
        flags+=(--interface "$stage/$dep.rti" --codegen-interface "$stage/$dep.rtc")
        rtg+=("$stage/$dep.rtg")
      done
      "$rattle" interface "${flags[@]}" --output "$stage/$c.rti" --codegen-output "$stage/$c.rtc" "$sources/library/$c/src/lib.rt"
      "$rattle" bodies "${flags[@]}" --output "$stage/$c.rtb" --export-output "$stage/$c.rtg" "$sources/library/$c/src/lib.rt"
      object_flags=(--library-crates "$crate_list" --crate-name "$c")
      [ "$build_mode" != release ] || object_flags+=(--no-debug-assertions "$c")
      "$rattle" object "${object_flags[@]}" --output "$stage/$c.rto" "$stage/$c.rtb" ${rtg[@]+"${rtg[@]}"}
    done
    : > "$stage/.complete"
    mv -T "$stage" "$std_dir" 2> /dev/null || find "$stage" -depth -delete
  fi
  local out=$dir/out
  mkdir -p "$out"
  local rattle_cache_root=${MIR_CACHE:-$fork_root/mir}/rattle-units
  local rattle_cache_on=1
  [ "${DANGER_CARGO_CACHE:-on}" = off ] && rattle_cache_on=
  local rattle_bin_hash=
  if [ -n "$rattle_cache_on" ]; then
    mkdir -p "$rattle_cache_root"
    rattle_bin_hash=$("${hash256_cmd[@]}" < "$rattle" | cut -c1-64)
  fi
  std_interfaces=() std_exports=() objects=()
  for c in core std; do std_interfaces+=(--interface "$std_dir/$c.rti" --codegen-interface "$std_dir/$c.rtc"); done
  for c in "${crates[@]}"; do std_exports+=("$std_dir/$c.rtg"); objects+=("$std_dir/$c.rto"); done
  declare -A closure unit_rto_key
  local hits=0 misses=0
  if [ -n "$rattle_cache_on" ] && command -v python3 > /dev/null 2>&1; then
    while IFS=$'\t' read -r _n _k _cl; do
      unit_rto_key[$_n]=$_k
      closure[$_n]=$_cl
    done < <(python3 - "$dir" "$rattle_bin_hash" "$std_dir" "$build_mode" <<'PY'
import hashlib, os, sys
root_dir, rhash, std_dir, mode = sys.argv[1:5]
rows = []
with open(os.path.join(root_dir, "crates.tsv"), "r", encoding="utf-8") as f:
    for line in f:
        line = line.rstrip("\n")
        if not line: continue
        name, root_rel, deps = line.split("\t")
        rows.append((name, root_rel, [] if deps == "-" else deps.split(",")))
closures = {}
keys = {}
for name, root_rel, deps in rows:
    cl = set()
    for d in deps:
        cl.add(d)
        cl.update(closures.get(d, ()))
    cl_sorted = sorted(cl)
    closures[name] = cl_sorted
    h = hashlib.sha256()
    h.update(f"rattle-unit-v2\n{rhash}\n{std_dir}\n{mode}\n{name}\n{root_rel}\n".encode())
    for d in cl_sorted:
        h.update(f"dep:{d}:{keys.get(d, '')}\n".encode())
    udir = os.path.join(root_dir, "units", name)
    if os.path.isdir(udir):
        files = []
        for dp, dn, fn in os.walk(udir):
            dn.sort()
            for fname in fn:
                full = os.path.join(dp, fname)
                rel = os.path.relpath(full, udir).replace(os.sep, "/")
                files.append((rel, full))
        files.sort()
        for rel, full in files:
            fh = hashlib.sha256()
            with open(full, "rb") as fp:
                while True:
                    chunk = fp.read(65536)
                    if not chunk: break
                    fh.update(chunk)
            h.update(f"{fh.hexdigest()}  ./{rel}\n".encode())
    keys[name] = h.hexdigest()[:32]
    print(f"{name}\t{keys[name]}\t{' '.join(cl_sorted)}")
PY
    )
  fi
  local max_jobs=${DANGER_JOBS:-}
  if [ -z "$max_jobs" ]; then
    max_jobs=$(nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 4)
  fi
  declare -A wave_of
  local max_wave=0
  for i in "${!names[@]}"; do
    name=${names[$i]}
    local w=0
    if [ "${below_of[$i]}" != - ]; then
      IFS=, read -r -a deps <<< "${below_of[$i]}"
      for dep in "${deps[@]}"; do
        local dw=${wave_of[$dep]:-0}
        [ $((dw + 1)) -gt "$w" ] && w=$((dw + 1))
      done
    fi
    wave_of[$name]=$w
    [ "$w" -gt "$max_wave" ] && max_wave=$w
  done
  for ((wave = 0; wave <= max_wave; wave++)); do
    local wave_misses=()
    for i in "${!names[@]}"; do
      name=${names[$i]}
      [ "${wave_of[$name]}" -eq "$wave" ] || continue
      root=${roots[$i]}
      if [ -z "${closure[$name]+x}" ]; then
        below=()
        if [ "${below_of[$i]}" != - ]; then
          IFS=, read -r -a deps <<< "${below_of[$i]}"
          for dep in "${deps[@]}"; do
            below+=("$dep") ; [ -z "${closure[$dep]:-}" ] || below+=(${closure[$dep]})
          done
        fi
        closure[$name]=$(printf '%s\n' ${below[@]+"${below[@]}"} | LC_ALL=C sort -u | tr '\n' ' ')
      fi
      local cdir=
      if [ -n "$rattle_cache_on" ]; then
        local key=${unit_rto_key[$name]:-}
        if [ -z "$key" ]; then
          key=$(
            {
              printf 'rattle-unit-v2\n%s\n%s\n%s\n%s\n%s\n' "$rattle_bin_hash" "$std_dir" "$build_mode" "$name" "${root#"$dir"/}"
              for dep in ${closure[$name]}; do
                printf 'dep:%s:%s\n' "$dep" "${unit_rto_key[$dep]:-}"
              done
              if [ -d "$dir/units/$name" ]; then
                (
                  cd -- "$dir/units/$name"
                  LC_ALL=C find . -type f -print0 | LC_ALL=C sort -z | xargs -0 -r "${hash256_cmd[@]}"
                )
              fi
            } | "${hash256_cmd[@]}" | cut -c1-32
          )
          unit_rto_key[$name]=$key
        fi
        cdir="$rattle_cache_root/${name}-${key}"
      fi
      if [ -n "$cdir" ] && [ -f "$cdir/.complete" ] && [ -f "$cdir/$name.rto" ]; then
        ln "$cdir/$name.rti" "$out/$name.rti" 2>/dev/null || cp "$cdir/$name.rti" "$out/$name.rti"
        ln "$cdir/$name.rtc" "$out/$name.rtc" 2>/dev/null || cp "$cdir/$name.rtc" "$out/$name.rtc"
        ln "$cdir/$name.rtg" "$out/$name.rtg" 2>/dev/null || cp "$cdir/$name.rtg" "$out/$name.rtg"
        ln "$cdir/$name.rto" "$out/$name.rto" 2>/dev/null || cp "$cdir/$name.rto" "$out/$name.rto"
        hits=$((hits + 1))
      else
        wave_misses+=("$i")
        misses=$((misses + 1))
      fi
    done
    if [ "${#wave_misses[@]}" -eq 1 ] || [ "$max_jobs" -le 1 ]; then
      for i in ${wave_misses[@]+"${wave_misses[@]}"}; do
        name=${names[$i]} root=${roots[$i]}
        interfaces=("${std_interfaces[@]}")
        if [ "${below_of[$i]}" != - ]; then
          IFS=, read -r -a deps <<< "${below_of[$i]}"
          for dep in "${deps[@]}"; do
            interfaces+=(--interface "$out/$dep.rti" --codegen-interface "$out/$dep.rtc")
          done
        fi
        exports=("${std_exports[@]}")
        for dep in ${closure[$name]}; do exports+=("$out/$dep.rtg"); done
        common=(--crate-name "$name" --library-crates "$crate_list" ${options[@]+"${options[@]}"} "${interfaces[@]}")
        (cd -- "$dir" && "$rattle" interface "${common[@]}" --output "$out/$name.rti" --codegen-output "$out/$name.rtc" "$root")
        (cd -- "$dir" && "$rattle" bodies "${common[@]}" --output "$out/$name.rtb" --export-output "$out/$name.rtg" "$root")
        (cd -- "$dir" && "$rattle" object "${common[@]}" --output "$out/$name.rto" "$out/$name.rtb" "${exports[@]}")
        if [ -n "$rattle_cache_on" ]; then
          local cdir="$rattle_cache_root/${name}-${unit_rto_key[$name]}"
          local tmp
          tmp=$(mktemp -d "$rattle_cache_root/.tmp-${name}.XXXXXX")
          cp "$out/$name.rti" "$out/$name.rtc" "$out/$name.rtg" "$out/$name.rto" "$tmp/"
          : > "$tmp/.complete"
          mv -T "$tmp" "$cdir" 2>/dev/null || find "$tmp" -depth -delete
        fi
      done
    elif [ "${#wave_misses[@]}" -gt 1 ]; then
      local pids=() active=0 fail=0
      for i in "${wave_misses[@]}"; do
        (
          name=${names[$i]} root=${roots[$i]}
          interfaces=("${std_interfaces[@]}")
          if [ "${below_of[$i]}" != - ]; then
            IFS=, read -r -a deps <<< "${below_of[$i]}"
            for dep in "${deps[@]}"; do
              interfaces+=(--interface "$out/$dep.rti" --codegen-interface "$out/$dep.rtc")
            done
          fi
          exports=("${std_exports[@]}")
          for dep in ${closure[$name]}; do exports+=("$out/$dep.rtg"); done
          common=(--crate-name "$name" --library-crates "$crate_list" ${options[@]+"${options[@]}"} "${interfaces[@]}")
          (cd -- "$dir" && "$rattle" interface "${common[@]}" --output "$out/$name.rti" --codegen-output "$out/$name.rtc" "$root")
          (cd -- "$dir" && "$rattle" bodies "${common[@]}" --output "$out/$name.rtb" --export-output "$out/$name.rtg" "$root")
          (cd -- "$dir" && "$rattle" object "${common[@]}" --output "$out/$name.rto" "$out/$name.rtb" "${exports[@]}")
          if [ -n "$rattle_cache_on" ]; then
            cdir="$rattle_cache_root/${name}-${unit_rto_key[$name]}"
            tmp=$(mktemp -d "$rattle_cache_root/.tmp-${name}.XXXXXX")
            cp "$out/$name.rti" "$out/$name.rtc" "$out/$name.rtg" "$out/$name.rto" "$tmp/"
            : > "$tmp/.complete"
            mv -T "$tmp" "$cdir" 2>/dev/null || find "$tmp" -depth -delete
          fi
        ) &
        pids+=($!)
        active=$((active + 1))
        if [ "$active" -ge "$max_jobs" ]; then
          if ! wait "${pids[0]}"; then fail=1; fi
          pids=("${pids[@]:1}")
          active=$((active - 1))
        fi
      done
      for pid in ${pids[@]+"${pids[@]}"}; do
        if ! wait "$pid"; then fail=1; fi
      done
      [ "$fail" -eq 0 ] || exit 1
    fi
  done
  for name in "${names[@]}"; do
    objects+=("$out/$name.rto")
  done
  echo "rattle-unit-cache: hits=$hits misses=$misses total=$((hits + misses))" >&2
  native_args=()
  while IFS= read -r word; do
    [ -z "$word" ] || native_args+=("${word//@DIR@/$dir}")
  done < "$dir/native-links.txt"
  "$rattle" imports --crate-name "$program" --output "$out/$program.imports.o" "${objects[@]}"
  local img_cached=
  if [ -n "$rattle_cache_on" ]; then
    local img_key
    img_key=$(
      {
        printf 'rattle-image-v1\n'
        "${hash256_cmd[@]}" < "$out/$program.imports.o"
        printf '%s\n' "${native_args[@]}"
        for w in "${native_args[@]}"; do
          [ ! -f "$w" ] || "${hash256_cmd[@]}" < "$w"
        done
      } | "${hash256_cmd[@]}" | cut -c1-32
    )
    img_cached="$rattle_cache_root/image-${img_key}"
  fi
  if [ -n "$img_cached" ] && [ -f "$img_cached" ]; then
    ln "$img_cached" "$out/$program.image" 2>/dev/null || cp "$img_cached" "$out/$program.image"
  else
    link_image "$out/$program.imports.o" "$out/$program.image" ${native_args[@]+"${native_args[@]}"}
    if [ -n "$img_cached" ]; then
      local itmp="$img_cached.tmp.$$"
      cp "$out/$program.image" "$itmp" && mv -f "$itmp" "$img_cached"
    fi
  fi
  if [ -n "${DANGER_SAVE_IMAGE:-}" ]; then
    mkdir -p "$(dirname "$DANGER_SAVE_IMAGE")"
    local stmp="${DANGER_SAVE_IMAGE}.tmp.$$"
    cp "$out/$program.image" "$stmp" && mv -f "$stmp" "$DANGER_SAVE_IMAGE"
  fi
  "$rattle" link --unproved --crate-name "$program" --image "$out/$program.image" --output "$output" "${objects[@]}" 2> >(quiet)
}

case $backend in
  rattle|rattle-o3) [ -n "$check" ] || {
    [ -z "$target_cpu" ] || { echo "--target-cpu is for the llvm back end" >&2; exit 2; }
    if [ -s "$dir/native-links.txt" ]; then
      if [ -n "$unwinds" ]; then
        echo "linking native libraries with unwinding requires --backend llvm" >&2
        exit 2
      fi
      [ "$backend" = rattle ] || { echo "only --backend rattle links native libraries; use --backend llvm for an optimized build" >&2; exit 2; }
      below_of=("${below[@]}")
      hosted_rattle
      exit 0
    fi
    inputs=() optimize=()
    for i in "${!names[@]}"; do
      deps=core,std
      [ "${below[$i]}" = - ] || deps+=",${below[$i]}"
      inputs+=("${names[$i]}=${roots[$i]},$deps")
    done
    [ "$backend" = rattle-o3 ] && optimize=(-O3)
    "$rattle" build --unproved ${optimize[@]+"${optimize[@]}"} ${rattle_unwind_options[@]+"${rattle_unwind_options[@]}"} ${lib_flags[@]+"${lib_flags[@]}"} ${options[@]+"${options[@]}"} --crate-name "$program" --output "$output" \
      --library-crates "$crate_list" ${named[@]+"${named[@]}"} "${inputs[@]}" 2> >(quiet)
    exit 0
  } ;;
  llvm) ;;
  *) echo "$usage" >&2; exit 2 ;;
esac

out=$dir/out
mkdir -p "$out"
# Keep the random staging directory out of file!() and panic locations.
# Resolve host inputs first so the compiler sees stable units/... names.
case "$rattle" in /*) ;; *) rattle="$PWD/$rattle" ;; esac
case "$library" in /*) ;; *) library="$PWD/$library" ;; esac
compile_unit() (cd -- "$dir" && "$rattle" "$@")
library_interfaces=() library_mir=()
for crate in core std; do
  library_interfaces+=(--interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc")
done
for crate in "${crates[@]}"; do library_mir+=("$library/$crate/$crate.rtm"); done
cargo_cache=1
[ "${DANGER_CARGO_CACHE:-on}" = off ] && cargo_cache=
unit_cache_root=${MIR_CACHE:-$fork_root/mir}/cargo-units
rattle_hash= library_hash= cache_mode=mir
[ -n "$check" ] && cache_mode=check
if [ -n "$cargo_cache" ]; then
  rattle_hash=$("${hash256_cmd[@]}" < "$rattle" | cut -c1-64)
  library_hash=$(
    {
      printf '%s\n' "$library"
      for crate in core std; do
        [ -f "$library/$crate/$crate.rti" ] && "${hash256_cmd[@]}" < "$library/$crate/$crate.rti"
        [ -f "$library/$crate/$crate.rtc" ] && "${hash256_cmd[@]}" < "$library/$crate/$crate.rtc"
      done
    } | "${hash256_cmd[@]}" | cut -c1-64
  )
fi
unit_keys=()
unit_key_of() {
  local want=$1 idx
  for idx in "${!names[@]}"; do
    if [ "${names[$idx]}" = "$want" ]; then
      printf '%s' "${unit_keys[$idx]}"
      return 0
    fi
  done
  return 1
}
unit_options_for() {
  local want=$1 idx=0 count=${#raw_options[@]} flag val
  while [ "$idx" -lt "$count" ]; do
    flag=${raw_options[$idx]}
    case $flag in
      --edition|--feature|--cfg|--extern|--env)
        if [ $((idx + 1)) -lt "$count" ]; then
          val=${raw_options[$((idx + 1))]}
          case $val in
            "$want"/*) printf '%s\n%s\n' "$flag" "$val" ;;
          esac
          idx=$((idx + 2))
        else
          idx=$((idx + 1))
        fi
        ;;
      --no-debug-assertions)
        if [ $((idx + 1)) -lt "$count" ]; then
          val=${raw_options[$((idx + 1))]}
          [ "$val" = "$want" ] && printf '%s\n%s\n' "$flag" "$val"
          idx=$((idx + 2))
        else
          idx=$((idx + 1))
        fi
        ;;
      *)
        printf '%s\n' "$flag"
        idx=$((idx + 1))
        ;;
    esac
  done
}
unit_cache_key() {
  local idx=$1 uname=$2 uroot=$3 udeps=$4 dep
  {
    printf 'cargo-unit-cache-v1\n'
    printf 'compiler:%s\nlibrary:%s\nmode:%s:%s:%s\n' "$rattle_hash" "$library_hash" "$cache_mode" "$build_mode" "$crate_list"
    printf 'target:%s\n' "${target_flags[*]-}"
    printf 'unit:%s:%s\n' "$uname" "$uroot"
    printf -- '---options---\n'
    unit_options_for "$uname"
    printf -- '---deps---\n'
    if [ "$udeps" != - ]; then
      IFS=, read -r -a dep_list <<< "$udeps"
      for dep in "${dep_list[@]}"; do
        printf 'dep:%s:%s\n' "$dep" "$(unit_key_of "$dep")"
      done
    fi
    printf -- '---files---\n'
    if [ -d "$dir/units/$uname" ]; then
      (
        cd -- "$dir/units/$uname"
        if [ -n "$(find . -type f | head -n 1)" ]; then
          LC_ALL=C find . -type f -print0 | LC_ALL=C sort -z | xargs -0 "${hash256_cmd[@]}"
        fi
      )
    fi
  } | "${hash256_cmd[@]}" | cut -c1-32
}
restore_cached_file() {
  ln "$1" "$2" 2>/dev/null || cp "$1" "$2"
}
cache_hit_unit() {
  local cdir=$1 uname=$2
  [ -f "$cdir/.complete" ] && [ -f "$cdir/$uname.rti" ] && [ -f "$cdir/$uname.rtc" ] || return 1
  if [ -n "$check" ]; then
    [ -f "$cdir/$uname.bodies" ] && [ -f "$cdir/$uname.rtg" ]
  else
    [ -f "$cdir/$uname.rtm" ]
  fi
}
save_cached_unit() (
  local cdir=$1 uname=$2 tmp lock extra
  mkdir -p "$unit_cache_root" || exit 1
  tmp=$(mktemp -d "$unit_cache_root/.tmp-${uname}.XXXXXX") || exit 1
  trap 'if [ -d "$tmp" ]; then find "$tmp" -depth -delete 2>/dev/null || rm -rf "$tmp"; fi' EXIT
  cp "$out/$uname.rti" "$out/$uname.rtc" "$tmp/" || exit 1
  if [ -n "$check" ]; then
    cp "$out/$uname.bodies" "$out/$uname.rtg" "$tmp/" || exit 1
  else
    cp "$out/$uname.rtm" "$tmp/" || exit 1
    for extra in "$out/$uname.rtm."*; do
      [ -f "$extra" ] || continue
      cp "$extra" "$tmp/" || exit 1
    done
  fi
  : > "$tmp/.complete" || exit 1
  if mv -T "$tmp" "$cdir" 2>/dev/null; then
    :
  else
    lock="$cdir.lock"
    while ! mkdir "$lock" 2>/dev/null; do
      [ -d "$cdir" ] && break
      sleep 0.05
    done
    if [ ! -d "$cdir" ]; then
      mv "$tmp" "$cdir" 2>/dev/null || true
    fi
    rmdir "$lock" 2>/dev/null || true
  fi
)

mirs=()
if [ -n "$cargo_cache" ] && command -v python3 > /dev/null 2>&1; then
  while IFS=$'\t' read -r _idx _key; do
    unit_keys[$_idx]=$_key
  done < <(python3 - "$dir" "$rattle_hash" "$library_hash" "$cache_mode" "$build_mode" "$crate_list" "${target_flags[*]-}" <<'PY'
import hashlib, os, sys
root_dir, rhash, lhash, cmode, bmode, clist, tflags = sys.argv[1:8]
raw_opts = []
with open(os.path.join(root_dir, "options.txt"), "r", encoding="utf-8") as f:
    for line in f:
        w = line.rstrip("\n")
        if w: raw_opts.append(w)
global_opts = []
unit_opts = {}
idx = 0
n = len(raw_opts)
while idx < n:
    flag = raw_opts[idx]
    if flag in ("--edition", "--feature", "--cfg", "--extern", "--env") and idx + 1 < n:
        val = raw_opts[idx + 1]
        if "/" in val:
            u = val.split("/", 1)[0]
            unit_opts.setdefault(u, []).append((flag, val))
        idx += 2
    elif flag == "--no-debug-assertions" and idx + 1 < n:
        val = raw_opts[idx + 1]
        unit_opts.setdefault(val, []).append((flag, val))
        idx += 2
    else:
        global_opts.append(flag)
        idx += 1
keys = {}
with open(os.path.join(root_dir, "crates.tsv"), "r", encoding="utf-8") as f:
    for i, line in enumerate(f):
        line = line.rstrip("\n")
        if not line: continue
        uname, uroot, udeps = line.split("\t")
        h = hashlib.sha256()
        h.update(f"cargo-unit-cache-v1\ncompiler:{rhash}\nlibrary:{lhash}\nmode:{cmode}:{bmode}:{clist}\ntarget:{tflags}\nunit:{uname}:{uroot}\n---options---\n".encode())
        for g in global_opts:
            h.update(f"{g}\n".encode())
        for flag, val in unit_opts.get(uname, ()):
            h.update(f"{flag}\n{val}\n".encode())
        h.update(b"---deps---\n")
        if udeps != "-":
            for dep in udeps.split(","):
                h.update(f"dep:{dep}:{keys.get(dep, '')}\n".encode())
        h.update(b"---files---\n")
        udir = os.path.join(root_dir, "units", uname)
        if os.path.isdir(udir):
            files = []
            for dp, dn, fn in os.walk(udir):
                dn.sort()
                for fname in fn:
                    full = os.path.join(dp, fname)
                    rel = os.path.relpath(full, udir).replace(os.sep, "/")
                    files.append((rel, full))
            files.sort()
            for rel, full in files:
                fh = hashlib.sha256()
                with open(full, "rb") as fp:
                    while True:
                        chunk = fp.read(65536)
                        if not chunk: break
                        fh.update(chunk)
                h.update(f"{fh.hexdigest()}  ./{rel}\n".encode())
        key = h.hexdigest()[:32]
        keys[uname] = key
        print(f"{i}\t{key}")
PY
  )
fi
max_jobs=${DANGER_JOBS:-}
if [ -z "$max_jobs" ]; then
  max_jobs=$(nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 4)
fi
declare -A mir_wave_of
mir_max_wave=0
for i in "${!names[@]}"; do
  name=${names[$i]}
  w=0
  if [ "${below[$i]}" != - ]; then
    IFS=, read -r -a deps <<< "${below[$i]}"
    for dep in "${deps[@]}"; do
      dw=${mir_wave_of[$dep]:-0}
      [ $((dw + 1)) -gt "$w" ] && w=$((dw + 1))
    done
  fi
  mir_wave_of[$name]=$w
  [ "$w" -gt "$mir_max_wave" ] && mir_max_wave=$w
done
for ((wave = 0; wave <= mir_max_wave; wave++)); do
  wave_misses=()
  for i in "${!names[@]}"; do
    name=${names[$i]}
    [ "${mir_wave_of[$name]}" -eq "$wave" ] || continue
    root=${roots[$i]#"$dir"/}
    cache_dir=
    if [ -n "$cargo_cache" ]; then
      key=${unit_keys[$i]:-}
      if [ -z "$key" ]; then
        key=$(unit_cache_key "$i" "$name" "$root" "${below[$i]}")
        unit_keys[$i]=$key
      fi
      cache_dir="$unit_cache_root/${name}-${key}"
      if cache_hit_unit "$cache_dir" "$name"; then
        restore_cached_file "$cache_dir/$name.rti" "$out/$name.rti"
        restore_cached_file "$cache_dir/$name.rtc" "$out/$name.rtc"
        if [ -n "$check" ]; then
          restore_cached_file "$cache_dir/$name.bodies" "$out/$name.bodies"
          restore_cached_file "$cache_dir/$name.rtg" "$out/$name.rtg"
        else
          restore_cached_file "$cache_dir/$name.rtm" "$out/$name.rtm"
          for extra in "$cache_dir/$name.rtm."*; do
            [ -f "$extra" ] || continue
            restore_cached_file "$extra" "$out/$(basename -- "$extra")"
          done
        fi
        if [ "${DANGER_CARGO_CACHE:-}" = verbose ]; then
          echo "danger: cached crate $name" >&2
        fi
        continue
      fi
    fi
    wave_misses+=("$i")
  done
  if [ "${#wave_misses[@]}" -eq 1 ] || [ "$max_jobs" -le 1 ]; then
    for i in ${wave_misses[@]+"${wave_misses[@]}"}; do
      name=${names[$i]} root=${roots[$i]#"$dir"/}
      cache_dir=
      [ -n "$cargo_cache" ] && cache_dir="$unit_cache_root/${name}-${unit_keys[$i]}"
      interfaces=("${library_interfaces[@]}")
      if [ "${below[$i]}" != - ]; then
        IFS=, read -r -a deps <<< "${below[$i]}"
        for dep in "${deps[@]}"; do interfaces+=(--interface "$out/$dep.rti" --codegen-interface "$out/$dep.rtc"); done
      fi
      common=(--crate-name "$name" --library-crates "$crate_list" ${options[@]+"${options[@]}"} "${interfaces[@]}")
      compile_unit interface "${common[@]}" --output "$out/$name.rti" --codegen-output "$out/$name.rtc" "$root"
      if [ -n "$check" ]; then
        compile_unit bodies "${common[@]}" --output "$out/$name.bodies" --export-output "$out/$name.rtg" "$root"
      else
        compile_unit mir "${common[@]}" --output "$out/$name.rtm" "$root"
      fi
      if [ -n "$cache_dir" ]; then
        save_cached_unit "$cache_dir" "$name" 2>/dev/null || :
      fi
    done
  elif [ "${#wave_misses[@]}" -gt 1 ]; then
    pids=() active=0 fail=0
    for i in "${wave_misses[@]}"; do
      (
        name=${names[$i]} root=${roots[$i]#"$dir"/}
        cache_dir=
        [ -n "$cargo_cache" ] && cache_dir="$unit_cache_root/${name}-${unit_keys[$i]}"
        interfaces=("${library_interfaces[@]}")
        if [ "${below[$i]}" != - ]; then
          IFS=, read -r -a deps <<< "${below[$i]}"
          for dep in "${deps[@]}"; do interfaces+=(--interface "$out/$dep.rti" --codegen-interface "$out/$dep.rtc"); done
        fi
        common=(--crate-name "$name" --library-crates "$crate_list" ${options[@]+"${options[@]}"} "${interfaces[@]}")
        compile_unit interface "${common[@]}" --output "$out/$name.rti" --codegen-output "$out/$name.rtc" "$root"
        if [ -n "$check" ]; then
          compile_unit bodies "${common[@]}" --output "$out/$name.bodies" --export-output "$out/$name.rtg" "$root"
        else
          compile_unit mir "${common[@]}" --output "$out/$name.rtm" "$root"
        fi
        if [ -n "$cache_dir" ]; then
          save_cached_unit "$cache_dir" "$name" 2>/dev/null || :
        fi
      ) &
      pids+=($!)
      active=$((active + 1))
      if [ "$active" -ge "$max_jobs" ]; then
        if ! wait "${pids[0]}"; then fail=1; fi
        pids=("${pids[@]:1}")
        active=$((active - 1))
      fi
    done
    for pid in ${pids[@]+"${pids[@]}"}; do
      if ! wait "$pid"; then fail=1; fi
    done
    [ "$fail" -eq 0 ] || exit 1
  fi
done
if [ -z "$check" ]; then
  for name in "${names[@]}"; do
    mirs+=("$out/$name.rtm")
  done
fi
if [ -n "$check" ]; then
  echo compiled > "$output"
  exit 0
fi
if [ -s "$dir/native-links.txt" ]; then
  case $target in
    x86_64) triple=x86_64-unknown-linux-gnu ;;
    aarch64) triple=aarch64-unknown-linux-gnu ;;
    *) echo "no target $target" >&2; exit 2 ;;
  esac
  native_args=()
  while IFS= read -r word; do
    [ -z "$word" ] || native_args+=("${word//@DIR@/$dir}")
  done < "$dir/native-links.txt"
  rm -f "$out/$program.hosted.rsp"
  lto_args=()
  if [ "${DANGER_NO_LTO:-0}" = 1 ]; then
    lto_args=(--no-lto)
  fi
  MIR_LLVM=$mir_llvm/target/release/mir-llvm CLANG=$clang CPU=${target_cpu:-${CPU:-}} "$mir_llvm/compile.sh" --hosted ${unwind_options[@]+"${unwind_options[@]}"} ${lto_args[@]+"${lto_args[@]}"} --crate "$program" --target "$target" \
    --response-file "$out/$program.hosted.rsp" --output "$out/$program.hosted.o" "${library_mir[@]}" "${mirs[@]}"
  if [ "$(uname -s)" = Darwin ] && [ "$target" = aarch64 ]; then
    mac_cpu=${target_cpu:-${CPU:-apple-m1}}
    case "$mac_cpu" in
      ""|armv*|arm64*|native) mac_cpu=apple-m1 ;;
    esac
    mac_link_lto=()
    if [ "${DANGER_NO_LTO:-0}" != 1 ]; then
      mac_link_lto=(-flto=thin)
    fi
    if [ -s "$out/$program.hosted.rsp" ]; then
      "$clang" -O3 -mcpu="$mac_cpu" ${mac_link_lto[@]+"${mac_link_lto[@]}"} @"$out/$program.hosted.rsp" ${native_args[@]+"${native_args[@]}"} -lpthread -lm -o "$output"
    else
      "$clang" -O3 -mcpu="$mac_cpu" ${mac_link_lto[@]+"${mac_link_lto[@]}"} "$out/$program.hosted.o" ${native_args[@]+"${native_args[@]}"} -lpthread -lm -o "$output"
    fi
  elif [ -s "$out/$program.hosted.rsp" ]; then
    link_lto_args=()
    if [ "${DANGER_NO_LTO:-0}" != 1 ]; then
      thinlto_cache=${DANGER_THINLTO_CACHE:-$HOME/.cache/danger/thinlto-cache}
      mkdir -p "$thinlto_cache"
      thinlto_jobs=${DANGER_THINLTO_JOBS:-4}
      link_lto_args=(-Wl,--thinlto-jobs="$thinlto_jobs" -Wl,--thinlto-cache-dir="$thinlto_cache" -Wl,--thinlto-cache-policy=cache_size_bytes=8g:prune_after=168h)
    fi
    "$clang" --target="$triple" -fuse-ld=lld ${link_lto_args[@]+"${link_lto_args[@]}"} -O3 @"$out/$program.hosted.rsp" -Wl,--start-group ${native_args[@]+"${native_args[@]}"} -Wl,--end-group -lpthread -ldl -lm -o "$output"
  else
    "$clang" --target="$triple" -fuse-ld=lld -O3 "$out/$program.hosted.o" -Wl,--start-group ${native_args[@]+"${native_args[@]}"} -Wl,--end-group -lpthread -ldl -lm -o "$output"
  fi
  exit 0
fi
# Cargo needs only the executable from this unproved, disposable build.
# Keep the last link per program, mode and target. The compiler validates
# the actual link inputs, including the freshly emitted IR, before reuse.
entry=
if [[ ${DANGER_LLVM_CACHE:-on} != off && $program =~ ^[A-Za-z0-9_]+$ ]]; then
  entry=${DANGER_BUILD_DIR:-$HOME/.cache/danger/build}/llvm/$program-$build_mode-$target
fi
MIR_LLVM_CACHE_FILE=$entry MIR_LLVM=$mir_llvm/target/release/mir-llvm CLANG=$clang CPU=${target_cpu:-${CPU:-}} "$mir_llvm/compile.sh" ${unwind_options[@]+"${unwind_options[@]}"} --crate "$program" --target "$target" \
  --output "$output" "${library_mir[@]}" "${mirs[@]}"
