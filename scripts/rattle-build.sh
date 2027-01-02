#!/usr/bin/env bash
set -euo pipefail

usage="usage: rattle-build.sh --backend rattle|rattle-o3|llvm [--lib | --staticlib] [--crate-name NAME] [--edition YEAR] [--target x86_64|aarch64|riscv64] [--release] [--target-cpu NAME] [--machine acquire-release|weak] [--no-alias-attributes] [--proof-facts FILE]... [--panic-unwind] [--feature NAME]... SOURCE.rs|SOURCE.rt OUTPUT

Builds a standalone program on the Rattle build host. With --lib, checks the library's interfaces
and MIR without a main function or linker, then writes compiled to OUTPUT. With --staticlib, for the llvm
back end, writes OUTPUT as one relocatable object of the crate's exports for foreign code to link:
the hosted runtime without its main, and a .danger.mir section with the SHA-256 of the crate's MIR,
which compile.sh checks again before it compiles it, and the digest of each of its functions. With --release,
the program and its standard library are built without debug assertions, so integer overflow wraps
as in Rust's release builds; otherwise it panics. --target-cpu sets the processor that LLVM builds
may assume. --no-alias-attributes leaves noalias and readonly off an LLVM build's parameters, to
measure what they are worth. --panic-unwind builds the program with #![panic(unwind)] added,
and it and its library with --panic unwind, on rattle, rattle-o3, or llvm.
  DANGER_FORK_ROOT
                  where the defaults below are (default ~/danger-fork)
  RATTLE          the compiler (default DANGER_FORK_ROOT/rattle/rattle/build/rattle)
  RATTLE_SOURCES  the fork's rattle/ directory (default DANGER_FORK_ROOT/rattle/rattle, a worktree
                  of the fork)
  RATTLE_LIBRARY  the standard library that Bazel built, if any (default \$RATTLE_SOURCES/bazel-bin/library)
  MIR_LLVM        a copy of the fork's tools/mir-llvm, built with cargo (default DANGER_FORK_ROOT/mir-llvm)
  MIR_CACHE       where the library is kept between builds, its MIR and, for --release, the whole
                  library built without debug assertions (default DANGER_FORK_ROOT/mir)
  CLANG           the clang that compiles an llvm build (default clang-19)
install.sh's toolchain sets each of these when \`danger build\` runs it on this machine."

backend='' check='' staticlib='' edition=2021 crate_name='' target=x86_64 release='' target_cpu='' unwinds='' auto_proof_facts=''
features=() emit_options=() positional=()
while [ $# -gt 0 ]; do
  case $1 in
    --backend) backend=$2; shift 2 ;;
    --lib) check=1; shift ;;
    --staticlib) staticlib=1; shift ;;
    --crate-name) crate_name=$2; shift 2 ;;
    --edition)
      case ${2:-} in
        2015|2018|2021|2024) edition=$2; shift 2 ;;
        *) echo "--edition takes 2015, 2018, 2021 or 2024" >&2; exit 2 ;;
      esac ;;
    --target) target=$2; shift 2 ;;
    --feature) features+=("$2"); shift 2 ;;
    --release) release=1; shift ;;
    --target-cpu) target_cpu=$2; shift 2 ;;
    --machine)
      case ${2:-} in
        acquire-release|weak) emit_options+=("$1" "$2"); shift 2 ;;
        *) echo "--machine takes acquire-release or weak" >&2; exit 2 ;;
      esac ;;
    --no-alias-attributes) emit_options+=("$1"); shift ;;
    --proof-facts) emit_options+=("$1" "$2"); shift 2 ;;
    --auto-proof-facts) auto_proof_facts=$2; shift 2 ;;
    --panic-unwind) unwinds=1; shift ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) positional+=("$1"); shift ;;
  esac
done
[ ${#positional[@]} -eq 2 ] && [ -n "$backend" ] || { echo "$usage" >&2; exit 2; }
source_file=${positional[0]} output=${positional[1]}
[[ -z $staticlib || ( $backend == llvm && -z $check ) ]] || { echo "--staticlib is for the llvm back end, without --lib" >&2; exit 2; }
if [[ -n $check ]]; then
  [[ -z $target_cpu ]] || { echo "--lib does not generate machine code. Omit --target-cpu." >&2; exit 2; }
  [[ ${#emit_options[@]} -eq 0 ]] || { echo "emission options require a program. Omit --lib." >&2; exit 2; }
  case $backend:$target in
    rattle:x86_64|rattle-o3:x86_64|rattle:aarch64|rattle-o3:aarch64|llvm:x86_64|llvm:aarch64|llvm:riscv64) ;;
    *) echo "$usage" >&2; exit 2 ;;
  esac
fi
name=${crate_name:-$(basename "$source_file")}
name=${name%.*}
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
clang=${CLANG:-}
if [ -z "$clang" ]; then
  clang=clang-19
  for cand in clang-19 clang-20 clang-18 /opt/homebrew/opt/llvm/bin/clang /usr/local/opt/llvm/bin/clang clang; do
    if command -v "$cand" > /dev/null 2>&1 || [ -x "$cand" ]; then
      clang=$cand
      break
    fi
  done
fi
[ -x "$rattle" ] || { echo "no Rattle compiler at $rattle. Set RATTLE on the build host." >&2; exit 1; }
if [[ $backend == llvm && -z $check ]]; then
  darwin_native_link=false
  if [[ $(uname -s) == Darwin && $target == aarch64 && -z $staticlib && -z ${DANGER_LINUX_ELF:-} ]]; then
    darwin_native_link=true
  fi
  lld=${LLD:-}
  for cand in ld.lld ld.lld-19 ld.lld-20 ld.lld-18; do
    if [ -z "$lld" ] && command -v "$cand" > /dev/null 2>&1; then lld=$cand; fi
  done
  if [ -z "$lld" ] && command -v rustc > /dev/null 2>&1; then
    sysroot=$(rustc --print sysroot 2>/dev/null || true)
    for cand in "$sysroot"/lib/rustlib/*/bin/gcc-ld/ld.lld; do
      if [ -z "$lld" ] && [ -x "$cand" ]; then lld=$cand; fi
    done
  fi
  if ! command -v "$clang" > /dev/null 2>&1 && [ ! -x "$clang" ]; then
    echo "the llvm back end needs clang-19 (or Homebrew llvm clang on macOS). Or set CLANG." >&2
    exit 1
  fi
  if [ "$darwin_native_link" = false ] && [ -z "$lld" ]; then
    echo "the llvm back end needs clang-19 and ld.lld on PATH. On Debian or Ubuntu run: sudo apt install clang-19 lld-19 llvm-19 (an older release gets them from https://apt.llvm.org). Or set CLANG and LLD." >&2
    exit 1
  fi
  [ -x "$mir_llvm/target/release/mir-llvm" ] || { echo "no mir-llvm at $mir_llvm/target/release/mir-llvm. Run scripts/build-toolchain.sh or set MIR_LLVM to the built tools/mir-llvm directory on the build host." >&2; exit 1; }
fi
panic_options=()
unwind_tmp_dir=
work=
cleanup() {
  if [[ -n ${work:-} && -d $work ]]; then find "$work" -depth -delete; fi
  if [[ -n ${unwind_tmp_dir:-} && -d $unwind_tmp_dir ]]; then find "$unwind_tmp_dir" -depth -delete; fi
}
trap cleanup EXIT
if [ -n "$unwinds" ]; then
  panic_options=(--panic unwind)
  if [[ -z $check ]]; then emit_options+=(--unwind); fi
  ext=rs
  case "$source_file" in
    *.rt) ext=rt ;;
    *.rs) ext=rs ;;
  esac
  unwind_tmp_dir=$(mktemp -d "${TMPDIR:-/tmp}/danger-unwind.XXXXXX")
  unwind_src_abs=$(realpath "$source_file" 2>/dev/null || printf '%s' "$source_file")
  unwind_src_dir=$(dirname -- "$unwind_src_abs")
  unwind_src_base=$(basename -- "$unwind_src_abs")
  unwind_source="$unwind_tmp_dir/$unwind_src_base"
  if command -v python3 >/dev/null 2>&1; then
    if python3 -I - "$source_file" "$unwind_source" <<'PY'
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

src, dst = sys.argv[1], sys.argv[2]
raw = open(src, "rb").read()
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
if found:
    sys.exit(0)
if shebang_end:
    sep = "" if text[shebang_end - 1] == "\n" else "\n"
    out = bom + (text[:shebang_end] + sep + "#![panic(unwind)] " + text[shebang_end:]).encode("utf-8", errors="surrogateescape")
else:
    out = bom + ("#![panic(unwind)] " + text).encode("utf-8", errors="surrogateescape")
open(dst, "wb").write(out)
sys.exit(10)
PY
    then
      :
    else
      rc=$?
      [ "$rc" -eq 10 ] || exit "$rc"
      if [ -d "$unwind_src_dir" ]; then
        for sibling in "$unwind_src_dir"/* "$unwind_src_dir"/.[!.]* "$unwind_src_dir"/..?*; do
          [ -e "$sibling" ] || [ -L "$sibling" ] || continue
          sbase=$(basename -- "$sibling")
          [ "$sbase" = "$unwind_src_base" ] && continue
          ln -s -- "$sibling" "$unwind_tmp_dir/$sbase" 2>/dev/null || true
        done
      fi
      source_file=$unwind_source
    fi
  else
    has_attr=0
    awk '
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
    ' "$source_file" && has_attr=1 || has_attr=0
    if [ "$has_attr" -eq 0 ]; then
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
      ' "$source_file" > "$unwind_source"
      if [ -d "$unwind_src_dir" ]; then
        for sibling in "$unwind_src_dir"/* "$unwind_src_dir"/.[!.]* "$unwind_src_dir"/..?*; do
          [ -e "$sibling" ] || [ -L "$sibling" ] || continue
          sbase=$(basename -- "$sibling")
          [ "$sbase" = "$unwind_src_base" ] && continue
          ln -s -- "$sibling" "$unwind_tmp_dir/$sbase" 2>/dev/null || true
        done
      fi
      source_file=$unwind_source
    fi
  fi
fi
helper=$(dirname -- "${BASH_SOURCE[0]}")/rattle-library.sh
if [[ -f $helper ]]; then
  # shellcheck source=scripts/rattle-library.sh
  source "$helper"
else
  # The standalone benchmark harnesses send only this file to a host
  # with a built mir-llvm. Their existing invocation remains self-contained.
  if command -v sha256sum >/dev/null 2>&1; then
    hash256_cmd=(sha256sum)
  elif command -v shasum >/dev/null 2>&1; then
    hash256_cmd=(shasum -a 256)
  else
    echo "Need sha256sum or shasum on PATH." >&2
    exit 1
  fi
  rattle_help=$("$rattle" --help 2>&1 || true)
  target_flags=()
  if [[ $target == aarch64 && $rattle_help == *"--target TARGET"* ]]; then
    target_flags=(--target aarch64-linux)
    if [[ $backend != llvm && $(uname -s) == Darwin ]]; then target_flags=(--target arm64-macos); fi
  elif [[ $target == aarch64 && $backend != llvm ]]; then
    echo "This Rattle compiler lacks --target. Install a newer compiler for ARM64." >&2
    exit 2
  fi
  crates=(core os access heap global alloc std)
  crate_list=$(IFS=,; echo "${crates[*]}")
  toolchain_inputs=("$rattle")
  [ ! -e "$bazel_library/std/std.rti" ] || toolchain_inputs+=("$bazel_library/std/std.rti")
  toolchain=$(cat "${toolchain_inputs[@]}" | "${hash256_cmd[@]}" | cut -c1-16)
  library=${MIR_CACHE:-$fork_root/mir}/$toolchain/$build_mode
  [ -z "$unwinds" ] || library=$library-unwind
  "$mir_llvm/library.sh" --rattle "$rattle" --sources "$sources" --library "$bazel_library" --mode "$build_mode" \
    ${panic_options[@]+"${panic_options[@]}"} --output "$library"
  lib_flags=() named=()
  for crate in "${crates[@]}"; do named+=("$crate=$library/$crate/$crate.rti"); done
fi

options=(${target_flags[@]+"${target_flags[@]}"})
case "$source_file" in
  *.rs) options+=(--edition "$name/$edition") ;;
esac
for feature in ${features[@]+"${features[@]}"}; do options+=(--feature "$name/$feature"); done
if [ -n "$release" ]; then options+=(--no-debug-assertions "$name"); fi

if [[ -n $check ]]; then
  work=$(mktemp -d "$output.check.XXXXXX")
  flags=(--crate-name "$name" --library-crates "$crate_list" ${panic_options[@]+"${panic_options[@]}"} ${options[@]+"${options[@]}"})
  for crate in core std; do
    flags+=(--interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc")
  done
  "$rattle" interface "${flags[@]}" --output "$work/$name.rti" --codegen-output "$work/$name.rtc" "$source_file"
  "$rattle" mir "${flags[@]}" --output "$work/$name.rtm" "$source_file"
  printf 'compiled\n' > "$output"
  exit 0
fi

case $backend in
  rattle|rattle-o3)
    optimize=()
    [ "$backend" = rattle-o3 ] && optimize=(-O3)
    "$rattle" build --unproved ${optimize[@]+"${optimize[@]}"} ${panic_options[@]+"${panic_options[@]}"} ${lib_flags[@]+"${lib_flags[@]}"} ${options[@]+"${options[@]}"} --crate-name "$name" --output "$output" \
      --library-crates "$crate_list" ${named[@]+"${named[@]}"} "$name=$source_file,core,std" 2> >(grep -v '^note: this build checks no proof' >&2 || true)
    ;;
  llvm)
    interfaces=() library_mir=()
    for crate in "${crates[@]}"; do
      interfaces+=(--interface "$library/$crate/$crate.rti" --codegen-interface "$library/$crate/$crate.rtc")
      library_mir+=("$library/$crate/$crate.rtm")
    done
    "$rattle" mir ${panic_options[@]+"${panic_options[@]}"} --crate-name "$name" --output "$output.rtm" --library-crates "$crate_list" ${options[@]+"${options[@]}"} \
      "${interfaces[@]}" "$source_file"
    if [[ -n $auto_proof_facts && -f $auto_proof_facts ]]; then
      "$mir_llvm/target/release/mir-llvm" digests ${unwinds:+--erase-unwind} "$output.rtm" > "$output.digests"
      awk -v crate="$name" '
        NR == FNR {
          split($0, f, "\t")
          if (length(f) == 2 && index(f[2], crate "::") == 1) {
            short_name = substr(f[2], length(crate) + 3)
            if (index(short_name, "::") == 0) {
              digest[short_name] = f[1]
              full[short_name] = f[2]
            }
          }
          next
        }
        /^[[:space:]]*#/ || /^[[:space:]]*$/ || $0 == "format 1" || $0 == "format 2" { next }
        {
          kind = $1
          target = $2
          if (kind == "bind") next
          if (target in digest) {
            if (!(target in bound)) {
              bound[target] = 1
              binds[++nb] = "bind " full[target] " mir_sha256 " digest[target]
            }
            rest = ""
            for (i = 3; i <= NF; i++) rest = rest " " $i
            facts[++nf] = kind " " full[target] rest
          }
        }
        END {
          if (nb > 0) {
            print "format 2"
            for (i = 1; i <= nb; i++) print binds[i]
            for (i = 1; i <= nf; i++) print facts[i]
          }
        }
      ' "$output.digests" "$auto_proof_facts" > "$output.auto.pfacts"
      if [ -s "$output.auto.pfacts" ]; then
        emit_options+=(--proof-facts "$output.auto.pfacts")
      fi
    fi
    if [[ -n $staticlib ]]; then
      sha256=$("${hash256_cmd[@]}" < "$output.rtm" | cut -c1-64)
      { echo "rtm-sha256 $sha256"; "$mir_llvm/target/release/mir-llvm" digests ${unwinds:+--erase-unwind} "$output.rtm"; } > "$output.note"
      DANGER_MIR_NOTE=$output.note MIR_LLVM=$mir_llvm/target/release/mir-llvm CLANG=$clang LLD=$lld CPU=${target_cpu:-${CPU:-}} "$mir_llvm/compile.sh" --lib --hosted \
        --mir-sha256 "$sha256" --crate "$name" --target "$target" ${emit_options[@]+"${emit_options[@]}"} --output "$output" "${library_mir[@]}" "$output.rtm"
      exit 0
    fi
    MIR_LLVM=$mir_llvm/target/release/mir-llvm CLANG=$clang LLD=$lld CPU=${target_cpu:-${CPU:-}} "$mir_llvm/compile.sh" --crate "$name" --target "$target" ${emit_options[@]+"${emit_options[@]}"} \
      --output "$output" "${library_mir[@]}" "$output.rtm"
    ;;
  *) echo "$usage" >&2; exit 2 ;;
esac
