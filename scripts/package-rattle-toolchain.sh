#!/usr/bin/env bash
set -euo pipefail

usage="usage: scripts/package-rattle-toolchain.sh --version VERSION --rattle BIN --rattle-sources DIR [OPTIONS]

Packages a self-contained prebuilt Rattle + mir-llvm toolchain archive:
  danger-rattle-VERSION-TARGET.tar.gz
  danger-rattle-VERSION-TARGET.tar.gz.sha256

Archive layout:
  bin/rattle                                    the prebuilt Rattle compiler
  rattle/library/<crate>/src/                   standard library .rt sources only
  rattle/NOTICE                                 Rattle upstream notice
  mir-llvm/target/release/mir-llvm              MIR-to-LLVM IR compiler (if --mir-llvm)
  mir-llvm/compile.sh, mir-llvm/library.sh      LLVM backend driver scripts
  mir-llvm/runtime/                             runtime sources and third-party notices
  share/doc/danger-rattle/                      Apache 2.0 LICENSE, NOTICE, CHANGES.md & notices
  manifest.txt                                  version, target, git_rev, binary sha256s

Required options:
  --version VERSION         Release version (e.g. 0.1.0)
  --rattle FILE             Path to the built rattle binary
  --rattle-sources DIR      Path to rattle/ (containing library/core/src/lib.rt)
                            or directly to rattle/library/

Optional:
  --mir-llvm DIR            Path to built tools/mir-llvm/ directory
  --notices DIR             Directory holding fork LICENSE, NOTICE, CHANGES.md
                            (defaults to parent of --rattle-sources and repo rattle/)
  --target TARGET           Target triple (default: detected from --rattle binary)
                            e.g. x86_64-unknown-linux-gnu, aarch64-unknown-linux-gnu,
                            aarch64-apple-darwin, x86_64-apple-darwin
  --output DIR              Output directory (default: current directory)
  --git-rev REV             Git revision recorded in manifest.txt
  --no-strip                Do not strip debug symbols from mir-llvm
  --no-stdlib-built         Do not prebuild stdlib-built/debug into the archive
  -h, --help                Show this message"

fail() { echo "package-rattle-toolchain.sh: $*" >&2; exit 1; }

version=
rattle=
rattle_sources=
mir_llvm=
notices_dir=
target=
output=.
git_rev=
strip_mir_llvm=1
bundle_stdlib_built=1

while [ $# -gt 0 ]; do
  case $1 in
    --version) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; version=$2; shift 2 ;;
    --rattle) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; rattle=$2; shift 2 ;;
    --rattle-sources) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; rattle_sources=$2; shift 2 ;;
    --mir-llvm) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; mir_llvm=$2; shift 2 ;;
    --notices) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; notices_dir=$2; shift 2 ;;
    --target) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; target=$2; shift 2 ;;
    --output) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; output=$2; shift 2 ;;
    --git-rev) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; git_rev=$2; shift 2 ;;
    --no-strip) strip_mir_llvm=; shift ;;
    --no-stdlib-built) bundle_stdlib_built=; shift ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) echo "error: unknown option \`$1\`" >&2; echo "$usage" >&2; exit 2 ;;
  esac
done

[ -n "$version" ] || fail "missing required --version"
[[ $version =~ ^[0-9A-Za-z._-]+$ ]] || fail "invalid --version \`$version\`"
[ -n "$rattle" ] || fail "missing required --rattle"
[ -n "$rattle_sources" ] || fail "missing required --rattle-sources"

[ -f "$rattle" ] && [ -x "$rattle" ] || fail "rattle binary is not executable: $rattle"

# Accept either .../rattle (containing library/core/src/lib.rt) or .../rattle/library.
if [ -f "$rattle_sources/library/core/src/lib.rt" ]; then
  rattle_root=$(cd "$rattle_sources" && pwd)
  library_root="$rattle_root/library"
elif [ -f "$rattle_sources/core/src/lib.rt" ]; then
  library_root=$(cd "$rattle_sources" && pwd)
  rattle_root=$(dirname "$library_root")
else
  fail "--rattle-sources must contain library/core/src/lib.rt or core/src/lib.rt: $rattle_sources"
fi

if [ -n "$mir_llvm" ]; then
  mir_llvm=$(cd "$mir_llvm" && pwd)
  [ -x "$mir_llvm/target/release/mir-llvm" ] || fail "missing executable $mir_llvm/target/release/mir-llvm"
  [ -x "$mir_llvm/compile.sh" ] || fail "missing executable $mir_llvm/compile.sh"
  [ -x "$mir_llvm/library.sh" ] || fail "missing executable $mir_llvm/library.sh"
  [ -d "$mir_llvm/runtime" ] || fail "missing directory $mir_llvm/runtime"
fi

hash256() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | awk '{print $1}'
  else
    fail "needs sha256sum or shasum on PATH"
  fi
}

detect_target() {
  local bin=$1 info
  if command -v file >/dev/null 2>&1; then
    info=$(file -Lb "$bin" 2>/dev/null || true)
    case $info in
      *ELF*x86-64*|*ELF*x86_64*) echo "x86_64-unknown-linux-gnu"; return 0 ;;
      *ELF*aarch64*|*ELF*ARM\ aarch64*) echo "aarch64-unknown-linux-gnu"; return 0 ;;
      *Mach-O*arm64*) echo "aarch64-apple-darwin"; return 0 ;;
      *Mach-O*x86_64*) echo "x86_64-apple-darwin"; return 0 ;;
    esac
  fi
  local os arch
  os=$(uname -s)
  arch=$(uname -m)
  case "$os:$arch" in
    Linux:x86_64) echo "x86_64-unknown-linux-gnu" ;;
    Linux:aarch64|Linux:arm64) echo "aarch64-unknown-linux-gnu" ;;
    Darwin:arm64|Darwin:aarch64) echo "aarch64-apple-darwin" ;;
    Darwin:x86_64) echo "x86_64-apple-darwin" ;;
    *) fail "cannot detect target for $os/$arch; pass --target" ;;
  esac
}

if [ -z "$target" ]; then
  target=$(detect_target "$rattle")
fi
case $target in
  x86_64-unknown-linux-gnu|aarch64-unknown-linux-gnu|aarch64-apple-darwin|x86_64-apple-darwin) ;;
  *) fail "unsupported --target \`$target\` (expected x86_64-unknown-linux-gnu, aarch64-unknown-linux-gnu, aarch64-apple-darwin, or x86_64-apple-darwin)" ;;
esac

script_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo_root=$(cd "$script_dir/.." 2>/dev/null && pwd || true)

if [ -z "$git_rev" ]; then
  for cand in "$rattle_root" "$(dirname "$rattle_root")" "$repo_root"; do
    if [ -n "$cand" ] && git -C "$cand" rev-parse --short=12 HEAD >/dev/null 2>&1; then
      git_rev=$(git -C "$cand" rev-parse HEAD)
      break
    fi
  done
  git_rev=${git_rev:-unknown}
fi

source_date_epoch=${SOURCE_DATE_EPOCH:-}
if [ -z "$source_date_epoch" ]; then
  for cand in "$rattle_root" "$(dirname "$rattle_root")" "$repo_root"; do
    if [ -n "$cand" ] && git -C "$cand" log -1 --format=%ct >/dev/null 2>&1; then
      source_date_epoch=$(git -C "$cand" log -1 --format=%ct)
      break
    fi
  done
  source_date_epoch=${source_date_epoch:-0}
fi

mkdir -p "$output"
output=$(cd "$output" && pwd)

work=$(mktemp -d "${TMPDIR:-/tmp}/danger-rattle-pkg.XXXXXX")
cleanup() {
  chmod -R u+w "$work" 2>/dev/null || true
  rm -rf "$work"
}
trap cleanup EXIT

stage="$work/stage"
mkdir -p "$stage/bin" "$stage/rattle/library" "$stage/share/doc/danger-rattle"

# 1. Prebuilt rattle binary (never strip rattle: its static-pie ELF cannot be stripped safely).
cp -L "$rattle" "$stage/bin/rattle"
chmod 0755 "$stage/bin/rattle"
rattle_sha256=$(hash256 "$stage/bin/rattle")
# On macOS, rattle links @loader_path/libantt_facade.dylib beside the executable.
rattle_dir=$(cd "$(dirname "$rattle")" && pwd)
if [ -f "$rattle_dir/libantt_facade.dylib" ]; then
  cp -L "$rattle_dir/libantt_facade.dylib" "$stage/bin/libantt_facade.dylib"
  chmod 0755 "$stage/bin/libantt_facade.dylib"
fi
# On Linux, rattle links libantt_facade.so beside the executable (DT_RUNPATH $ORIGIN).
if [ -f "$rattle_dir/libantt_facade.so" ]; then
  cp -L "$rattle_dir/libantt_facade.so" "$stage/bin/libantt_facade.so"
  chmod 0755 "$stage/bin/libantt_facade.so"
fi

# 2. Standard library sources only (dereference symlinks into library/third_party/ so the
#    archive is completely self-contained with no dangling symlinks).
required_crates=(core os access heap global alloc std)
optional_crates=(arena bump)
for crate in "${required_crates[@]}"; do
  [ -f "$library_root/$crate/src/lib.rt" ] || fail "missing stdlib crate source: $library_root/$crate/src/lib.rt"
  mkdir -p "$stage/rattle/library/$crate"
  cp -RL "$library_root/$crate/src" "$stage/rattle/library/$crate/src"
done
for crate in "${optional_crates[@]}"; do
  if [ -f "$library_root/$crate/src/lib.rt" ]; then
    mkdir -p "$stage/rattle/library/$crate"
    cp -RL "$library_root/$crate/src" "$stage/rattle/library/$crate/src"
  fi
done

# A newer library can be packaged beside an older prebuilt compiler. That
# combination used to compile gzip programs which trapped on the first
# prefetch or failed to clone a file. Exercise the staged pair before shipping.
if [[ $target == aarch64-apple-darwin && $(uname -s) == Darwin && $(uname -m) == arm64 ]]; then
  cat > "$work/apple_smoke.rs" <<'RS'
fn main() {
    let bytes = [1u8; 64];
    let mut calls = 0;
    unsafe {
        core::arch::asm!("prfm pldl1keep, [{src}]",
            src = in(reg) { calls += 1; bytes.as_ptr() },
            options(nostack, preserves_flags, readonly));
    }
    assert_eq!(calls, 1);
    let file = std::fs::File::open("/dev/null").unwrap();
    drop(file.try_clone().unwrap());
    println!("ok");
}
RS
  RATTLE="$stage/bin/rattle" RATTLE_SOURCES="$stage/rattle" RATTLE_LIBRARY= \
    bash "$script_dir/rattle-build.sh" --release --backend rattle-o3 --target aarch64 \
    "$work/apple_smoke.rs" "$work/apple_smoke" || fail "cannot compile the Apple silicon smoke test"
  chmod +x "$work/apple_smoke"
  result=$(ulimit -c 0; "$work/apple_smoke") || fail "Apple silicon prefetch or file cloning failed. Rebuild the compiler before packaging."
  [[ $result == ok ]] || fail "the Apple silicon smoke test produced unexpected output"
fi

# Preserve third-party library license/notice files under share/doc/danger-rattle/library/third_party/.
if [ -d "$library_root/third_party" ]; then
  (
    cd "$library_root/third_party"
    find . -type f \( -iname 'LICENSE*' -o -iname 'NOTICE*' -o -iname 'COPYING*' -o -iname 'COPYRIGHT*' -o -iname 'UNLICENSE*' \) -print0
  ) | while IFS= read -r -d '' rel; do
    rel=${rel#./}
    mkdir -p "$stage/share/doc/danger-rattle/library/third_party/$(dirname "$rel")"
    cp -L "$library_root/third_party/$rel" "$stage/share/doc/danger-rattle/library/third_party/$rel"
  done
fi

# 2b. Prebuild stdlib-built/debug when running natively on the target host so a fresh
#     `danger toolchain install` gets instant (~0.3s) first incremental builds without
#     waiting for the one-time stdlib compilation.
if [ -n "$bundle_stdlib_built" ]; then
  host_os=$(uname -s)
  host_arch=$(uname -m)
  native_stdlib_target=
  is_arm64_stdlib=
  if [[ $target == aarch64-apple-darwin && $host_os == Darwin && $host_arch == arm64 ]]; then
    native_stdlib_target="arm64-macos"
    is_arm64_stdlib=1
  elif [[ $target == x86_64-unknown-linux-gnu && $host_os == Linux && $host_arch == x86_64 ]]; then
    native_stdlib_target="x86_64-linux"
    is_arm64_stdlib=
  elif [[ $target == aarch64-unknown-linux-gnu && $host_os == Linux && ( $host_arch == aarch64 || $host_arch == arm64 ) ]]; then
    native_stdlib_target="aarch64-linux"
    is_arm64_stdlib=1
  fi
  if [ -n "$native_stdlib_target" ]; then
    sb_out="$stage/stdlib-built/debug"
    mkdir -p "$sb_out"
    stdlib_list="core,os,access,heap,global,alloc,std"
    build_sb_crate() {
      local name=$1; shift
      local root="$stage/rattle/library/$name/src/lib.rt"
      local common=(--library-crates "$stdlib_list" --crate-name "$name")
      if [ "$native_stdlib_target" != "x86_64-linux" ]; then
        common+=(--target "$native_stdlib_target")
      fi
      local dep
      for dep in "$@"; do
        common+=(--interface "$sb_out/$dep.rti" --codegen-interface "$sb_out/$dep.rtc")
      done
      "$stage/bin/rattle" interface "${common[@]}" \
        --output "$sb_out/$name.rti" --codegen-output "$sb_out/$name.rtc" "$root" \
        || fail "failed to prebuild stdlib interface $name"
      if [ -n "$is_arm64_stdlib" ]; then
        "$stage/bin/rattle" bodies "${common[@]}" \
          --output "$sb_out/$name.rtb" "$root" \
          || fail "failed to prebuild stdlib bodies $name"
      else
        "$stage/bin/rattle" bodies "${common[@]}" \
          --output "$sb_out/$name.rtb" --export-output "$sb_out/$name.rtg" "$root" \
          || fail "failed to prebuild stdlib bodies $name"
        local obj_deps=()
        for dep in "$@"; do obj_deps+=("$sb_out/$dep.rtg"); done
        "$stage/bin/rattle" object --library-crates "$stdlib_list" --crate-name "$name" \
          --output "$sb_out/$name.rts" "$sb_out/$name.rtb" "${obj_deps[@]}" \
          || fail "failed to prebuild stdlib object $name"
        ln -sf "$name.rts" "$sb_out/$name.rto"
      fi
    }
    echo "package-rattle-toolchain.sh: prebuilding stdlib-built/debug for $native_stdlib_target..." >&2
    build_sb_crate core
    build_sb_crate os core & pid_os=$!
    build_sb_crate global core & pid_global=$!
    wait "$pid_os" && wait "$pid_global"
    build_sb_crate access core os & pid_access=$!
    build_sb_crate alloc core global & pid_alloc=$!
    wait "$pid_access" && wait "$pid_alloc"
    build_sb_crate heap core access os
    build_sb_crate std core access alloc global heap os
    # Compute the exact content-based SHA-256 expected by `daemon::stdlib_content_sha256`.
    content_manifest="$work/stdlib-content-manifest.txt"
    {
      printf 'stdlib-content-v1\ntarget=%s\nrelease=false\nrattle=%s\n' \
        "$native_stdlib_target" "$rattle_sha256"
      (
        cd "$stage/rattle/library"
        for crate in core os access heap global alloc std; do
          find "$crate/src" -type f \( -name '*.rt' -o -name '*.rs' \)
        done | LC_ALL=C sort
      ) | while IFS= read -r rel; do
        printf '%s=%s\n' "$rel" "$(hash256 "$stage/rattle/library/$rel")"
      done
    } > "$content_manifest"
    hash256 "$content_manifest" > "$sb_out/.content-sha256"
    printf 'ok\n' > "$sb_out/.complete"
  fi
fi

# 3. Optional mir-llvm binary, driver scripts, and runtime.
mir_llvm_sha256=none
if [ -n "$mir_llvm" ]; then
  mkdir -p "$stage/mir-llvm/target/release"
  cp -L "$mir_llvm/target/release/mir-llvm" "$stage/mir-llvm/target/release/mir-llvm"
  chmod 0755 "$stage/mir-llvm/target/release/mir-llvm"
  if [ -n "$strip_mir_llvm" ] && command -v strip >/dev/null 2>&1; then
    host_os=$(uname -s)
    if { [ "$host_os" = Linux ] && [[ $target == *-linux-* ]]; }; then
      strip --strip-unneeded "$stage/mir-llvm/target/release/mir-llvm" 2>/dev/null \
        || strip "$stage/mir-llvm/target/release/mir-llvm" 2>/dev/null || true
    elif { [ "$host_os" = Darwin ] && [[ $target == *-apple-darwin ]]; }; then
      strip -x "$stage/mir-llvm/target/release/mir-llvm" 2>/dev/null || true
    fi
  fi
  mir_llvm_sha256=$(hash256 "$stage/mir-llvm/target/release/mir-llvm")
  cp -L "$mir_llvm/compile.sh" "$mir_llvm/library.sh" "$stage/mir-llvm/"
  chmod 0755 "$stage/mir-llvm/compile.sh" "$stage/mir-llvm/library.sh"
  cp -RL "$mir_llvm/runtime" "$stage/mir-llvm/runtime"
  # Ensure runtime helper scripts stay executable.
  for helper in outline_atomics.sh unwinder.sh; do
    [ ! -f "$stage/mir-llvm/runtime/$helper" ] || chmod 0755 "$stage/mir-llvm/runtime/$helper"
  done
  # Mirror runtime third-party notices into share/doc/danger-rattle/mir-llvm/runtime/.
  for rel in musl/COPYRIGHT compiler-rt/LICENSE.TXT libunwind/LICENSE.TXT; do
    if [ -f "$mir_llvm/runtime/$rel" ]; then
      mkdir -p "$stage/share/doc/danger-rattle/mir-llvm/runtime/$(dirname "$rel")"
      cp -L "$mir_llvm/runtime/$rel" "$stage/share/doc/danger-rattle/mir-llvm/runtime/$rel"
    fi
  done
fi

# 4. Apache 2.0 LICENSE, NOTICE, CHANGES.md, and rattle/NOTICE.
find_doc() {
  local name=$1
  local candidates=()
  [ -n "$notices_dir" ] && candidates+=("$notices_dir/$name")
  candidates+=(
    "$(dirname "$rattle_root")/$name"
    "$rattle_root/$name"
  )
  [ -n "$repo_root" ] && candidates+=("$repo_root/rattle/$name" "$repo_root/$name")
  for path in "${candidates[@]}"; do
    if [ -f "$path" ]; then
      echo "$path"
      return 0
    fi
  done
  return 1
}

license_file=$(find_doc LICENSE || true)
notice_file=$(find_doc NOTICE || true)
changes_file=$(find_doc CHANGES.md || true)

[ -n "$license_file" ] || fail "could not find LICENSE; pass --notices DIR"
[ -n "$notice_file" ] || fail "could not find NOTICE; pass --notices DIR"
cp -L "$license_file" "$stage/share/doc/danger-rattle/LICENSE"
cp -L "$notice_file" "$stage/share/doc/danger-rattle/NOTICE"
if [ -n "$changes_file" ]; then
  cp -L "$changes_file" "$stage/share/doc/danger-rattle/CHANGES.md"
fi

rattle_notice=
for cand in \
  "$rattle_root/NOTICE" \
  "${notices_dir:+$notices_dir/rattle/NOTICE}" \
  "${repo_root:+$repo_root/rattle/rattle/NOTICE}"; do
  if [ -n "$cand" ] && [ -f "$cand" ]; then
    rattle_notice=$cand
    break
  fi
done
if [ -n "$rattle_notice" ]; then
  cp -L "$rattle_notice" "$stage/rattle/NOTICE"
  mkdir -p "$stage/share/doc/danger-rattle/rattle"
  cp -L "$rattle_notice" "$stage/share/doc/danger-rattle/rattle/NOTICE"
fi

# 5. Manifest with version, target, git_rev, and binary sha256s.
cat > "$stage/manifest.txt" <<EOF
format=danger-rattle-toolchain-v1
version=$version
target=$target
git_rev=$git_rev
rattle_sha256=$rattle_sha256
mir_llvm_sha256=$mir_llvm_sha256
EOF

# 6. Create archive + .sha256 checksum atomically.
archive_name="danger-rattle-${version}-${target}.tar.gz"
archive_path="$output/$archive_name"
sha_path="$archive_path.sha256"

# Collect top-level entries explicitly so archives have no leading "./".
entries=(bin manifest.txt rattle share)
[ -d "$stage/stdlib-built" ] && entries+=(stdlib-built)
[ -d "$stage/mir-llvm" ] && entries+=(mir-llvm)

if tar --version 2>/dev/null | grep -qi 'GNU tar'; then
  tar -C "$stage" --sort=name --owner=0 --group=0 --numeric-owner \
    --mtime="@$source_date_epoch" -cf - "${entries[@]}" \
    | gzip -n -9 > "$archive_path.partial"
else
  COPYFILE_DISABLE=1 tar -C "$stage" -cf - "${entries[@]}" \
    | gzip -n -9 > "$archive_path.partial"
fi
mv "$archive_path.partial" "$archive_path"

archive_sha256=$(hash256 "$archive_path")
printf '%s  %s\n' "$archive_sha256" "$archive_name" > "$sha_path.partial"
mv "$sha_path.partial" "$sha_path"

size_bytes=$(wc -c < "$archive_path" | tr -d ' ')
size_mb=$(awk -v b="$size_bytes" 'BEGIN { printf "%.1f MB", b / 1048576 }')
echo "package-rattle-toolchain.sh: wrote $archive_path ($size_mb)" >&2
echo "package-rattle-toolchain.sh: wrote $sha_path" >&2
printf '%s\n' "$archive_path"
