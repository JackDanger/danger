#!/usr/bin/env bash
set -euo pipefail

usage="usage: scripts/package-z3.sh --version VERSION [--target TARGET] [--output DIR] [--z3-version VER] [--z3 BIN]

Packages the pinned z3 that \`--prove\` runs as one release archive:
  danger-z3-VERSION-TARGET.tar.gz
  danger-z3-VERSION-TARGET.tar.gz.sha256

Archive layout:
  bin/z3            the pinned z3 binary, and the libz3.* it cannot run without
  LICENSE.txt       Z3's MIT license, from the sources of the pinned version

The pinned version is Z3_REQUIRED_VERSION in crates/dangerc/src/formal/z3.rs; --z3-version
overrides it. Where Z3 publishes a prebuilt for this target (x86_64 Linux and Windows, macOS),
its Python wheel is fetched from the Z3Prover/z3 release for the pinned version; elsewhere, such as
aarch64, the pinned tag is built with cmake. The packed binary must report the pinned version:
the resolver refuses an archive whose z3 does not.

Required:
  --version VERSION   Release version (e.g. 0.1.0), named by the archive
Options:
  --target TARGET     Target triple (default: this machine), e.g. aarch64-unknown-linux-gnu
  --z3-version VER    Z3 release to package (default: read the pin from crates/dangerc/src/formal/z3.rs)
  --z3 BIN            Pack this already-installed z3, instead of fetching or building one
  --output DIR        Output directory (default: the current directory)
  -h, --help          Show this message"

fail() { echo "package-z3.sh: $*" >&2; exit 1; }

version= target= z3_version= z3= output=.
root="$(dirname "$(dirname "$(realpath "${BASH_SOURCE[0]}")")")"
while [ $# -gt 0 ]; do
  case $1 in
    --version) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; version=$2; shift 2 ;;
    --target) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; target=$2; shift 2 ;;
    --z3-version) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; z3_version=$2; shift 2 ;;
    --z3) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; z3=$2; shift 2 ;;
    --output) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; output=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) echo "error: unknown option \`$1\`" >&2; echo "$usage" >&2; exit 2 ;;
  esac
done
[[ $version =~ ^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.]+)?$ ]] \
  || fail "--version takes a release version such as 0.1.0, not \`$version\`"

if [ -z "$z3_version" ]; then
  pin_file="$root/crates/dangerc/src/formal/z3.rs"
  z3_version=$(sed -n 's/.*Z3_REQUIRED_VERSION: &str = "\([^"]*\)".*/\1/p' "$pin_file" | head -1)
  [ -n "$z3_version" ] || fail "no Z3_REQUIRED_VERSION found in $pin_file; pass --z3-version"
fi
[[ $z3_version =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]] \
  || fail "--z3-version takes three numbers such as 5.5.0, not \`$z3_version\`"

if [ -z "$target" ]; then
  case "$(uname -s)-$(uname -m)" in
    Linux-x86_64) target=x86_64-unknown-linux-gnu ;;
    Linux-aarch64) target=aarch64-unknown-linux-gnu ;;
    Darwin-x86_64) target=x86_64-apple-darwin ;;
    Darwin-arm64) target=aarch64-apple-darwin ;;
    *) fail "cannot name the target for $(uname -s)-$(uname -m); pass --target" ;;
  esac
fi

for tool in curl gzip tar; do
  command -v "$tool" > /dev/null || fail "needs $tool on PATH"
done
hash256() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | awk '{print $1}'
  else
    fail "needs sha256sum or shasum on PATH"
  fi
}

work=$(mktemp -d "${TMPDIR:-/tmp}/danger-z3.XXXXXX")
cleanup() {
  find "$work" -mindepth 1 \( -type f -o -type l \) -delete 2> /dev/null || true
  find "$work" -depth -type d -empty -delete 2> /dev/null || true
}
trap cleanup EXIT
mkdir -p "$output"
output=$(realpath "$output")
archive_name="danger-z3-$version-$target.tar.gz"

stage=$work/danger-z3-$version-$target
mkdir -p "$stage/bin"

echo "package-z3.sh: the pinned z3 for $target" >&2
if [ -n "$z3" ]; then
  cp -- "$z3" "$stage/bin/z3"
elif [ -f "$stage/bin/z3" ]; then
  :
else
  # The wheel for each target in the Z3Prover/z3 release holds the program, built
  # for older systems than the zip beside it. Without one, the same tag is
  # built here. Both are verified before anything is packed.
  builtin_src=
  case $target in
    x86_64-unknown-linux-gnu) builtin_src="z3_solver-$z3_version.0-py3-none-manylinux_2_27_x86_64.whl" ;;
    x86_64-apple-darwin) builtin_src="z3_solver-$z3_version.0-py3-none-macosx_13_0_x86_64.whl" ;;
    aarch64-apple-darwin) builtin_src="z3_solver-$z3_version.0-py3-none-macosx_13_0_arm64.whl" ;;
    x86_64-pc-windows-msvc) builtin_src="z3_solver-$z3_version.0-py3-none-win_amd64.whl" ;;
  esac
  mkdir -p "$work/unpack"
  if [ -n "$builtin_src" ]; then
    url="https://github.com/Z3Prover/z3/releases/download/z3-$z3_version/$builtin_src"
    echo "package-z3.sh: fetch $builtin_src from Z3's release" >&2
    curl -fsSL --proto '=https' --tlsv1.2 --retry 3 -o "$work/z3.zip" "$url" \
      || fail "could not fetch $url"
    command -v unzip > /dev/null || fail "needs unzip on PATH to unpack $builtin_src"
    unzip -o -q "$work/z3.zip" -d "$work/unpack"
    z3_dir=$(find "$work/unpack" -type f -path '*/bin/z3*' | head -1 | xargs dirname 2>/dev/null) \
      || fail "$builtin_src holds no bin/z3"
    [ -n "$z3_dir" ] || fail "$builtin_src holds no bin/z3"
    cp -- "$z3_dir/z3" "$stage/bin/" 2>/dev/null || cp -- "$z3_dir/z3.exe" "$stage/bin/z3.exe"
    for lib in "$z3_dir"/libz3.*; do
      [ -e "$lib" ] || continue
      cp -- "$lib" "$stage/bin/"
    done
    license="https://raw.githubusercontent.com/Z3Prover/z3/z3-$z3_version/LICENSE.txt"
    curl -fsSL --proto '=https' --tlsv1.2 --retry 3 -o "$stage/LICENSE.txt" "$license" \
      || fail "could not fetch $license"
  else
    url="https://github.com/Z3Prover/z3/archive/refs/tags/z3-$z3_version.tar.gz"
    echo "package-z3.sh: build z3-$z3_version from source with cmake" >&2
    for tool in cmake; do
      command -v "$tool" > /dev/null || fail "needs $tool on PATH to build z3-$z3_version for $target"
    done
    curl -fsSL --proto '=https' --tlsv1.2 --retry 3 -o "$work/sources.tar.gz" "$url" \
      || fail "could not fetch $url"
    tar -xzf "$work/sources.tar.gz" -C "$work/unpack"
    # GitHub roots a repo archive `z3-<repo>-<ref>`; match the tag either way.
    src=$(find "$work/unpack" -maxdepth 1 -type d -name "*z3-$z3_version" | head -1)
    [ -n "$src" ] || fail "$url unpacks to no z3-$z3_version directory"
    # z3-$z3_version generates its API with a python that imports distutils,
    # which modern pythons removed; its setuptools re-implementation stands in.
    run_python=$(command -v python3 || command -v python) || true
    if [ -n "$run_python" ] && ! "$run_python" -c "import distutils.sysconfig" 2>/dev/null; then
      python3 -m venv "$work/python" || fail "needs python3 with distutils, or a venv, to build z3-$z3_version"
      "$work/python/bin/pip" install -q setuptools >/dev/null \
        || fail "cannot provision setuptools for the z3-$z3_version build; install python3-setuptools"
      run_python="$work/python/bin/python3"
    fi
    cmake -S "$src" -B "$src/build" -DCMAKE_BUILD_TYPE=Release \
      -DZ3_BUILD_PYTHON_BINDINGS=OFF -DCMAKE_POLICY_VERSION_MINIMUM=3.5 \
      ${run_python:+-DPYTHON_EXECUTABLE=$run_python} > /dev/null \
      || fail "cmake cannot configure z3-$z3_version for $target"
    if ! cmake --build "$src/build" -j "$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 4)" \
      > "$work/cmake-build.log" 2>&1; then
      tail -20 "$work/cmake-build.log" >&2 \
        || true
      fail "cmake cannot build z3-$z3_version for $target"
    fi
    cp -- "$src/build/z3" "$stage/bin/z3"
    for lib in "$src"/build/libz3.*; do
      [ -e "$lib" ] || continue
      cp -- "$lib" "$stage/bin/"
    done
    cp -- "$src/LICENSE.txt" "$stage/" 2>/dev/null || true
  fi
fi
chmod 755 "$stage/bin/"z3*
[ -x "$stage/bin/z3" ] || fail "the archive would have no executable bin/z3"

reports=$("$stage/bin/z3" --version 2>&1 | grep -oE '[0-9]+\.[0-9]+\.[0-9]+' | head -1 || true)
if [ "$reports" != "$z3_version" ]; then
  fail "the packed z3 for $target reports version \`${reports:-none}\`, not the pinned $z3_version"
fi

if tar --version 2>/dev/null | grep -qi 'GNU tar'; then
  tar -C "$work" --sort=name --owner=0 --group=0 --numeric-owner \
    -cf - "danger-z3-$version-$target" | gzip -n -9 > "$output/$archive_name.partial"
else
  COPYFILE_DISABLE=1 tar -C "$work" -cf - "danger-z3-$version-$target" \
    | gzip -n -9 > "$output/$archive_name.partial"
fi
mv "$output/$archive_name.partial" "$output/$archive_name"
printf '%s  %s\n' "$(hash256 "$output/$archive_name")" "$archive_name" > "$output/$archive_name.sha256"
echo "package-z3.sh: $output/$archive_name" >&2
cat "$output/$archive_name.sha256"
