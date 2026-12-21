#!/usr/bin/env bash
set -euo pipefail

version=0.1.0
url_template=${DANGER_RELEASE_URL:-https://github.com/JackDanger/danger/releases/download/v{version}/{file}}

usage="usage: install.sh --go-ahead [--version VERSION] [--prefix DIR] [--archive FILE --sums FILE]

Do not run this without the project owner's go-ahead: Danger has no public release yet, and the
URL below serves nothing until there is one. --go-ahead says that you have that go-ahead.

Installs Danger for this machine, x86-64 or AArch64 Linux. It downloads
danger-VERSION-TARGET.tar.gz and SHA256SUMS from
  $url_template
(DANGER_RELEASE_URL overrides it; {version} and {file} are filled in), checks the archive's
SHA-256 against SHA256SUMS, and unpacks it into PREFIX/versions/VERSION (PREFIX defaults to
~/.danger). PREFIX/current then names that version, and PREFIX/bin holds links to its commands.
--archive and --sums install an archive and its SHA256SUMS that you already have.

VERSION defaults to $version. The x86-64 archive holds the fork's prebuilt compiler, proof kits
and standard library, so nothing is bootstrapped or built with Bazel. The AArch64 archive has the
danger CLI and the runtime only: the fork's compiler runs on x86-64.

What each part needs on this machine:
  danger check, danger test   Rust's cargo and rustc (https://rustup.rs)
  danger build --backend rustc   rustc
  --backend llvm              clang-19 and ld.lld (Debian and Ubuntu: clang-19 lld-19)
  --target aarch64 runs       qemu-aarch64 on an x86-64 machine (qemu-user)"

go_ahead= prefix=${DANGER_PREFIX:-$HOME/.danger} archive= sums=
while [ $# -gt 0 ]; do
  case $1 in
    --go-ahead) go_ahead=1; shift ;;
    --version) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; version=$2; shift 2 ;;
    --prefix) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; prefix=$2; shift 2 ;;
    --archive) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; archive=$2; shift 2 ;;
    --sums) [ $# -ge 2 ] || { echo "$usage" >&2; exit 2; }; sums=$2; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) echo "error: unknown option \`$1\`" >&2; echo "$usage" >&2; exit 2 ;;
  esac
done
fail() { echo "install.sh: $*" >&2; exit 1; }
[ -n "$go_ahead" ] || { echo "error: install.sh runs only with the project owner's go-ahead, since Danger is not released yet; pass --go-ahead once you have it" >&2; exit 2; }
if { [ -n "$archive" ] && [ -z "$sums" ]; } || { [ -z "$archive" ] && [ -n "$sums" ]; }; then
  fail "--archive and --sums go together"
fi
[[ $version =~ ^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.]+)?$ ]] || fail "--version takes a version such as 0.1.0, not \`$version\`"

[ "$(uname -s)" = Linux ] || fail "Danger's archives are for Linux; on $(uname -s), build it from a checkout"
case $(uname -m) in
  x86_64|amd64) target=x86_64-unknown-linux-gnu ;;
  aarch64|arm64) target=aarch64-unknown-linux-gnu ;;
  *) fail "there is no archive for $(uname -m); the archives are for x86-64 and AArch64" ;;
esac
for tool in sha256sum tar gzip; do
  command -v "$tool" > /dev/null || fail "needs $tool on PATH"
done

file=danger-$version-$target.tar.gz
mkdir -p "$prefix"
prefix=$(realpath "$prefix")
download=$(mktemp -d "$prefix/.download.XXXXXX")
trap 'find "$download" -mindepth 1 \( -type f -o -type l \) -delete; find "$download" -depth -type d -empty -delete' EXIT

fetch() {
  local from=$1 to=$2
  if command -v curl > /dev/null; then
    curl --fail --silent --show-error --location --proto '=https' --tlsv1.2 --output "$to" "$from"
  elif command -v wget > /dev/null; then
    wget --quiet --https-only --output-document "$to" "$from"
  else
    fail "needs curl or wget to download"
  fi
}

if [ -n "$archive" ]; then
  [ "$(basename "$archive")" = "$file" ] || fail "$archive is not $file, the archive for this machine and version $version"
  cp -- "$archive" "$download/$file"
  cp -- "$sums" "$download/SHA256SUMS"
else
  for name in "$file" SHA256SUMS; do
    from=${url_template//\{version\}/$version}
    from=${from//\{file\}/$name}
    echo "install.sh: downloading $from" >&2
    fetch "$from" "$download/$name" || fail "could not download $from. If version $version is released, check the network; if not, ask for the archive and use --archive and --sums"
  done
fi
expected=$(awk -v file="$file" '$2 == file || $2 == "*" file { print $1 }' "$download/SHA256SUMS")
[ -n "$expected" ] || fail "SHA256SUMS lists no $file"
actual=$(sha256sum < "$download/$file" | cut -d' ' -f1)
[ "$actual" = "$expected" ] || fail "$file has SHA-256 $actual, but SHA256SUMS says $expected: the download is damaged or not the release's, so nothing was installed"

versions=$prefix/versions
destination=$versions/$version
[ ! -e "$destination" ] || fail "$destination exists already; move it aside to reinstall version $version"
mkdir -p "$versions"
unpacked=$(mktemp -d "$versions/.unpacking.XXXXXX")
tar -C "$unpacked" -xzf "$download/$file" || fail "could not unpack $file"
[ -x "$unpacked/danger-$version/bin/danger" ] || fail "$file has no danger-$version/bin/danger"
mv -T -- "$unpacked/danger-$version" "$destination"
rmdir -- "$unpacked"
ln -sfn "versions/$version" "$prefix/current.partial"
mv -T -- "$prefix/current.partial" "$prefix/current"
mkdir -p "$prefix/bin"
for command in "$prefix/current/bin/"*; do
  ln -sfn "../current/bin/$(basename "$command")" "$prefix/bin/$(basename "$command")"
done

echo "Installed Danger $version for $target in $destination."
case ":$PATH:" in
  *":$prefix/bin:"*) ;;
  *) echo "Add it to PATH, for example in ~/.profile:  export PATH=\"$prefix/bin:\$PATH\"" ;;
esac
command -v cargo > /dev/null || echo "danger check needs cargo, which is not on PATH: install Rust from https://rustup.rs"
if [ "$target" = x86_64-unknown-linux-gnu ]; then
  command -v clang-19 > /dev/null || echo "danger build --backend llvm needs clang-19 and ld.lld, which are not on PATH"
fi
echo "Try it:  danger check $destination/lib/danger/examples/peterson.dg --variant bug"
