#!/usr/bin/env bash
# Run only after Bash has received the complete installer.
install_danger() (
set -euo pipefail
version=0.1.4
url_template='https://github.com/JackDanger/danger/releases/download/v{version}/{file}'
url_template=${DANGER_RELEASE_URL:-$url_template}
prefix=${DANGER_PREFIX:-$HOME/.danger}
archive= sums=
fail() { printf 'install.sh: %s\n' "$*" >&2; exit 1; }
usage='usage: install.sh [--prefix DIR] [--version VERSION] [--archive FILE --sums FILE]
Installs Danger and its runtime under ~/.danger. Set DANGER_NO_RUSTUP=1 to
skip installing missing Rust and DANGER_NO_PATH=1 to leave shell profiles alone.'
while [ "$#" -gt 0 ]; do
  case "$1" in
    --go-ahead) shift ;; # compatibility with offline release kits
    --prefix) prefix=${2:?missing prefix}; shift 2 ;;
    --version) version=${2:?missing version}; shift 2 ;;
    --archive) archive=${2:?missing archive}; shift 2 ;;
    --sums) sums=${2:?missing sums}; shift 2 ;;
    -h|--help) echo "$usage"; exit 0 ;;
    *) fail "$usage" ;;
  esac
done
[[ $version =~ ^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.]+)?$ ]] || fail "invalid version"
case $(uname -m) in
  x86_64|amd64) arch=x86_64 ;;
  aarch64|arm64) arch=aarch64 ;;
  *) fail "unsupported CPU $(uname -m)" ;;
esac
ext=
case $(uname -s) in
  Linux) target=$arch-unknown-linux-gnu ;;
  Darwin) target=$arch-apple-darwin ;;
  MINGW*|MSYS*) target=x86_64-pc-windows-msvc; ext=.exe ;;
  *) fail "unsupported system $(uname -s)" ;;
esac
digest() {
  if command -v sha256sum >/dev/null; then sha256sum < "$1"
  else shasum -a 256 < "$1"; fi | awk '{print $1}'
}
fetch() {
  curl -fsSL --retry 3 --proto '=https' --tlsv1.2 -o "$2" "$1"
}
mkdir -p "$prefix"/{bin,versions}
prefix=$(cd "$prefix" && pwd -P)
tmp=$(mktemp -d "$prefix/.install.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
file=danger-$version-$target.tar.gz
if [ -n "$archive$sums" ]; then
  [ -f "$archive" ] && [ -f "$sums" ] || fail "provide both --archive and --sums"
  [ "$(basename "$archive")" = "$file" ] || fail "expected $file"
  cp "$archive" "$tmp/$file"
  cp "$sums" "$tmp/SHA256SUMS"
else
  for name in SHA256SUMS "$file"; do
    url=${url_template//\{version\}/$version}
    fetch "${url//\{file\}/$name}" "$tmp/$name"
  done
fi
# Pin the default hosted manifest independently of the archive download.
if [ -z "$archive" ] && [ -z "${DANGER_RELEASE_URL:-}" ] && [ "$version" = 0.1.4 ]; then
  [ "$(digest "$tmp/SHA256SUMS")" = "d24be0c2976d3341d79da707091ce2808d19abc73b6b571619fa267b7f2bd4ba" ] || fail "unexpected checksum manifest"
fi
expected=$(awk -v file="$file" '$2==file || $2=="*"file {print $1}' "$tmp/SHA256SUMS")
[ -n "$expected" ] && [ "$(digest "$tmp/$file")" = "$expected" ] || fail "checksum mismatch for $file"
dest="$prefix/versions/$version"
if [ ! -d "$dest" ]; then
  tar -xzf "$tmp/$file" -C "$tmp"
  stage="$tmp/danger-$version"
  [ -x "$stage/bin/danger$ext" ] && [ -f "$stage/lib/danger/crates/danger-rt/Cargo.toml" ] || fail "missing CLI or runtime"
  mv "$stage" "$dest"
fi
[ -x "$dest/bin/danger$ext" ] || fail "incomplete installation in $dest"
if [ -x "$dest/lib/danger/counter$ext" ]; then
  "$dest/lib/danger/counter$ext" | grep 'observed 4000000'
fi
# Git Bash cannot rely on permission to create NTFS symlinks.
if [ -n "$ext" ]; then
  printf '#!/usr/bin/env bash\nexec %q "$@"\n' "$dest/bin/danger.exe" > "$tmp/danger"
  chmod +x "$tmp/danger"
  mv -f "$tmp/danger" "$prefix/bin/danger"
else
  ln -s "versions/$version" "$tmp/current"
  case $(uname -s) in
    Darwin) mv -fh "$tmp/current" "$prefix/current" ;;
    *) mv -Tf "$tmp/current" "$prefix/current" ;;
  esac
  for exe in "$dest/bin/"*; do
    name=$(basename "$exe")
    ln -s "../current/bin/$name" "$tmp/$name"
    mv -f "$tmp/$name" "$prefix/bin/$name"
  done
fi
echo "Installed Danger $version for $target in $prefix/bin"
if [ -z "$archive" ]; then
  export PATH="${CARGO_HOME:-$HOME/.cargo}/bin:$PATH"
  if ! (rustc -V && cargo -V) >/dev/null 2>&1 && [ "${DANGER_NO_RUSTUP:-0}" != 1 ]; then
    if [ -n "$ext" ]; then
      echo "For custom programs install Rust MSVC from https://rustup.rs and Visual Studio C++ Build Tools."
    else
      echo "Installing stable Rust for checking and compiling custom programs."
      fetch https://sh.rustup.rs "$tmp/rustup.sh"
      sh "$tmp/rustup.sh" -y --profile minimal --default-toolchain stable --no-modify-path
    fi
  fi
  if [ "${DANGER_NO_PATH:-0}" != 1 ]; then
    case ${SHELL:-} in
      */zsh) profile="$HOME/.zshrc" ;;
      *) profile="$HOME/.bashrc" ;;
    esac
    printf -v line 'export PATH=%q:%q:$PATH' "$prefix/bin" "${CARGO_HOME:-$HOME/.cargo}/bin"
    if ! grep -Fqx "$line" "$profile" 2>/dev/null; then
      printf '\n%s\n' "$line" >> "$profile"
    fi
  fi
fi
echo "Open a new terminal or use $prefix/bin/danger"
echo "Try: danger test \"$dest/lib/danger/examples/counter.dg\""
)
install_danger "$@"
