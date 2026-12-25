#!/usr/bin/env bash
# Run only after Bash has received the complete installer.
install_danger() (
set -euo pipefail
version=0.1.28
url_template='https://github.com/JackDanger/danger/releases/download/v{version}/{file}'
url_template=${DANGER_RELEASE_URL:-$url_template}
prefix=${DANGER_PREFIX:-$HOME/.danger}
archive='' sums=''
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
  Darwin)
    if [ "$(sysctl -n sysctl.proc_translated 2>/dev/null || true)" = 1 ]; then arch=aarch64; fi
    target=$arch-apple-darwin ;;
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
  echo "Downloading Danger $version for $target..."
  for name in SHA256SUMS "$file"; do
    url=${url_template//\{version\}/$version}
    fetch "${url//\{file\}/$name}" "$tmp/$name"
  done
fi
# Pin the default hosted manifest independently of the archive download.
if [ -z "$archive" ] && [ -z "${DANGER_RELEASE_URL:-}" ] && [ "$version" = 0.1.27 ]; then
  [ "$(digest "$tmp/SHA256SUMS")" = "750748f2be9e32da9f57707d51aea3dcee041f8713cef77b0759d0d8883401ae" ] || fail "unexpected checksum manifest"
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
  "$dest/lib/danger/counter$ext" >"$tmp/demo.log" 2>&1 && grep -q 'observed 4000000' "$tmp/demo.log" || {
    cat "$tmp/demo.log" >&2
    fail "the bundled counter failed its self-test"
  }
  echo "Verified the download and ran the counter successfully."
fi
# Git Bash cannot rely on permission to create NTFS symlinks.
if [ -n "$ext" ]; then
  printf '#!/usr/bin/env bash\nexec %q "$@"\n' "$dest/bin/danger.exe" > "$tmp/danger"
  chmod +x "$tmp/danger"
  mv -f "$tmp/danger" "$prefix/bin/danger"
  printf '@echo off\r\n"%%~dp0..\\versions\\%s\\bin\\danger.exe" %%*\r\n' "$version" > "$tmp/danger.cmd"
  mv -f "$tmp/danger.cmd" "$prefix/bin/danger.cmd"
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
echo "Installed Danger $version in $prefix/bin"
original_path=$PATH
cargo_bin=${CARGO_HOME:-$HOME/.cargo}/bin
if [ -z "$archive" ]; then
  if ! (cd "$tmp" && rustc -V && cargo -V) >/dev/null 2>&1; then
    export PATH="$cargo_bin:$PATH"
  fi
  if ! (cd "$tmp" && rustc -V && cargo -V) >/dev/null 2>&1 && [ "${DANGER_NO_RUSTUP:-0}" != 1 ]; then
    if [ -n "$ext" ]; then
      echo "For custom programs install Rust MSVC from https://rustup.rs and Visual Studio C++ Build Tools."
    else
      echo "Installing stable Rust for checking and compiling custom programs."
      fetch https://sh.rustup.rs "$tmp/rustup.sh"
      sh "$tmp/rustup.sh" -y --profile minimal --default-toolchain stable --no-modify-path
    fi
  fi
  if [ "$(uname -s)" = Darwin ] && ! xcrun --find clang >/dev/null 2>&1; then
    echo "For custom programs, install the Apple command line tools with xcode-select --install"
  fi
  if [ "$(uname -s)" = Linux ]; then
    clang='' lld=''
    for tool in clang-19 clang-20 clang-18; do
      if command -v "$tool" >/dev/null 2>&1; then clang=$tool; fi
    done
    for tool in ld.lld ld.lld-19 ld.lld-20 ld.lld-18; do
      if command -v "$tool" >/dev/null 2>&1; then lld=$tool; fi
    done
    if [ -z "$clang" ] || [ -z "$lld" ]; then
      echo "To build Cargo packages with danger build, install clang-19 and lld. On Debian or Ubuntu run"
      echo "  sudo apt install clang-19 lld-19 llvm-19"
      echo "Older releases get them from https://apt.llvm.org. Checking models needs neither."
    fi
  fi
  if [ "${DANGER_NO_PATH:-0}" != 1 ]; then
    # Use an existing user bin directory when possible. Do not replace a
    # different installation or write to a system-wide location.
    local_bin="$HOME/.local/bin"
    if [ "$prefix" = "$(cd "$HOME" && pwd -P)/.danger" ] && [ -z "$ext" ] &&
        [[ :$original_path: == *":$local_bin:"* ]] && [ -w "$local_bin" ] &&
        ! command -v danger >/dev/null && [ ! -L "$local_bin/danger" ]; then
      ln -s "$prefix/bin/danger" "$local_bin/danger" || true
    fi
    if ! (PATH=$original_path; command -v danger >/dev/null &&
          [ "$(command -v danger)" -ef "$prefix/bin/danger" ]) || [ "$PATH" != "$original_path" ]; then
      # Leave an existing Rust toolchain in its original position on PATH.
      printf -v line 'export PATH=%q:$PATH' "$prefix/bin"
      if [ "$PATH" != "$original_path" ]; then
        printf -v line 'export PATH=%q:%q:$PATH' "$prefix/bin" "$cargo_bin"
      fi
      case ${SHELL:-} in
        */zsh) profile="${ZDOTDIR:-$HOME}/.zshrc" ;;
        */fish)
          profile="${XDG_CONFIG_HOME:-$HOME/.config}/fish/config.fish"
          printf -v line 'fish_add_path %q' "$prefix/bin"
          if [ "$PATH" != "$original_path" ]; then printf -v line 'fish_add_path %q %q' "$prefix/bin" "$cargo_bin"; fi ;;
        *) profile="$HOME/.bashrc" ;;
      esac
      mkdir -p "$(dirname "$profile")"
      if ! grep -Fqx "$line" "$profile" 2>/dev/null; then
        printf '\n%s\n' "$line" >> "$profile"
        echo "Added Danger to $profile."
      fi
      printf '\nTo use Danger in this terminal, run\n  %s\n' "$line"
    fi
  fi
fi
cmd=danger
if [ -n "$archive" ] || [ "${DANGER_NO_PATH:-0}" = 1 ] ||
   ! (PATH=$original_path; command -v danger >/dev/null && [ "$(command -v danger)" -ef "$prefix/bin/danger" ]); then
  printf -v cmd '%q' "$prefix/bin/danger"
fi
if "$prefix/bin/danger" --version >/dev/null 2>&1; then
  printf '\nSee a lost update, even without Rust\n  %s demo\n' "$cmd"
  printf '\nCheck your toolchain\n  %s doctor\n' "$cmd"
else
  printf '\nTry the counter\n  %s test %q\n' "$cmd" "$dest/lib/danger/examples/counter.dg"
fi
)
install_danger "$@"
