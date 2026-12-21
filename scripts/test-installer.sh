#!/usr/bin/env bash
# Exercise the download and shell-profile paths using the locally built
# archive. No network requests, rustup changes or writes to the user's home.
set -euo pipefail
version=${1:?supply the release number}
archive=${2:?supply the release archive}
work=$(mktemp -d "${TMPDIR:-/tmp}/danger-installer.XXXXXXXX")
trap 'find "$work" -depth -delete' EXIT
mkdir -p "$work/bin" "$work/files"
cp "$archive" "$work/files/"
cp "${3:?supply the checksum file}" "$work/files/SHA256SUMS"
cat > "$work/bin/curl" <<'SH'
#!/usr/bin/env bash
set -eu
while [[ $# -gt 0 && $1 != -o ]]; do shift; done
[[ $3 == https://test.invalid/* ]]
cp "$files/${3##*/}" "$2"
SH
printf '#!/bin/sh\nexit 0\n' > "$work/bin/rustc"
cp "$work/bin/rustc" "$work/bin/cargo"
chmod +x "$work/bin/"*
export PATH="$work/bin:/usr/bin:/bin" files="$work/files"
unset DANGER_HOME DANGER_TOOLCHAIN DANGER_PREFIX DANGER_NO_PATH ZDOTDIR DANGER_BUILD_HOST
export DANGER_NO_RUSTUP=1 DANGER_RELEASE_URL='https://test.invalid/{version}/{file}'
for shell in bash zsh fish; do
  export SHELL="/bin/$shell" HOME="$work/$shell home"
  export XDG_CONFIG_HOME="$HOME/.config"
  profile="$HOME/.${shell}rc"
  if [[ $shell == fish ]]; then profile="$XDG_CONFIG_HOME/fish/config.fish"; fi
  for _ in 1 2; do
    bash install.sh --version "$version" > "$work/log"
    grep -q 'bin/danger demo' "$work/log"
  done
  [[ $(grep -c '/.danger/bin' "$profile") == 1 ]]
  "$HOME/.danger/bin/danger" --version | grep -F "Danger $version "
done
export HOME="$work/no-profile"
DANGER_NO_PATH=1 bash install.sh --version "$version" > "$work/log"
[[ ! -f "$HOME/.bashrc" && ! -f "$HOME/.zshrc" && ! -d "$HOME/.config" ]]
export HOME="$work/direct"
mkdir -p "$HOME/.local/bin"
PATH="$HOME/.local/bin:$PATH" bash install.sh --version "$version" > "$work/log"
[[ "$HOME/.local/bin/danger" -ef "$HOME/.danger/bin/danger" ]]
grep -q '^  danger demo$' "$work/log"
printf 'bad checksum\n' > "$files/SHA256SUMS"
if bash install.sh --version "$version" > "$work/log" 2>&1; then
  echo 'accepted a bad checksum' >&2
  exit 1
fi
grep -q 'checksum mismatch' "$work/log"
"$HOME/.local/bin/danger" --version | grep -F "Danger $version "
