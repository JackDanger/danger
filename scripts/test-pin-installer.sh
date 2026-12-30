#!/usr/bin/env bash
set -euo pipefail

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
pin="$repo/scripts/pin-installer.sh"

bash "$pin" --root "$repo" --check

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

cp "$repo/install.sh" "$repo/install.ps1" "$tmp/"
printf 'deadbeef  danger-0.2.0-x86_64-unknown-linux-gnu.tar.gz\n' > "$tmp/SHA256SUMS"
expected=$(if command -v sha256sum >/dev/null; then sha256sum < "$tmp/SHA256SUMS"; else shasum -a 256 < "$tmp/SHA256SUMS"; fi | awk '{print tolower($1)}')

bash "$pin" --root "$tmp" 0.2.0 "$tmp/SHA256SUMS"
grep -qx 'version=0.2.0' "$tmp/install.sh"
grep -qF "\$version\" = 0.2.0" "$tmp/install.sh"
grep -qF "$expected" "$tmp/install.sh"
grep -qx "    \[string\]\$Version = '0.2.0'," "$tmp/install.ps1"
grep -qF "\$Version -eq '0.2.0'" "$tmp/install.ps1"
grep -qF "$expected" "$tmp/install.ps1"
bash "$pin" --root "$tmp" --check

cp "$tmp/install.ps1" "$tmp/install.ps1.bak"
sed -i "s/'0.2.0'/'0.2.1'/" "$tmp/install.ps1"
if bash "$pin" --root "$tmp" --check >/dev/null 2>&1; then
  echo "test-pin-installer.sh: expected version mismatch failure" >&2
  exit 1
fi
mv "$tmp/install.ps1.bak" "$tmp/install.ps1"

sed -i "s/$expected/$(printf '0%.0s' {1..64})/" "$tmp/install.sh"
if bash "$pin" --root "$tmp" --check >/dev/null 2>&1; then
  echo "test-pin-installer.sh: expected digest mismatch failure" >&2
  exit 1
fi

echo "test-pin-installer.sh: OK"
