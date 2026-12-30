#!/usr/bin/env bash
set -euo pipefail

usage() {
  cat <<'EOF'
usage:
  scripts/pin-installer.sh --check [--require-latest-tag] [--root DIR]
  scripts/pin-installer.sh [--root DIR] VERSION SHA256SUMS_FILE
  scripts/pin-installer.sh [--root DIR] VERSION --sha256 HEX64
EOF
}

mode=update
require_latest=0
root=''
version=''
sums_file=''
digest=''

while [ "$#" -gt 0 ]; do
  case "$1" in
    --check) mode=check; shift ;;
    --require-latest-tag) require_latest=1; shift ;;
    --root) root=${2:?missing --root directory}; shift 2 ;;
    --sha256) digest=${2:?missing --sha256 digest}; shift 2 ;;
    -h|--help) usage; exit 0 ;;
    -*) usage >&2; exit 2 ;;
    *)
      if [ -z "$version" ]; then version=$1
      elif [ -z "$sums_file" ]; then sums_file=$1
      else usage >&2; exit 2
      fi
      shift
      ;;
  esac
done

if [ -z "$root" ]; then
  root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
fi

sh_file="$root/install.sh"
ps_file="$root/install.ps1"

fail() { printf 'pin-installer.sh: %s\n' "$*" >&2; exit 1; }

[ -f "$sh_file" ] || fail "missing $sh_file"
[ -f "$ps_file" ] || fail "missing $ps_file"

hash_file() {
  if command -v sha256sum >/dev/null; then sha256sum < "$1"
  else shasum -a 256 < "$1"; fi | awk '{print tolower($1)}'
}

check_pins() {
  python3 - "$sh_file" "$ps_file" "$require_latest" "$root" <<'PY'
import re, subprocess, sys
from pathlib import Path

sh_path, ps_path, req_latest, root = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3] == "1", sys.argv[4]
sh = sh_path.read_text(encoding="utf-8")
ps = ps_path.read_text(encoding="utf-8")

def extract(text, pattern, label, path):
    hits = re.findall(pattern, text, re.M)
    if len(hits) != 1:
        sys.exit(f"pin-installer.sh: expected 1 {label} in {path}, found {len(hits)}")
    return hits[0]

sh_default = extract(sh, r'^version=([0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z.]+)?)$', "default version", sh_path)
sh_guard_ver, sh_digest = extract(
    sh,
    r'^if \[ -z "\$archive" \] && \[ -z "\$\{DANGER_RELEASE_URL:-\}" \] && \[ "\$version" = ([0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z.]+)?) \]; then\n  \[ "\$\(digest "\$tmp/SHA256SUMS"\)" = "([0-9a-f]{64})" \] \|\| fail "unexpected checksum manifest"',
    "pinned SHA256SUMS guard",
    sh_path,
)
ps_default = extract(ps, r"^    \[string\]\$Version = '([0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z.]+)?)',$", "default version", ps_path)
ps_guard_ver, ps_digest = extract(
    ps,
    r"^            if \(\$Version -eq '([0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z.]+)?)' -and \(Get-FileHash -Algorithm SHA256 -LiteralPath \$Manifest\)\.Hash -ne '([0-9a-f]{64})'\) \{$",
    "pinned SHA256SUMS guard",
    ps_path,
)

versions = {sh_default, sh_guard_ver, ps_default, ps_guard_ver}
if len(versions) != 1:
    sys.exit(
        f"pin-installer.sh: installer version pins disagree: "
        f"install.sh default={sh_default} guard={sh_guard_ver}, "
        f"install.ps1 default={ps_default} guard={ps_guard_ver}"
    )
if sh_digest != ps_digest:
    sys.exit(
        f"pin-installer.sh: installer SHA256SUMS pins disagree: "
        f"install.sh={sh_digest}, install.ps1={ps_digest}"
    )

pinned = sh_default
if req_latest:
    res = subprocess.run(
        ["git", "-C", root, "tag", "-l", "v*", "--sort=-v:refname"],
        text=True,
        capture_output=True,
        check=True,
    )
    tags = [t.strip() for t in res.stdout.splitlines() if re.fullmatch(r"v[0-9]+\.[0-9]+\.[0-9]+", t.strip())]
    if tags and tags[0][1:] != pinned:
        sys.exit(f"pin-installer.sh: pinned version {pinned} lags latest tag {tags[0]}")

print(f"pin-installer.sh: OK ({pinned} {sh_digest})")
PY
}

if [ "$mode" = check ]; then
  [ -z "$version$sums_file$digest" ] || { usage >&2; exit 2; }
  check_pins
  exit 0
fi

[ -n "$version" ] || { usage >&2; exit 2; }
[[ $version =~ ^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.]+)?$ ]] || fail "invalid version: $version"

if [ -n "$sums_file" ] && [ -n "$digest" ]; then
  fail "pass either SHA256SUMS_FILE or --sha256 HEX64, not both"
fi
if [ -n "$sums_file" ]; then
  [ -f "$sums_file" ] || fail "missing checksum manifest: $sums_file"
  digest=$(hash_file "$sums_file")
elif [ -n "$digest" ]; then
  digest=$(printf '%s' "$digest" | tr '[:upper:]' '[:lower:]')
else
  usage >&2
  exit 2
fi
[[ $digest =~ ^[0-9a-f]{64}$ ]] || fail "invalid sha256 digest: $digest"

python3 - "$sh_file" "$ps_file" "$version" "$digest" <<'PY'
import os, re, sys, tempfile
from pathlib import Path

sh_path, ps_path, version, digest = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], sys.argv[4]

def sub_one(text, pattern, replacement, label, path):
    updated, count = re.subn(pattern, replacement, text, count=0, flags=re.M)
    if count != 1:
        sys.exit(f"pin-installer.sh: expected 1 {label} in {path}, found {count}")
    return updated

def write_atomic(path, content):
    mode = path.stat().st_mode
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as f:
            f.write(content)
        os.chmod(tmp_name, mode)
        os.replace(tmp_name, path)
    except Exception:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)
        raise

sh = sh_path.read_text(encoding="utf-8")
sh = sub_one(sh, r'^version=[0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z.]+)?$', f"version={version}", "default version", sh_path)
sh = sub_one(
    sh,
    r'^if \[ -z "\$archive" \] && \[ -z "\$\{DANGER_RELEASE_URL:-\}" \] && \[ "\$version" = [0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z.]+)? \]; then\n  \[ "\$\(digest "\$tmp/SHA256SUMS"\)" = "[0-9a-f]{64}" \] \|\| fail "unexpected checksum manifest"',
    f'if [ -z "$archive" ] && [ -z "${{DANGER_RELEASE_URL:-}}" ] && [ "$version" = {version} ]; then\n  [ "$(digest "$tmp/SHA256SUMS")" = "{digest}" ] || fail "unexpected checksum manifest"',
    "pinned SHA256SUMS guard",
    sh_path,
)

ps = ps_path.read_text(encoding="utf-8")
ps = sub_one(ps, r"^    \[string\]\$Version = '[0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z.]+)?',$", f"    [string]$Version = '{version}',", "default version", ps_path)
ps = sub_one(
    ps,
    r"^            if \(\$Version -eq '[0-9]+\.[0-9]+\.[0-9]+(?:-[0-9A-Za-z.]+)?' -and \(Get-FileHash -Algorithm SHA256 -LiteralPath \$Manifest\)\.Hash -ne '[0-9a-f]{64}'\) \{$",
    f"            if ($Version -eq '{version}' -and (Get-FileHash -Algorithm SHA256 -LiteralPath $Manifest).Hash -ne '{digest}') {{",
    "pinned SHA256SUMS guard",
    ps_path,
)

write_atomic(sh_path, sh)
write_atomic(ps_path, ps)
PY

check_pins
