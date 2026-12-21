#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
: "${ANTT_HOME:=$here/../rattle/antt}"
if [[ ! -d "$ANTT_HOME/lib/native" ]]; then
    echo 'Missing the AnTT library. Use a full Danger checkout or set ANTT_HOME to its rattle/antt directory.' >&2
    exit 2
fi
if [[ -n "${ANTT:-}" ]]; then
    if ! command -v "$ANTT" >/dev/null; then
        echo "Cannot run ANTT=$ANTT. Set it to an executable or unset it to use the bundled sources." >&2
        exit 2
    fi
    checker=("$ANTT")
elif [[ -x "$ANTT_HOME/target/release/antt" ]]; then
    checker=("$ANTT_HOME/target/release/antt")
elif [[ -f "$ANTT_HOME/Cargo.toml" ]] && command -v cargo >/dev/null; then
    checker=(cargo run --locked --manifest-path "$ANTT_HOME/Cargo.toml" -p antt --bin antt --)
elif command -v antt >/dev/null; then
    checker=(antt)
else
    echo 'Install Cargo to build the checker automatically or set ANTT to an antt executable.' >&2
    exit 2
fi

# Keep machine-specific paths out of the tree and concurrent runs independent.
work=$(mktemp -d "${TMPDIR:-/tmp}/danger-proofs.XXXXXXXX")
trap 'find "$work" -depth -delete' EXIT
cp -R "$here/src" "$work/src"
python3 - "$ANTT_HOME" "$work" <<'PY'
import json
from pathlib import Path
import sys

lib = Path(sys.argv[1]).resolve() / "lib"
project = {
    "name": "danger_proofs",
    "mounts": {"std": str(lib), "native": str(lib / "native")},
    "native-extensions": ["nat"],
}
(Path(sys.argv[2]) / "antt-project.json").write_text(json.dumps(project))
PY
"${checker[@]}" check --no-cache "$work/src"
