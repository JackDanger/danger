#!/usr/bin/env bash
set -euo pipefail
here="$(dirname "$(realpath "${BASH_SOURCE[0]}")")"
: "${ANTT_HOME:?set ANTT_HOME to the antt folder of a Rattle checkout}"
antt="${ANTT:-antt}"
printf '{"name": "danger_proofs", "mounts": {"std": "%s/lib", "native": "%s/lib/native"}, "native-extensions": ["nat"]}\n' \
    "$ANTT_HOME" "$ANTT_HOME" > "$here/antt-project.json"
exec "$antt" check --no-cache "$here/src"
