#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# make.sh ANTT: writes crates/antt-native/modules/Nat/Arith.core.antt from src/Lib.antt.
# The text is checked beside copies of the extension's modules, which are bound to nothing, so no literal gets into the print.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); from=$here/../../crates/antt-native/modules; work=$(mktemp -d); trap 'rm -r "$work"' EXIT
mkdir -p "$work/src/Nat"; echo '{"name": "Copy"}' > "$work/antt-project.json"; echo 'pub mod Nat' > "$work/src/Lib.antt"
cp "$from"/Nat/[a-z]*.antt "$work/src/Nat"; cp "$here/src/Lib.antt" "$work/src/Nat/Arith.antt"
sed -i 's/Prim\.Native\.Nat/Copy.Nat/g' "$work"/src/Nat/*.antt
for f in "$work"/src/Nat/*.antt; do echo "pub mod «$(basename "$f" .antt)»"; done | cat - "$from/Nat.antt" > "$work/src/Nat.antt"
# (left out: what antt derives for each data type, which it derives as it loads the text, and its confirmations of clauses, which nothing names)
"$1" print --no-cache "$work/src/Nat/Arith.antt" | sed 's/"Copy\.Nat\./"Prim.Native.Nat./g' |
  awk -v RS= -v ORS='\n\n' '!/^"Prim\.Native\.Nat\.Arith\.[A-Z][a-z]*\.[A-Za-z]/ && !/^"[^ ]*\.@clauses"/' > "$work/core"
{ printf -- '-- Copyright 2026 Anthropic PBC\n-- SPDX-License-Identifier: Apache-2.0\n\n'; cat "$work/core"; } > "$from/Nat/Arith.core.antt"
