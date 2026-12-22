#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A trial reports what the theorem step does of the chosen functions, and leaves nothing that a verdict could take.
set -euo pipefail

work=$1
shift
logic=(--logic-hashes "$LOGIC_HASHES")
while (($#)); do
  logic+=(--logic "$1=$2")
  shift 2
done
mkdir -p "$work"

# step STEP CRATE ARGUMENT...
step() {
  "$RATTLE" "$1" --crate-name "$2" --library-crates low --threads 8 --output "$work/$2.$1" "${@:3}"
}

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/low.logic" --untracked
}

# share CRATE SOURCE DEPENDENCY...
share() {
  local source=("$work/$1.rt") below=() name
  echo "$2" > "$work/$1.rt"
  for name in "${@:3}"; do
    source+=(--interface "$work/$name.interface")
    below+=(--contracts "$work/$name.contracts")
  done
  step interface "$1" "${source[@]}"
  proving_step contracts "$1" "${source[@]}" "${below[@]}"
}

theorem() {
  proving_step theorem app "$work/app.rt" --antt "Lib.antt=$work/Lib.antt" \
    --interface "$work/low.interface" --contracts "$work/low.contracts" \
    --interface "$work/high.interface" --contracts "$work/high.contracts" "$@"
}

# refused MESSAGE COMMAND...
refused() {
  if "${@:2}" 2> "$work/errors" || ! grep -q -- "$1" "$work/errors"; then
    echo "expected an error with: $1"
    cat "$work/errors"
    exit 1
  fi
}

step logic low "${logic[@]}"
share low '#[lang = "prelude"] pub mod prelude {}'
share middle 'pub fn seven() -> u8 ensures { result ≡ 7 } { 7 }' low
share high 'pub fn status() -> u8 ensures { result ≡ 7 } { middle::seven() }' low middle
echo 'pub from native.List use lengths as default_tactic' > "$work/Lib.antt"
records=$(printf -- '--records %s ' "$work"/{low,middle,high}.contracts.records)

echo 'fn main() -> u8 ensures { result ≡ 7 } { high::status() } fn other() {}' > "$work/app.rt"
for options in '' '--only main' "$records" "$records --only main"; do
  theorem
  theorem --trial $options
  [[ ! -e $work/app.theorem ]] || { echo "a theorem stayed after: $options"; exit 1; }
done
refused 'one build' theorem --trial --records "$work/high.contracts.records"
refused 'needs `--trial`' theorem $records
refused 'takes `--trial`' proving_step contracts app "$work/app.rt" --trial

echo 'fn main() -> u8 ensures { result ≡ 8 } { high::status() } fn other() {}' > "$work/app.rt"
refused 'goal returns' theorem
mv "$work/errors" "$work/expected"
for options in '' '--only main' "$records" "$records --only main"; do
  refused 'goal returns' theorem --trial $options
  cmp "$work/errors" "$work/expected"
done

# A trial keeps what a file names, and what the selected functions lead to. Only a trial drops the rest.
echo 'fn main() -> u8 { 7 } fn other() {}' > "$work/app.rt"
echo 'from Rattle.app.crate.src use other' >> "$work/Lib.antt"
theorem --trial --only main

echo 'fn helper() -> u8 ensures { result ≡ unknown } { 7 } fn main() -> u8 { helper() } fn other() {}' > "$work/app.rt"
refused 'unknown' theorem --only main
mv "$work/errors" "$work/expected"
refused 'unknown' theorem --trial --only main
cmp "$work/errors" "$work/expected"
refused 'unknown' theorem --only other
theorem --trial --only other

# Unless it is told to leave them, a trial also proves what the chosen functions call.
echo 'fn helper() -> u8 ensures { result ≡ 8 } { 7 } fn main() -> u8 { helper() } fn other() {}' > "$work/app.rt"
refused 'goal returns' theorem --trial --only main
theorem --trial --only main --no-callees
refused 'goal returns' theorem --trial --only helper --no-callees
refused 'needs `--trial` and `--only`' theorem --only main --no-callees
refused 'needs `--trial` and `--only`' theorem --trial --no-callees
refused 'needs `--contracts`' proving_step theorem low "$work/low.rt" --trial $records
