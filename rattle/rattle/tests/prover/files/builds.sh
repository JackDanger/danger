#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A verdict refuses theorems that aren't from one build, and an author can't name what only a theorem shows.
source "$(dirname "$0")/../steps.sh"
library=lib

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

# prove CRATE SOURCE DEPENDENCY...
prove() {
  local source=("$work/$1.rt") below=() name
  echo "$2" > "$work/$1.rt"
  for name in "${@:3}"; do
    source+=(--interface "$work/$name.interface")
    below+=(--contracts "$work/$name.contracts")
  done
  step interface "$1" "${source[@]}"
  proving_step contracts "$1" "${source[@]}" "${below[@]}"
  proving_step theorem "$1" "${source[@]}" "${below[@]}" --contracts "$work/$1.contracts" \
    --antt "Lib.antt=$work/Lib.antt" $sliced
}

prove_app() {
  proving_step theorem app "$work/app.rt" --antt "Lib.antt=$work/Lib.antt" "$@" \
    --interface "$work/lib.interface" --contracts "$work/lib.contracts" \
    --interface "$work/high.interface" --contracts "$work/high.contracts"
}

# refused MESSAGE COMMAND...
refused() {
  if ! fails "${@:2}" || ! grep -qF -- "$1" "$work/errors" || [[ -e $work/app.verdict ]]; then
    echo "expected an error with: $1"
    cat "$work/errors"
    exit 1
  fi
}

step logic lib "${logic[@]}"
echo 'pub from native.List use lengths as default_tactic' > "$work/Lib.antt"
echo 'fn main() -> u8 ensures { result ≡ 7 } { high::status() }' > "$work/app.rt"

for sliced in '' --sliced; do
  prove lib '#[lang = "prelude"] pub mod prelude {}'
  prove low 'pub fn status() -> u8 ensures { result ≡ 8 } { 8 }' lib
  mv "$work/low.theorem" "$work/other.theorem"
  prove low 'pub fn status() -> u8 ensures { result ≡ 7 } { 7 }' lib
  prove high 'pub fn status() -> u8 ensures { result ≡ 7 } { low::status() }' lib low
  prove_app

  proving_step verdict app "$work"/{lib,low,high,app}.theorem
  refused 'one build' proving_step verdict app "$work"/{lib,other,high,app}.theorem
  refused 'one build' proving_step verdict app "$work"/{lib,high,app}.theorem
  refused 'one build' proving_step verdict app "$work"/{low,high,app}.theorem
  refused 'Rattle-low-crate' proving_step verdict app "$work"/{lib,other,low,high,app}.theorem
  refused 'Rattle-low-crate' proving_step verdict app "$work"/{lib,low,other,high,app}.theorem
done

for library in code gathered items link private proofs src; do
  echo "use Rattle.high.crate.$library as hidden" > "$work/specs.antt"
  refused 'not found' prove_app --spec "Lib.antt=$work/specs.antt"
done

# A theorem that leaves out `main` gives no verdict, and the error says why.
echo 'fn other() {} fn main() -> u8 ensures { result ≡ 8 } { high::status() }' > "$work/app.rt"
prove_app --only other
refused 'in `Program`' proving_step verdict app "$work"/{lib,low,high,app}.theorem
