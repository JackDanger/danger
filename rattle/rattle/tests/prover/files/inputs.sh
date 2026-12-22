#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Run by hand, a step refuses a proof that was made with other options, and a verdict refuses one that
# read an old interface.
source "$(dirname "$0")/../steps.sh"
library=lib
failed=0

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic"
}

# Each of these takes more options.
make_interfaces() {
  step interface lib "$work/lib.rt" "$@"
  step codegen-interface lib "$work/lib.rt" "$@"
}

prove_lib() {
  proving_step contracts lib "$work/lib.rt" "$@"
  proving_step theorem lib "$work/lib.rt" --contracts "$work/lib.contracts" "$@"
}

prove_app() {
  proving_step theorem app "$work/app.rt" --interface "$work/lib.interface" \
    --codegen-interface "$work/lib.codegen-interface" --contracts "$work/lib.contracts" "$@"
}

verdict() {
  proving_step verdict app "$work"/{lib,app}.theorem "$@"
}

# refused CASE MESSAGE COMMAND...
refused() {
  if ! fails "${@:3}"; then
    echo "NOT REFUSED $1"
    failed=1
  elif ! grep -qE -- "$2" "$work/errors"; then
    echo "OTHER ERROR $1: $(head -n 2 "$work/errors")"
    failed=1
  fi
}

library() {
  echo "#[lang = \"prelude\"] pub mod prelude {} $1" > "$work/lib.rt"
}

# edit BEFORE AFTER APP, where the app exits with 2 over the edited library.
edit() {
  local status=0
  echo "$3" > "$work/app.rt"
  library "$1"
  make_interfaces
  library "$2"
  prove_lib
  prove_app
  refused "an old interface of: $2" 'read an interface of .lib.' verdict
  refused "the same, turned" 'read an interface of .lib.' proving_step verdict app "$work"/{app,lib}.theorem

  make_interfaces
  prove_app
  verdict
  "$work/app.verdict" || status=$?
  [[ $status == 2 ]]
}

step logic lib "${logic[@]}"

item='#[macro_export] macro_rules! status { () => { 1 }; }'
edit "$item" "${item/1/2}" 'fn main() -> u8 { lib::status!() }'

item='pub const STATUS: u8 = 1;'
edit "$item" "${item/1/2}" 'fn main() -> u8 { lib::STATUS }'

# Only the codegen interface has this body.
item='pub const fn status() -> u8 { 1 }'
edit "$item" "${item/1/2}" 'const STATUS: u8 = lib::status(); fn main() -> u8 { STATUS }'

# A new method takes the call from the trait's.
item='pub struct It;'
edit "$item" "$item impl It { pub fn status() -> u8 { 2 } }" \
  'trait Status { fn status() -> u8; } impl Status for lib::It { fn status() -> u8 { 1 } }
  fn main() -> u8 { lib::It::status() }'

# An edit to an ordinary body leaves the interfaces and the app's theorem current.
echo 'fn main() -> u8 { lib::status() }' > "$work/app.rt"
library 'pub fn status() -> u8 { 1 }'
make_interfaces
prove_lib
prove_app
library 'pub fn status() -> u8 { let status = 2; status }'
prove_lib
verdict

for option in '--feature CRATE/fast' '--env CRATE/MODE=fast' '--no-debug-assertions CRATE' '--edition CRATE/2021'; do
  for_lib=${option/CRATE/lib} for_app=${option/CRATE/app}
  prove_lib $for_lib
  refused "a step above $for_lib" 'made with another .* for .lib.' prove_app
  prove_app $for_lib
  refused "a verdict with $for_app" 'made with another .* for .app.' verdict $for_lib $for_app
  verdict $for_lib
done

prove_lib --feature lib/a --feature lib/b --env lib/A=1 --env lib/B=2
prove_app --env lib/B=2 --env lib/A=1 --feature lib/b --feature lib/a
refused 'another value' 'made with another' prove_app --feature lib/a --feature lib/b --env lib/A=1 --env lib/B=3

# A build that keeps the library current is trusted for both.
prove_lib --feature lib/fast --untracked
prove_app
verdict

exit $failed
