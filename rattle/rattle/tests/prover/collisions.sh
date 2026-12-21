#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Each odd name here is chosen so that two paths have the same hash. The program is then refused for that,
# or is proved as under any other name.
source "$(dirname "$0")/steps.sh"
library=core

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
}

# prove CRATE SOURCE DEPENDENCY...
prove() {
  local interfaces=() contracts=() name
  for name in "${@:3}"; do
    interfaces+=(--interface "$work/$name.interface")
    contracts+=(--contracts "$work/$name.contracts")
  done

  echo "$2" > "$work/$1.rt"
  local source=("${interfaces[@]}" "$work/$1.rt")
  step interface "$1" "${source[@]}" &&
    proving_step contracts "$1" "${source[@]}" "${contracts[@]}" &&
    proving_step theorem "$1" "${source[@]}" "${contracts[@]}" --contracts "$work/$1.contracts" ${only:-}
}

# verdict DEPENDENCY...
verdict() {
  proving_step verdict app --fuel 0 --no-fallback $(printf "$work/%s.theorem " "$@" app)
}

refused() {
  if ! fails "$@" || ! grep -q "${words:-have the same hash}" "$work/errors"; then
    echo "expected a collision in: $*"
    cat "$work/errors"
    exit 1
  fi
}

step logic core "${logic[@]}"

# Takes a name, and prints a struct whose fields its contracts hide.
hidden() {
  echo "pub struct $1 { count: u8 } impl core::Model for $1 { ghost Value = { ℕ }; ghost $1 = { λ count. count }; }"
}

prove core '#[lang = "prelude"] pub mod prelude {} #[lang = "model"] pub trait Model {}'

# It has the id of app::seven, which would count as having no statement and go unproved.
prove lib "mod m { $(hidden z9o0aqstyhiW3B) }" core
refused prove app 'pub fn seven() -> u8 ensures { result ≡ 7 } { 8 }' core lib

# It has the id of lib::f, whose summary it would replace.
prove lib 'pub fn f() {}'
prove other 'trait ze9ihx0mt83xv {}'
refused prove app 'fn g() { lib::f() }' lib other

# These have the id of app::main. Only the verdict sees the second.
main='fn main() -> u8 { 7 }'
prove lib 'struct za7oL9xkKJhlU(u8);'
refused prove app "$main" lib

only='--only f' prove lib 'pub fn f() {} mod m { fn zkr2x_2sk25R15() {} }'
prove app "$main" lib
refused verdict lib

# So does this, in a crate with no main.
refused prove app 'fn z3c2eY1Z37E559(x: u8) requires { x ≡ 1 } {}'

# A definition about each has the hash of one about main, which would be hidden with it.
prove app "$(hidden z406y4ylBEP4P) $(hidden z11igOoTjctsnN) $main" core
verdict core

# It has the id of app::inner. Neither is an item, so only the ids that the theorems carry show that.
prove lib 'mod zIGIBCABk2qg1iR {}'
prove app "$main" lib
verdict lib
prove app "mod inner {} $main" lib
refused verdict lib

proving_step typing lib "$work/lib.theorem"
refused proving_step verdict app "$work/lib.typing" "$work/app.theorem"

# It has the id of a path that only the verdict's own step makes.
prove lib 'mod zEBEDEAB0fldpLr {}'
prove app "$main" lib
refused verdict lib
[[ ! -e $work/app.verdict ]]

# A name is looked for in each enum that a glob opens, and an import's in each module that re-exports one.
# Those paths would fill the log of ids.
long=$(printf 'x%.0s' $(seq 1500))
prove lib "$(for i in $(seq 160); do echo "pub enum E$i { V$i$long } pub use E$i::*;"; done)"
prove lib "$(for i in $(seq 160); do
  echo "mod m$i { mod inner { pub mod n$i$long {} } pub use self::inner::*; } use m$i::n$i$long;"
done)"

core=$(dirname "$0")/../../library/core
step interface core "$core/src/lib.rt"
proving_step contracts core "$core/src/lib.rt" $(find -L "$core/specs" -name '*.antt' -printf '--antt %P=%p\n') \
  $(find -L "$core/proofs" -path '*/proofs/Impls*.antt' -printf '--antt ../proofs/%P=%p\n')

# Its impl has the id of the Drop impl that f's future doesn't have.
refused prove app 'struct Linear; async fn pause() {} async fn f(it: Linear) { pause().await; let Linear = it; }
trait T {} struct zzc67wCl5GsOw; impl T for zzc67wCl5GsOw {}' core

# Each type's id is 90, which is one of the logic's own types'.
refused prove app 'pub struct z96bo0Y5RJu5t(u8);' core
refused prove app 'pub fn zeisEzx42O4D3() { let _nothing = || (); }' core

# Its crossing has the id of KEY's value, and would be stated in its place. A program has no contracts step.
cat > "$work/app.rt" << 'END'
const fn key() -> [u8; 3] { [1, 2, 3] }
const KEY: [u8; 3] = key();
extern "C" fn zBFDGHA7bBtwE9Z() {}
fn main() -> u8 ensures { result < length types.KEY } { 20 }
END
refused proving_step theorem app --interface "$work/core.interface" "$work/app.rt" --contracts "$work/core.contracts"

# What it returns has an impl with the id of that of app::one, and would make that one Loud.
prove side 'pub trait Speak { ghost number: { ℕ }; } impl Speak for u8 { ghost number = { 1 }; }
pub mod loud { pub impl super::Speak for u8 as Loud { ghost number = { 2 }; } }
pub trait Other {} impl Other for u8 {}' core
prove lib 'use side::loud::Loud; fn zLIGACANVNMPix8() -> impl side::Other + side::Speak { 1u8 }' core side
refused prove app 'pub fn one() -> impl side::Speak + Copy ensures { result-Speak.number ≡ 2 } { 1u8 }' core side lib

# The contracts have no value for PAIR. This static has that value's id, and would be stated in its place.
prove lib 'pub const PAIR: (u8, u8) = { let one = 1; (one, 2) };' core
refused prove app 'static zCDCBCAZeEVGCaP: (u8, u8) = (9, 9); pub fn first() -> u8 ensures { result ≡ 9 } { lib::PAIR.0 }' core lib

# The function has the id of the impl that `Shared` would have, if it listed `Send`.
refused prove forged '#[rust_path = "code"] extern "Rust" { type Shared; }
struct Wrapped(Shared); unsafe impl Send for Wrapped {} fn mfimdaayHGWIlki() {}' core
