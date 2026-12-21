#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Links crates that define what a crate below them declares, and checks what the verdict refuses.
source "$(dirname "$0")/steps.sh"
library=core,global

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

  echo "${mark-#![total]} $2" > "$work/$1.rt"
  local source=("${interfaces[@]}" "$work/$1.rt")
  step interface "$1" "${source[@]}" &&
    proving_step contracts "$1" "${source[@]}" "${contracts[@]}" ${specs:-} &&
    proving_step theorem "$1" "${source[@]}" "${contracts[@]}" --contracts "$work/$1.contracts" ${sliced:-} ${proofs:-} &&
    proving_step typing "$1" "${contracts[@]}" "$work/$1.theorem"
}

# verdict DEPENDENCY...
verdict() {
  proving_step verdict app --fuel 0 --no-fallback $(printf "$work/%s.typing " "$@" app)
}

# refused DEPENDENCIES WORDS...
refused() {
  if ! fails verdict $1; then
    echo "expected no verdict with: $1"
    cat "$work/errors"
    exit 1
  fi
  for words in "${@:2}"; do
    grep -qF -- "$words" "$work/errors" || { echo "expected: $words"; cat "$work/errors"; exit 1; }
  done
}

step logic core "${logic[@]}"

prove low 'unsafe extern "Rattle" { pub safe fn f() -> u8; pub safe fn g() -> u8; } pub fn own() -> u8 { g() }'
prove user 'pub fn call() -> u8 { low::f() } pub fn one() -> u8 { 1 }' low
prove gives '#[unsafe(defines(low::g))] fn g() -> u8 { 2 }' low
defines='fn main() -> u8 { user::call() } #[unsafe(defines(low::f))] fn f() -> u8'

# The declaring crate calls one, which a library defines.
prove app "$defines { low::own() }" low user gives
verdict low user gives
refused 'low user' '`low::extern-g`' 'no crate defines'

prove app "$defines { step() } fn step() -> u8 { user::call() }" low user gives
refused 'low user gives' 'in `app`, `low::extern-f`' 'uses `app::step`' 'uses `user::call`' \
  'in `user`, `user::call`' 'uses `low::extern-f`'

# A crate that defines nothing is linked whole.
prove app "$defines { user::one() }" low user gives
refused 'low user gives' 'uses `user::one`' 'in `user`, `user::call`'

prove app "$defines { 3 } #[unsafe(defines(low::g))] fn g() -> u8 { 4 }" low user
verdict low user
refused 'low user gives' '`gives` and `app` both define `low::extern-g`'

# So it is if a theorem leaves one of them out.
proofs='--unproved-module m' prove skips 'mod m { #[unsafe(defines(low::g))] fn g() -> u8 { 5 } }' low
refused 'low user skips' '`skips` and `app` both define `low::extern-g`'

for name in low user gives app; do
  step mir $name $(printf -- "--interface $work/%s.interface " low user | sed "s#--interface $work/$name.*##") "$work/$name.rt"
done
if ! fails step interpret app "$work"/{low,user,gives,app}.mir || ! grep -q 'defined twice' "$work/errors"; then
  echo "expected a second body to be refused"
  exit 1
fi

# One definition calls a crate that calls another, and the two share a function.
both="$defines { low::own() & shared() } #[unsafe(defines(low::g))] fn g() -> u8"
prove app "$both { shared() } fn shared() -> u8 { 4 }" low user
verdict low user

prove app "$both { shared() } fn shared() -> u8 { low::own() }" low user
refused 'low user' 'in `app`, `low::extern-g`' 'in `app`, `app::shared`' 'in `low`, `low::own`'

prove app "$both { user::call() } fn shared() -> u8 { 4 }" low user
refused 'low user' 'in `app`, `low::extern-f`' 'in `app`, `low::extern-g`' 'in `user`, `user::call`'

# unprovable WORDS SOURCE DEPENDENCY...
unprovable() {
  if ! fails prove app "${@:2}" || ! grep -qF -- "$1" "$work/errors"; then
    echo "expected an error with: $1"
    cat "$work/errors"
    exit 1
  fi
}

# A definition is named after the crate that declares it, and is in the module where it is written.
prove other 'unsafe extern "Rattle" { pub safe fn f() -> u8; #[partial] pub safe fn endless(); }
pub mod m { unsafe extern "Rattle" { pub safe fn zero() -> u8 ensures { result ≡ 0 }; } }'
prove app "$defines { 1 } #[unsafe(defines(other::f))] fn f() -> u8 { 2 }" low user gives other
verdict low user gives other
wrong='#[unsafe(defines(other::m::zero))] fn zero() -> u8 { 1 }'
proofs='--unproved-module m' prove app "$defines { 1 } mod m { $wrong }" low user other
proofs='--unproved-module m' unprovable other-m-extern-zero "$defines { 1 } $wrong mod m { fn g() {} }" low user other
unprovable 'marked `total`' "$defines { 1 } #[unsafe(defines(other::endless))] fn endless() { loop {} }" low user other

# A declaration claims nothing that its definition isn't asked to prove.
triple='partial (λ _. any_effects) (λ _. ⊤) run (λ _ _. ⊤)'
prove claims "unsafe extern \"Rattle\" { #[partial] pub safe fn less() spec { λ run. $triple };
#[partial] pub safe fn more() spec { λ run. $triple × terminates run }; }"
mark= prove app '#[unsafe(defines(claims::less))] fn f() { loop {} }' claims
mark= unprovable claims-extern-more-spec-by_hand '#[unsafe(defines(claims::more))] fn f() { loop {} }' claims
unprovable 'takes the place of' "unsafe extern \"Rattle\" { pub safe fn f() spec { λ run. $triple }; }"

# The defining crate's table of allowances covers its definitions, but for the allocator's.
prove quiet 'unsafe extern "Rattle" { pub safe fn f() spec { λ run. limited_to (λ _. no_effects) this-clauses run }; }'
prove global 'unsafe extern "Rattle" { pub safe fn f(); }'
echo 'pub mod Allows' > "$work/specs.antt"
# table LINE...
table() {
  printf '%s\n' 'from Prim.Native.String use String' 'from std.List use List, [], ◌∷◌' \
    'from RattleDescriptions.Mode use Allowance, no_more, unrestricted' \
    'from RattleGenerated.Prelude.Allowed use calls_named' \
    'abbrev pub allowances {𝓁} : List (String × Allowance {𝓁})' 'allowances = [' "$@" ']' > "$work/table.antt"
}
specs="--antt Lib.antt=$work/specs.antt --antt Allows.antt=$work/table.antt"
table '  ("", no_more),'
unprovable 'limits this to `no_more`' "$defines { 1 }" low user
prove app '#[unsafe(defines(quiet::f))] fn f() {} #[unsafe(defines(global::f))] fn g() {}' quiet global
table '  ("m", no_more),'
unprovable 'no function to limit' 'mod m { #[unsafe(defines(global::f))] fn g() {} }' global
table '  ("", no_more),' '  ("m", unrestricted),'
prove app 'mod m { #[unsafe(defines(low::f))] fn f() -> u8 { 1 } }' low
table '  ("", calls_named [ "write" ]),'
prove writes 'unsafe extern "Rattle" { pub safe fn f(); }'
specs=
prove app '#[unsafe(defines(writes::f))] fn f() {}' writes

# Each layer inherits a default, which has no MIR for its impl.
prove app 'trait Two { fn one(&self) -> u8; fn two(&self) -> u8 { self.one() } }
struct Inner(u8); struct Outer(Inner);
impl Two for Inner { fn one(&self) -> u8 { self.0 } }
impl Two for Outer { fn one(&self) -> u8 { self.0.two() } }
static INNER: Inner = Inner(1); static OUTER: Outer = Outer(Inner(2));
#[unsafe(defines(low::f))] fn f() -> u8 { INNER.two() }
fn main() -> u8 { user::call() & OUTER.two() }' low user gives
verdict low user gives

# Two definitions call an inherited method, which waits for a third.
prove app 'trait Two { fn one(&self) -> u8; fn two(&self) -> u8 { self.one() } }
struct It(u8); impl Two for It { fn one(&self) -> u8 { low::own() } } static IT: It = It(1);
#[unsafe(defines(low::f))] fn f() -> u8 { IT.two() } #[unsafe(defines(other::f))] fn f() -> u8 { IT.two() }
#[unsafe(defines(low::g))] fn g() -> u8 { IT.0 } fn main() -> u8 { user::call() & other::f() }' low user other
verdict low user other

# A crate calls a method that a library's impl inherits, while that library's upper layer waits for `g`.
prove shape 'pub trait Three { fn one(&self) -> u8; fn two(&self) -> u8 { self.one() } fn three(&self) -> u8 { self.one() } }'
prove both 'use shape::Three; pub struct It(pub u8); impl Three for It { fn one(&self) -> u8 { self.0 } } static IT: It = It(1);
#[unsafe(defines(low::f))] fn f() -> u8 { IT.two() } pub fn later() -> u8 { low::g() }' low shape
prove third 'use shape::Three; pub fn of(it: &both::It) -> u8 { it.three() }' low shape both
prove app 'static IT: both::It = both::It(2); fn main() -> u8 { third::of(&IT) }
#[unsafe(defines(low::g))] fn g() -> u8 { 4 }' low shape both third
verdict low shape both third

# The definition calls machine code.
cat > "$work/specs.antt" <<'END'
from RattleAssembly.Body use Body
from RattleAssembly.Notation use ret
from std.List use [], ◌∷◌

abbrev pub body : Body
body = record { code = [ ret ]; Claims = Unit }
END
cat > "$work/proofs.antt" <<'END'
from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
use Rattle.app.crate.assembly as assembly
from RattleAssembly.Machine use returns
from std.Path use refl

pub idle-asm-by_hand {𝓁} : assembly.idle {𝓁}
idle-asm-by_hand _ _ _ _ = record {
  result = tt;
  left = tt;
  is_valid = (tt, tt);
  is_allowed = tt;
  is_only = λ _ _ _ _. (refl, refl);
  computes = record { floats_fit = omega; runs = λ _ _. returns (refl, tt, tt) };
}
END
specs="--antt Lib.antt=$work/specs.antt" proofs="--antt Lib.antt=$work/proofs.antt" prove app \
  "$defines { idle(0); 5 } asm fn idle(_x: u64) for \"x86-64-v3\" { specs.body } {}" low user gives
verdict low user gives

# A slice may go below one that the build lists first, and needs a definition only if it reaches the call.
sliced=--sliced
prove low 'unsafe extern "Rattle" { pub safe fn f() -> u8; pub safe fn g() -> u8; } pub fn own() -> u8 { g() }'
prove user 'pub fn call() -> u8 { low::f() }' low
prove helper 'pub fn one() -> u8 { 1 }' low user
if ! fails prove gives '#[unsafe(defines(low::g))] fn g() -> u8 { 2 }' low || ! grep -q sliced "$work/errors"; then
  echo "expected a sliced definition to be refused"
  exit 1
fi

sliced=
prove app "$defines { helper::one() }" low user helper
verdict low user helper

# The declaring crate's own callers need the type alive too.
prove low 'unsafe extern "Rattle" { pub type Held; pub safe fn f() -> u8; } pub fn own() -> u8 { f() }'

# A program that passes its own impl to generic code needs no definition for the library's impl.
sliced=--sliced
prove low 'unsafe extern "Rattle" { pub type Held; pub safe fn f() -> u8; }'
prove user 'pub trait Source { fn take(&self) -> u8; } #[uses(low::Held)] pub struct Usual;
impl Source for Usual { fn take(&self) -> u8 { low::f() } }
pub fn take_from<A: Source>(from: &A) -> u8 { from.take() }' low

sliced=
own='struct Own(u8); impl user::Source for Own { fn take(&self) -> u8 { self.0 } } static OWN: Own = Own(7);'
prove app "$own fn main() -> u8 { user::take_from(&OWN) }" low user
verdict low user

# Nor does one with machine code.
specs="--antt Lib.antt=$work/specs.antt" proofs="--antt Lib.antt=$work/proofs.antt" prove app \
  "$own fn main() -> u8 { idle(0); user::take_from(&OWN) } asm fn idle(_x: u64) for \"x86-64-v3\" { specs.body } {}" low user
verdict low user

# One that passes the library's impl does.
prove app 'static USUAL: user::Usual = user::Usual; fn main() -> u8 { user::take_from(&USUAL) }' low user
refused 'low user' '`low::extern-f`' 'no crate defines'

# Every crate knows a linked type's layout, and a program that uses it has to define the type once.
cp "$(dirname "$0")/../language/linked/low/specs/Lib.antt" "$work/specs.antt"
held='#[unsafe(defines(low::Held))] type Held = u8;'
for sliced in --sliced ''; do
  specs="--antt Lib.antt=$work/specs.antt" prove low 'unsafe extern "Rattle" { pub type Held; }
pub enum Maybe { No, Yes(Held) } pub static NO: Maybe = Maybe::No; pub fn wrap(it: Held) -> Maybe { Maybe::Yes(it) }'
  prove user 'pub fn pass(it: low::Held) -> low::Maybe { low::wrap(it) }
pub fn has() -> u8 { match &low::NO { low::Maybe::No => 0, low::Maybe::Yes(_) => 1 } }' low

  sliced=
  prove gives "$held" low
  prove app 'fn again(it: low::Held) -> low::Maybe { user::pass(it) } fn main() -> u8 { user::has() }' low user
  verdict low user gives
  refused 'low user' '`low::extern-Held`' 'no crate defines'
done

prove app "$held fn main() -> u8 { user::has() }" low user
verdict low user
refused 'low user gives' '`gives` and `app` both define `low::extern-Held`'

# A definition uses the layout of a type that its own crate declares.
prove other 'unsafe extern "Rattle" { pub safe fn f() -> u8; }'
specs="--antt Lib.antt=$work/specs.antt" prove low 'pub mod m { unsafe extern "Rattle" { pub type Held; } } pub use m::Held;
enum Maybe { No, Yes(Held) } static NO: Maybe = Maybe::No;
#[unsafe(defines(other::f))] fn f() -> u8 { match &NO { Maybe::No => 0, Maybe::Yes(_) => 1 } }' other
prove app "$held fn main() -> u8 { other::f() }" other low
verdict other low
