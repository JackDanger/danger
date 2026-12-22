#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A body may mention something that has no statement in the logic. Its author is told what that is.
source "$(dirname "$0")/steps.sh"
library=lib

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic"
}

cat > "$work/Lib.antt" << 'END'
pub from RattleOwnership.Formula use ftrue
pub from RattleOwnership.Model use Model
pub from RattleOwnership.Ends use Ends
END

cat > "$work/lib.rt" << 'END'
#[lang = "prelude"] pub mod prelude {}
#[lang = "non_null"] pub struct NonNull<T>;
#[lang = "ref_dyn"] pub struct RefDyn<'a, D>(NonNull<u8>, NonNull<()>);
#[lang = "maybe_uninit"] pub struct MaybeUninit<T>;
#[lang = "owns"] pub unsafe trait Owns {}

pub struct WithGhosts(u8);

unsafe impl<level l> Owns for WithGhosts logic l {
    ghost holds: { specs.Ends → specs.Model → Type l };
    ghost Value = { ℕ };
    ghost decode = { λ _ _. 0 };
    ghost definition = {
        record { owned = λ _ _. specs.ftrue; lent = λ _ _ _. specs.ftrue; pinned = None }
    };
}

pub trait HasOutput { type Output; }
impl HasOutput for u8 { type Output = WithGhosts; }

pub trait Endless { type Next: Endless; }
impl Endless for u8 { type Next = u8; }
pub fn endless<T: Endless>() {}

pub fn nothing() -> MaybeUninit<u8> { nothing() }
END

step logic lib "${logic[@]}"
step interface lib "$work/lib.rt"
proving_step contracts lib --antt "Lib.antt=$work/Lib.antt" "$work/lib.rt"

# Takes a crate's source, and the theorem step's options.
prove() {
  local source=(--interface "$work/lib.interface" --contracts "$work/lib.contracts" "$work/app.rt")
  echo "$1" > "$work/app.rt"
  proving_step contracts app "${source[@]}" &&
    proving_step theorem app "${source[@]}" --contracts "$work/app.contracts" "${@:2}"
}

# Takes a crate's source, the words that the error has, and those options.
told() {
  if ! fails prove "$1" "${@:3}" || ! grep -qF "$2" "$work/errors"; then
    echo "expected an error with: $2"
    cat "$work/errors"
    exit 1
  fi
}

refused() {
  told "$1" "no proof can be generated yet for $2"
}

# In an unproved module a function may have such a signature, and then only proved callers are refused.
raw='pub mod raw {
  pub fn pass<T>(it: lib::MaybeUninit<T>) -> lib::MaybeUninit<T> { it }
  pub fn nothing() -> lib::MaybeUninit<u8> { nothing() }
}'
prove "$raw pub trait A { fn a(&self); } pub fn f<T: A>(it: &T) { it.a() }" --unproved-module raw
proving_step typing app --contracts "$work/lib.contracts" "$work/app.theorem"
told "$raw" "proofs don't support a type here"
told "$raw fn f() { raw::nothing(); }" 'a proved function uses `app::raw::nothing`' --unproved-module raw
told "${raw/ \{ it \}/ always \{ ⊥ \} \{ it \}}" 'app.rt:2' --unproved-module raw
told 'fn f() { lib::nothing(); }' 'a proved function uses `lib::nothing`'
told 'fn f() { lib::endless::<u8>() }' 'a proved function uses `lib::endless`'

# The contracts step speaks of such an item only if an error is about it.
told "$raw pub fn f(n: u8) requires { typo } {}" 'is not in scope'
if grep -qF "proofs don't support" "$work/errors"; then
  cat "$work/errors"
  exit 1
fi
told 'pub struct S(pub lib::MaybeUninit<u8>); pub fn f() requires { types.S } {}' "proofs don't support"

refused 'fn g<T>() {} fn f() { g::<lib::MaybeUninit<u8>>() }' 'a function that uses a `MaybeUninit`'
told 'fn g<T: lib::HasOutput>() {} fn f() { g::<u8>() }' 'given WithGhosts-ghosts'
refused "trait Source { type Item; } trait Fam { type Of<X>: Source<Item = u8>; } struct W<T: Source>(T);
trait Plain { type Of<X>; fn put<X>(&self, x: X) -> Self::Of<X>; fn take<X>(&self, x: Self::Of<X>) -> X; }
fn wrap<G: Plain, X>(g: &G, x: X) -> G::Of<X> { g.put(x) }
fn open<G: Plain, X>(g: &G, x: G::Of<X>) -> X { g.take(x) }
fn f<'a, F: Fam, G: Plain>(g: &G, w: F::Of<&'a u8>) -> F::Of<&'a u8> {
    let W(x) = open::<G, W<F::Of<&'a u8>>>(g, wrap(g, W(w)));
    x
}" 'a type that keeps a bound with lifetimes'

# A `dyn` has other members and types for a bound than an impl has, so this law would be false of it.
law() {
  echo "pub trait Weigh { type Unit; ghost weight: { Self → ℕ } = { λ _. 0 }; }
impl Weigh for u8 { type Unit = (); ghost weight = { λ _. 1 }; }
pub trait Base<T: Weigh> { ghost heavy: { T → ℕ } = { T-Weigh.weight }; }
pub trait Make<T: Weigh>: Base<T> { ghost law: { ℕ → Option ($1) } = { λ _. None }; fn make(&self); }
pub fn f(it: &&dyn Make<u8>) {}"
}

told "$(law '(it : T) → T-Weigh.weight it ≡ 1')" 'bounds a type other than'
told "$(law '(it : T) → Self-Base.heavy it ≡ 1')" 'bounds a type other than'
told "$(law '(one other : T-Unit) → one ≡ other')" 'bounds a type other than'
prove "$(law '(it : T) → it ≡ it')"

# A type, a trait or an impl in an unproved module may be unsupported too. It costs only its users their proofs.
cat > "$work/lib.rt" << 'END'
#[lang = "prelude"] pub mod prelude {}
#[lang = "maybe_uninit"] pub struct MaybeUninit<T>;

pub fn seven() -> u8 { 7 }
pub trait Has { type Of; fn count() -> u8; }
impl Has for u16 { type Of = u8; fn count() -> u8 { 2 } }
pub fn count<T: Has>() -> u8 { T::count() }

pub mod raw {
  pub struct Buffer(crate::MaybeUninit<u8>, pub u8);
  pub struct Holder(pub Buffer);
  impl crate::Has for u8 { type Of = Holder; fn count() -> u8 { 1 } }

  pub trait Fill { fn fill(room: crate::MaybeUninit<u8>) -> crate::MaybeUninit<u8>; }
  impl Fill for u8 { fn fill(room: crate::MaybeUninit<u8>) -> crate::MaybeUninit<u8> { room } }
  pub fn pass(it: Holder) -> Holder { it }
}
END
for it in interface codegen-interface; do
  step $it lib "$work/lib.rt"
done
proving_step contracts lib "$work/lib.rt"
proving_step theorem lib --unproved-module raw --contracts "$work/lib.contracts" "$work/lib.rt"

prove 'fn main() -> u8 { lib::seven() | lib::count::<u16>() }' --codegen-interface "$work/lib.codegen-interface"
proving_step verdict app "$work"/{lib,app}.theorem

needs='this needs `lib::raw::'
told 'pub struct Mine(lib::raw::Holder);' "$needs"
told 'pub fn f(it: lib::raw::Holder) -> lib::raw::Holder { it }' "$needs"
told 'fn g<T>() {} fn f() { g::<lib::raw::Holder>() }' "$needs"
told 'fn f() -> u8 { lib::count::<u8>() }' "$needs"
told 'fn f<T: lib::raw::Fill>() {}' 'this needs `lib::raw::Fill'
prove 'mod rest { pub struct Mine(lib::raw::Holder); }' --unproved-module rest
told 'mod rest { pub struct Mine(lib::MaybeUninit<u8>); }' "proofs don't support a type here"
told 'mod rest { pub struct Mine(lib::MaybeUninit<u8>); } struct Outer(rest::Mine);' \
  'this needs `app::rest::Mine`' --unproved-module rest
