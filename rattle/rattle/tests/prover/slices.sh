#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A verdict takes only what its program reaches of a sliced crate, and still checks all of that.
source "$(dirname "$0")/steps.sh"
library=lib

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

# Takes the number that `status` promises and returns.
write_library() {
  cat > "$work/lib.rt" << END
#[lang = "prelude"] pub mod prelude {}
pub trait Give { fn give(self) -> u8; }
struct Nine;
impl Give for Nine { fn give(self) -> u8 { let Nine = self; nine() } }
fn nine() -> u8 { 9 }
pub fn giver() -> impl Give { Nine }
pub fn status() -> u8 ensures { result ≡ $1 } { $1 }
static MARK: u64 = 0x7a7a7a7a7a7a7a7a;
pub fn mark() -> &'static u64 { &MARK }
pub fn through<T: Give>(it: T) -> u8 { it.give() }
pub trait Step { const BY: isize; }
impl Step for u8 { const BY: isize = -1; }
pub fn step<T: Step>() -> isize { T::BY }
pub mod raw {
    pub fn eight() -> u8 { 8 }
    pub struct Eight;
    impl crate::Give for Eight { fn give(self) -> u8 { let Eight = self; 8 } }
}
END
}

cat > "$work/Lib.antt" << 'END'
pub from native.List use lengths as default_tactic
END
proofs=(--antt "Lib.antt=$work/Lib.antt")

prove_library() {
  proving_step theorem lib --sliced --unproved-module raw --contracts "$work/lib.contracts" "${proofs[@]}" "$work/lib.rt"
}

# Takes the body of a `main` that claims to return 7.
verdict() {
  local source=(--interface "$work/lib.interface" --codegen-interface "$work/lib.codegen-interface" "$work/app.rt")
  echo "fn main() -> u8 ensures { result ≡ 7 } { $1 }" > "$work/app.rt"

  proving_step theorem app --contracts "$work/lib.contracts" "${proofs[@]}" "${source[@]}" &&
    proving_step verdict app "$work"/{lib,app}.theorem
}

fail() {
  echo "$1"
  exit 1
}

write_library 7
step logic lib "${logic[@]}"
step interface lib "$work/lib.rt"
step codegen-interface lib "$work/lib.rt"
proving_step contracts lib "$work/lib.rt"
prove_library
proving_step typing lib "$work/lib.theorem"

verdict 'lib::mark(); lib::status()'
grep -aq zzzzzzzz "$work/app.verdict" || fail "a static that main reaches is missing"

verdict 'lib::Give::give(lib::giver()); lib::status()'
! grep -aq zzzzzzzz "$work/app.verdict" || fail "a static that nothing reaches is linked"

proving_step verdict app --mir "$work"/{lib,app}.theorem
[ "$(head -c 4 "$work/app.verdict" | tr -d '\0')" != $'\x7fELF' ] || fail "--mir wrote an executable"
grep -aq lib::nine "$work/app.verdict" || fail "the MIR lacks a function that main reaches"
! grep -aq lib::MARK "$work/app.verdict" || fail "the MIR has a static that nothing reaches"

verdict 7

# A negative word's static needs wide pointers, though no function here does.
verdict 'lib::step::<u8>(); 7'

# Nothing in an unproved module may be reached, whether directly or through a bound.
for call in 'lib::raw::eight()' 'lib::through(lib::raw::Eight)'; do
  if ! fails verdict "$call; 7" || ! grep -q "lib::raw::.*theorem leaves out" "$work/errors"; then
    cat "$work/errors"
    fail "expected a refusal of $call"
  fi
done

# The library's theorem is now of another contract than the one that `main` relies on.
verdict 'lib::status()'
write_library 8
proving_step contracts lib "$work/lib.rt"
prove_library
if ! fails proving_step verdict app "$work"/{lib,app}.theorem || ! grep -q "one build" "$work/errors"; then
  cat "$work/errors"
  fail "expected a refusal of the changed contract"
fi


# A function that nothing reaches may use what has no theorem, if its crate is sliced.
echo '#[lang = "prelude"] pub mod prelude {}
#[lang = "drop"] pub trait Drop { fn drop(&mut self); }
pub fn proved() {}
pub mod rest { pub fn unproved() {} }' > "$work/lib.rt"
cat > "$work/mid.rt" << 'END'
pub fn seven() -> u8 { 7 }
pub fn calls() { lib::rest::unproved() }
pub fn calls_that() { calls() }
static POINTER: fn() = lib::rest::unproved;
pub fn points() -> &'static fn() { &POINTER }
static TWIN: fn() = lib::proved;
pub fn points_well() -> &'static fn() { &TWIN }
pub trait Two { fn used(&self) -> u8; fn unused(&self); }
pub struct Both;
impl Two for Both { fn used(&self) -> u8 { 7 } fn unused(&self) { lib::rest::unproved() } }
pub static BOTH: Both = Both;
pub fn through<T: Two>(it: &T) -> u8 { it.used() }
pub struct Loud;
impl lib::Drop for Loud { fn drop(&mut self) { lib::rest::unproved() } }
pub fn discard<T: lib::Drop>(_it: T) {}
END

for it in interface codegen-interface; do
  step $it lib "$work/lib.rt"
done
proving_step contracts lib "$work/lib.rt"
proving_step theorem lib --sliced --unproved-module rest --contracts "$work/lib.contracts" "$work/lib.rt"

on_lib=(--interface "$work/lib.interface" --codegen-interface "$work/lib.codegen-interface")
for it in interface codegen-interface; do
  step $it mid "${on_lib[@]}" "$work/mid.rt"
done
on_lib+=(--contracts "$work/lib.contracts")
proving_step contracts mid "${on_lib[@]}" "$work/mid.rt"
on_lib+=(--contracts "$work/mid.contracts")

# Takes the body of a `main` that uses `mid`.
verdict_over_mid() {
  echo "fn main() -> u8 { $1 }" > "$work/app.rt"
  proving_step theorem app "${on_lib[@]}" --interface "$work/mid.interface" \
    --codegen-interface "$work/mid.codegen-interface" "$work/app.rt"
  proving_step verdict app "$work"/{lib,mid,app}.theorem
}

# refused MESSAGE BODY
refused() {
  if ! fails verdict_over_mid "$2" || ! grep -qF -- "$1" "$work/errors"; then
    cat "$work/errors"
    fail "expected the refusal: $1"
  fi
}

proving_step theorem mid --sliced "${on_lib[@]}" "$work/mid.rt"
verdict_over_mid 'mid::seven()'
refused 'needs `lib::rest::unproved`' 'mid::calls(); 7'
refused 'needs `lib::rest::unproved`' 'mid::calls_that(); 7'
refused 'needs `lib::rest::unproved`' 'mid::through(&mid::BOTH)'
refused 'needs `lib::rest::unproved`' 'mid::discard(mid::Loud); 7'

# The search that words those errors doesn't read statics, so only antt refuses this one.
refused 'in `Rattle.mid.crate.link`' 'mid::points(); 7'
verdict_over_mid 'mid::points_well(); 7'

proving_step theorem mid "${on_lib[@]}" "$work/mid.rt"
refused '`mid` uses it' 'mid::seven()'

# A slice that takes a lower one's Copy struct also needs what its private fields hold.
cat > "$work/lib.rt" << 'END'
#[lang = "prelude"] pub mod prelude {}
#[lang = "copy"] pub trait Copy {}
struct A { a: u8 }
impl Copy for A {}
pub struct ByRef<'a> { it: &'a A }
impl<'a> Copy for ByRef<'a> {}
pub struct ByPointer { it: *const A }
impl Copy for ByPointer {}
pub struct ByFn { it: fn(A) }
impl Copy for ByFn {}
END
cat > "$work/mid.rt" << 'END'
pub fn by_ref(_it: lib::ByRef<'_>) {}
pub fn by_pointer(_it: lib::ByPointer) {}
pub fn by_fn(_it: lib::ByFn) {}
END

for crate in lib mid; do
  for it in interface codegen-interface contracts; do
    below=()
    [ $crate = lib ] || below=(--interface "$work/lib.interface" --codegen-interface "$work/lib.codegen-interface")
    if [ $it != contracts ]; then
      step $it $crate "${below[@]}" "$work/$crate.rt"
    elif [ $crate = lib ]; then
      proving_step $it lib "$work/lib.rt"
    else
      proving_step $it mid "${below[@]}" --contracts "$work/lib.contracts" "$work/mid.rt"
    fi
  done
done
proving_step theorem lib --sliced --contracts "$work/lib.contracts" "${proofs[@]}" "$work/lib.rt"
proving_step theorem mid --sliced "${on_lib[@]}" "${proofs[@]}" "$work/mid.rt"

on_both=(--interface "$work/mid.interface" --codegen-interface "$work/mid.codegen-interface" "${on_lib[@]}")
for it in "by_ref:ByRef<'_>" by_pointer:ByPointer by_fn:ByFn; do
  echo "fn pass(it: lib::${it#*:}) { mid::${it%:*}(it) } fn main() -> u8 { 7 }" > "$work/app.rt"
  proving_step theorem app "${on_both[@]}" "${proofs[@]}" "$work/app.rt"
  proving_step verdict app "$work"/{lib,mid,app}.theorem
done
