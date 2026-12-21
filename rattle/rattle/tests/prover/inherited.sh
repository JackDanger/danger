#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Verdicts for impls that inherit a default body, from their own crate or another, sliced or whole.
source "$(dirname "$0")/steps.sh"
library=lib

proving_step() {
  step "$@" "${logic[@]}" --checked-logic "$work/lib.logic" --untracked
}

cat > "$work/lib.rt" << 'END'
#[lang = "prelude"] pub mod prelude {}

pub trait Give {
    fn give(&self) -> u8;
    #[total] fn again(&self) -> u8 { self.give() }
}

impl Give for bool { #[total] fn give(&self) -> u8 { 1 } }
impl<T: Give> Give for &T { fn give(&self) -> u8 { T::again(*self) } }

pub trait Large<level l> logic l {
    ghost gives: { Self → Type l } = { λ _. Unit {l} };
    fn touch(&self) ensures { gives self.now } {}
}
END

cat > "$work/app.rt" << 'END'
use lib::{Give, Large};

impl Give for Own { #[total] fn give(&self) -> u8 { 7 } }
impl Large for Own {}
pub struct Own;

fn through<T: Give>(it: &T) -> u8 { it.again() }
#[total] fn known(it: &Own) -> u8 { true.again(); it.again() }

fn main() -> u8 {
    let own = Own;
    own.touch();
    let status = through(&&true) & through(&own) & known(&own);
    let Own = own;
    status
}
END

echo 'pub from native.List use lengths as default_tactic' > "$work/Lib.antt"
proofs=(--antt "Lib.antt=$work/Lib.antt")
app=(--interface "$work/lib.interface" --codegen-interface "$work/lib.codegen-interface" "$work/app.rt")

step logic lib "${logic[@]}"
step interface lib "$work/lib.rt"
step codegen-interface lib "$work/lib.rt"
proving_step contracts lib "$work/lib.rt"
proving_step theorem app --contracts "$work/lib.contracts" "${proofs[@]}" "${app[@]}"

for sliced in "" --sliced; do
  proving_step theorem lib $sliced --contracts "$work/lib.contracts" "${proofs[@]}" "$work/lib.rt"
  proving_step verdict app "$work"/{lib,app}.theorem
done
