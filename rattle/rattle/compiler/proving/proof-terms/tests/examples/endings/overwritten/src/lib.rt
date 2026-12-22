// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A write ends each `&mut` inside the value that it replaces.

pub struct Holder<'a> {
    counter: Option<&'a mut u8>,
    rest: &'a mut [u8],
    size: u8,
    ghost is_small: { size < 9 },
}

fn release(holder: &mut Holder<'_>)
    ensures { elim holder.old.counter [ Some it ↦ it.new ≡ it.old | None ↦ ⊤ ] }
{
    holder.counter = None;
}

fn point_elsewhere<'a>(holder: &mut &mut Holder<'a>, other: &'a mut [u8])
    ensures { holder.old.old.rest.new ≡ holder.old.old.rest.old }
{
    holder.rest = other;
}

fn lend_for_nothing(mut number: u8) -> u8
    ensures { result ≡ number }
{
    let mut pair = (Some(&mut number), 1u8);
    let lent = &mut pair;
    lent.0 = None;
    number
}

// ---- These give no such fact, and still have proofs

fn in_an_element(all: &mut [Option<&mut u8>; 2]) {
    all[0] = None;
}

pub struct Waiting<'a, F> {
    pin future: F,
    counter: Option<&'a mut u8>,
}

fn behind_a_pin<F>(waiting: &pin mut Waiting<'_, F>) {
    waiting.counter = None;
}
