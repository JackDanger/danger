// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure that captures a value of an associated type meets a `Clone` bound.

pub trait Has {
    type Item: Clone + Drop;
}

fn again<F: Clone>(function: &F) -> F {
    function.clone()
}

pub fn cloned<H: Has>(item: H::Item) {
    let holder = move || {
        let _held = &item;
    };
    let _other = again(&holder);
}

pub fn beside_a_loan<H: Has>(item: H::Item, count: &u8) -> u8 {
    let holder = move || {
        let _held = &item;
        *count
    };
    again(&holder)()
}
