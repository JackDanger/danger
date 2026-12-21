// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A derived drop, under a bound whose trait has a bound on a `type Of<X>`.

pub trait Family {
    type Of<X>: Drop;
}

#[derive(Drop)]
pub struct Holder<F: Family>(F, u8);

pub fn finish<F: Family + Drop>(_: Holder<F>) {}
