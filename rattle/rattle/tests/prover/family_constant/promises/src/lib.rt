// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A constant in a bound on a generic associated type doesn't inherit that type's own promises.

pub trait P {
    type X;
}

pub trait Promises {
    type Of<'a, T: P<X = [u8; 1 + 2]>>: 'a;
}
