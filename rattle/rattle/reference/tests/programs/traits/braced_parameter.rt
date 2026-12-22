// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 5

const N: usize = 2;

struct S<const N: usize>;
impl<const N: usize> S<N> { fn f() -> usize { g::<{ N }>() } }
fn g<const M: usize>() -> usize { M }

fn main() -> u8 { S::<5>::f() as u8 }
