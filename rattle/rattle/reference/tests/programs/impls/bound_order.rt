// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 1

trait A { fn a() -> u8; }
impl A for u8 { fn a() -> u8 { 1 } }
impl A for u16 { fn a() -> u8 { 2 } }

trait T { fn f<X: A, Y: A>() -> u8; }
impl T for bool { fn f<X, Y: A>() -> u8 where X: A { X::a() } }

fn main() -> u8 { <bool as T>::f::<u8, u16>() }
