// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 109

#[derive(Clone, Copy, PartialEq, Eq)] struct Id(u8); #[derive(Clone, Copy, PartialEq, Eq)] enum K { A(Id), B }
impl Id { const ROOT: Id = Id(0); } const FIRST: K = K::A(Id(1));
fn f(k: K) -> u8 { match k { K::A(Id::ROOT) => 1, FIRST => 2, K::A(_) => 4, K::B => 8 } }
fn test() -> u8 { f(K::A(Id(0))) + f(FIRST) * 10 + f(K::A(Id(5))) * 20 + f(K::B) }
fn main() -> u8 { test() }
