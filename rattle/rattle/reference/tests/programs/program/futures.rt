// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 30004 00009 50001 00009 50002 20004 50004 30005 30055 00009 50001 00009 50005 50055 50002 00025
//= 50006 50007 00025 returns 0

mod base; use base::*;
async fn two<X: Make>(n: u32) -> X { let a: X = make(n); let _b = later(Loud(1), Loud(2)).await; later(3u8, a).await }
fn main() -> u8 { show(&drive(5, two::<Loud>(4))); show(&drive(2, two::<Pair<Loud>>(5))); show(&drive(0, later(Loud(6), Loud(7)))); 0 }
