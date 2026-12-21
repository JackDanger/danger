// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 00002 50008 50009 50010 00002 00002 00005 00005 00002 50011 50012 50013 50014 00001 50015 50016
//= 20018 20017 50018 50017 00004 00004 50019 00002 50020 00004 20022 50022 00004 50001 50003 50004
//= 50005 50006 50007 returns 0

mod base; use base::*;
fn arr<X: Make, const N: usize>(_a: [X; N]) { say(1) }
fn main() -> u8 {
  let _t = (Loud(1), 2u8, Loud(3), (Loud(4), Loud(5)), [Loud(6), Loud(7)]);
  eat([Loud(8), Loud(9), Loud(10)]); let z: [Loud; 0] = []; eat(z); eat([Empty, Empty]); eat([[Loud(11), Loud(12)], [Loud(13), Loud(14)]]);
  arr([Loud(15), Loud(16)]);
  let (a, b, c) = (Loud(17), Loud(18), Loud(19));
  once(true, move || { show(&b); show(&a); }); once(false, move || { show(&c); });
  let d = Loud(20); once(true, move || { eat(d); });
  let mut e = Loud(21); once(true, move || { e.0 += 1; show(&e); });
  0 }
