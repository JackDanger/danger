// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 00007 00007 00014 00099 00212 00006 00001 20008 50008 00003 00005 50007 returns 0

mod base; use base::*;
trait Base { fn base(&self) -> u32; fn twice(&self) -> u32 { self.base() * 2 } }
trait Sub: Base { fn sub(&mut self, n: u32) -> u32; }
trait Gen<X> { type Out; fn get(&self, x: X) -> Self::Out; }
impl Base for Loud { fn base(&self) -> u32 { self.0 } }
impl Sub for Loud { fn sub(&mut self, n: u32) -> u32 { self.0 += n; self.0 } }
impl Base for u8 { fn base(&self) -> u32 { 7 } fn twice(&self) -> u32 { 99 } }
impl<X: Base> Base for Pair<X> { fn base(&self) -> u32 { self.0.twice() + self.1.base() } }
impl Gen<u8> for u32 { type Out = u32; fn get(&self, x: u8) -> u32 { *self + x as u32 } }
impl Gen<bool> for u32 { type Out = u8; fn get(&self, x: bool) -> u8 { x as u8 } }
fn erase<X: Base>(x: &X) -> u32 { let d: &dyn Base = x; d.twice() }
fn main() -> u8 {
  let mut l = Loud(3);
  { let d: &mut dyn Sub = &mut l; say(d.sub(4)); say(d.base()); say(d.twice()); }
  say(erase(&1u8)); say(erase(&Pair(1u8, 2u8)));
  let m = 5u32; let a: &dyn Gen<u8, Out = u32> = &m; say(a.get(1));
  let n = 6u32; let c: &(dyn Gen<bool, Out = u8> + Sync) = &n; say(c.get(true) as u32);
  let k = Loud(8); let f: Box<dyn FnOnce(u32, u8) -> u32> = Box::new(move |a: u32, b: u8| { show(&k); a + b as u32 }); say(f(1, 2));
  let mut t = 0u32; { let mut g = |x: u32| { t += x; }; let h: &mut dyn FnMut(u32) = &mut g; h(2); h(3); } say(t);
  0 }
