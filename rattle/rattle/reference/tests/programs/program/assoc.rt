// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 20004 00004 20041 00012 00005 50041 20042 50042 00009 00042 50004 returns 0

mod base; use base::*;
trait It { type Item: Make; fn next(&mut self) -> Self::Item; fn with<Y: Make>(&mut self, y: Y) -> (Self::Item, Y) { (self.next(), y) } }
trait More: It { type Inner: It; fn inner(&self) -> Self::Inner; }
impl It for u32 { type Item = Loud; fn next(&mut self) -> Loud { *self += 1; Loud(*self) } }
impl<X: It> It for Pair<X> { type Item = Option<X::Item>; fn next(&mut self) -> Option<X::Item> { Some(self.1.next()) } }
impl More for u32 { type Inner = Pair<u32>; fn inner(&self) -> Pair<u32> { Pair(*self, 40) } }
struct Peek<X: It> { seen: X::Item, it: X }
struct Outer<X: It>(u8, Peek<X>);
fn peek<X: It>(mut it: X) -> Outer<X> { let seen = it.next(); Outer(1, Peek { seen, it }) }
fn deep<X: More>(x: &X) -> X::Inner { let mut i = x.inner(); show(&i.with(5u8)); let Outer(_, Peek { seen, it }) = peek(i); show(&seen); it }
fn poly<X: Show>(x: &X, n: u32) { if n == 0 { show(x) } else { poly(&x, n - 1) } }
fn main() -> u8 { let Outer(_, Peek { seen, it }) = peek(3u32); show(&seen); say(it); show(&deep(&9u32)); 0 }
