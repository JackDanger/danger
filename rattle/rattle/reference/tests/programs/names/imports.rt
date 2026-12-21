// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 00002 00006 00003 00007 returns 0

mod base;
use base::say;

mod first {
    pub const K: u32 = 1;
    pub const V: u32 = 2;
    pub struct Private(u32);
    pub fn drop(_: u32) -> u32 { 3 }
    pub mod both {}
    pub fn both() -> u32 { 4 }
}

mod second {
    pub const K: u32 = 5;
    pub fn Private(_: u32) -> u32 { 6 }
    pub fn both() -> u32 { 7 }
    pub(crate) use super::V as Late;
}

use first::*;
use second::*;
use self::Late as K;

mod inner {
    use super::first::both::{self};
    use super::second::*;

    pub fn run() -> u32 { both() }
}

fn main() -> u8 {
    say(K);
    say(Private(0));
    say(drop(0));
    say(inner::run());
    0
}
