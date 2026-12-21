// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 00008 00032 00004 00001 returns 0

mod base;
use base::say;

trait Pick<X = u8> {
    fn pick(x: X) -> u32;
}

impl Pick<u8> for bool {
    fn pick(_: u8) -> u32 { 8 }
}

impl Pick<i32> for bool {
    fn pick(_: i32) -> u32 { 32 }
}

type Maybe<X = u8> = Option<X>;

fn size<T>(_: &Option<T>) -> u32 { core::mem::size_of::<T>() as u32 }

fn main() -> u8 {
    say(<bool as Pick>::pick(1));
    say(<bool as Pick<_>>::pick(1));
    say(size(&Maybe::Some(1)));
    say(size(&<Maybe>::Some(1)));
    0
}
