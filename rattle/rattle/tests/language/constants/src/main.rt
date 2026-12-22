// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A table that is built at compile time, and whose length is a computed discriminant.

mod cells;
mod statics;

use core::mem::size_of;

#[derive(Clone, Copy)]
#[repr(u8)]
enum Class {
    Other,
    Vowel = VOWELS.len() as u8 + 1,
    End = 'z' as u8 + 1,
}

const VOWELS: &str = "aeiou";

const fn classify<const N: usize>(vowels: &[u8]) -> [Class; N] {
    let (mut classes, mut index) = ([Class::Other; N], 0);
    while index < vowels.len() {
        classes[vowels[index] as usize] = Class::Vowel;
        index += 1;
    }
    classes
}

static CLASSES: &[Class; Class::End as usize] = &classify(VOWELS.as_bytes());

const _: () = if size_of::<Option<Class>>() != 1 || i8::MIN != -128 {
    abort()
};

/// It waits for `LATER`, which only the function names.
const EARLY: &u8 = zero_unless_later(1);

static POINTER: &u8 = EARLY;

const fn zero_unless_later(count: usize) -> &'static u8 {
    if count == LATER { &7 } else { &0 }
}

const LATER: usize = VOWELS.len();

/// Its fields are sorted, in a constant as at run time.
struct Padded(u8, u32, u8);

const _: () = if size_of::<Padded>() != 8 {
    abort()
};

fn words() -> &'static [&'static [u8]] {
    &[b"queueing", &[], &[b'a', b'x', b'e']]
}

/// An impl of this has no witness of `Source` until the length is computed.
trait Quad: Source<Item = [u8; 2 * 2]> {}

trait Source {
    type Item;
}

impl Source for u8 {
    type Item = [u8; 4];
}

impl Quad for u8 {}

const fn discard<T: Drop>(_value: T) {}

const PAST_A_PIN: bool = {
    let mut byte = 0u8;
    discard(&pin mut byte);
    true
};

fn main() -> u8 {
    if !cells::check() || !statics::check() || !PAST_A_PIN {
        abort()
    }

    let mut sums = [0; VOWELS.len() - 2];

    let mut word = 0;
    while word < words().len() {
        let mut letter = 0;
        while letter < words()[word].len() {
            sums[word] += CLASSES[words()[word][letter] as usize] as u8;
            letter += 1;
        }
        word += 1;
    }
    sums[0] + sums[1] + sums[2] + *POINTER
}
