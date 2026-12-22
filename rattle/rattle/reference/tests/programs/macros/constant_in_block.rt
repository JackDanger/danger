// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 12

struct Message { kind: u8, text: &'static str }

macro_rules! message {
    ($kind:literal, $text:literal) => {{
        const IT: &Message = &Message { kind: $kind, text: $text };
        IT
    }};
}

fn first() -> Option<&'static Message> { Some(message!(1, "abc")) }
fn second<T>() -> Option<&'static Message> { Some(message!(2, "abcdef")) }
fn clobber(junk: [u8; 512]) -> u8 { junk[511] - 200 }

fn main() -> u8 {
    let (one, two) = (first().unwrap(), second::<u8>().unwrap());
    clobber([200; 512]) + one.kind + two.kind + (one.text.len() + two.text.len()) as u8
}
