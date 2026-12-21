// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What holds of a type holds of each lifetime in it.

pub fn first(all: &'static [&str]) -> &'static str {
    match all {
        [first, ..] => *first,
        _ => "",
    }
}

pub trait Pick {
    fn pick(&self, all: &'static [&str]) -> &'static str;
}

impl Pick for u8 {
    fn pick(&self, all: &'static [&str]) -> &'static str {
        first(all)
    }
}

#[derive(Drop)]
pub struct Reader<'b>(&'b u8);

impl<'b> Reader<'b> {
    fn into_byte<'a>(self) -> &'a u8
    where
        Self: 'a,
    {
        self.0
    }
}

pub trait Peek {
    fn peek(&self) -> &u8;
}

impl<'b> Peek for Reader<'b> {
    fn peek(&self) -> &u8 {
        self.0
    }
}

fn with_no_type_parameter<'b>(reader: &Reader<'b>) -> u8
where
    Reader<'b>: Peek,
{
    *reader.peek()
}

pub fn callers(byte: u8) -> u8 {
    let reader = Reader(&byte);
    first(&["one"]);
    with_no_type_parameter(&reader) ^ *reader.into_byte()
}
