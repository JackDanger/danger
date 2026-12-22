// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An enum's fields have their facts, though nothing reads them.

#[derive(Clone, Copy)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

#[derive(Drop)]
pub enum Token<'a, T> {
    End,
    Number(u64),
    Word { text: &'a [u8], span: Span },
    Other(T, usize),
    Bytes(Vec<u8>),
}

pub fn unmatched(byte: Option<u8>)
    ensures { (n : ℕ) → byte ≡ Some n → n < 256 }
{}

pub fn shared<T>(token: &Token<'_, T>)
    ensures number { (n : ℕ) → token.now ≡ types.Number n → n < 2 ^ 64 }
{}

pub fn in_one_arm<T>(token: &Token<'_, T>) -> bool
    ensures { (n : ℕ) → token.now ≡ types.Number n → (result ≡ true) × (n < 2 ^ 64) }
{
    match token {
        Token::End | Token::Number(_) => true,
        _ => false,
    }
}

pub struct Cursor {
    pub last: Result<Span, i8>,
    pub count: u8,
}

pub fn in_a_field(cursor: &mut Cursor)
    ensures { (span : types.Span) → cursor.old.last ≡ Ok span → span.end < 2 ^ 32 }
{}

fn change(byte: &mut Option<u8>) {
    *byte = Some(1);
}

fn make() -> Option<u8> {
    None
}

pub fn called() -> Option<u8>
    ensures { (n : ℕ) → result ≡ Some n → n < 256 }
{
    make()
}

pub fn lent(mut byte: Option<u8>) -> Option<u8>
    ensures { (n : ℕ) → result ≡ Some n → n < 256 }
{
    change(&mut byte);
    byte
}

pub fn looped(mut byte: Option<u8>, mut turns: u8) -> Option<u8>
    ensures { (n : ℕ) → result ≡ Some n → n < 256 }
{
    while turns > 0 {
        byte = make();
        turns -= 1;
    }
    byte
}
