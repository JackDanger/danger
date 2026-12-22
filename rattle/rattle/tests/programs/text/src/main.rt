// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Claims that rest on the library's contracts for text.

use std::fmt::Write;
use std::num::ParseIntError;

fn again(n: u32) -> Result<u32, ParseIntError>
    ensures { result ≡ Ok n }
{
    n.to_string().as_str().parse::<u32>()
}

fn again_signed(n: i64) -> Result<i64, ParseIntError>
    ensures { result ≡ Ok n }
{
    n.to_string().as_str().parse::<i64>()
}

fn label(n: u8) -> String
    ensures { result ≡ 35 ∷ specs.decimal.of_natural n }
{
    format!("#{}", n)
}

fn push_and_pop(text: &mut String, c: char) -> Option<char>
    ensures { (result ≡ Some c) × (text.new ≡ text.old) }
{
    text.push(c);
    text.pop()
}

fn first_of_one(c: char) -> Option<char>
    ensures { result ≡ Some c }
{
    let mut text = String::new();
    text.push(c);
    text.as_str().chars().next()
}

fn is_utf8(text: &str) -> bool
    ensures { result ≡ true }
{
    matches!(std::str::from_utf8(text.as_bytes()), Ok(_))
}

/// A `dyn` has the default members, whatever its hidden type's impl gives.
fn is_spent(characters: &mut dyn Iterator<Item = char>) -> bool {
    characters.next().is_none()
}

/// So does a generic method's own bound.
trait Skip {
    fn skip<I: Iterator<Item = char>>(&self, characters: &mut I);
}

impl Skip for u8 {
    fn skip<I: Iterator<Item = char>>(&self, characters: &mut I) {
        characters.next();
    }
}

fn skip_in<S: Skip>(skipper: &S, text: &str) {
    skipper.skip(&mut text.chars());
}

/// So does a `dyn Write`, and a field can therefore take one from a parameter.
#[derive(Drop)]
struct Held<'a>(&'a mut dyn Write);

fn exclaim(out: &mut dyn Write) -> bool {
    Held(out).0.write_str("!").is_ok()
}

fn exclaim_in(line: &mut String) -> bool {
    exclaim(line)
}

/// With another marker, `write!` opens the `dyn`.
fn exclaim_unpinned(out: &mut (dyn Write + Unpin)) -> bool {
    write!(out, "{}", '!').is_ok()
}

#[derive(Drop)]
struct Nowhere;

impl Write for Nowhere as Quietly {
    fn write_str(&mut self, _text: &str) -> std::fmt::Result {
        Ok(())
    }
}

fn main() -> u8
    ensures { result ≡ 42 }
{
    let mut text = label(7);
    push_and_pop(&mut text, '€');
    first_of_one('é');
    is_spent(&mut text.as_str().chars());
    skip_in(&1u8, text.as_str());
    exclaim_in(&mut text);
    exclaim_unpinned(&mut text);
    is_utf8("né".trim());
    'é'.encode_utf8(&mut [0; 2]);
    again_signed(-42);

    let mut mixed = String::from("@AZ[é");
    mixed.make_ascii_lowercase();
    assert!(mixed == "@az[é");
    mixed.make_ascii_uppercase();
    assert!(mixed == "@AZ[é");

    match again(42) {
        Ok(n) => n as u8,
        Err(_) => 0,
    }
}
