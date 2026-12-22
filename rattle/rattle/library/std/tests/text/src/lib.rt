// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a proof can learn from the methods of characters, text and strings.

#![total]

use std::borrow::Cow;
use std::rc::Rc;
use std::sync::Arc;

// ---- Characters

fn decimal(character: char) -> u8
    ensures { result < 10 × (specs.char.is_ascii_digit character ≡ true → result + 0x30 ≡ character) }
{
    if character.is_ascii_digit() { character as u8 - b'0' } else { 0 }
}

fn hexadecimal() -> (Option<u32>, Option<char>)
    ensures { result ≡ (Some 11, Some 0x62) }
{
    ('B'.to_digit(16), char::from_digit(11, 16))
}

fn loud(byte: u8) -> bool
    ensures { result ≡ false }
{
    byte.to_ascii_uppercase().is_ascii_lowercase()
}

// ---- Text

fn first_byte(text: &str) -> Option<u8>
    ensures { (byte : ℕ) → result ≡ Some byte → (rest : List ℕ) × (text.now ≡ byte ∷ rest) }
{
    text.bytes().next()
}

fn shortened(text: &str, most: usize) -> &str
    ensures { length result.now ≤ most }
{
    &text[..text.floor_char_boundary(most)]
}

fn middle(text: &str) -> Option<&str>
    ensures { elim result [ Some part ↦ part.now ≡ drop 1 (take 3 text.now) | None ↦ ¬ (specs.str.IsRange text.now 1 3) ] }
{
    text.get(1..3)
}

fn after<'a>(text: &'a str, prefix: &str) -> &'a str
    ensures { take (length prefix.now) text.now ≡ prefix.now → result.now ≡ drop (length prefix.now) text.now }
{
    text.strip_prefix(prefix).unwrap_or(text)
}

fn is_signed(text: &str) -> bool
    ensures { result ≡ true → (rest : List ℕ) × (text.now ≡ specs.utf8.encode 0x2d ++ rest) }
{
    text.starts_with('-')
}

fn around<'a>(text: &'a str, separator: &str) -> Option<(&'a str, &'a str)>
    ensures {
        elim result [
          | Some parts ↦ length parts.0.now + length separator.now + length parts.1.now ≡ length text.now
          | None ↦ ⊤
        ]
    }
{
    text.split_once(separator)
}

fn position(text: &str) -> usize
    ensures { result ≤ length text.now }
{
    text.find('=').unwrap_or(0)
}

fn starts_blank(text: &str) -> bool
    ensures { result ≡ false }
{
    text.trim_start().starts_with(' ')
}

// ---- Strings

fn quoted(text: &str) -> String
    ensures { result ≡ (specs.utf8.encode 0x22 ++ text.now) ++ specs.utf8.encode 0x22 }
{
    let mut quoted = String::from('"');
    quoted.push_str(text);
    quoted.push('"');
    quoted
}

fn halves(mut text: String, middle: usize) -> (String, String)
    requires { specs.str.IsBoundary text middle }
    ensures { result ≡ (take middle text, drop middle text) }
{
    let rest = text.split_off(middle);
    (text, rest)
}

fn quiet(text: &str) -> usize
    ensures { result ≡ length text.now }
{
    text.to_ascii_lowercase().len()
}

fn twice(text: &str) -> String
    ensures { result ≡ text.now ++ text.now }
{
    text.repeat(2)
}

fn through_deref(text: &String) -> bool
    ensures { result ≡ true ↔ specs.str.IsAscii text.now }
{
    text.is_ascii()
}

pub fn without_second(text: &mut String)
    requires { specs.str.IsRange text.old 1 2 }
    ensures { text.new ≡ specs.str.replaced text.old 1 2 [] }
{
    let mut drained = text.drain(1..2);
    drained.next();
}

fn sliced(text: &String) -> &str
    requires { specs.str.IsRange text.now 1 3 }
    ensures { result.now ≡ drop 1 (take 3 text.now) }
{
    &text[1..3]
}

fn without_first(text: &mut String) -> char
    requires { text.old ≡ [ 0x61, 0x62 ] }
    ensures { result ≡ 0x61 × (text.new ≡ [ 0x62 ]) }
{
    text.remove(0)
}

fn renamed(text: &mut String)
    requires { specs.str.IsBoundary text.old 2 }
    ensures { text.new ≡ [ 0x61 ] ++ drop 2 text.old }
{
    text.replace_range(..2, "a");
}

fn emptied(text: &mut String) -> Option<char>
    requires { text.old ≡ [ 0x61 ] }
    ensures { result ≡ Some 0x61 × (text.new ≡ []) }
{
    text.drain(..).next()
}

fn name_len(name: &Option<String>) -> usize
    ensures { elim name.now [ Some text ↦ result ≡ length text | None ↦ result ≡ 0 ] }
{
    name.as_deref().unwrap_or("").len()
}

fn viewed<S: AsRef<str>>(text: &S) -> &str
    ensures { S-AsStr.as_ref_gives text.now result.now }
{
    text.as_ref()
}

fn shouted(text: &str) -> String
    ensures { specs.str.IsAscii text.now → length result ≡ length text.now }
{
    text.to_uppercase()
}

fn listed(names: &[String], words: &[&str]) -> (String, String) {
    (names.join(", "), words.concat())
}

// ---- Text with other owners

fn shared(text: &str) -> (Arc<str>, Rc<str>)
    ensures { result ≡ (text.now, text.now) }
{
    let (far, near) = (Arc::<str>::from(text), Rc::<str>::from(String::from(text)));
    (far.clone(), near.clone())
}

fn shared_len(far: &Arc<str>, near: &Rc<str>, boxed: &Box<str>) -> (usize, usize, usize)
    ensures { result ≡ (length far.now, length near.now, length boxed.now) }
{
    (far.len(), viewed(near).len(), boxed.clone().len())
}

fn extended(text: &str) -> String
    ensures { result ≡ text.now ++ [ 0x21 ] }
{
    let mut cow: Cow<'_, str> = Cow::from(text);
    cow.to_mut().push_str("!");
    cow.into_owned()
}
