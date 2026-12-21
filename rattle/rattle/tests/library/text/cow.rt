// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::borrow::{Borrow, BorrowMut, Cow};
use std::collections::{BTreeSet, HashMap};
use std::borrow::{CowSlice, CowStr};

#[derive(Clone, Debug, Default, PartialEq)]
struct Token<'a> {
    text: CowStr<'a>,
}

struct Meters(u32);

impl AsRef<u32> for Meters {
    fn as_ref(&self) -> &u32 {
        &self.0
    }
}

impl AsStr for Token<'_> {
    fn as_ref(&self) -> &str {
        &self.text
    }
}

fn untabbed(text: &str) -> CowStr<'_> {
    if text.contains('\t') { Cow::Owned(text.replace('\t', " ")) } else { Cow::Borrowed(text) }
}

fn shorten<'a>(text: CowStr<'static>) -> CowStr<'a> {
    text
}

fn token<'a, S: Into<CowStr<'a>>>(text: S) -> Token<'a> {
    Token { text: text.into() }
}

fn without_zeros(numbers: &mut CowSlice<'_, u8>) {
    if numbers.contains(&0) {
        numbers.to_mut().retain(|it| *it != 0);
    }
}

fn width<S: AsStr>(text: S) -> usize {
    text.as_ref().chars().count()
}

fn size<B: AsSlice<u8>>(bytes: B) -> usize {
    bytes.as_ref().len()
}

fn clear<B: AsMutSlice<u8>>(mut bytes: B) {
    bytes.as_mut().fill(0);
}

fn number<N: AsRef<u32>>(it: N) -> u32 {
    *it.as_ref()
}

fn doubled<N: BorrowMut<u32>>(mut it: N) -> u32 {
    *it.borrow_mut() *= 2;
    copied::<&u32>(it.borrow())
}

fn copied<N: Borrow<u32>>(it: N) -> u32 {
    *it.borrow()
}

fn lengths<S: Borrow<str>, B: std::borrow::BorrowMutSlice<u8>>(text: S, mut bytes: B) -> usize {
    text.borrow().len() + bytes.borrow_mut().len()
}

fn main() {
    let (same, changed) = (untabbed("a b"), untabbed("a\tb"));
    println!("{} {}", matches!(same, Cow::Borrowed(_)), matches!(changed, Cow::Borrowed(_)));
    println!("{same:>5} {changed:?} {} {} {}", same == changed, same.len(), changed.to_uppercase());

    let mut text = shorten(Cow::Borrowed("x"));
    text += "y";
    text.to_mut().push('z');
    println!("{} {}", text.as_ref(), String::from(text.clone() + "!"));
    println!("{:?} {:?} {}", token("a"), Token::default(), token("a") == token(String::from("a")));

    let words: BTreeSet<CowStr<'_>> = [text, same.clone(), changed].into_iter().collect();
    let words: Vec<_> = words.into_iter().collect();
    println!("{} {}", words.join("+"), words.iter().cloned().collect::<String>());
    let mut counts = HashMap::new();
    counts.insert(same, 1);
    println!("{:?} {:?}", counts.get("a b"), Some(untabbed("q")).as_deref());

    let mut numbers = Cow::Borrowed(&[1, 0, 2][..]);
    without_zeros(&mut numbers);
    println!("{numbers:?} {} {:?}", numbers[1], numbers.clone().into_owned());
    let mut single = Cow::Borrowed(&7);
    *single.to_mut() += 1;
    println!("{}", *single + 1);

    let (owned, mut bytes) = (String::from("né"), vec![1, 2]);
    println!("{} {} {} {}", width("abc"), width(&owned), width(token("ab")), width(untabbed("")));
    println!("{} {} {} {} {}", size("é"), size(&owned), size(b"abcd"), size(&bytes), size(&bytes[1..]));
    clear(&mut bytes);
    println!("{bytes:?} {} {}", number(&Meters(3)), number(Box::new(4)));
    println!("{} {}", doubled(4), doubled(Box::new(5)));
    let boxed = [owned.clone().into_boxed_str(), untabbed("z").into()];
    println!("{} {} {}", lengths("a", [1, 2]), lengths(owned, bytes), boxed.join("-"));
}
