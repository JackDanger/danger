// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

#![allow(deprecated)]

use std::ascii::AsciiExt;
use std::borrow::Cow;
use std::sync::{ONCE_INIT, Once};

static START: Once = ONCE_INIT;

fn per_hasher() -> u64 {
    use std::cell::Cell;
    thread_local! {
        static SEEN: Cell<u64> = const { Cell::new(0) };
    }
    SEEN.with(|cell| {
        let next = cell.get() + 1;
        cell.set(next);
        next
    })
}

fn main() {
    let letters: Vec<char> = (b'a'..=b'e').map(|byte| char::try_from(byte).unwrap()).collect();
    println!("{letters:?}");
    let high = char::try_from(0xe9u8).unwrap();
    println!("{high} {}", high as u32);

    let owned: Vec<Vec<u8>> = vec![b"ab".to_vec(), b"cd".to_vec()];
    println!("{:?}", owned.join(&b','));
    let borrowed: Vec<&[u8]> = vec![b"x", b"", b"yz"];
    println!("{:?}", borrowed.join(&b'-'));
    let words = vec![String::from("one"), String::from("two")];
    println!("{}", words.join(" + "));
    let names = vec!["a", "b", "c"];
    println!("{}", names.join("/"));
    let quoted: Vec<Cow<[u8]>> = vec![Cow::Borrowed(b"echo"), Cow::Owned(b"'hi there'".to_vec())];
    println!("{}", String::from_utf8(quoted.join(&b' ')).unwrap());

    let mut runs = 0;
    START.call_once(|| runs += 1);
    START.call_once(|| runs += 1);
    println!("{runs} {}", START.is_completed());

    let byte = b'q';
    println!("{} {}", AsciiExt::to_ascii_uppercase(&byte) as char, AsciiExt::eq_ignore_ascii_case(&'Q', &'q'));
    let mut letter = 'm';
    AsciiExt::make_ascii_uppercase(&mut letter);
    println!("{letter}");

    println!("{} {} {}", per_hasher(), per_hasher(), per_hasher());
}
