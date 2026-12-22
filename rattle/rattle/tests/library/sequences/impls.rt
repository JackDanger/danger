// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::cmp::Ordering;
use std::collections::HashSet;
use std::hash::Hash;
use std::io::Write;

/// Defines a method that says whether a probe's type meets the bound, by which of two a call finds.
macro_rules! probe {
    ($method:ident, $bound:path, $meets:ident, $fails:ident) => {
        trait $meets: Drop {
            fn $method(self) -> bool {
                true
            }
        }
        impl<T: $bound> $meets for Probe<T> {}

        trait $fails {
            fn $method(&self) -> bool {
                false
            }
        }
        impl<T> $fails for Probe<T> {}
    };
}

struct Probe<T>(T);

probe!(has_order, Ord, HasOrder, LacksOrder);
probe!(has_hash, Hash, HasHash, LacksHash);
probe!(has_default, Default, HasDefault, LacksDefault);
probe!(has_len, ExactSizeIterator, HasLen, LacksLen);

fn look_ups() {
    let mut items = [1u8, 2, 3];
    println!("{:?}", [Probe(&mut items[..]).has_order(), Probe(&mut [0.5f32][..]).has_order()]);
    println!("{:?}", [Probe(&mut items[..]).has_hash(), Probe(items).has_hash()]);
    println!("{:?}", [Probe([0u8; 32]).has_default(), Probe([0u8; 33]).has_default()]);
    println!("{:?}", [Probe("a".bytes()).has_len(), Probe("a".chars()).has_len()]);
}

fn order<T: Ord>(left: T, right: T) -> (bool, Option<Ordering>, Ordering) {
    (left == right, left.partial_cmp(&right), left.cmp(&right))
}

fn order_slices<T: Ord>(left: &mut [T], right: &mut [T]) -> (bool, Option<Ordering>, Ordering) {
    order(left, right)
}

fn comparisons() {
    for mut b in [[1, 2], [1, 3], [0, 9]] {
        let mut a = [1, 2];
        println!("{:?}", order_slices(&mut a, &mut b));
    }

    let mut seen = HashSet::new();
    println!("{:?}", [seen.insert([1u8, 2]), seen.insert([2, 1]), seen.insert([1, 2])]);
}

fn conversions() {
    println!("{:?}", <[String; 2]>::default());

    let mut bytes = [1u8, 2, 3];
    let (fits, fails) = (<[u8; 2]>::try_from(&bytes[1..]), <[u8; 2]>::try_from(&bytes[..]));
    println!("{fits:?} {fails:?} {}", fails.unwrap_err());

    let words = vec![String::from("a"), String::from("b")];
    println!("{:?} {:?}", <[String; 2]>::try_from(words.clone()), <[String; 3]>::try_from(words));

    let all: [Vec<u8>; 4] = [Vec::from(&bytes), Vec::from(&mut bytes[1..]), "é".into(), String::from("z").into()];
    println!("{all:?} {:?}", [[1, 2], [3, 4]].concat());

    let mut out = Vec::new();
    write!(out, "{}", 12).unwrap();
    println!("{:?} {:?} {out:?}", out.write(b"a").unwrap(), out.flush().is_ok());
}

fn both_ends() {
    let items = [1, 2, 3, 4, 5];
    for size in [1, 2, 5, 6, usize::MAX] {
        let (windows, chunks) = (items.windows(size), items.chunks(size));
        println!("{} {:?}", windows.len(), windows.clone().rev().collect::<Vec<_>>());
        println!("{} {:?}", chunks.len(), chunks.clone().rev().collect::<Vec<_>>());
    }
    let mut chunks = items.chunks(2);
    println!("{:?}", [chunks.next(), chunks.next_back(), chunks.next_back(), chunks.next_back()]);

    for text in ["", "\n", "a\r\n\nb", "é\n\r\n", "a\nb\r"] {
        println!("{:?}", text.lines().rev().collect::<Vec<_>>());
        println!("{:?} {}", text.char_indices().rev().collect::<Vec<_>>(), text.bytes().len());
        println!("{:?}", text.matches(['a', 'b']).rev().collect::<Vec<_>>());
    }
}

fn patterns() {
    let (text, needle, marks) = ("a,b;c", "b;", [',', ';']);
    println!("{:?} {:?} {}", text.find(&needle), text.rfind(&marks), text.ends_with(&"c"));
    println!("{:?} {:?}", text.split(marks).collect::<Vec<_>>(), text.split_once(&marks[1..]));
}

fn main() {
    look_ups();
    comparisons();
    conversions();
    both_ends();
    patterns();
}
