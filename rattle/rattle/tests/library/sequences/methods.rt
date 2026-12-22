// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::Debug;
use std::ops::Bound;

fn all<T: Debug>(items: impl Iterator<Item = T>) -> Vec<T> {
    items.collect()
}

#[derive(Debug)]
struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("dropped {}", self.0);
    }
}

fn slice_parts() {
    let mut items = [1, 2, 3, 4, 5];
    for size in [1, 2, 5, 6] {
        let exact = items.chunks_exact(size);
        println!("{} {:?} {:?}", exact.len(), exact.remainder(), all(exact.clone().rev()));
        println!("{} {:?}", items.chunks_mut(size).len(), all(items.chunks_mut(size).rev()));
        for chunk in items.chunks_exact_mut(size) {
            chunk.reverse();
        }
        println!("{:?}", all(items.chunks_mut(size)));
    }

    println!("{:?} {:?}", all([0, 1, 0, 0, 2].split(|n| *n == 0)), all([1, 0].split(|n| *n == 0)));
    println!("{:?}", [b"abc".strip_prefix(b"ab"), b"abc".strip_prefix(b"b"), b"a".strip_prefix(b"ab")]);
    println!("{:?}", [b"abc".strip_suffix(b"bc"), b"abc".strip_suffix(b"b"), b"a".strip_suffix(b"ba")]);
    println!("{:?}", items.split_first_mut());
    println!("{:?}", items.as_mut_slice().split_last_mut());
    println!("{:?}", items[..0].split_first_mut());
}

fn slice_moves() {
    for count in 0..=4 {
        let (mut left, mut right, mut copied) = ([1, 2, 3, 4], [1, 2, 3, 4], [1, 2, 3, 4, 5, 6, 7]);
        left.rotate_left(count);
        right.rotate_right(count);
        copied.copy_within(2..=4, count);
        println!("{left:?} {right:?} {copied:?}");
    }

    let (mut names, mut count) = (vec![String::new(); 3], 0);
    names.fill_with(|| {
        count += 1;
        count.to_string()
    });
    names[1..].clone_from_slice(&[String::from("x"), String::from("y")]);
    println!("{names:?}");
}

fn slice_searches() {
    let mut items = [7, 1, 3, 3, 5];
    println!("{} {} {}", items.is_sorted(), items[1..].is_sorted(), [0.0, f64::NAN].is_sorted());
    items.sort_unstable_by(|a, b| b.cmp(a));
    for len in [0, 1, 5] {
        println!("{:?}", all((0..9).map(|wanted| items[..len].binary_search_by(|n| wanted.cmp(n)))));
    }
}

fn ascii() {
    let (mut bytes, mut text) = (*b"aZ@\xe9", String::from("aZé"));
    println!("{:?}", [bytes.is_ascii(), bytes[..3].is_ascii(), text.is_ascii(), "".is_ascii()]);
    println!("{} {}", bytes.eq_ignore_ascii_case(b"Az@\xe9"), bytes.eq_ignore_ascii_case(b"az"));
    bytes.make_ascii_uppercase();
    text.make_ascii_uppercase();
    println!("{bytes:?} {text}");
    text.make_ascii_lowercase();
    println!("{text}");
}

fn text_parts() {
    for text in ["", ",", "a,,é", "aaa,"] {
        for mark in [",", "aa", ""] {
            println!("{:?} {:?}", all(text.rsplit(mark)), all(text.match_indices(mark)));
            println!("{:?} {:?}", all(text.split_terminator(mark)), all(text.split_inclusive(mark)));
            for count in [0, 1, 2, 9] {
                print!("{:?} {:?} ", all(text.splitn(count, mark)), all(text.rsplitn(count, mark)));
                println!("{:?}", text.replacen(mark, "-", count));
            }
        }
    }

    let words = " a\u{a0}b\x0bc\td\n".split_ascii_whitespace();
    println!("{:?} {:?}", all(words.clone()), all(words.rev()));
    println!("{:?}", all((0..4).map(|middle| "é".split_at_checked(middle))));
}

fn vectors() {
    let mut items: Vec<Loud> = (0..9).map(Loud).collect();
    let mut drained = items.drain(1..6);
    println!("{:?} {:?} {}", drained.next(), drained.next_back(), drained.len());
    drop(drained);

    items.dedup_by(|next, kept| next.0 == kept.0 + 1);
    items.retain_mut(|item| {
        item.0 += 1;
        item.0 != 7
    });
    println!("{:?}", all(items.drain((Bound::Excluded(0), Bound::Unbounded))));
    items.drain(..);
    println!("{items:?}");
}

fn strings() {
    let mut text = String::from("aébcd");
    text.reserve(9);
    println!("{}", text.drain(1..=3).rev().collect::<String>());
    text.replace_range(..1, "x é ");
    text.retain(|character| character != ' ');
    text.shrink_to_fit();
    println!("{text}");
    println!("{:?}", text.drain(..).size_hint());
}

fn main() {
    slice_parts();
    slice_moves();
    slice_searches();
    ascii();
    text_parts();
    vectors();
    strings();
}
