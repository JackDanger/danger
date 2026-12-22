// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `?Sized`, and `str` and `[T]` in impls and paths.
#![dialect(Rust)]

use std::fmt::{Debug, Display};
use std::ops::{Deref, DerefMut};

trait Words {
    const KIND: &'static str;

    fn first_word(&self) -> &str;

    fn len(&self) -> usize;
}

impl Words for str {
    const KIND: &'static str = "text";

    fn first_word(&self) -> &Self {
        self.split(' ').next().unwrap_or(self)
    }

    // The library's `len` comes first, so this doesn't call itself.
    fn len(&self) -> usize {
        self.len() + Self::len(self)
    }
}

impl Words for &str {
    const KIND: &'static str = "reference";

    fn first_word(&self) -> &str {
        "none"
    }

    fn len(&self) -> usize {
        0
    }
}

trait Top<T: Sized> {
    fn top(&mut self) -> &mut T;
}

impl<T> Top<T> for [T] {
    fn top(&mut self) -> &mut T {
        &mut self[0]
    }
}

trait Shout {
    fn shout(&self) -> String;
}

impl<T: Display + ?Sized> Shout for T {
    fn shout(&self) -> String {
        format!("{self}!")
    }
}

struct Label(String);

impl Deref for Label {
    type Target = str;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

struct Pair<T>([T; 2]);

impl<T> DerefMut for Pair<T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<T> Deref for Pair<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.0
    }
}

trait Holder {
    type Held: ?Sized + Debug;
    type Lent<'a>: ?Sized;

    fn held(&self) -> &Self::Held;
}

impl Holder for Label {
    type Held = String;
    type Lent<'a> = &'a str;

    fn held(&self) -> &String {
        &self.0
    }
}

fn compare<T>(left: &T, right: &T)
where
    T: Debug + Ord + ?Sized,
{
    println!("{left:?} {} {right:?}", if left < right { "<" } else { ">=" });
}

fn main() {
    let words: Vec<&str> = "a b\nc d".lines().map(|line| line.first_word()).collect();
    println!("{words:?} {}", (&words[0]).first_word());
    println!("{} {} {}", str::KIND, <&str>::KIND, <str as Words>::len("ab"));

    let label = Label(String::from("to be"));
    println!("{} {}", label.first_word().shout(), &label[3..]);
    println!("{:?}", label.held());

    let mut pair = Pair([1, 2]);
    *pair.top() += 5;
    <[_]>::reverse(&mut pair);
    println!("{:?}", Some(&pair[..]).map(<[_]>::to_vec));

    compare("a", "b");
    compare(&pair[1..], &pair[..]);
}
