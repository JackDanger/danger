// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 7

trait Query: Copy {
    type At<'a>: Copy where Self: 'a;

    fn eq_at<'a>(self, other: Self::At<'a>) -> bool where Self: 'a;
}

trait Lends<R: Query> {
    fn lend<'a>(&'a self) -> R::At<'a> where R: 'a;
}

impl<'q, T: PartialEq> Query for &'q T {
    type At<'a> = &'a T where Self: 'a;

    fn eq_at<'a>(self, other: &'a T) -> bool where Self: 'a { T::eq(other, self) }
}

impl<'q> Query for &'q str {
    type At<'a> = &'a str where Self: 'a;

    fn eq_at<'a>(self, other: &'a str) -> bool where Self: 'a { other == self }
}

impl<'q, T: PartialEq> Lends<&'q T> for T {
    fn lend<'a>(&'a self) -> &'a T where &'q T: 'a { self }
}

impl<'q> Lends<&'q str> for String {
    fn lend<'a>(&'a self) -> &'a str where &'q str: 'a { self.as_str() }
}

fn score<K: Lends<R>, R: Query>(stored: &K, key: R, points: u8) -> u8 {
    if key.eq_at(<K as Lends<R>>::lend(stored)) { points } else { 0 }
}

fn main() -> u8 {
    let name = String::from("ab");
    score(&name, "ab", 1) | score(&name, &name, 2) | score(&5u8, &5u8, 4) | score(&name, "b", 8)
}
