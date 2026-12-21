// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions that return `impl Trait`. The status is the first check that fails, or 0.

#![dialect(Rust)]

fn compose<A, B, C>(first: impl Fn(A) -> B, second: impl Fn(B) -> C) -> impl Fn(A) -> C {
    move |x| second(first(x))
}

fn head() -> impl Fn(&[u8]) -> &u8 {
    |all| &all[0]
}

fn once(boxed: Box<u8>) -> impl FnOnce() -> Box<u8> {
    move || boxed
}

fn scaled(all: &[u8], factor: &u8) -> impl Iterator<Item = u8> {
    all.iter().map(move |it| *it * *factor)
}

fn below(end: Option<u8>) -> Option<(u8, impl DoubleEndedIterator<Item = u8>)> {
    Some((end?, 0..end?))
}

trait Animal {
    fn legs(&self) -> u8 {
        4
    }
}

trait Pet: Animal {}

struct Hen<'a>(&'a mut u8);

impl Animal for Hen<'_> {
    fn legs(&self) -> u8 {
        2
    }
}

impl Pet for Hen<'_> {}

impl Drop for Hen<'_> {
    fn drop(&mut self) {
        *self.0 += 1;
    }
}

fn pet(drops: &mut u8) -> impl Pet {
    Hen(drops)
}

trait Shrinks: Sized {
    fn size(&self) -> u8;

    fn split(self) -> Result<(Self, Self), u8>;

    fn smaller(&self) -> Option<Self> {
        None
    }
}

impl Shrinks for u8 {
    fn size(&self) -> u8 {
        *self
    }

    fn split(self) -> Result<(u8, u8), u8> {
        if self > 1 {
            Ok((1, self - 1))
        } else {
            Err(self)
        }
    }

    fn smaller(&self) -> Option<u8> {
        self.checked_sub(1)
    }
}

fn shrinking(size: u8) -> impl Shrinks {
    size
}

fn halves(all: &[u8]) -> (impl Iterator<Item = u8>, impl Fn() -> usize + use<>) {
    let len = all.len();
    (all.iter().copied(), move || len)
}

fn twice(number: &u8) -> impl IntoIterator<Item = u8> + use<> {
    [*number; 2]
}

fn rows(grid: &[[u8; 2]]) -> impl Iterator<Item = impl Iterator<Item = u8> + '_> {
    grid.iter().map(|row| row.iter().copied())
}

fn things() -> impl IntoIterator {
    [Box::new(1u8), Box::new(2)]
}

fn hides_several() -> bool {
    let ((numbers, len), pair) = (halves(&[1, 2]), twice(&Box::new(3)));
    numbers.last() == Some(2)
        && len() == 2
        && pair.into_iter().sum::<u8>() == 6
        && rows(&[[1, 2], [3, 4]]).flatten().sum::<u8>() == 10
        && things().into_iter().count() == 2
}

fn key() -> impl std::hash::Hash + Eq {
    1u8
}

fn stage(items: impl Iterator<Item = u8>) -> impl Iterator<Item = u8> {
    items.map(|it| it + 1)
}

fn wrap(inner: impl Fn(u8) -> u8) -> impl Fn(u8) -> u8 {
    move |it| inner(it) + 1
}

/// Each hidden type holds its argument's witnesses, which repeat that argument's own.
fn nests_deeply() -> bool {
    let five = stage(stage(stage(stage(stage(0..2)))));
    let ten = stage(stage(stage(stage(stage(five)))));
    let four = wrap(wrap(wrap(wrap(|it| it))));
    ten.sum::<u8>() == 21 && wrap(wrap(wrap(wrap(four))))(0) == 8
}

fn promises_both() -> impl Iterator<Item = u8> + IntoIterator<Item = u8> {
    0..3
}

trait Wrap {
    type Of<T>;

    fn enclose(byte: u8) -> Self::Of<u8>;
}

impl Wrap for u8 {
    type Of<T> = Option<T>;

    fn enclose(byte: u8) -> Option<u8> {
        Some(byte)
    }
}

/// The hidden result has the same index in this trait as `Of` has in `Wrap`.
trait Part {
    fn part<W: Wrap>(&self) -> (W::Of<u8>, impl Iterator<Item = u8>);
}

impl Part for u8 {
    fn part<W: Wrap>(&self) -> (W::Of<u8>, impl Iterator<Item = u8>) {
        (W::enclose(*self), 0..*self)
    }
}

fn main() -> u8 {
    let mut drops = 0;
    let legs = pet(&mut drops).legs();
    let checks = [
        compose(compose(|x: u8| x + 1, |x| x > 1), |it| it as u8 + 4)(1) == 5,
        *head()(&[7, 8]) == 7,
        *once(Box::new(3))() == 3,
        scaled(&[1, 2], &3).fold(0, |sum, it| sum + it) == 9,
        below(None).is_none() && below(Some(3)).map(|it| it.1.rev().count()) == Some(3),
        legs == 2 && drops == 1,
        shrinking(5).smaller().map(|it| it.size()) == Some(4),
        matches!(shrinking(5).split(), Ok((a, b)) if a.size() == 1 && b.size() == 4),
        matches!(shrinking(1).split(), Err(1)),
        hides_several(),
        nests_deeply(),
        3u8.part::<u8>().1.count() == 3,
        promises_both().into_iter().last() == Some(2),
        std::collections::HashSet::from([[key()]]).contains(&[key()]),
    ];

    for index in 0..checks.len() {
        if !checks[index] {
            return index as u8 + 1;
        }
    }
    0
}
