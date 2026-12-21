// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each of these would silently run another impl than the one that was chosen.

#[derive(Clone, Copy)]
pub struct Counter;

pub trait Count {
    fn count(&self) -> u8;
}

pub trait Recount: Count {}

impl Count for Counter {
    fn count(&self) -> u8 {
        1
    }
}

pub impl Count for Counter as Two {
    fn count(&self) -> u8 {
        2
    }
}

impl Iterator for Counter {
    type Item = u8;

    fn next(&mut self) -> Option<u8> {
        Some(1)
    }
}

pub impl Iterator for Counter as Two {
    type Item = u8;

    fn next(&mut self) -> Option<u8> {
        Some(2)
    }
}

#[derive(Clone, Copy)]
pub struct Ones;

impl IntoIterator for Ones {
    type Item = u8;

    type IntoIter = Counter;

    fn into_iter(self) -> Counter {
        Counter
    }
}

fn exhaust<T: IntoIterator<IntoIter = Counter>>(items: T) {
    for _ in items {}
}

mod chooser {
    use super::{Counter, Recount, Two};

    pub impl Recount for Counter as OnTwo {}

    fn through_a_loop() {
        for _ in super::Ones {}
    }

    fn through_a_fixed_type() {
        super::exhaust(Counter)
    }
}

mod searcher {
    use super::chooser::OnTwo;
    use super::{Counter, Recount};

    fn through_a_dyn(counter: &Counter) -> &(dyn Recount + Drop) {
        counter
    }

    fn through_a_result() -> impl Recount + Drop {
        Counter
    }
}

// ---- A bound mustn't change a pattern, and an operator or `?` mustn't ignore one.

fn is_yes(text: &'static str) -> bool
where
    &'static str: PartialEq,
{
    matches!(text, "yes")
}

fn is_zero(number: u8) -> bool
where
    u8: PartialEq,
{
    number == 0
}

fn pass_on<E: From<E>>(result: Result<u8, E>) -> Result<u8, E> {
    Ok(result?)
}

pub impl<'a> PartialEq for &'a str as AnyText {
    fn eq(&self, _other: &&'a str) -> bool {
        true
    }
}

pub impl PartialEq for u8 as AnyNumber {
    fn eq(&self, _other: &u8) -> bool {
        true
    }
}

pub impl From<u8> for u8 as Zeroed {
    fn from(_number: u8) -> u8 {
        0
    }
}

mod built_in {
    use super::{AnyNumber, AnyText, is_yes, is_zero, pass_on};

    fn through_a_pattern() -> bool {
        is_yes("no")
    }

    fn through_an_operator() -> bool {
        is_zero(1)
    }

    fn through_a_conversion() -> Result<u8, u8> {
        pass_on::<super::Zeroed>(Err(1))
    }
}
