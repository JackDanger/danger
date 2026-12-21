// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Goals know the values of constants and statics, here and in `../reader`.

#![total]

#[derive(Clone, Copy)]
pub struct Step {
    pub length: u8,
    pub slope: isize,
}

pub const DOWN: Step = Step { length: 5, slope: -4 };
pub const FARTHER: Step = Step { length: DOWN.length + (1 << 2), ..DOWN };
pub const NAME: &str = "rattle";

/// Its function builds it, and the result is a large term.
pub const SEASONS: [&[&str]; 2] = [
    &["the first days of spring", "the longest day of the summer"],
    &["the first frost of the autumn", "the longest night of the winter"],
];

pub static LAST: Step = Step { length: 0, slope: -1 };
pub static WORDS: [(&str, &Step); 2] = [(NAME, &LAST), ("", &DOWN)];

pub const SQUARES: [u8; 16] = {
    let (mut all, mut i) = ([0; 16], 0);
    while i < 16 {
        all[i] = (i * i) as u8;
        i += 1;
    }
    all
};

/// Its proof goes through `SQUARES-value`.
pub fn after_square(i: usize) -> u8
    requires { i < 16 }
{
    SQUARES[i] + 1
}

#[derive(Clone, Copy)]
pub struct Digit {
    pub value: u8,
    ghost is_small: { value < 10 },
}

#[derive(Clone, Copy)]
pub enum Span {
    Empty,
    Between { low: u8, high: u8, ghost is_ordered: { low ≤ high } },
}

const fn digit(value: u8) -> Digit
    requires { value < 10 }
{
    Digit { value }
}

/// Its invariant is a goal of the constant.
pub const THREE: Digit = digit(3);

/// These invariants are a goal of each crate that borrows the static, with a claim for each distinct value.
pub static DIGITS: [Digit; 3] = [digit(1), digit(2), digit(1)];
static SPANS: &[Span] = &[Span::Empty, Span::Between { low: 1, high: 2 }];

pub fn span_count() -> usize
    ensures { result ≡ 2 }
{
    SPANS.len()
}

/// Goals don't know the values of these, since their expressions don't compute on every target.
pub const LIMITS: [usize; 2] = [1 << 20, !0];
pub const BOTH: ([usize; 2], u8) = (LIMITS, if DOWN.length < 9 { 1 } else { 2 });

/// Nor of these. One has the address of `LAST`, but is only a part of it.
pub const LAST_LENGTH: &u8 = &LAST.length;
pub const LAST_SLOPE: &isize = &LAST.slope;

/// `../reader` computes constants of these, though it can't see their fields.
#[derive(Clone, Copy)]
pub struct Delay {
    seconds: u64,
    millis: u32,
    ghost is_reduced: { millis < 1000 },
}

impl Delay {
    pub const ZERO: Delay = Delay::from_millis(0);

    pub const fn from_millis(millis: u32) -> Delay {
        Delay { seconds: (millis / 1000) as u64, millis: millis % 1000 }
    }

    pub fn seconds(self) -> u64
        ensures { result ≡ self.seconds }
    {
        self.seconds
    }
}

#[derive(Clone, Copy)]
pub struct Peer<T> {
    address: [u8; 4],
    pub port: u16,
    name: &'static str,
    marks: Option<([char; 1], u32, T)>,
    patience: Result<Delay, isize>,
}

impl<T> Peer<T> {
    pub const fn local(port: u16, mark: T) -> Peer<T> {
        Peer {
            address: [127, 0, 0, 1],
            port,
            name: NAME,
            marks: Some((['a'], 0xd800, mark)),
            patience: Ok(Delay::ZERO),
        }
    }
}

pub trait Waits {
    const TIMEOUT: core::time::Duration;
}

impl Waits for u8 {
    const TIMEOUT: core::time::Duration = core::time::Duration::from_millis(1500);
}

fn timeout_of<T: Waits>() -> core::time::Duration {
    T::TIMEOUT
}

pub fn timeout() -> core::time::Duration {
    timeout_of::<u8>()
}
