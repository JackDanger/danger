// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A derived drop ends, panics and shows what its fields' drops do.

#![total]

pub struct Fuse {
    pub is_lit: bool,
}

impl Drop for Fuse {
    fn drop(&mut self)
        total_if { self.is_lit ≡ false }
        panics_only_if { self.is_lit ≡ true }
    {
        if self.is_lit {
            panic!();
        }
    }
}

#[derive(Drop)]
pub enum Failure {
    Blown(u8, Fuse),
    Other,
}

#[derive(Drop)]
pub struct Reader<S> {
    source: S,
    buffer: Vec<u8>,
    failure: Option<Failure>,
}

#[derive(Drop)]
pub enum Either<L, R> {
    Left(L),
    Right(R),
    Neither,
}

#[derive(Drop)]
pub struct Writer<'a> {
    out: &'a mut u8,
    buffer: Vec<u8>,
}

pub trait Takes<T> {}

/// Its impl of `Drop` may depend on lifetimes, though dropping its field runs no code.
#[derive(Drop)]
pub struct Feeder<'a, S: Takes<u8>>(&'a mut S);

#[derive(Drop)]
pub enum Cursor<'a> {
    At(&'a mut u8, usize),
    Done(Vec<u8>),
}

/// Its invariant makes up for its fuse's conditions, so its drop has none.
#[derive(Drop)]
pub struct Capped<'a> {
    out: &'a mut u8,
    cap: u8,
    fuse: Fuse,
    ghost fits: { out.old ≤ cap },
    ghost is_safe: { fuse.is_lit ≡ false },
}

#[derive(Drop)]
pub enum Slot<'a> {
    Empty,
    Small { out: &'a mut u8, ghost fits: { out.old ≤ 9 } },
}

/// Its drop shows nothing of its invariant.
#[derive(Drop)]
pub struct Counted<'a, T> {
    items: &'a mut Vec<T>,
    count: usize,
    ghost is_exact: { count ≡ length items.old },
}

pub trait Number: Copy {}

/// Its first field is never dropped.
#[derive(Drop)]
pub struct Scaled<N: Number>(N, Vec<u8>);

pub fn holds_no_fuse(byte: u8) {
    let _failure = Failure::Other;
    let _either: Either<u8, Fuse> = Either::Left(byte);
    let _pair: (u8, Option<Fuse>) = (byte, None);
}

pub fn holds_a_safe_one() {
    let _failure = Failure::Blown(0, Fuse { is_lit: false });
    let _triple = (0u8, Fuse { is_lit: false }, Failure::Other);
}

pub fn needs_no_goal<T: Drop>(_it: Either<Vec<T>, (T, u8)>) {}

pub fn ends_a_parameter(x: &mut u8)
    ensures { x.new ≡ x.old }
{
    let _reader = Reader { source: x, buffer: Vec::new(), failure: None };
}

pub fn ends_a_field(x: &mut u8)
    ensures { x.new ≡ 7 }
{
    let writer = Writer { out: x, buffer: Vec::new() };
    *writer.out = 7;
    drop(writer);
}

pub fn ends_under_an_invariant(x: &mut u8, y: &mut u8)
    requires { y.old ≤ 9 }
    ensures { (x.new ≡ 7) × (y.new ≡ y.old) }
{
    let capped = Capped { out: x, cap: 255, fuse: Fuse { is_lit: false } };
    *capped.out = 7;
    let _slot = Slot::Small { out: y };
}

#[derive(Drop)]
pub struct Leaked {
    pub count: &'static mut u32,
}

#[derive(Drop)]
pub struct PartlyLeaked<'a> {
    pub count: &'static mut u32,
    pub out: &'a mut u8,
}

pub fn ends_beside_a_leak(count: &'static mut u32, x: &mut u8)
    ensures { x.new ≡ x.old }
{
    let _both = PartlyLeaked { count, out: x };
}
