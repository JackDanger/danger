// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One closed term.

ghost { from Rattle.mir_optimizer.specs.Terms use IsHead };

use super::TermId;
use base::ItemId;
use mir::{Format, Ty};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Head {
    Scalar(Ty),
    MaybeUninit,
    Array(u64),
    Simd(u32),
    Const(u64),
    Named(ItemId),
    /// An impl or a function. With its generic arguments, a function is an *instance*.
    Applied(ItemId),
}

/// A term whose head is this function.
#[derive(Clone, Copy)]
pub struct Instance {
    pub function: ItemId,
    pub term: TermId,
}

#[derive(Drop)]
pub struct Node {
    pub head: Head,
    pub arguments: Vec<TermId>,
    /// It is the same on every thread and in every crate.
    pub hash: u64,
    /// How deeply its arguments nest.
    pub depth: u32,
}

pub fn hash_of(head: Head) -> u64
    requires { IsHead head }
{
    let (kind, payload) = match head {
        Head::MaybeUninit => (1, 0),
        Head::Array(length) => (2, length),
        Head::Simd(count) => (3, count as u64),
        Head::Const(number) => (4, number),
        Head::Named(id) => (5, id.to_bits()),
        Head::Applied(id) => (6, id.to_bits()),
        Head::Scalar(Ty::Unit) => (8, 0),
        Head::Scalar(Ty::Bool) => (9, 0),
        Head::Scalar(Ty::Usize) => (10, 0),
        Head::Scalar(Ty::Isize) => (11, 0),
        Head::Scalar(Ty::RawPointer) => (12, 0),
        Head::Scalar(Ty::NonNull) => (13, 0),
        Head::Scalar(Ty::Int(ty)) => (if ty.is_signed() { 14 } else { 15 }, ty.width() as u64),
        Head::Scalar(Ty::Float(format)) => (16, (format == Format::Binary64) as u64),
        Head::Scalar(Ty::MaybeNan(format)) => (17, (format == Format::Binary64) as u64),
        Head::Scalar(Ty::Term(_)) => unreachable!(),
    };
    mix(mix(0, kind), payload)
}

/// Where an instance's hash starts.
pub fn function_hash(id: ItemId) -> u64 {
    mix(mix(0, 7), id.to_bits())
}

/// The fraction of the golden ratio, in 64 bits.
const MULTIPLIER: u64 = 0x9e37_79b9_7f4a_7c15;

#[inline]
pub fn mix(hash: u64, word: u64) -> u64 {
    let first = (hash.rotate_left(23) ^ word).wrapping_mul(MULTIPLIER);
    let second = (first ^ (first >> 32)).wrapping_mul(MULTIPLIER);
    second ^ (second >> 29)
}
