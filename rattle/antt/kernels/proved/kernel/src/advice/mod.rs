// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Strategy, limits and bookkeeping. The proof assumes nothing of what these functions answer, so they are any safe Rust.
//! They make, keep and hand back no tree, and what one answers depends on its arguments alone, unless it takes `&mut Advice`.
use crate::prelude::*;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

pub mod check;
pub mod code;
pub mod cof;
pub mod conv;
pub mod data;
pub mod door;
pub mod eval;
pub mod kan;
pub mod native;

#[derive(Default)]
pub struct Advice {
    /// the work of this task, its limit, and the work at which the innermost trial is cut short
    pub spent: u64,
    pub most: u64,
    pub until: u64,
    /// the lowest address of the stack that may be used
    pub floor: usize,
    pub door: door::State,
    pub cof: cof::State,
    pub eval: eval::State,
    pub code: code::State,
    pub kan: kan::State,
    pub native: native::State,
    pub conv: conv::State,
    pub check: check::State,
}

/// A table by words or their hashes. It forgets by count alone, so that steps do not turn on addresses.
#[derive(Default)]
pub struct Jotter<X>(HashMap<u64, X, BuildHasherDefault<Spread>>);

#[derive(Default)]
struct Spread(u64);

impl Hasher for Spread {
    fn write(&mut self, _: &[u8]) {
        unreachable!()
    }
    fn write_u64(&mut self, key: u64) {
        self.0 = key
    }
    fn finish(&self) -> u64 {
        let p = u128::from(self.0) * 0x9E37_79B9_7F4A_7C15;
        p as u64 ^ (p >> 64) as u64
    }
}

impl<X: Copy> Jotter<X> {
    #[inline(always)]
    pub fn get(&self, key: u64) -> Option<X> {
        self.0.get(&key).copied()
    }

    pub fn replace(&mut self, key: u64, x: X) -> Option<X> {
        if self.0.len() >= 1 << 20 {
            self.0.clear();
        }
        self.0.insert(key, x)
    }

    pub fn clear(&mut self) {
        if !self.0.is_empty() {
            self.0.clear();
            self.0.shrink_to(400);
        }
    }
}

/// What unwinds.
#[derive(Debug)]
pub enum Stop {
    No(u8),
    /// as wire.md numbers them
    Limit(u8),
}

pub const KINDS: &[&str] = &[
    "AnnotationMismatch",
    "BoundaryMismatch",
    "CannotInfer",
    "CofibrationNotEntailed",
    "ConstructorArity",
    "DuplicateDefinition",
    "ExpectedCofibration",
    "ExpectedComposite",
    "ExpectedDataType",
    "ExpectedDimension",
    "ExpectedFunction",
    "ExpectedPath",
    "ExpectedRecord",
    "ExpectedType",
    "ExpectedVType",
    "ExtBoundaryScope",
    "FieldMismatch",
    "IllSorted",
    "IndexMismatch",
    "InvalidLiteral",
    "InvalidRecordType",
    "InvalidSeal",
    "InvalidSignature",
    "LevelArity",
    "LevelScope",
    "LevelTooLarge",
    "NotKan",
    "TypeMismatch",
    "UnboundVariable",
    "UnknownData",
    "UnknownDefinition",
    "UnknownField",
    "Internal",
];

/// The mark of a value in which a variable of 𝕀 or 𝔽 occurs.
pub const ATOMS: u8 = 1;

#[cold]
pub fn stop(why: Stop) -> ! {
    std::panic::resume_unwind(Box::new(why))
}

#[cold]
pub fn refuse(kind: u8) {
    stop(Stop::No(kind))
}

pub fn begin_task(a: &mut Advice) {
    (a.spent, a.until) = (0, u64::MAX);
    a.door.begin_task();
    a.cof.begin_task();
    a.eval.begin_task();
    a.code.begin_task();
    a.kan.begin_task();
    a.native.begin_task();
    a.conv.begin_task();
    a.check.begin_task();
}

#[inline]
fn stack_address() -> usize {
    let here = 0u8;
    // (address: of the stack, for its floor)
    std::ptr::from_ref(&here).addr()
}

#[inline(always)]
pub fn stack(a: &Advice) {
    if stack_address() < a.floor {
        stop(Stop::Limit(1))
    }
}

/// For `antt_proved::Kernel::open`, which tries it at 255 to see that this crate has overflow checks.
#[inline(never)]
pub fn successor(n: u8) -> u8 {
    n + 1
}

/// Counts work. True if a trial is cut short: evaluation then stops where it stands, and nothing is remembered as final.
#[inline(always)]
pub fn tick(a: &mut Advice, work: u64) -> bool {
    a.spent = a.spent.wrapping_add(work);
    if a.spent > a.most {
        stop(Stop::Limit(2))
    }
    a.spent > a.until
}

/// Counts the work of closing a text over very many variables.
pub fn wide_closure(a: &mut Advice, t: T) {
    tick(
        a,
        if store::listed(t) == 0 {
            loose(t)
        } else {
            store::listed(t)
        } as u64
            / 16,
    );
}

#[inline(always)]
pub fn cut(a: &Advice) -> bool {
    a.spent > a.until
}

/// Begins a trial. The answer is for `end_trial`.
pub fn begin_trial(a: &mut Advice, work: u64) -> u64 {
    let outer = a.until;
    a.until = outer.min(a.spent.saturating_add(work));
    outer
}

/// Whether the trial ran to its end.
pub fn end_trial(a: &mut Advice, outer: u64) -> bool {
    let whole = !cut(a);
    a.until = outer;
    whole
}

#[inline(always)]
pub fn put_off(t: T) -> bool {
    weight(t) > 96 && !(UNIV..=ELIM).contains(&tag(t))
        || tag(t) == CASES
        || tag(t) == APP && tag(kid(t, 0)) == CASES
}

/// A closed text is its own value. Else that is a node of the task, which has cells.
#[inline(always)]
pub fn stays(t: T) -> bool {
    !lasting(t) || tag(t) >= BINDERS && tag(t) != LET
}

#[inline(always)]
pub fn variable_marks(ty: T) -> u8 {
    if matches!(tag(ty), DIMT | COFT) {
        ATOMS
    } else {
        0
    }
}

/// The tags whose nodes have cells of their own: all but those that never compute.
pub const CELLED: u128 = {
    let (mut all, mut t) = (0, 0);
    while t < 128 {
        all |= (eval::MOVES[t] as u128) << t;
        t += 1;
    }
    all
};
