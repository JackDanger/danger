// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a draft's statements nest.

ghost {
  from Rattle.elaborate.specs.Internal.Balance use
    Allows, IsAt, IsPlain, Nests, after, mark_of, open_at, opened_of
};
ghost { from Rattle.elaborate.specs.Internal.Drafting use HasOp, IsBalanced, IsWhole };
ghost { from Rattle.elaborate.specs.Internal.Ends use op_terms };
ghost { from Rattle.elaborate.types use draft-balance-Mark as Mark };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };
ghost { from native.List use length as vec_len, set };

use crate::draft::Draft;
use crate::op::{Name, Op};
use base::Span;
use stack::Stack;

/// The arms that an open statement can still be given.
#[derive(Clone, Copy)]
pub(crate) enum Takes {
    NoArm,
    /// One with no keys.
    LastArm,
    AnyArm,
}

/// The open statements, but for the outermost scope.
#[derive(Drop)]
pub(crate) struct Nesting {
    written: Stack<Takes>,
    /// Those inside them whose start can't be reached. Nothing is written in these.
    skipped: Stack<Takes>,
}

impl Nesting {
    pub fn new() -> Self
        ensures { (result.written ≡ []) × (result.skipped ≡ []) }
    {
        Nesting {
            written: Stack::new(),
            skipped: Stack::new(),
        }
    }

    pub fn clear(&mut self)
        ensures { (self.new.written ≡ []) × (self.new.skipped ≡ []) }
    {
        if !self.written.is_empty() || !self.skipped.is_empty() {
            *self = Nesting::new();
        }
    }

    /// Whether the start of the innermost one can be reached.
    pub fn is_entered(&self) -> bool {
        self.skipped.is_empty()
    }

    #[inline(always)]
    pub fn add(&mut self, ops: &mut Vec<(Op, Span, Name)>, it: (Op, Span, Name), is_reached: bool)
        requires { Allows (mark_of it.0) (opened_of self.old) }
        ensures ops { (ops.new ≡ ops.old) ⊎ (ops.new ≡ ops.old ++ it ∷ []) }
        ensures opened { opened_of self.new ≡ after (mark_of it.0) (opened_of self.old) }
        ensures nests {
            Nests ops.old self.old.written → Nests ops.new self.new.written
        }
    {
        if self.skipped.is_empty() && (is_reached || !matches!(mark(it.0), Mark::Opens(_))) {
            add(ops, &mut self.written, it);
        } else {
            pass(&mut self.skipped, mark(it.0));
        }
    }

    #[inline(always)]
    pub fn close(&mut self, ops: &mut Vec<(Op, Span, Name)>, it: (Op, Span, Name))
        requires { (mark_of it.0 ≡ Mark.Close) × (0 < length (opened_of self.old)) }
        ensures ops { (ops.new ≡ ops.old) ⊎ (ops.new ≡ ops.old ++ it ∷ []) }
        ensures opened { opened_of self.new ≡ drop 1 (opened_of self.old) }
        ensures count { length (opened_of self.new) + 1 ≡ length (opened_of self.old) }
        ensures nests {
            Nests ops.old self.old.written → Nests ops.new self.new.written
        }
    {
        self.add(ops, it, true);
    }

    #[inline(always)]
    pub fn add_plain(&mut self, ops: &mut Vec<(Op, Span, Name)>, it: (Op, Span, Name))
        requires { IsPlain it.0 }
        ensures ops { ops.new ≡ ops.old ++ it ∷ [] }
        ensures nests {
            Nests ops.old self.old.written → Nests ops.new self.old.written
        }
        ensures same { self.new ≡ self.old }
    {
        add(ops, &mut self.written, it);
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Mark {
    Plain,
    Opens(Takes),
    /// With how many keys it has.
    Arm(u32),
    Close,
}

#[inline(always)]
pub(crate) fn mark(op: Op) -> Mark
    ensures { result ≡ mark_of op }
{
    match op {
        Op::Scope(_) | Op::Block | Op::Loop | Op::Await { .. } => Mark::Opens(Takes::NoArm),
        Op::Branch(_) => Mark::Opens(Takes::LastArm),
        Op::Switch(_) => Mark::Opens(Takes::AnyArm),
        Op::Arm(keys) => Mark::Arm(keys.len),
        Op::Close(_) => Mark::Close,
        _ => Mark::Plain,
    }
}

/// Adds a statement, and says whether it fits there.
#[inline(always)]
pub(super) fn add(
    ops: &mut Vec<(Op, Span, Name)>,
    around: &mut Stack<Takes>,
    it: (Op, Span, Name),
) -> bool
    ensures adds { ops.new ≡ ops.old ++ it ∷ [] }
    ensures fits {
        IsTrue result
        → (around.new ≡ after (mark_of it.0) around.old)
          × (Nests ops.old around.old → Nests ops.new around.new)
    }
    ensures allows { IsTrue result ↔ Allows (mark_of it.0) around.old }
    ensures stays { IsFalse result → around.new ≡ around.old }
{
    ops.push(it);
    pass(around, mark(it.0))
}

/// Replaces a plain statement with another, and says whether it was plain.
pub(crate) fn put(ops: &mut Vec<(Op, Span, Name)>, position: usize, it: (Op, Span, Name)) -> bool
    requires { (position < vec_len ops.old) × IsPlain it.0 }
    ensures sets {
        (ops.new ≡ set ops.old position it) ⊎ (ops.new ≡ ops.old)
    }
    ensures fits { (left : _) → Nests ops.old left → Nests ops.new left }
{
    if !matches!(mark(ops[position].0), Mark::Plain) {
        return false;
    }
    ops[position] = it;
    true
}

/// Says whether the statement fits there. If not, nothing changes.
#[inline(always)]
pub(super) fn pass(around: &mut Stack<Takes>, it: Mark) -> bool
    ensures fits { IsTrue result → Allows it around.old × (around.new ≡ after it around.old) }
    ensures stays { IsFalse result → (Allows it around.old → ⊥) × (around.new ≡ around.old) }
{
    match it {
        Mark::Plain => {}
        Mark::Opens(takes) => around.push(takes),
        Mark::Arm(keys) => return pass_arm(around, keys),
        Mark::Close => return around.pop().is_some(),
    }
    true
}

fn pass_arm(around: &mut Stack<Takes>, keys: u32) -> bool
    ensures fits {
        IsTrue result
        → Allows (Mark.Arm keys) around.old × (around.new ≡ after (Mark.Arm keys) around.old)
    }
    ensures stays {
        IsFalse result → (Allows (Mark.Arm keys) around.old → ⊥) × (around.new ≡ around.old)
    }
{
    let Some(innermost) = around.pop() else {
        return false;
    };
    let (fits, next) = match innermost {
        Takes::AnyArm | Takes::LastArm if keys == 0 => (true, Takes::NoArm),
        Takes::AnyArm => (true, Takes::AnyArm),
        _ => (false, innermost),
    };
    around.push(next);
    fits
}

/// It is `Draft::op`, with what a reader needs to know.
#[inline(always)]
pub(crate) fn read(draft: &Draft, position: usize) -> Option<(Op, Span, Name)>
    requires { IsBalanced draft.now × (position ≤ length draft.now.written) }
    ensures has {
        IfSome result
          (λ it. HasOp draft.now it.0 × (op_terms it.0 ≤ draft.now.terms) × (position < 2 ^ usize_bits - 1))
    }
    ensures nests { IfSome result (λ it. IsAt draft.now.written position it.0) }
    ensures ends { result ≡ None → open_at draft.now.written position ≡ [] }
{
    draft.op(position)
}

/// It does nothing at run time.
#[inline(always)]
pub(crate) fn know_balanced(draft: &Draft)
    requires { IsWhole draft.now }
    ensures { IsBalanced draft.now }
{
    let _ = draft.ops.len();
}
