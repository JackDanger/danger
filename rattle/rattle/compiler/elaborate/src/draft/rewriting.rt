// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writing all of a finished draft's statements anew.

ghost { from Rattle.elaborate.specs.Internal.Balance use Nests };
ghost {
  from Rattle.elaborate.specs.Internal.Drafting use Edits, HasAny, HasOp, HasOps, IsWhole, Sizes
};
ghost { from Rattle.elaborate.specs.Internal.Ends use op_terms };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::draft::Draft;
use crate::draft::balance::{Takes, add};
use crate::op::{Name, Op};
use crate::place::Place;
use base::Span;
use stack::Stack;
use std::marker::Model;

#[derive(Drop)]
pub(crate) struct Rewrite<'a> {
    draft: &'a Draft,
    /// The variable that shared returns leave their value in.
    kept: Option<Place>,
    ops: Vec<(Op, Span, Name)>,
    around: Stack<Takes>,
    /// Whether each statement so far fits where it is.
    fits: bool,
    ghost invariant: {
        (IsTrue fits → Nests ops around)
          × (HasAny draft.now kept × HasOps draft.now ops)
    },
}

/// A contract sees the draft.
impl<'a> Model for Rewrite<'a> {
    ghost Value = { Sizes };

    ghost Rewrite = {
        λ draft kept ops around fits. draft.now
    };
}

impl<'a> Rewrite<'a> {
    /// It uses the memory of `spare`.
    pub fn new(draft: &'a Draft, kept: Option<Place>, mut spare: Vec<(Op, Span, Name)>) -> Self
        requires { HasAny draft.now kept }
        ensures { result ≡ draft.now }
    {
        spare.clear();
        spare.reserve(draft.op_count());
        Rewrite {
            draft,
            kept,
            ops: spare,
            around: Stack::new(),
            fits: true,
        }
    }

    #[inline(always)]
    pub fn draft(&self) -> &'a Draft
        ensures { result.now ≡ self.now }
    {
        self.draft
    }

    pub fn kept(&self) -> Option<Place>
        ensures { HasAny self.now result }
    {
        self.kept
    }

    #[inline(always)]
    pub fn push(&mut self, op: Op, span: Span, name: Name)
        requires { HasOp self.old op × (op_terms op ≤ self.old.terms) }
        ensures { self.new ≡ self.old }
    {
        if !add(&mut self.ops, &mut self.around, (op, span, name)) {
            self.fits = false;
        }
    }

    /// It gives the statements if they nest.
    pub fn finish(self) -> Option<Vec<(Op, Span, Name)>>
        ensures { IfSome result (λ it. HasOps self it × Nests it []) }
    {
        let Rewrite {
            ops,
            around,
            fits,
            ..
        } = self;
        if fits && around.is_empty() {
            Some(ops)
        } else {
            None
        }
    }
}

impl Draft {
    pub fn op_count(&self) -> usize {
        self.ops.len()
    }

    /// It gives the old ones back.
    pub fn set_ops(&mut self, ops: Vec<(Op, Span, Name)>) -> Vec<(Op, Span, Name)>
        requires { IsWhole self.old × HasOps self.old ops × Nests ops [] }
        ensures { Edits self.old self.new }
    {
        std::mem::replace(&mut self.ops, ops)
    }
}
