// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the walk reads.

ghost { from Rattle.body.specs.Internal.Readers use HasNames };
ghost { from Rattle.body.specs.Ranges use HasPoint };
ghost { from Rattle.body.specs.Reading use read };
ghost { from Rattle.derivation.specs.Handles.Input use body_of };
ghost { from Rattle.derivation.specs.Handles.Lookups use AreFor };
ghost { from RattleLemmas.Quantifiers use All };

use crate::lookups::Lookups;
use crate::source::{Reader, Source};
use base::Name;
use body::{Arm, Place, Point, Ranged, Statement, Variable};
use borrowck::{Solution, Solved};
use types::Access;

#[derive(Clone, Copy)]
pub(crate) struct Input<'a> {
    source: Source<'a>,
    pub(crate) solution: &'a Solution,
    /// The same, for what is looked up by point or variable.
    pub(crate) solved: Solved<'a>,
    lookups: &'a Lookups<'a>,
    pub(crate) by_hand: &'a [Name],
    pub(crate) may_be_canceled: bool,
    ghost has_lookups: { AreFor (read solved.function) lookups.now },
    ghost has_names: { HasNames (read solved.function) },
}

impl<'a> Input<'a> {
    ghost {
      from Rattle.body.specs.Ranges use
        CanEnter, HasKeys, HasPlace, HasPoint, HasVariable, Leads, StatementIn, points_of
    };
    ghost { from Rattle.derivation.specs.Handles.Lookups use ArmsFit, Fits, Lends };
    ghost { from Rattle.derivation.specs.Handles.Reader use body_in };
    ghost { from Rattle.derivation.specs.Handles.Input use body_of };
    ghost { from RattleLemmas.Quantifiers use All };
    ghost { from RattleLemmas.Options use IfSome };

    pub(crate) fn new(
        source: Source<'a>,
        function: Ranged<'a>,
        lookups: &'a Lookups<'a>,
        solution: &'a Solution,
        by_hand: &'a [Name],
        may_be_canceled: bool,
    ) -> Option<Self>
        requires { AreFor (read function) lookups.now }
        ensures body { IfSome result λ it. body_of it ≡ read function }
        ensures names { IfSome result λ _. HasNames (read function) }
    {
        let solved = Solved::new(function, solution)?;
        if !function.has_names() {
            return None;
        }
        Some(Input {
            source,
            solution,
            solved,
            lookups,
            by_hand,
            may_be_canceled,
        })
    }

    /// Like `Ranged`'s, with what was tested of the statement.
    #[inline]
    pub(crate) fn step(&self, point: Point, end: Point) -> (&'a Statement, Point)
        requires left { ¬ (point.field-0 ≡ end.field-0) }
        requires leads { (targets : ℕ) × Leads (body_of self.now) targets point.field-0 end.field-0 }
        ensures point { HasPoint (body_of self.now) point }
        ensures has { StatementIn (body_of self.now) result.0.now }
        ensures fits { Fits (body_of self.now) self.now.lookups.now result.0.now }
        ensures leads {
            (targets : ℕ)
            → Leads (body_of self.now) targets point.field-0 end.field-0
            → CanEnter (body_of self.now) targets result.0.now
              × Leads (body_of self.now) targets result.1.field-0 end.field-0
        }
    {
        self.ranged().step(point, end)
    }

    pub(crate) fn lent_by(&self, variable: Variable) -> Access
        requires variable { HasVariable (body_of self.now) variable }
        requires lends { Lends (body_of self.now) self.now.lookups.now variable }
    {
        self.lookups.lent_by(self.ranged(), variable)
    }

    /// The variant that an arm is for, if the switch is on an enum and the arm has one key.
    pub(crate) fn only_variant(&self, place: Place, arms: &[Arm], index: usize) -> Option<u32>
        requires place { HasPlace (body_of self.now) place }
        requires index { index < length arms.now }
        requires keys { All (HasKeys (body_of self.now)) arms.now }
        requires fit { ArmsFit (body_of self.now) self.now.lookups.now place arms.now }
    {
        let function = self.ranged();
        let count = self.lookups.of_place(function, place).variants?;
        only_key(function.keys(arms[index]), count)
    }

    #[inline]
    pub(crate) fn ranged(&self) -> Ranged<'a>
        ensures { read result ≡ body_of self.now }
    {
        self.solved.function()
    }

    #[inline]
    pub(crate) fn source(&self) -> Reader<'a>
        ensures { body_in result ≡ body_of self.now }
    {
        Reader::new(self.source, self.ranged(), self.lookups)
    }

    pub(crate) fn is_by_hand(&self, point: Point) -> bool
        requires { HasPoint (body_of self.now) point }
    {
        for wanted in self.by_hand {
            if let Some(label) = self.source().label_at(point)
                && label == wanted.as_str()
            {
                return true;
            }
        }
        false
    }

    pub(crate) fn point_count(&self) -> u32
        ensures { result ≡ points_of (body_of self.now) }
    {
        self.ranged().on_cancel().end().index()
    }
}

fn only_key(keys: &[u64], _count: u32) -> Option<u32>
    requires { All (λ key. key < _count) keys.now }
{
    if keys.len() == 1 {
        Some(keys[0] as u32)
    } else {
        None
    }
}
