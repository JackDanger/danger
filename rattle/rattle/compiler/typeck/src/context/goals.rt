// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What waits for more to be known.

ghost { from Rattle.typeck.specs.Closed use GoalsBelow };
ghost { from Rattle.typeck.specs.Ids use HasAnyTy, HasGoal, HasTy, HasTys };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from std.List use map };

use super::Context;
use base::Span;
use std::mem::replace;
use types::{Goal, Ty};

#[derive(Drop)]
pub(super) struct Goals {
    pending: Vec<(Span, Goal)>,
    /// Memory that takes the place of `pending` while those goals are being solved.
    spare: Vec<(Span, Goal)>,
    /// Those that a lookup or the solver has just added, which have no span yet.
    pub(super) added: Vec<Goal>,
    /// Witnesses that types hold. Their goals wait, since a later use may decide them.
    postponed: Vec<Ty>,
    /// The witnesses of stuck goals that a guess might have solved, each with the assumption that
    /// it would take.
    contested: Vec<(Span, Ty, Option<Ty>)>,
    /// The `Self` of each path that doesn't say which form it means, and the origin's type or bound.
    open_paths: Vec<(Span, Ty, Ty)>,
    pub(super) diverging: Vec<Ty>,
    /// The values of `?`. Each is `()` if nothing else decides, as in `Err(error)?;`.
    pub(super) tried: Vec<Ty>,
}

impl Goals {
    pub(super) fn new() -> Self {
        Goals {
            pending: Vec::new(),
            spare: Vec::new(),
            added: Vec::new(),
            postponed: Vec::new(),
            contested: Vec::new(),
            open_paths: Vec::new(),
            diverging: Vec::new(),
            tried: Vec::new(),
        }
    }

    pub(super) fn clear(&mut self)
        ensures { GoalsBelow 0 self.new }
    {
        self.pending.clear();
        self.added.clear();
        self.postponed.clear();
        self.contested.clear();
        self.open_paths.clear();
        self.diverging.clear();
        self.tried.clear();
    }
}

impl Context<'_> {
    #[inline]
    pub(crate) fn has_new_goals(&self) -> bool {
        !self.goals.added.is_empty()
    }

    /// Gives a span to the new goals.
    #[inline]
    pub(crate) fn defer(&mut self, span: Span)
        ensures { self.new ≡ self.old }
    {
        add_all(&mut self.goals.pending, span, &self.goals.added);
        self.goals.added.clear();
    }

    pub(crate) fn drop_new_goals(&mut self)
        ensures { self.new ≡ self.old }
    {
        self.goals.added.clear();
    }

    /// Before the body's end, the first of these may be done: see the checker's `stuck_goals`.
    #[inline]
    pub(crate) fn pending(&self) -> &[(Span, Goal)]
        ensures { All (λ it. HasGoal self.now it.1) result.now }
    {
        &self.goals.pending
    }

    #[inline]
    pub(crate) fn add_goal(&mut self, span: Span, goal: Goal)
        requires { HasGoal self.old goal }
        ensures { self.new ≡ self.old }
    {
        self.goals.pending.push((span, goal));
    }

    /// Drops the goal that seeks this witness, and says whether there was one.
    pub(crate) fn withdraw(&mut self, sought: Ty) -> bool
        ensures { self.new ≡ self.old }
    {
        let (goals, mut is_found) = (self.take_pending(), false);
        for &(span, goal) in &goals {
            if !is_found && matches!(goal, Goal::Holds { witness, .. } if witness == sought) {
                is_found = true;
            } else {
                self.add_goal(span, goal);
            }
        }
        is_found
    }

    #[inline]
    pub(crate) fn take_pending(&mut self) -> Vec<(Span, Goal)>
        ensures { (self.new ≡ self.old) × All (λ it. HasGoal self.new it.1) result }
    {
        let mut spare = replace(&mut self.goals.spare, Vec::new());
        spare.clear();
        replace(&mut self.goals.pending, spare)
    }

    /// Puts these before those that have been added since `take_pending`.
    #[inline]
    pub(crate) fn restore_pending(&mut self, mut goals: Vec<(Span, Goal)>)
        requires { All (λ it. HasGoal self.old it.1) goals }
        ensures { self.new ≡ self.old }
    {
        goals.append(&mut self.goals.pending);
        self.goals.spare = replace(&mut self.goals.pending, goals);
    }

    #[inline]
    pub(crate) fn postponed(&self) -> &[Ty]
        ensures { HasTys self.now result.now }
    {
        &self.goals.postponed
    }

    pub(crate) fn postpone(&mut self, witness: Ty)
        requires { HasTy self.old witness }
        ensures { self.new ≡ self.old }
    {
        self.goals.postponed.push(witness);
    }

    pub(crate) fn clear_postponed(&mut self)
        ensures { self.new ≡ self.old }
    {
        self.goals.postponed.clear();
    }

    pub(crate) fn contested(&self) -> &[(Span, Ty, Option<Ty>)]
        ensures { All (λ it. HasTy self.now it.1 × HasAnyTy self.now it.2) result.now }
    {
        &self.goals.contested
    }

    pub(crate) fn keep_contested(&mut self, span: Span, witness: Ty, preferred: Option<Ty>)
        requires { HasTy self.old witness × HasAnyTy self.old preferred }
        ensures { self.new ≡ self.old }
    {
        self.goals.contested.push((span, witness, preferred));
    }

    pub(crate) fn open_paths(&self) -> &[(Span, Ty, Ty)]
        ensures { All (λ it. HasTy self.now it.1 × HasTy self.now it.2) result.now }
    {
        &self.goals.open_paths
    }

    pub(crate) fn keep_open_path(&mut self, span: Span, self_ty: Ty, origin: Ty)
        requires { HasTy self.old self_ty × HasTy self.old origin }
        ensures { self.new ≡ self.old }
    {
        self.goals.open_paths.push((span, self_ty, origin));
    }

    pub(crate) fn keep_diverging(&mut self, ty: Ty)
        requires { HasTy self.old ty }
        ensures { self.new ≡ self.old }
    {
        self.goals.diverging.push(ty);
    }

    pub(crate) fn has_tried(&self) -> bool {
        !self.goals.tried.is_empty()
    }

    pub(crate) fn keep_tried(&mut self, ty: Ty)
        requires { HasTy self.old ty }
        ensures { self.new ≡ self.old }
    {
        self.goals.tried.push(ty);
    }
}

#[inline]
fn add_all(pending: &mut Vec<(Span, Goal)>, span: Span, goals: &[Goal])
    ensures { pending.new ≡ pending.old ++ map (λ goal. (span, goal)) goals.now }
{
    for &goal in goals {
        pending.push((span, goal));
    }
}
