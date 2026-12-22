// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The question put to the kernel (13.7): `Γ , Λ ⊢ f p̄σ ≡ E[σ̂][f̄] : T[p̄σ]`.
//!
//! It is asked as a closed judgment of the kernel's own: whether `λ Γ Λ. refl` has the type
//! `(Γ Λ) → Id T[p̄σ] (f p̄σ) E[σ̂]`. This module writes the `Id`, over Γ, the block's functions as variables, and Λ; the
//! implementation closes it, keeps it, and asks once the functions are admitted ([`Sem::to_confirm`]). The kernel types
//! the question from nothing, and its typing of the left side gives R1 (13.1).

use super::lambda;
use super::walk::{self, Applied, ClauseOver};
use crate::lower;
use crate::sem::{Ask, Asked, Check, Premise, Question, Rule, Sem, SortOf, Tm, Typed};
use crate::state::Entry;
use crate::text::Function;
use crate::tree;
use crate::why::{ClauseAt, FailedOf, Made, Why};

/// The question of a clause, where `e` is the E that 13.6's reading gave and `function` heads the left side. When the run seeks a refusal's words
/// ([`Sem::seeking`]), it also returns the refusal to give if the kernel answers "no" (13.10); that refusal is made here, where Λ's binders are in scope.
pub(super) fn the_question<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    stated: &ClauseOver<S::T>,
    check: Check,
    function: Tm<S>,
    e: &Tm<S>,
) -> Made<S, (Question<S::T>, Option<FailedOf<S>>)> {
    let (lambda, one) = (&stated.state, &stated.clause);
    let at = tree::clause(f, one.clause).at;
    let goal = [Typed::a_type(lambda.goal)];
    // What is left of T is the Kan type T' (13.3, 1): at a pretype `Id` cannot be formed.
    let by = Asked::new(Rule::Statement, Premise::GoalSort);
    let sort = match lambda.goal_sort_of_a_statement() {
        Some(sort) => Ok(sort),
        None => s.sort(lambda.goal),
    };
    let SortOf::Kan(level) = lambda.asked(sort, s, by, &goal, at)? else {
        let why = Why::GoalIsAPretype {
            goal: lambda.goal,
            node: by,
        };
        return Err(lambda.refused(s, why, at).into());
    };
    let brought_in = super::brought_in(lambda);
    let dead = lambda::sigma_hat(s, lambda, &one.places, at)?;

    let written = (|| -> Ask<(Tm<S>, Tm<S>, Tm<S>)> {
        // `E[σ̂]`, not E: what was read over Λ may name a dead binder. At a pretype goal it is applied to Λᵍ: E is most
        // often a λ, which the kernel checks and does not infer, so the head of the application states its type (9.7).
        let mut right = s.put_in(e, &dead)?;
        if let Some(left_type) = lower::left_type(s, lambda.goal, &brought_in)? {
            let head = s.ascribe(left_type, right);
            let args = lower::args_of(s, &brought_in);
            right = lower::apply(s, head, args);
        }
        // `f p̄σ`, and Λᵍ after it, each at its live binder.
        let mut left = function;
        let mut plain = Vec::new();
        let mut columns = lambda.label.columns.iter();
        let mut next = |s: &mut S| {
            let slot = columns.next().expect("a column for each that 3.8 made");
            let (value, _) = lambda.label.read(s, *slot)?;
            s.quote(value)
        };
        for applied in &walk::how_applied(lambda) {
            match applied {
                Applied::Plainly => plain.push(next(s)?),
                Applied::Together(n) => {
                    left = lower::apply(s, left, std::mem::take(&mut plain));
                    let dims = (0..*n).map(|_| next(s)).collect::<Ask<Vec<_>>>()?;
                    left = s.ext_app(left, dims);
                }
            }
        }
        plain.extend(lower::args_of(s, &brought_in));
        let left = lower::apply(s, left, plain);
        let ty = s.quote_type(lambda.goal)?;
        Ok((s.id(level, ty, left.clone(), right.clone()), left, right))
    })();
    let by = Asked::new(Rule::Statement, Premise::Emission);
    let (id, left, right) = lambda.asked(written, s, by, &goal, at)?;

    // The two sides as values are for the words alone.
    let if_not = if s.seeking() {
        let sides = (|| Ok((s.eval(&left)?, s.eval(&right)?)))();
        let (left, right) = lambda.asked(sides, s, by, &goal, at)?;
        let why = Why::ClauseNotConfirmed {
            clause: ClauseAt { id: one.clause, at },
            over: lambda.told(),
            left,
            right,
            ty: lambda.goal,
        };
        Some(lambda.refused(s, why, at))
    } else {
        None
    };
    let mut over = Vec::new();
    for entry in super::in_sight(lambda) {
        match entry {
            Entry::Variable(v) => over.push((v.bound.var, Some(v.bound.ty))),
            Entry::Cube(c) => over.extend(c.dims.iter().map(|dim| (dim.0, None))),
        }
    }
    let question = Question {
        check,
        clause: one.clause,
        at,
        over,
        id,
    };
    Ok((question, if_not))
}
