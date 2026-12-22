// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether each written clause holds by `refl` of the compiled function (section 13; 20.7): **two checks of antt's own
//! work, and no rule of the language.**
//!
//! A clause `f p̄ = e` is an equation that the compiled function must satisfy. The tree is built so that it does: it
//! refuses a split that is not exact, a clause that is not reached and a face that is not met. That what it admits
//! computes as its clauses say is argued rule by rule and tested, not proved: Goguen, McBride and McKinna's Theorem 24 is of
//! their design, and no theorem covers antt's. The verdict on a text is the tree's; what stands here looks for a fault in
//! the compiler. **Nothing here ever refuses the text.** Each check ends, for each clause, in one of three ways:
//!
//! - *confirmed*: the kernel, asked once the function is admitted, says that the equation holds ([`Sem::to_confirm`]);
//! - *not confirmed*: the kernel says no, or two things that antt made apart do not agree: antt's own fault;
//! - *silent*: the check could not be made. That is the check's own inability, and is counted ([`Sem::silent`]).
//!
//! | check | when | the equation's left side | over |
//! |---|---|---|---|
//! | 20.7's test ([`Check::TheLeaf`]) | a debug build | `f p̄`, read off the STATE's label at the clause's leaf | the leaf's own Δ |
//! | the oracle ([`Check::TheClause`]) | a run that asks for it | `f p̄σ`, made from the TEXT and the declared type | a telescope Λ of its own |
//!
//! Both read the body once more with the function opaque ([`Sem::read_opaque`]), so that a call stands as `f r̄` and no
//! hypothesis needs a value, and both make the question by the same code (`question`). The oracle has a walk of its own:
//!
//! | | rule | where |
//! |---|---|---|
//! | Λ, its live and dead binders, places, σ̂ | 13.2; 13.4, 2 to 6 | `lambda` |
//! | the walk, in the tree's order; its outcomes | 13.3, 13.5 | `walk` |
//! | section 7's steps | 13.4 | [`crate::unify`], as it stands, on a state whose form is a statement's |
//! | δ̂, where Λ meets the leaf | 13.8 | `bridge` |
//!
//! **When.** The tree has no finished form: a leaf is filled as the recursion comes to it. So a clause is checked at its
//! own leaf, and an absurd clause at its absurd split; a clause comes to exactly one of the two
//! ([`crate::tree::every_clause_has_its_leaf`]). There the path from the root is known, which gives the walk its order, and Λ
//! and the leaf's Δ are in scope together, which 13.8 wants.
//!
//! **A local `elim`** (13.11). The cases of the λ form and of the form with no motive (12.2, 12.3) are the clauses of the
//! function N that the form defines, with Γ⁺ as Γ. A flat case under a written motive (12.1) is the kernel's own rule. Of
//! such a case with a nested pattern c's method is stated, when the method has been made ([`of_a_method`]).

use crate::elim;
use crate::lower;
use crate::sem::{
    Asked, At, Check, ConDecl, Leaf, LeafName, Premise, Reading, Rule, Sem, Silent, Stage, Tm,
    Typed, Types, V,
};
use crate::state::{Entry, Label, State};
use crate::stop::{Asking, finish, settle};
use crate::text::{Body, Clause, ClauseId, Form, Function, Named, Pat, PatPlace, Plicity};
use crate::tree::{self, Alive};
use crate::why::{ClauseAt, Ended, FailedOf, Fault, Made, Why};

mod bridge;
pub(crate) mod lambda;
mod question;
#[cfg(test)]
mod tests;
mod walk;

use walk::{ClauseOver, End};

/// How a check ends, if it does not hand a question over.
enum Unmade<S: Sem> {
    /// A refusal, or a stop, was met on the way.
    Met(Ended<S::T, S::Here>),
    /// The walk's Λ grew too long.
    TooLong(usize),
}

impl<S: Sem, E: Into<Ended<S::T, S::Here>>> From<E> for Unmade<S> {
    fn from(ended: E) -> Self {
        Unmade::Met(ended.into())
    }
}

/// Runs a check of a clause **apart**: in a scope of its own, whose binders end with it, and with a stop state of its own
/// ([`Sem::apart`]), so that what stops or refuses in it neither stops nor refuses the match. Nothing comes back from it. What
/// it met is told to the implementation, which counts it, or tells it as antt's own fault where it is one.
fn heard<S: Sem>(
    s: &mut S,
    check: Check,
    clause: ClauseId,
    at: At<S>,
    made: impl FnOnce(&mut S) -> Result<(), Unmade<S>>,
) {
    s.apart(|s| {
        let said: Result<(), Silent<FailedOf<S>>> = s.scope(|s| match made(s) {
            Ok(()) => Ok(()),
            Err(Unmade::TooLong(binders)) => Err(Silent::TooLong(binders)),
            Err(Unmade::Met(Ended::Refused(failed))) => Err(Silent::Met(failed)),
            // (what stopped is read while the stop still stands)
            Err(Unmade::Met(Ended::Stopped(stop))) => {
                let asking = Asking::of(Asked::new(Rule::Statement, Premise::Carrying), Vec::new());
                let label = Label::empty(Form::Statement);
                Err(Silent::Met(finish(s, stop, asking, label, at)))
            }
        });
        if let Err(why) = said {
            s.silent(check, clause, why);
        }
    });
}

/// Whether a clause's whole body is `elim y [ ]` (4.8), by the text. Such a clause states nothing (13.3, 6), also where y's
/// slot is indirect and the clause comes to a leaf; beneath a cube that leaf's goal is not the function's (14.6).
fn is_absurd<T: Types>(f: &Function<T>, clause: ClauseId) -> bool {
    matches!(tree::clause(f, clause).body, Body::ElimOfNoCase(_))
}

/// The body of the one clause alive at a leaf (9.7), for [`crate::tree`]'s leaf; and the two checks of the clause. `st` is
/// the leaf's state, `one` the clause as the tree has it there, `leaf` what the elaborator is handed.
pub fn body<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &State<S::T>,
    one: &Alive<S::T>,
    leaf: Leaf<S::T>,
) -> Made<S, Tm<S>> {
    let at = tree::clause(f, one.clause).at;
    let body = s.body(leaf);
    let at_the_leaf = Asked::new(Rule::Leaf, Premise::Body);
    let body = st.asked(body, s, at_the_leaf, &[Typed::a_type(st.goal)], at)?;
    // 13.11: flat, a case under a written motive is the kernel's own rule. With a nested pattern its method is stated, once
    // that is made ([`of_a_method`]): here the case notes the tree's order. (Which of the two it is, the text says: whether
    // the tree has taken a pattern of the case's.)
    if let Some(orders) = &one.under_a_motive {
        if !one.met.is_empty() && !one.is_a_copy() {
            orders.borrow_mut().push((one.clause, one.met.clone()));
        }
        return Ok(body);
    }
    if is_absurd(f, one.clause) {
        return Ok(body);
    }
    // 20.7. The clause over its own leaf: no walk, so nothing can be stuck.
    if cfg!(debug_assertions) && s.tests_leaves() {
        heard(s, Check::TheLeaf, one.clause, at, |s| {
            let stated = ClauseOver {
                state: st.clone(),
                clause: one.clone(),
            };
            let function = s.the_function(f.id);
            asked_of_the_kernel(s, f, &stated, Check::TheLeaf, function)
        });
    }
    // Section 13. (It states a clause as it is written.)
    if s.states_clauses() && !one.is_a_copy() {
        heard(s, Check::TheClause, one.clause, at, |s| {
            let stated = walked(s, f, one.clause, &one.met, st)?;
            let function = s.the_function(f.id);
            asked_of_the_kernel(s, f, &stated, Check::TheClause, function)?;
            Ok(bridge::to_the_leaf(s, f, &stated, st, one)?)
        });
    }
    Ok(body)
}

/// An absurd clause (4.8) at its absurd split. `st` is the state there, `alive` the clauses alive: the absurd clause alone.
///
/// **Of the language:** its `where` block is read, over that state ([`Sem::read_the_block`]): what is refused there refuses
/// the text. **Of the oracle** (13.3, 6): the clause is walked to its empty split, and states nothing; the walk is the
/// check that its left-hand side is well typed (13.5).
pub fn absurd<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &State<S::T>,
    alive: &[Alive<S::T>],
) -> Made<S, ()> {
    // (under a written motive a case's columns are not the form's)
    for one in alive.iter().filter(|one| one.under_a_motive.is_none()) {
        let at = tree::clause(f, one.clause).at;
        // A case of a local `elim` has no `where` block. And what a reading is handed of such a case's names is made for a
        // check ([`elim::names_in_a_statement`]: the form's function, opaque), which reading the block for the language does not ask for.
        if st.label.form == Form::Clauses {
            let here = ClauseOver {
                state: st.clone(),
                clause: one.clone(),
            };
            let reading = reading(s, f, &here)?;
            let read = s.read_the_block(reading);
            st.asked(
                read,
                s,
                Asked::new(Rule::AbsurdSplit, Premise::Body),
                &[],
                at,
            )?;
        }
        if s.states_clauses() && !one.is_a_copy() {
            heard(s, Check::TheClause, one.clause, at, |s| {
                walked(s, f, one.clause, &one.met, st).map(|_| ())
            });
        }
    }
    Ok(())
}

/// 13.6 and 13.7: the clause's body is read over the state with the function opaque, and the question is handed over.
fn asked_of_the_kernel<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    stated: &ClauseOver<S::T>,
    check: Check,
    function: Tm<S>,
) -> Result<(), Unmade<S>> {
    let at = tree::clause(f, stated.clause.clause).at;
    let reading = reading(s, f, stated)?;
    let e = s.read_opaque(reading);
    let e = asked_at(e, s, stated, Stage::Reading, Premise::Body, at)?;
    let (question, if_not) = question::the_question(s, f, stated, check, function, &e)?;
    let handed_over = s.to_confirm(question, if_not);
    Ok(asked_at(
        handed_over,
        s,
        stated,
        Stage::Question,
        Premise::Emission,
        at,
    )?)
}

/// 13.11, under a written motive (12.1): **what is stated of a case with a nested pattern is c's method,**
/// `Γ⁺ , Λ ⊢ m_c p̄σ h̄ ≡ E[σ̂] : P ū (c p̄σ)`. The function is m_c, at the kernel's own type for c's method. Its columns are c's
/// fields, and after each recursive field its hypothesis, which is a binder of Λ that no pattern meets: a named
/// `(r → h)` reads as that binder. By the kernel's own ι, `N (c ā) ≡ m_c ā` at the hypotheses that N computes, this gives
/// `N (c p̄)σ ≡ E[σ̂]`; and it holds at every h̄, which is more.
///
/// It is made when the method is: no hypothesis is a call, so no function stands opaque, and the left side is headed by
/// the method's own term. `f` has c's cases as clauses whose columns are c's fields (12.5); `orders`, for each case that
/// has a nested pattern, the tree's order.
pub fn of_a_method<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    decl: &ConDecl<S::T>,
    method_type: V<S>,
    method: &Tm<S>,
    orders: &[(ClauseId, Vec<PatPlace<S::T>>)],
) {
    if !s.states_clauses() || orders.is_empty() {
        return;
    }
    // The columns; and which one each field has, a path constructor's dimensions counting as its last fields (11.1).
    let (mut binders, mut column_of) = (Vec::new(), Vec::new());
    for field in &decl.fields {
        column_of.push(binders.len());
        binders.push(match field.implicit {
            true => Plicity::Implicit,
            false => Plicity::Explicit,
        });
        if field.recursive.is_some() {
            binders.push(Plicity::Explicit);
        }
    }
    for _ in 0..decl.dims {
        column_of.push(binders.len());
        binders.push(Plicity::Explicit);
    }
    let with_its_hypotheses = |case: &Clause<S::T>| {
        let (mut written, mut explicit, mut named) = (case.explicit.iter(), Vec::new(), Vec::new());
        for (k, field) in decl.fields.iter().enumerate() {
            let by_name = (case.named.iter()).find(|n| n.positions.first() == Some(&Some(k)));
            let pattern = match field.implicit {
                true => by_name.map(|n| &n.pat),
                false => written.next(),
            };
            let (pattern, hypothesis) = match pattern {
                Some(Pat::WithHypothesis {
                    field,
                    hypothesis,
                    at,
                }) => (Some((**field).clone()), hypothesis.map(|h| (h, *at))),
                other => (other.cloned(), None),
            };
            match (pattern, by_name) {
                (Some(pat), Some(n)) if field.implicit => named.push(Named {
                    positions: vec![Some(column_of[k])],
                    name_at: n.name_at,
                    pat,
                    after: explicit.len(),
                    passed_over: n.passed_over,
                }),
                (Some(pat), _) => explicit.push(pat),
                (None, _) => {}
            }
            if field.recursive.is_some() {
                explicit.push(match hypothesis {
                    Some((name, at)) => Pat::Variable { name, at },
                    None => Pat::blank(case.at),
                });
            }
        }
        explicit.extend(written.cloned());
        Clause {
            explicit,
            named,
            ..case.clone()
        }
    };
    let of_the_method = Function {
        id: f.id,
        at: f.at,
        ty: method_type,
        explicit: binders.iter().filter(|b| **b == Plicity::Explicit).count(),
        binders,
        clauses: f.clauses.iter().map(with_its_hypotheses).collect(),
    };
    for (case, met) in orders {
        if is_absurd(&of_the_method, *case) {
            continue;
        }
        let at = tree::clause(&of_the_method, *case).at;
        let met: Vec<PatPlace<S::T>> = (met.iter())
            .map(|place| PatPlace {
                column: column_of[place.column],
                path: place.path.clone(),
            })
            .collect();
        heard(s, Check::TheClause, *case, at, |s| {
            let nowhere = State::empty(Form::Statement, method_type);
            let stated = walked(s, &of_the_method, *case, &met, &nowhere)?;
            // (a λ is checked and not inferred, so the head of the application states its type)
            let stated_at = s.quote(method_type);
            let stated_at = asked_at(
                stated_at,
                s,
                &stated,
                Stage::Question,
                Premise::Emission,
                at,
            )?;
            let function = s.ascribe(stated_at, method.clone());
            asked_of_the_kernel(s, &of_the_method, &stated, Check::TheClause, function)
        });
    }
}

/// The walk of a clause that the tree has brought to a leaf or to an absurd split (13.3), held to 13.5: "The walk and
/// the tree must agree on 'yes' against 'no instance'." The tree has said yes. `st` is the tree's state there.
fn walked<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    clause: ClauseId,
    met: &[PatPlace<S::T>],
    st: &State<S::T>,
) -> Result<ClauseOver<S::T>, Unmade<S>> {
    let at = tree::clause(f, clause).at;
    match walk::walk(s, f, clause, met, st.root.as_ref())? {
        End::Yes(walked) => Ok(*walked),
        End::TooLong(binders) => Err(Unmade::TooLong(binders)),
        End::NoInstance => {
            let fault = Fault::WalkAndTreeDiffer {
                clause: ClauseAt { id: clause, at },
                case: Box::new(st.label_now(s, at)?),
                tree_refutes: false,
            };
            Err(st.refused(s, Why::Internal(fault), at).into())
        }
    }
}

/// What 3.8's rider brought in, as it stands: the live entries, in the order of the bringing in (15.4).
fn brought_in<T: Types>(st: &State<T>) -> Vec<Entry<T>> {
    let mut entries: Vec<Entry<T>> = (st.delta.iter())
        .filter(|e| e.brought_in().is_some() && !st.is_dead(e.key()))
        .cloned()
        .collect();
    entries.sort_by_key(Entry::brought_in);
    entries
}

/// The entries of a clause's state that a check has to do with: what its reading has in sight ([`Reading::lambda`]) and what
/// its question is closed over ([`crate::sem::Question::over`]), which are to be one list: a metavariable that is made in the
/// reading can name whatever is in sight. A hypothesis and a `Below` argument of a leaf's state are left out: with the
/// function opaque no call is served, so nothing names them, and nothing is typed over them. Λ has none.
fn in_sight<T: Types>(st: &State<T>) -> impl Iterator<Item = &Entry<T>> {
    let left_out = st.left_out();
    (st.delta.iter()).filter(move |e| !left_out.contains(&e.key()))
}

/// What 13.6's reading is handed: `Γ , Λ , each slot x ≔ σx , f̄ ⊢ e ⇐ T[p̄σ]`.
fn reading<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    stated: &ClauseOver<S::T>,
) -> Made<S, Reading<S::T>> {
    let (st, one) = (&stated.state, &stated.clause);
    let at = tree::clause(f, one.clause).at;
    let goal = [Typed::a_type(st.goal)];
    let emission = Asked::new(Rule::Statement, Premise::Emission);
    // As at a leaf (9.7, 15.4): where the rider brought binders in, the body is read against the Π over them.
    let left = lower::left_type(s, st.goal, &brought_in(st));
    let against = match st.asked(left, s, emission, &goal, at)? {
        Some(ty) => {
            let value = s.eval(&ty);
            st.asked(value, s, emission, &goal, at)?
        }
        None => st.goal,
    };
    let mut names: Vec<LeafName<S::T>> = Vec::with_capacity(one.names.len());
    for &(name, slot) in &one.names {
        let (value, ty) = st.carried(st.label.read(s, slot), s, at)?;
        names.push(LeafName {
            name,
            value,
            ty,
            own: st.label.row(slot).own,
            hypothesis: false,
            catches: one.catches(&st.label, slot),
        });
    }
    // 13.11: with the function opaque a named hypothesis reads as the call that 12.4 says it is.
    names.extend(elim::names_in_a_statement(s, f, st, one)?);
    Ok(Reading {
        clause: one.clause,
        against,
        names,
        lambda: in_sight(st).flat_map(lambda::binders).collect(),
        plain: st.label.plain_order().to_vec(),
    })
}

/// An answer passes; a stop becomes the refusal, told with the stage that was at work (13.10, 18.3).
fn asked_at<S: Sem, R>(
    answer: crate::sem::Ask<R>,
    s: &mut S,
    stated: &ClauseOver<S::T>,
    stage: Stage,
    premise: Premise,
    at: At<S>,
) -> Made<S, R> {
    let asking = || Asking {
        stage: Some(stage),
        ..Asking::of(Asked::new(Rule::Statement, premise), Vec::new())
    };
    Ok(settle(answer, s, asking, &stated.state.label, at)?)
}
