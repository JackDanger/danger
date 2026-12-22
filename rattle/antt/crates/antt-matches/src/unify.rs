// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The equations, step by step (section 7); the opening in the equations (8.2).
//!
//! [`equations`] takes the equations that stand in Δ strictly left to right (7.0). Of the one in hand
//! it asks the steps in one fixed order, and the first whose guard says yes acts:
//!
//! | step | rule | where |
//! |---|---|---|
//! | One element | 7.1 | `discharge` |
//! | Record at an opened place | 7.2a, with 7.2 | `discharge` |
//! | Refute: conflict, cycle | 7.4 | `refute` |
//! | Field | 7.5, with 7.9 and 8.2 | `solve` |
//! | Binder | 7.6, with 7.9 and 8.2 | `solve` |
//! | Heads | 7.7 | `heads` |
//! | Record by the sides | 7.2b, with 7.2 | `discharge` |
//! | Stuck | 7.8 | here |
//!
//! **A guard's "no" passes to the next step; a premise's "no" is stuck** (7.0): the match is refused,
//! and no later step and no other direction is tried. 7.11 argues for every pair of steps that the
//! falling through is no choice; so a guard here asks exactly what its rule's guard names. Nothing is
//! passed over, and nothing is asked again.
//!
//! **An equation at a record type is solved whole where it can be.** Record is one step, with one term and one change of state
//! (7.2), under two guards: so Field and Binder are reached at a record type, and a variable there is solved by one J, whatever
//! the number of the record's fields. It is taken apart only at an opened place; where each side is shut, and so can become no
//! variable at any instance (2.3e); and where what was to live before the variable hangs past it at every instance, which is the
//! one kind of "no" of a premise that passes on (7.5, 7.6).
//!
//! Each step that fires is made as a record of [`crate::deriv`] from the tokens of its premises, and
//! changes the state by [`State::bind_again`]: what it binds again, Ξ, stands last (3.9, (iv)).

use std::cell::Cell;
use std::rc::Rc;

use crate::deriv::{Frame, Opening, OpeningParts, Outcome, Step};
use crate::judge::{self, AllStay, Elements, Formed, Head, LivesBefore, MoreThanOne, Witnessed};
use crate::sem::{
    Ask, Asked, At, Bound, Client, Field, Hint, Lv, Premise, Rule, Segment, Sem, Side, SortOf,
    Tele, TypeHead, Typed, Types, V, Var,
};
use crate::state::{
    CaseInHand, Entry, EquationAt, FieldNow, NodeKind, Parts, Role, State, Variable,
};

use crate::text::{FieldLabel, Form, Labels, PatStep};
use crate::why::{
    Arose, Ended, HeadKind, Invariant, Made, Near, Stuck, StuckAt, ValueKind, Why, WhyEntry,
};

mod discharge;
mod heads;
mod refute;
mod solve;

use solve::Said;

#[cfg(test)]
mod tests;

/// Takes the equations that stand in Δ, left to right, strictly and at once (7.0): One element, Record
/// at an opened place, Refute, Field, Binder, Heads, Record by the sides, Stuck. The new binders are made in the scope in which this
/// is called, so the caller builds *rest* there. *Yes* gives the state with no equation left, with
/// [`State::case`] taken down and the case's [`Role::Field`] entries reset to [`Role::Argument`];
/// *refuted* gives the steps; *stuck* is a refusal (5.3, 7.8).
pub fn equations<S: Sem>(s: &mut S, mut st: State<S::T>) -> Made<S, Outcome<S::T>> {
    let mut steps = Vec::new();
    let (mut goal_level, mut solved_whole) = (None, Vec::new());
    while let Some(q) = st.equation_in_hand() {
        let mut hand = InHand::new(&st, q, goal_level, solved_whole);
        if let Went::Refuted = take(s, &mut st, &mut hand, &mut steps)? {
            return Ok(Outcome::Refuted { steps });
        }
        check_the_state(s, &st, Rule::Lowering, hand.at)?;
        goal_level = hand.known_goal_level.get();
        solved_whole = hand.solved_whole;
    }
    take_the_case_down(&mut st);
    Ok(Outcome::Yes {
        state: Box::new(st),
        steps,
    })
}

/// ONE opening (8.1): the change of state and the record, for a tuple pattern in the tree (`slots`:
/// the components get slots, as parts of x's) and for the equations (8.2, where no pattern is
/// written, and x's slot only turns indirect).
///
/// The caller has asked what the text owes (that T's head form is a record type of the pattern's
/// arity) and 15.2's premise, with x in hand and under the copy of ALL that is movable after x:
/// nothing is left out of an opening. Here G is asked to be a Kan type (15.4). Then x leaves Δ; the
/// components stand where x stood; everything goes through `[⟨c̄⟩/x]`; Ξ, every movable entry after
/// x, is bound again and stands last. The components of an opened field are fields of the case in its
/// stead, those of a reach's copy or of an index variable are what it was (3.7). No node is recorded.
///
/// The new binders are made in the scope in which this is called. `by` is the rule that opens, `at`
/// the text on whose account it does.
pub fn open<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    x: Var<S>,
    stays: AllStay<S::T>,
    slots: bool,
    by: Asked,
    at: At<S>,
) -> Made<S, Opening<S::T>> {
    let level = goal_level(s, st, at, by.rule)?;
    open_knowing(s, st, x, stays, slots, by, at, level)
}

/// [`open`], G's level being known.
fn open_knowing<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    x: Var<S>,
    stays: AllStay<S::T>,
    slots: bool,
    by: Asked,
    at: At<S>,
    goal_level: Lv<S>,
) -> Made<S, Opening<S::T>> {
    let position = st.position(x).expect("x is live (3.4)");
    let opened = st
        .variable(x)
        .expect("what is opened is a variable")
        .clone();
    let ty = Typed::a_type(opened.bound.ty);
    // Whoever opens x has asked that its type is a record type (8.1; 8.2: x has a component).
    let asked = Asked::new(by.rule, Premise::TypeHead);
    let no_record = |s: &mut S| st.broken(s, Invariant::Telescope, at);
    let Formed::Record { fields, tele, .. } = st.formed(s, ty.value, asked, at, no_record)?.0
    else {
        return Err(no_record(s).into());
    };
    let components = components(s, &opened, &fields, &tele);
    let components = st.asked(components, s, by, &[ty], at)?;
    let bounds: Vec<Bound<S::T>> = components.iter().map(|c| c.bound).collect();
    let values: Vec<V<S>> = bounds.iter().map(|c| c.value).collect();
    let tuple = s.tuple(ty.value, &values);

    put_the_witnesses_of_what_stays(s, st, at, &stays, by.rule)?;
    if let (Role::Field { position, path }, Some(case)) = (&opened.role, &mut st.case)
        && let (field, []) = case.fields[*position].reach_mut(path)
    {
        let spared = matches!(field, FieldNow::Spared(_));
        let part = |c: &Bound<S::T>| match spared {
            true => FieldNow::Spared(c.var),
            false => FieldNow::Unsolved(c.var),
        };
        *field = FieldNow::Opened(
            fields
                .iter()
                .copied()
                .zip(bounds.iter().map(part))
                .collect(),
        );
    }
    let slot = st.label.slot_of(x);
    let xi = st.movable_after(position, &[]);
    st.leaves_before(x, &Vec::from_iter(bounds.iter().map(|c| c.var)));
    let goal = st.goal;
    let again = st.bind_again(s, vec![(x, tuple)], &[x], &xi, by);
    let again = st.asked(again, s, by, &[ty], at)?;
    // In a statement nothing leaves, and "binders for the fields are appended" (13.4, 6): they stand after all that
    // stood, the dead x among it, and in front of the copies that the opening has just made.
    let position = match st.nothing_leaves() {
        true => st.delta.len() - again.new.len(),
        false => position,
    };
    st.insert(
        position,
        components.into_iter().map(Entry::Variable).collect(),
    );
    if let (true, Some(slot)) = (slots, slot) {
        let parts = bounds
            .iter()
            .map(|c| (st.label).add_whole(c.value, Some(c.ty), Some(c.var), false))
            .collect();
        st.label.row_mut(slot).parts = Parts::Tuple(parts, labels(s, &fields, at));
    }
    Ok(Opening::new(
        stays,
        OpeningParts {
            x: opened.bound,
            fields,
            components: bounds,
            frame: Frame {
                xi: again.old,
                goal,
                goal_level,
            },
            rebound: again.new,
        },
    ))
}

/// The labels of a record type's fields, read on account of the text `at`; a tuple's, if they are the places in order (8.1).
pub(crate) fn labels<S: Sem>(s: &S, fields: &[Field<S>], at: At<S>) -> Labels<S::T> {
    let all = || (fields.iter().enumerate()).map(|(k, f)| s.label_of(*f, k));
    match all().enumerate().all(|(k, it)| it == FieldLabel::Place(k)) {
        true => Labels::places(),
        false => all().map(|label| (label, at)).collect(),
    }
}

/// c̄: a fresh variable for each field, at its type over the earlier ones.
fn components<S: Sem>(
    s: &mut S,
    opened: &Variable<S::T>,
    fields: &[Field<S>],
    tele: &Tele<S::T>,
) -> Ask<Vec<Variable<S::T>>> {
    let mut components: Vec<Variable<S::T>> = Vec::new();
    for (k, f) in fields.iter().enumerate() {
        let earlier: Vec<V<S>> = components.iter().map(|c| c.bound.value).collect();
        let ty = s.tele_type(tele, &earlier)?;
        let role = match &opened.role {
            Role::Field { position, path } => Role::Field {
                position: *position,
                path: path.iter().chain([f]).copied().collect(),
            },
            role @ (Role::Copy { .. } | Role::Index { .. }) => role.clone(),
            _ => Role::Component,
        };
        components.push(Variable {
            sort: s.sort(ty)?,
            bound: Bound::fresh(s, ty, Hint::Component(*f)),
            role,
            place: (opened.place.as_ref()).map(|p| p.then(PatStep::Tuple(k, s.label_of(*f, k)))),
        });
    }
    Ok(components)
}

/// What came of the equation in hand, if it was not stuck.
enum Went {
    /// A step has acted, and the first equation that now stands in Δ is in hand.
    On,
    /// Refute has closed the case.
    Refuted,
}

/// 7.0's order, asked of the equation in hand.
fn take<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    hand: &mut InHand<S>,
    steps: &mut Vec<Step<S::T>>,
) -> Made<S, Went> {
    let ty = hand.q.equation.ty;
    // T's head form picks among the steps, and nothing is split, opened or recursed on at T: at none the equation goes
    // on to the steps that read a side (2.2's named exception).
    let by = Asked::new(Rule::OneElement, Premise::TypeHead);
    let head = judge::type_head_or_none(s, ty);
    let (head, elements) = st.asked(head, s, by, &[Typed::a_type(ty)], hand.at)?;
    hand.at_a_record = discharge::has_fields(&head);
    // 2.6 is not asked at a data type or a universe: it goes without η at an empty type, neither has another, and 7.11 relies on
    // 7.1's never firing there.
    let more_than_one = match elements {
        Elements::MoreThanOne(more) => more,
        Elements::NotAsked(of) => match discharge::one_element(s, st, hand, of)? {
            Ok(step) => {
                steps.push(step);
                return Ok(Went::On);
            }
            Err(more) => more,
        },
    };
    // 7.2a; and the rest of a longer record, whose parent chose. Neither side is read.
    if let Some(by) = discharge::apart_by_its_place(st, &hand.q, &head) {
        steps.push(discharge::record(s, st, hand, &head, by)?);
        return Ok(Went::On);
    }
    // T has more than one element, so a side's head form may be asked (2.3).
    let mut sides = Sides::unasked(more_than_one);
    if let Some(step) = refute::refute(s, st, hand, &head, &mut sides)? {
        steps.push(step);
        return Ok(Went::Refuted);
    }
    let said = match solve::field(s, st, hand, &mut sides, steps)? {
        Said::No => solve::binder(s, st, hand, &mut sides, steps)?,
        said => said,
    };
    match said {
        Said::No => {}
        Said::Solved => return Ok(Went::On),
        Said::Apart(by) => {
            // Where an opening has gone before, it has bound q again, and T's head form is read anew, at the new telescope.
            let head = match hand.opening {
                Some(_) => {
                    let asked = Asked::new(Rule::Record, Premise::TypeHead);
                    let ty = Typed::a_type(hand.q.equation.ty);
                    let anew = judge::type_head_or_none(s, ty.value);
                    st.asked(anew, s, asked, &[ty], hand.at)?.0
                }
                None => head,
            };
            steps.push(discharge::record(s, st, hand, &head, by)?);
            return Ok(Went::On);
        }
    }
    if let Some(step) = heads::heads(s, st, hand, &head, &mut sides)? {
        steps.push(step);
        return Ok(Went::On);
    }
    // 7.2b. At a record type its no is stuck.
    if let Some(by) = discharge::apart_by_the_sides(s, st, hand, &head, &mut sides)? {
        steps.push(discharge::record(s, st, hand, &head, by)?);
        return Ok(Went::On);
    }
    Err(no_step(s, st, hand, &head, &mut sides)?)
}

/// When no equation is left the case is no longer in hand, and its fields "are variables like any
/// other" (3.7). A hypothesis, a `Below` argument, a reach's copy and an index variable keep their
/// roles: sections 11 and 12 read them beneath the case.
fn take_the_case_down<T: Types>(st: &mut State<T>) {
    st.case = None;
    for entry in &mut st.delta {
        if let Entry::Variable(v) = entry
            && let Role::Field { .. } = v.role
        {
            v.role = Role::Argument;
        }
    }
}

// ---------------------------------------------------------------------------------------------
// What every step has in hand
// ---------------------------------------------------------------------------------------------

/// How a part of the equations ends, if not with what it was to make.
type EndedOf<S> = Ended<<S as Sem>::T, <S as Sem>::Here>;

/// The equation in hand (7.0), with what a refusal tells of it (7.8).
struct InHand<S: Sem> {
    /// q, its sides, T and its place. An opening (8.2) binds q again, and then this is read anew.
    q: EquationAt<S::T>,
    /// The span of the split, or of the recursion node, that put the equation.
    at: At<S>,
    /// The component's path, from the moment when 8.2 is at work: a refusal then says that it arose
    /// at an opening (8, "What it refuses").
    opening: Option<Vec<Field<S>>>,
    /// T's head form is a record type with one field or more; false until it has been asked. (An opening puts `⟨c̄⟩` for p in T,
    /// and a head form is kept.)
    at_a_record: bool,
    /// The variables at record types that this run's equations have solved whole so far, each as it stood when it was solved.
    /// It decides nothing: a refusal tells it, for its advice.
    solved_whole: Vec<WhyEntry<S::T>>,
    /// G's level, once a step of this case has asked for it.
    known_goal_level: Cell<Option<Lv<S>>>,
}

impl<S: Sem> InHand<S> {
    fn new(
        st: &State<S::T>,
        q: EquationAt<S::T>,
        goal_level: Option<Lv<S>>,
        solved_whole: Vec<WhyEntry<S::T>>,
    ) -> InHand<S> {
        let at = match case_of(st, &q) {
            Some(case) => case.at,
            None => st.node(q.equation.put_by).at,
        };
        InHand {
            q,
            at,
            opening: None,
            at_a_record: false,
            solved_whole,
            known_goal_level: Cell::new(goal_level),
        }
    }

    /// G's level, from the free [`goal_level`], kept once it is known. The steps change G by
    /// substitution alone, and no substitution changes a sort (15.1): so it is asked at most once in
    /// each run of [`equations`], by the first step that comes to this premise.
    fn goal_level(&self, s: &mut S, st: &State<S::T>, rule: Rule) -> Made<S, Lv<S>> {
        if let Some(level) = self.known_goal_level.get() {
            return Ok(level);
        }
        let level = goal_level(s, st, self.at, rule)?;
        self.known_goal_level.set(Some(level));
        Ok(level)
    }

    /// q's own binder.
    fn var(&self) -> Var<S> {
        self.q.q.var
    }

    /// A side of the equation, at T: T is homogeneous once the equation is in hand (7.0).
    fn side(&self, side: Side) -> Typed<V<S>> {
        let value = match side {
            Side::Target => self.q.equation.target.value,
            Side::Scrutinee => self.q.equation.scrutinee.value,
        };
        Typed {
            value,
            ty: self.q.equation.ty,
        }
    }
}

/// The case in hand, if the equation is one of its own, or a part of one (3.7). A recursion node's
/// equations have none (11.7).
fn case_of<'a, T: Types>(st: &'a State<T>, q: &EquationAt<T>) -> Option<&'a CaseInHand<T>> {
    st.case
        .as_ref()
        .filter(|case| case.node == q.equation.put_by)
}

/// Whether a `rec` node has put the equation, or that of which it is a part (11.7).
fn put_by_a_rec_node<T: Types>(st: &State<T>, q: &EquationAt<T>) -> bool {
    matches!(st.node(q.equation.put_by).kind, NodeKind::Rec(_))
}

/// The two sides' head forms (2.3), each asked when a guard first names it, and once.
struct Sides<T: Types> {
    /// T, which has more than one element.
    at: MoreThanOne<T>,
    target: Option<Rc<Head<T>>>,
    scrutinee: Option<Rc<Head<T>>>,
}

impl<T: Types> Sides<T> {
    fn unasked(at: MoreThanOne<T>) -> Sides<T> {
        Sides {
            at,
            target: None,
            scrutinee: None,
        }
    }

    /// The head form of a side; `rule` is the step whose guard asks.
    fn head<S: Sem<T = T>>(
        &mut self,
        s: &mut S,
        st: &State<T>,
        hand: &InHand<S>,
        side: Side,
        rule: Rule,
    ) -> Made<S, Rc<Head<T>>> {
        let known = match side {
            Side::Target => &mut self.target,
            Side::Scrutinee => &mut self.scrutinee,
        };
        if let Some(head) = known {
            return Ok(head.clone());
        }
        let value = hand.side(side);
        let head = judge::value_head(s, value.value, &self.at);
        let by = Asked::new(rule, Premise::ValueHead);
        let head = Rc::new(st.asked(head, s, by, &[value], hand.at)?);
        *known = Some(head.clone());
        Ok(head)
    }
}

/// 7.8: the match is refused. `chosen` is w or f, if one was chosen.
fn stuck<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    chosen: Option<Var<S>>,
    at: StuckAt<S::T>,
) -> EndedOf<S> {
    let arose = if let Some(path) = &hand.opening {
        Arose::Opening(path.clone())
    } else if put_by_a_rec_node(st, &hand.q) {
        Arose::RecNode
    } else {
        match st.label.form {
            Form::Clauses => Arose::Split,
            Form::LocalElim => Arose::LocalElim,
            Form::Statement => Arose::Statement,
        }
    };
    let why = Why::Stuck(Box::new(Stuck {
        equation: hand.q.equation.clone(),
        constructor: case_of(st, &hand.q).map(|case| case.declared.cons[case.con].con),
        split: hand.at,
        arose,
        chosen: chosen.map(|x| st.told_of(x)),
        at_a_record: hand.at_a_record,
        solved_whole: hand.solved_whole.clone(),
        at,
    }));
    st.refused(s, why, hand.at).into()
}

// ---------------------------------------------------------------------------------------------
// Premises that every step shares
// ---------------------------------------------------------------------------------------------

/// "G is a Kan type" (15.4), a premise of every step; its level goes into the step's motive (9.5).
fn goal_level<S: Sem>(s: &mut S, st: &State<S::T>, at: At<S>, rule: Rule) -> Made<S, Lv<S>> {
    let by = Asked::new(rule, Premise::GoalSort);
    let sort = match st.goal_sort_of_a_statement() {
        Some(sort) => Ok(sort),
        None => s.sort(st.goal),
    };
    match st.asked(sort, s, by, &[Typed::a_type(st.goal)], at)? {
        SortOf::Kan(level) => Ok(level),
        SortOf::Pretype => {
            let why = Why::GoalIsAPretype {
                goal: st.goal,
                node: by,
            };
            Err(st.refused(s, why, at).into())
        }
    }
}

/// What a step with q in hand binds again, and what its copy takes (7.0, 6.3): Ξ is every movable
/// entry after q; ρ_q copies q and Ξ.
fn after_the_equation<S: Sem>(st: &State<S::T>, hand: &InHand<S>) -> (Vec<Var<S>>, Segment<S::T>) {
    let position = st.position(hand.var()).expect("q is live (3.4)");
    let xi = st.movable_after(position, &[]);
    (xi, st.copy_from(hand.var(), None, &[]))
}

/// 15.2's premise: the type of every variable that stays after the variable in hand lives before it.
/// It is asked before a step's own premises (7.0). A "no" is stuck.
fn what_stays<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    in_hand: Var<S>,
    rule: Rule,
    from: &Segment<S::T>,
    chosen: Option<Var<S>>,
) -> Made<S, AllStay<S::T>> {
    let by = Asked::new(rule, Premise::Stays);
    let answer = judge::what_stays(s, st, in_hand, by, from);
    match st.asked(answer, s, by, &[], hand.at)? {
        Ok(all) => Ok(all),
        Err((entry, no)) => {
            let at = StuckAt::Stays {
                entry: st.told_of(entry.var),
                not_before: Box::new(no.told(st)),
            };
            Err(stuck(s, st, hand, chosen, at))
        }
    }
}

/// The witness's second and third clients (17.3): the type of an entry that keeps its place, while
/// what it may still spell leaves Δ or is bound again, is put in the state as its witness (15.2). It
/// is run once the step's premises have all said yes, and decides nothing (17.2).
pub(crate) fn put_the_witnesses<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    at: At<S>,
    entries: &[Var<S>],
    yeses: &[LivesBefore<S::T>],
    client: Client,
    rule: Rule,
) -> Made<S, Vec<Witnessed<S::T>>> {
    debug_assert!(entries.len() == yeses.len());
    // In a statement there is no witness: every name that a value can spell is bound in Λ (13.4, 8).
    if st.nothing_leaves() {
        let as_they_stand = yeses.iter().cloned();
        return Ok(as_they_stand
            .map(|yes| judge::as_it_stands(st, yes))
            .collect());
    }
    let by = Asked::new(rule, Premise::Witness);
    let mut all = Vec::new();
    for (x, yes) in entries.iter().zip(yeses) {
        let of = Typed::a_type(yes.subject().ty());
        let witnessed = judge::witness(s, yes.clone(), client);
        let witnessed = match st.asked(witnessed, s, by, &[of], at)? {
            Ok(witnessed) => witnessed,
            Err(fault) => return Err(st.refused(s, Why::Internal(fault), at).into()),
        };
        let position = st
            .position(*x)
            .expect("the entry keeps its place (6.3, 15.2)");
        if let Entry::Variable(v) = &mut st.delta[position] {
            v.bound.ty = witnessed.witness();
        }
        all.push(witnessed);
    }
    Ok(all)
}

/// [`put_the_witnesses`] for all that stays after the variable in hand.
pub(crate) fn put_the_witnesses_of_what_stays<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    at: At<S>,
    stays: &AllStay<S::T>,
    rule: Rule,
) -> Made<S, ()> {
    let position = st
        .position(stays.before())
        .expect("the variable in hand is live (3.4)");
    let entries: Vec<Var<S>> = st
        .variables_that_stay_after(position)
        .iter()
        .map(|b| b.var)
        .collect();
    put_the_witnesses(s, st, at, &entries, stays.yeses(), Client::Stays, rule)?;
    Ok(())
}

/// 3.9: "A debug build checks (i) to (iii) after every step": after a step of section 7, and after the change of state
/// at a case's start and at a `rec` node. `rule` is whose change it was.
pub(crate) fn check_the_state<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    rule: Rule,
    at: At<S>,
) -> Made<S, ()> {
    if cfg!(debug_assertions) {
        let by = Asked::new(rule, Premise::Invariant);
        let checked = st.check(s);
        if let Err(fault) = st.asked(checked, s, by, &[], at)? {
            return Err(st.refused(s, Why::Internal(fault), at).into());
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// 7.8: no step's guard said yes
// ---------------------------------------------------------------------------------------------

fn no_step<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    head: &TypeHead<S::T>,
    sides: &mut Sides<S::T>,
) -> Made<S, EndedOf<S>> {
    // Binder's guard has asked both.
    let target = sides.head(s, st, hand, Side::Target, Rule::Heads)?;
    let scrutinee = sides.head(s, st, hand, Side::Scrutinee, Rule::Heads)?;
    // What is near is for the words, and is sought in the second run alone (18.2, 18.3).
    let near = if s.seeking() {
        what_is_near(s, st, hand, head, &sides.at, &target, &scrutinee)?
    } else {
        None
    };
    let at = StuckAt::NoStep {
        ty_head: HeadKind::from(head),
        target_head: ValueKind::from(&*target),
        scrutinee_head: ValueKind::from(&*scrutinee),
        near,
    };
    Ok(stuck(s, st, hand, None, at))
}

/// 18.3's `Near`, at `NoStep`: a head constructor on each side where the guards of 7.4 and 7.7 are
/// closed by the declaration; sides that convert (7.10); a cycle at no live variable of Δ (7.4).
fn what_is_near<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    head: &TypeHead<S::T>,
    more_than_one: &MoreThanOne<S::T>,
    target: &Head<S::T>,
    scrutinee: &Head<S::T>,
) -> Made<S, Option<Near>> {
    let by = Asked::new(Rule::Heads, Premise::Guard);
    let (v, u) = (hand.side(Side::Target), hand.side(Side::Scrutinee));
    if let TypeHead::Data { sort, .. } = head
        && let (Head::Con { .. }, Head::Con { .. }) = (target, scrutinee)
    {
        let declared = s.declared(*sort, hand.at);
        let declared = st.asked(declared, s, by, &[], hand.at)?;
        if declared.paths_in_the_signature {
            return Ok(Some(Near::HeadsAtPathConstructors));
        }
        if declared.indices > 0 {
            return Ok(Some(Near::HeadsAtAnIndexedFamily));
        }
    }
    let same = judge::converts(s, v.value, u.value, v.ty);
    if st.asked(same, s, by, &[v, u], hand.at)?.is_ok() {
        return Ok(Some(Near::TheSidesConvert));
    }
    const LAYERS: usize = 8;
    let within = match (target, scrutinee) {
        (Head::Con { fields, .. }, _) => refute::holds(s, fields, u, more_than_one, LAYERS),
        (_, Head::Con { fields, .. }) => refute::holds(s, fields, v, more_than_one, LAYERS),
        _ => Ok(false),
    };
    Ok(st
        .asked(within, s, by, &[v, u], hand.at)?
        .then_some(Near::ACycleAtNoLiveVariable))
}
