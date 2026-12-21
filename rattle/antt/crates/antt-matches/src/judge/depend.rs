// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a step leaves out (6.3). All of 6.3 is here; and the two judgments on a side of an equation at a record type (2.3e).
//!
//! Some steps leave movable entries after w out of Ξ, and then out of ρ_w as well. Three things are
//! left out: **the equation's block**, **a node's own copies Σ°** and **what the other side hangs on, D**.
//! [`left_out`] says which entries the first two are at a step; [`types_live_before`] is the premise on all
//! three; [`lives_before_but_for`] is the premise on the other side where Σ° is left out; [`hung_on`] reads D
//! (2.3c), where the premise on the other side has said no.
//!
//! At a record type nothing more is left out. There [`shut`] says that a side can become no variable at any instance, and
//! [`hangs_past`] that the other side's no holds at every instance: on those two yeses an equation is taken apart (7.2b; 7.5
//! and 7.6 at a record type).
//!
//! This module is a child of [`crate::judge`], and so the one place outside it that can make a
//! [`LivesBefore`]: "lives before w but for Σ°" is a yes of that kind, and 7.5's and 7.6's steps take
//! it as they take 6.2's. It is seen from outside as `crate::depend`.

use std::ops::ControlFlow;

use super::{
    AllStay, Elements, Firm, Hanging, HangsPast, Head, Key, LivesBefore, NoEta, NotBefore, Shut,
    firm, holds, holds_before, lives_before, neutral_of_a_part, one_element, type_head_or_none,
    value_head, value_head_for_hanging, variable_for_hanging, whole_from,
};
use crate::sem::{
    Ask, Asked, At, Bound, Dom, Field, Hint, Lv, Premise, SegEntry, Segment, Sem, Side, SortOf,
    Subject, Tele, TypeHead, Typed, Types, V, Var,
};
use crate::state::{Entry, Equation, NodeId, State, TargetStep};
use crate::stop::Stop;

/// What a solution of w leaves out of Ξ and of ρ_w, in Δ's order. Only what stands after w is in
/// question: what stands before it is left alone by position.
///
/// - **The equation's block** (3.7) is left out by Binder **where w is on the scrutinee's side**: the
///   other side is then the target's, which is what names the constructor's fields, and a field on the
///   target's side is never a candidate. (Field's w is on the target's side.)
/// - **Σ°**, the own copies of `node`: the caller names the node (a) at Field, in the
///   node's own case; (b) at Binder, at an equation that a `rec` node has put, or a part of one, where
///   w is that node's index variable, or a component of it.
pub fn left_out<T: Types>(
    st: &State<T>,
    equation: &Equation<T>,
    side: Side,
    w: T::Var,
    node: Option<NodeId>,
) -> Vec<T::Var> {
    let mut left = match side {
        Side::Scrutinee => st.block(equation, Some(w)),
        Side::Target => Vec::new(),
    };
    if let Some(node) = node {
        left.extend(st.copies_of(node));
    }
    let at_w = st.position(w);
    left.retain(|x| st.position(*x) > at_w);
    left.sort_by_key(|x| st.position(*x));
    left
}

/// 6.3's premise, asked before the step's own premises on T and on the other side: for each entry
/// that is left out, in order, its type lives before w, with ρ leaving out the earlier ones of them.
/// With it ρ_w is well typed. The no names the entry.
pub fn types_live_before<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    w: Var<S>,
    q: Var<S>,
    left: &[Var<S>],
    by: Asked,
) -> Ask<Result<Vec<LivesBefore<S::T>>, (Var<S>, NotBefore<S::T>)>> {
    let mut yeses = Vec::new();
    for (k, x) in left.iter().enumerate() {
        let from = st.copy_from(w, Some(q), &left[..k]);
        let entry = st.variable(*x).expect("what is left out is a variable");
        match super::ask(s, Subject::Type(entry.bound.ty), w, by, &from)? {
            Ok(yes) => yeses.push(yes),
            Err(no) => return Ok(Err((*x, no))),
        }
    }
    Ok(Ok(yeses))
}

/// *t lives before w but for Σ°* (6.3): t, read down through records and head constructors as 11.5
/// reads an index, has leaves each of which lives before w under the copy that takes, beside what
/// 6.1 takes, every entry of Σ°, wherever it stands; or IS a copy of Σ°, or a projection path on one.
///
/// `from` is what ρ_w copies, with Σ° left out of it; `copies` is all of Σ° that is live, also what
/// stands before w. The wider copy must be made in Δ's order, so the state is asked for it. `at` is
/// the text on whose account a declaration is read (11.5, 3: "no path constructor").
///
/// The yes is a [`LivesBefore`] of the whole t, before w, from `from` (Σ° is not in section 17's C:
/// it is left out, 17.1). The no is the [`NotBefore`] of the leaf that failed.
///
/// `t ≡ t[ρ_w]` alone, with Σ° left out of ρ_w, would admit a neutral over a copy, which a
/// substitution can turn into the copy itself (6.3).
pub fn lives_before_but_for<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    t: Typed<V<S>>,
    w: Var<S>,
    by: Asked,
    from: &Segment<S::T>,
    copies: &[Var<S>],
    at: At<S>,
) -> Ask<Result<LivesBefore<S::T>, NotBefore<S::T>>> {
    let mut keys: Vec<Var<S>> = from
        .entries
        .iter()
        .map(|entry| match entry {
            SegEntry::Variable(b) => b.var,
            SegEntry::Cube(dims) => dims[0].0,
        })
        .collect();
    keys.extend(copies);
    // The wider copy is a whole final segment of Δ: everything from the first of those entries on, including what
    // stays and any entry that stands between a copy of Σ° and w. Such an entry can be typed over the copy, so a
    // copy that skipped it would not be a well-typed substitution; a copy of a final segment always is one (6.1).
    let first = st
        .delta
        .iter()
        .position(|entry| keys.contains(&entry.key()))
        .expect("w is live (3.4)");
    let mut leaves = ButForTheCopies {
        w,
        by,
        wider: whole_from(st, st.delta[first].key()),
        copies,
    };
    Ok(match read_down(s, &mut leaves, t, at)? {
        Some(no) => Err(no),
        None => Ok(LivesBefore {
            subject: Subject::Value(t),
            before: w,
            from: from.clone(),
        }),
    })
}

/// 6.3's leaves: one that lives before w under the wider copy, or IS a copy of Σ°.
struct ButForTheCopies<'a, S: Sem> {
    w: Var<S>,
    by: Asked,
    /// All of Δ from the first entry on that ρ_w copies or that is of Σ°.
    wider: AllStay<S::T>,
    copies: &'a [Var<S>],
}

impl<S: Sem> Leaves<S> for ButForTheCopies<'_, S> {
    type No = NotBefore<S::T>;
    type Stopped = Stop;

    /// A stop goes up as it came: the step that asked settles it.
    fn asked<R>(&self, _: &mut S, answer: Ask<R>, _: Premise, _: Typed<V<S>>) -> Ask<R> {
        answer
    }

    fn names_nothing(&mut self, s: &mut S, t: Typed<V<S>>) -> Ask<bool> {
        Ok(holds_before(s, t, self.w, &self.wider)?.is_some())
    }

    fn may_name(&mut self, x: Var<S>) -> bool {
        self.copies.contains(&x)
    }

    /// Step 1's question, which the walk has just asked of this same leaf and had answered no, asked again
    /// through [`lives_before`], whose no carries the refusal's words (19.4). It is one question, so the answer
    /// is the same; were it a yes, the leaf would live before w, as at step 1.
    fn no(&mut self, s: &mut S, leaf: Typed<V<S>>) -> Ask<Option<NotBefore<S::T>>> {
        Ok(lives_before(s, leaf, self.w, self.by, &self.wider)?.err())
    }
}

// ---------------------------------------------------------------------------------------------
// 6.3's third left-out: what the other side hangs on (2.3c, 2.3d)
// ---------------------------------------------------------------------------------------------

/// **D, what the other side hangs on** (6.3): the least set of entries of Ξ₁ that holds R(a : T) ∩ Ξ₁ and, with each member
/// x, R(the type of x) ∩ Ξ₁, in Δ's order. Ξ₁ is the movable variables between w and the equation in hand q, less `left`,
/// which the step leaves out already. R(t : A), **the entries on which t hangs at every instance,** is 2.3c's reading.
///
/// It is asked where the step's premise on the other side has said no under `under`, the step's own copy, and the step
/// leaves no Σ° out (7.5; 7.6, 4). T comes out of the token of 2.3d: it has no η at any instance. Empty: a's head form is
/// not as 2.3d asks, or the reading finds nothing; then the premise's no stands.
///
/// **Every member is a yes that conversion and σ keep** (2.9: Lemma H's induction, over head forms that are kept). That an
/// entry is NOT a member is kept by neither, and fires nothing: what is not in D is copied, so the step's premise on the
/// other side, asked again with D left out, refuses.
pub fn hung_on<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    a: V<S>,
    at: &NoEta<S::T>,
    w: Var<S>,
    q: Var<S>,
    left: &[Var<S>],
    under: &AllStay<S::T>,
) -> Ask<Vec<Var<S>>> {
    let a = Typed {
        value: a,
        ty: at.ty(),
    };
    if !is_never_a_variable(s, a, at)? {
        return Ok(Vec::new());
    }
    let mut reading = Reading {
        st,
        w,
        q: Some(q),
        left,
        in_question: between(st, w, q, left),
        found: Vec::new(),
        of_delta: under.from().clone(),
        joined: Vec::new(),
        any_will_do: false,
    };
    reading.read(s, a)?;
    let mut found = reading.found;
    found.sort_by_key(|x| st.position(*x));
    Ok(found)
}

/// The entries of `among` on which `t` hangs (2.3c), with those on which their types hang, in the order in which they are found (11.9.3, 3 (c)).
/// `left`: the parameter columns so far.
pub fn those_it_hangs_on<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    t: Subject<V<S>>,
    among: Vec<Var<S>>,
    left: &[Var<S>],
) -> Ask<Vec<Var<S>>> {
    let mut reading = Reading {
        st,
        w: st.delta[0].key(),
        q: None,
        left,
        in_question: among,
        found: Vec::new(),
        of_delta: Segment::empty(),
        joined: Vec::new(),
        any_will_do: false,
    };
    reading.of_delta = reading.all_but(left);
    match t {
        Subject::Type(ty) => reading.read_a_type(s, ty)?,
        Subject::Value(t) => reading.read(s, t)?,
    }
    Ok(reading.found)
}

/// The variables of `among` that `v` spells, with those that their types spell. It turns on a spelling, so no rule reads it: it is for [`crate::state::Label::plain_order`] alone.
pub fn spelled_among<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    v: V<S>,
    mut among: Vec<Var<S>>,
) -> Vec<Var<S>> {
    let (mut found, mut todo) = (Vec::new(), vec![v]);
    while let Some(v) = todo.pop() {
        let mut names = |these: &[Var<S>]| !s.surely_free_of(v, &st.segment(these), Key(()));
        if among.is_empty() || !names(&among) {
            continue;
        }
        let named: Vec<Var<S>> = among.extract_if(.., |x| names(&[*x])).collect();
        todo.extend(named.iter().filter_map(|x| Some(st.variable(*x)?.bound.ty)));
        found.extend(named);
    }
    found
}

/// Ξ₁ (6.3): the movable variables between w and the equation in hand q, less `left`, which the step leaves out already.
fn between<T: Types>(st: &State<T>, w: T::Var, q: T::Var, left: &[T::Var]) -> Vec<T::Var> {
    let (Some(at_w), Some(at_q)) = (st.position(w), st.position(q)) else {
        unreachable!("w and q are live (3.4)")
    };
    (st.movable_after(at_w, left).into_iter())
        .filter(|x| st.position(*x).is_some_and(|at_x| at_x < at_q) && st.variable(*x).is_some())
        .collect()
}

/// 2.3d's Lemma V: T has no η, so a answers `var` or `comp` only if it is a neutral whose spine is empty, or projections
/// alone. If a's head form is `con`, a type former, or `ne x s̄` with something in s̄ other than projections, a answers
/// neither at any σ. That is the reason that 6.3 asks of every left-out: a never IS an entry of D.
fn is_never_a_variable<S: Sem>(s: &mut S, a: Typed<V<S>>, at: &NoEta<S::T>) -> Ask<bool> {
    if at.universe && !matches!(type_head_or_none(s, a.value)?.0, TypeHead::Stuck) {
        return Ok(true);
    }
    Ok(match value_head_for_hanging(s, a.value, &at.firm())? {
        Hanging::Con(_) => true,
        Hanging::Neutral(neutral) => !neutral.projections_only,
        Hanging::Is(_) | Hanging::Other => false,
    })
}

/// 2.3c's reading, as it goes.
struct Reading<'a, S: Sem> {
    st: &'a State<S::T>,
    w: Var<S>,
    /// The equation in hand; with none, all of Δ is copied but what is left out.
    q: Option<Var<S>>,
    /// What the step leaves out already.
    left: &'a [Var<S>],
    /// Ξ₁.
    in_question: Vec<Var<S>>,
    /// The members of D so far, in the order in which they were found.
    found: Vec<Var<S>>,
    /// Of Δ, what row 1's copy takes: the step's copy, less what has been found ([`Reading::narrow`]).
    of_delta: Segment<S::T>,
    /// The reading's own fresh binders that row 1's copy takes as well, while their scopes last ([`Reading::beneath`]).
    joined: Vec<Bound<S::T>>,
    /// The reading is asked only WHETHER it finds an entry ([`hangs_past`]): it ends at its first find, with no closure over
    /// that entry's type, and so its copy never shrinks.
    any_will_do: bool,
}

impl<S: Sem> Reading<'_, S> {
    /// What row 1's copy takes.
    fn copied(&self) -> Segment<S::T> {
        let mut from = self.of_delta.clone();
        let joined = self.joined.iter().copied().map(SegEntry::Variable);
        from.entries.extend(joined);
        from
    }

    /// The step's copy, with `left` left out.
    fn all_but(&self, left: &[Var<S>]) -> Segment<S::T> {
        if self.q.is_some() {
            return self.st.copy_from(self.w, self.q, left);
        }
        let keys = self.st.delta.iter().map(Entry::key);
        let rest: Vec<Var<S>> = keys.filter(|x| !left.contains(x)).collect();
        self.st.segment(&rest)
    }

    /// R(t : A), read top down by head forms (2.3c). Each part that is read asks judgments, which spend the task's steps
    /// (18.5): there is no bound of its own, and no silent stop.
    fn read(&mut self, s: &mut S, t: Typed<V<S>>) -> Ask<()> {
        // It goes as deep as a value does.
        s.probe_stack();
        if self.any_will_do && !self.found.is_empty() {
            return Ok(());
        }
        // Row 1, asked as a guard asks: t lives before w under the copy. It only ever STOPS the reading, and changes no
        // answer: by Lemma H a part that hangs on an entry that the copy takes cannot say yes, so nothing that is still in
        // question is lost below a yes; and a no refuses nothing: the reading goes on.
        if holds(s, Subject::Value(t), self.w, &self.copied())?.is_some() {
            return Ok(());
        }
        // Row 2: A is not firm: the part may stop counting at σ.
        let Some((firm, ty_head)) = firm(s, t.ty)? else {
            return Ok(());
        };
        match ty_head {
            // A ⇓ record: row 3 first: if t IS y, or a component of y, that is all; else each field at its type. (Row 3 must
            // come first for the cost's sake alone: the fields of y would each find y again, through the whole tree of a nested
            // record's fields, for as long as the copy cannot shrink.)
            TypeHead::Record { fields, tele, .. } => {
                if let Some(y) = variable_for_hanging(s, t.value, &firm)? {
                    return self.find(s, y);
                }
                let mut earlier = Vec::new();
                for f in fields {
                    let value = s.project(t.value, f)?;
                    let ty = s.tele_type(&tele, &earlier)?;
                    self.read(s, Typed { value, ty })?;
                    earlier.push(value);
                }
                Ok(())
            }
            // A ⇓ Π from a Kan type, which "firm" has asked: row 3; else t x at C[x], x fresh.
            TypeHead::Pi {
                dom: Dom::Term(dom),
                cod,
            } => {
                if let Some(y) = variable_for_hanging(s, t.value, &firm)? {
                    return self.find(s, y);
                }
                self.beneath(s, dom, Hint::Binder(cod), |reading, s, x| {
                    let value = s.apply(t.value, x)?;
                    let ty = s.inst(cod, x)?;
                    reading.read(s, Typed { value, ty })
                })
            }
            // A ⇓ Type ℓ, and t has a head form. (A type that has one IS no variable, so row 3 does not come first.)
            TypeHead::Universe => match type_head_or_none(s, t.value)?.0 {
                TypeHead::Stuck => self.read_by_its_head(s, t.value, &firm),
                former => self.read_a_former(s, former),
            },
            _ => self.read_by_its_head(s, t.value, &firm),
        }
    }

    /// Rows 3 and 10 to 13: at a type with no η, by t's own head form.
    fn read_by_its_head(&mut self, s: &mut S, t: V<S>, at: &Firm<S::T>) -> Ask<()> {
        match value_head_for_hanging(s, t, at)? {
            // var y, comp y π: y.
            Hanging::Is(y) => self.find(s, y),
            // con c ā: each field at its type.
            Hanging::Con(fields) => self.read_all(s, fields),
            // ne x s̄: x, if it is a variable; then what conversion compares along the spine.
            Hanging::Neutral(neutral) => {
                if let Some(x) = neutral.at_the_head {
                    self.find(s, x)?;
                }
                self.read_all(s, neutral.along_the_spine)
            }
            // σ can change it: the reading stops.
            Hanging::Other => Ok(()),
        }
    }

    fn read_all(&mut self, s: &mut S, parts: Vec<Typed<V<S>>>) -> Ask<()> {
        for part in parts {
            self.read(s, part)?;
        }
        Ok(())
    }

    /// Rows 6 to 9: a type that has a head form, read as a value of a universe.
    fn read_a_former(&mut self, s: &mut S, former: TypeHead<S::T>) -> Ask<()> {
        match former {
            // data X ps ē: ps and ē, at the declared types.
            TypeHead::Data { ps, indices, .. } => {
                self.read_all(s, ps)?;
                self.read_all(s, indices)
            }
            // a declared record type: its parameters.
            TypeHead::Record {
                declared: Some((_, ps)),
                ..
            } => self.read_all(s, ps),
            // Π (x : B). C: B, then C under a fresh x.
            TypeHead::Pi {
                dom: Dom::Term(dom),
                cod,
            } => {
                self.read_a_type(s, dom)?;
                self.beneath(s, dom, Hint::Binder(cod), |reading, s, x| {
                    let cod = s.inst(cod, x)?;
                    reading.read_a_type(s, cod)
                })
            }
            // a × type: each field's type, under fresh variables for the earlier fields.
            TypeHead::Record { tele, .. } => self.read_the_fields(s, &tele, Vec::new()),
            // Another former: the reading stops.
            _ => Ok(()),
        }
    }

    fn read_the_fields(&mut self, s: &mut S, tele: &Tele<S::T>, mut earlier: Vec<V<S>>) -> Ask<()> {
        // It goes as deep as the type has fields.
        s.probe_stack();
        if earlier.len() == tele.len {
            return Ok(());
        }
        let ty = s.tele_type(tele, &earlier)?;
        self.read_a_type(s, ty)?;
        self.beneath(s, ty, Hint::Nothing, |reading, s, x| {
            earlier.push(x);
            reading.read_the_fields(s, tele, earlier)
        })
    }

    /// A Kan type, read as a value of its universe. At a pretype the reading stops.
    fn read_a_type(&mut self, s: &mut S, ty: V<S>) -> Ask<()> {
        match s.sort(ty)? {
            SortOf::Kan(level) => self.read_at_level(s, ty, level),
            SortOf::Pretype => Ok(()),
        }
    }

    fn read_at_level(&mut self, s: &mut S, value: V<S>, level: Lv<S>) -> Ask<()> {
        let universe = s.universe(level);
        let ty = s.eval(&universe)?;
        self.read(s, Typed { value, ty })
    }

    /// Goes on beneath a fresh binder x at `ty`. A fresh x is no entry of Δ, and counts for nothing.
    ///
    /// **x joins row 1's copy, while its scope lasts, unless its type lives before w under that copy.** Left alone at a type
    /// that hangs on a copied y, it would make the copy ill typed: `c {y} x` would go to `c {y'} x`. It is 6.1's premise on what
    /// a copy leaves alone, asked as a guard asks. Its no only widens the copy, and so only moves where the reading stops,
    /// never D (Lemma H, as at row 1).
    fn beneath(
        &mut self,
        s: &mut S,
        ty: V<S>,
        hint: Hint<S::T>,
        go_on: impl FnOnce(&mut Self, &mut S, V<S>) -> Ask<()>,
    ) -> Ask<()> {
        let joins = holds(s, Subject::Type(ty), self.w, &self.copied())?.is_none();
        s.scope(|s| {
            let x = Bound::fresh(s, ty, hint);
            if joins {
                self.joined.push(x);
            }
            let went = go_on(self, s, x.value);
            if joins {
                self.joined.pop();
            }
            went
        })
    }

    /// The reading has come to y. If y is in question it is a member of D, and so is all that its type hangs on (6.3's
    /// closure: the type read as a value of a universe).
    fn find(&mut self, s: &mut S, y: Var<S>) -> Ask<()> {
        if !self.in_question.contains(&y) || self.found.contains(&y) {
            return Ok(());
        }
        self.found.push(y);
        if self.any_will_do {
            return Ok(());
        }
        let entry = self
            .st
            .variable(y)
            .expect("what is in question is a variable");
        let (ty, sort) = (entry.bound.ty, entry.sort);
        // (what is movable stands at a Kan type: 3.4)
        if let SortOf::Kan(level) = sort {
            self.read_at_level(s, ty, level)?;
        }
        self.narrow(s)
    }

    /// What has been found is no longer in question, so row 1's copy need not take it: once every entry that a needs has been
    /// found, the next part stops the reading, and the rest of a, however large, is never gone through.
    ///
    /// **The copy shrinks only if 6.3's premise holds of what is then left out,** asked as a guard asks: the type of each
    /// member, in Δ's order, lives before w, with the copy leaving out the earlier ones. Without it the narrower copy is no
    /// well-typed substitution (y : F n, F of Γ, with n not yet found). At a no the copy stays as it was. That only moves where
    /// the reading stops, never D (Lemma H, as at row 1); whether the STEP's premise on D holds is asked by the step, of all of
    /// D. (Of what stays, and of what the step leaves out already, the step has had the yes under its own, wider copy, and a
    /// yes under a wider copy gives one under a narrower: 6.3.)
    fn narrow(&mut self, s: &mut S) -> Ask<()> {
        let mut left: Vec<Var<S>> = self.left.iter().chain(&self.found).copied().collect();
        left.sort_by_key(|x| self.st.position(*x));
        for (k, x) in left.iter().enumerate() {
            if self.left.contains(x) {
                continue;
            }
            let from = self.all_but(&left[..k]);
            let entry = self.st.variable(*x).expect("what is found is a variable");
            if holds(s, Subject::Type(entry.bound.ty), self.w, &from)?.is_none() {
                return Ok(());
            }
        }
        self.of_delta = self.all_but(&left);
        Ok(())
    }
}

// ---------------------------------------------------------------------------------------------
// 2.3e: the parts of a side of an equation at a record type; shut; hangs past w
// ---------------------------------------------------------------------------------------------

/// How a part of t reads (2.3e's table): of what t could be a component at an instance, as far as this part tells.
enum Reads<T: Types> {
    /// Of nothing: with this part where it stands, t answers neither `var` nor `comp` at any σ.
    Rigid,
    /// Of this variable alone, and at this path π' alone: the part, which stands at ρ, IS its component `.π'ρ`.
    Names(T::Var, Vec<T::Field>),
    /// σ can change the part.
    Free,
}

/// A part of t (2.3e).
struct Part<T: Types> {
    /// The part, at its type.
    value: Typed<T::V>,
    reads: Reads<T>,
    /// The live variable of Δ that the part IS, or is a component of, or is a neutral on (2.3b), if there is one.
    on: Option<T::Var>,
}

/// **The parts of t : A** (2.3e), read top down and shown to `see` in the fields' order, until it breaks off. `path` is ρ,
/// the fields taken so far. A field's type is the telescope's at t's own earlier fields.
///
/// | the part at ρ, at type B | reading |
/// |---|---|
/// | B has one element (2.6; not asked at a data type or a universe) | no part |
/// | answers `con` | rigid |
/// | answers `var y` | rigid if ρ is not empty; otherwise it names (y, ε) |
/// | answers `comp y π` | it names (y, π') if π = π'ρ; otherwise rigid |
/// | answers *other*, B ⇓ a record type with a field | its fields, each at ρ.f |
/// | answers *other*, B ⇓ `Type ℓ`, and the part has a head form | rigid |
/// | answers *other*, and is `ne x s̄` (2.3b) with something other than projections in s̄, or with x an axiom | rigid |
/// | any other | free |
///
/// Each row is a head form or a conversion, so two spellings of t have parts that read alike. Every reading but *free* is kept
/// by each σ at which B keeps more than one element (Con, Var, Head, Inert); one at which it does not gives a field of the
/// equation's type one element, and is 1.4's. **"Firm" is not asked here.**
///
/// (B's head form is asked only to know whether to go down, and nothing is split, opened or recursed on at B: so it is asked
/// by 2.2's named exception. At *none* the part is read by its own head form.)
fn each_part<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    t: Typed<V<S>>,
    path: &mut Vec<Field<S>>,
    see: &mut dyn FnMut(Part<S::T>) -> ControlFlow<()>,
) -> Ask<ControlFlow<()>> {
    // It goes as deep as a type does.
    s.probe_stack();
    let (ty_head, elements) = type_head_or_none(s, t.ty)?;
    let more_than_one = match elements {
        Elements::MoreThanOne(more) => more,
        Elements::NotAsked(of) => match one_element(s, of)? {
            Ok(_) => return Ok(ControlFlow::Continue(())),
            Err(more) => more,
        },
    };
    let known = match value_head(s, t.value, &more_than_one)? {
        // (In a statement a binder of Λ can be dead, 13.2: that is no live variable of Δ.)
        Head::Variable(y) | Head::Component { of: y, .. } if st.position(y).is_none() => {
            Head::Other
        }
        known => known,
    };
    let (reads, on) = match known {
        Head::Con { .. } => (Reads::Rigid, None),
        Head::Variable(y) if path.is_empty() => (Reads::Names(y, Vec::new()), Some(y)),
        Head::Variable(y) => (Reads::Rigid, Some(y)),
        Head::Component { of, path: whole } => match whole.strip_suffix(&path[..]) {
            Some(front) => (Reads::Names(of, front.to_vec()), Some(of)),
            None => (Reads::Rigid, Some(of)),
        },
        Head::Other => match &ty_head {
            TypeHead::Record { fields, tele, .. } if !fields.is_empty() => {
                let mut earlier = Vec::new();
                for f in fields {
                    let value = s.project(t.value, *f)?;
                    let ty = s.tele_type(tele, &earlier)?;
                    path.push(*f);
                    let went = each_part(s, st, Typed { value, ty }, path, see)?;
                    path.pop();
                    if went.is_break() {
                        return Ok(went);
                    }
                    earlier.push(value);
                }
                return Ok(ControlFlow::Continue(()));
            }
            TypeHead::Universe if !matches!(type_head_or_none(s, t.value)?.0, TypeHead::Stuck) => {
                (Reads::Rigid, None)
            }
            _ => match neutral_of_a_part(s, t.value, &more_than_one)? {
                Some(ne) if !ne.projections_only || ne.at_the_head.is_none() => {
                    (Reads::Rigid, ne.at_the_head)
                }
                Some(ne) => (Reads::Free, ne.at_the_head),
                None => (Reads::Free, None),
            },
        },
    };
    Ok(see(Part {
        value: t,
        reads,
        on,
    }))
}

/// The answer of [`shut`] when t is not shut: what a refusal reports.
pub struct NotShut<T: Types> {
    /// A live variable of Δ that no part rules out: for all that the parts tell, t becomes it, or a component of it, at an
    /// instance. Where more than one is left, the first in Δ's order.
    pub could_be: T::Var,
    /// The first part that an instance can change, at its type; none if every part names `could_be`.
    pub free: Option<Typed<T::V>>,
}

/// **Whether t is shut** (2.3e): for every live variable z of Δ whose type's head form is a record type, or none, at least one
/// of these holds: some part of t is rigid; some part names a variable other than z; two parts name z at two different paths;
/// some free part is free of z ([`what_hangs_on`]). A variable at any other head form has no component, and stands at no record
/// type, at any σ (Head). (A z at a type with one element converts with its copy, so every part is free of it.)
///
/// **Lemma S: the yes is kept.** At no σ at which every part's type keeps more than one element does t\[σ\] answer `var` or
/// `comp`. The no is not kept, and only refuses (7.2b; the pass on of 7.5 and 7.6).
///
/// **It asks less than "for every z" reads,** and answers the same:
/// - a rigid part rules every z out, so the walk ends there;
/// - two parts that name two variables, or one variable at two paths, rule every z out between them;
/// - if all the parts that name anything name one (y, π'), every z but y is ruled out by them, so only y is in question;
/// - a free part that lives before the FIRST z in question, under the copy of all from it on, is free of each: every C(z) is a
///   part of that copy ("a yes under a wider copy gives one under a narrower": 6.3). That is tried first: one conversion a part.
pub fn shut<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    t: Typed<V<S>>,
) -> Ask<Result<Shut<S::T>, NotShut<S::T>>> {
    let mut names: Vec<(Var<S>, Vec<Field<S>>)> = Vec::new();
    let mut free: Vec<Typed<V<S>>> = Vec::new();
    let went = each_part(s, st, t, &mut Vec::new(), &mut |part| match part.reads {
        Reads::Rigid => ControlFlow::Break(()),
        Reads::Names(y, front) => {
            names.push((y, front));
            ControlFlow::Continue(())
        }
        Reads::Free => {
            free.push(part.value);
            ControlFlow::Continue(())
        }
    })?;
    if went.is_break() || names.windows(2).any(|two| two[0] != two[1]) {
        return Ok(Ok(Shut { t }));
    }
    let named = names.first().map(|(y, _)| *y);
    let mut first = true;
    for entry in &st.delta {
        let Entry::Variable(z) = entry else { continue };
        let in_question = match named {
            Some(y) => z.bound.var == y,
            None => !st.is_dead(z.bound.var) && could_have_components(s, z.bound.ty)?,
        };
        if !in_question {
            continue;
        }
        let z = z.bound.var;
        if std::mem::take(&mut first) {
            let from_z_on = whole_from(st, z);
            for part in &free {
                if holds_before(s, *part, z, &from_z_on)?.is_some() {
                    return Ok(Ok(Shut { t }));
                }
            }
        }
        let copied = what_hangs_on(s, st, z)?;
        let mut ruled_out = false;
        for part in &free {
            if holds(s, Subject::Value(*part), z, &copied)?.is_some() {
                ruled_out = true;
                break;
            }
        }
        if !ruled_out {
            return Ok(Err(NotShut {
                could_be: z,
                free: free.first().copied(),
            }));
        }
    }
    Ok(Ok(Shut { t }))
}

/// Whether a variable at `ty` is in [`shut`]'s question: `ty`'s head form is a record type, or none. (The head form is asked only
/// to leave a variable out of the question: at *none* it stays in, which can only refuse more. This is 2.2's named exception.)
fn could_have_components<S: Sem>(s: &mut S, ty: V<S>) -> Ask<bool> {
    let head = type_head_or_none(s, ty)?.0;
    Ok(matches!(head, TypeHead::Record { .. } | TypeHead::Stuck))
}

/// **C(z)** (2.3e): z, and, going through the later variables of Δ in order, each whose type does not convert with itself under
/// the copy of C(z) so far. **r is free of z** if r converts with itself under the copy of C(z), asked as a guard asks.
///
/// That copy is well typed: what it leaves alone is typed over nothing that it takes. Each variable that is left out is left
/// out by a yes, which σ keeps; so at σ C(z) can only shrink, and "free of z: yes" is kept (6.3: a yes under a wider copy gives
/// one under a narrower). A cube has no type, and is left alone.
fn what_hangs_on<S: Sem>(s: &mut S, st: &State<S::T>, z: Var<S>) -> Ask<Segment<S::T>> {
    let position = st.position(z).expect("the variable is live (3.4)");
    let mut copied = st.segment(&[z]);
    let mut keys = vec![z];
    for entry in &st.delta[position + 1..] {
        let Entry::Variable(x) = entry else { continue };
        if holds(s, Subject::Type(x.bound.ty), z, &copied)?.is_none() {
            keys.push(x.bound.var);
            copied = st.segment(&keys);
        }
    }
    Ok(copied)
}

/// **Whether x hangs past w** (7.5 and 7.6 at a record type): R(x) (2.3c; a type is read as a value of its universe) names a
/// variable that `copied` takes, w among them. Where x is a value, also: some part of it (2.3e) IS such a variable other than w, or
/// a component of one, or is `ne y s̄` on one. It is asked where the premise "x lives before w" has said no under `copied`.
///
/// **The yes is kept, and with it the premise's no:** what x hangs on is copied, so by Lemma H x does not live before w at σ. For
/// a part at a type that is not firm the same holds at every σ at which that type keeps more than one element; the others are
/// 1.4's. The no is not kept, and only leaves the premise's refusal standing. At a pretype R stops, so the answer is no.
///
/// R is read here only until it finds something: which entries it would find beyond the first is not asked.
pub fn hangs_past<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    x: Subject<V<S>>,
    w: Var<S>,
    q: Var<S>,
    copied: &Segment<S::T>,
) -> Ask<Option<HangsPast<S::T>>> {
    let in_question: Vec<Var<S>> = (copied.entries.iter())
        .filter_map(|entry| match entry {
            SegEntry::Variable(b) => Some(b.var),
            SegEntry::Cube(_) => None,
        })
        .collect();
    let mut reading = Reading {
        st,
        w,
        q: Some(q),
        left: &[],
        in_question: in_question.clone(),
        found: Vec::new(),
        of_delta: copied.clone(),
        joined: Vec::new(),
        any_will_do: true,
    };
    let hangs = match x {
        Subject::Type(ty) => {
            reading.read_a_type(s, ty)?;
            !reading.found.is_empty()
        }
        Subject::Value(a) => {
            reading.read(s, a)?;
            !reading.found.is_empty()
                || each_part(s, st, a, &mut Vec::new(), &mut |part| match part.on {
                    Some(y) if y != w && in_question.contains(&y) => ControlFlow::Break(()),
                    _ => ControlFlow::Continue(()),
                })?
                .is_break()
        }
    };
    Ok(hangs.then_some(HangsPast { x, w }))
}

/// What [`read_down`] leaves to whoever has a value read down: 11.5 for an index, 6.3 for the other side.
pub trait Leaves<S: Sem> {
    /// What a leaf's "no" is.
    type No;
    /// What a stop becomes: the stop itself, or the refusal that it makes where it is settled at once.
    type Stopped;

    /// An answer to one of the walk's own questions, asked about `t` (19.7).
    fn asked<R>(
        &self,
        s: &mut S,
        answer: Ask<R>,
        premise: Premise,
        t: Typed<V<S>>,
    ) -> Result<R, Self::Stopped>;

    /// Step 1: the part names nothing that matters, however it is spelled: it is read no further.
    fn names_nothing(&mut self, s: &mut S, t: Typed<V<S>>) -> Result<bool, Self::Stopped>;

    /// Step 4: the leaf IS x, or a projection path on x: whether x is one that a leaf may be.
    fn may_name(&mut self, x: Var<S>) -> bool;

    /// Step 5: any other leaf. None: it is no "no" after all.
    fn no(&mut self, s: &mut S, leaf: Typed<V<S>>) -> Result<Option<Self::No>, Self::Stopped>;

    /// The walk goes down into a part, and comes back up: for a caller that tells where a leaf stands.
    fn enter(&mut self, _step: TargetStep<S::T>) {}
    /// See [`Leaves::enter`].
    fn leave(&mut self) {}
}

/// A value read down through records and head constructors (11.5, "By the indices", steps 1 to 5; 6.3 reads the
/// other side so too). It ends at the first leaf that says no; `None`: every leaf says yes. `at` is the text on whose
/// account a declaration is read.
pub fn read_down<S: Sem, L: Leaves<S>>(
    s: &mut S,
    leaves: &mut L,
    t: Typed<V<S>>,
    at: At<S>,
) -> Result<Option<L::No>, L::Stopped> {
    // It goes as deep as a value does.
    s.probe_stack();
    // 1. A "no" here refuses nothing yet: the reading goes on.
    if leaves.names_nothing(s, t)? {
        return Ok(None);
    }
    // (At a type with NO head form the reading goes on, to steps 4 and 5. 2.2's law is about whoever asks a head form
    // in order to split, open or recurse at that type; here it is asked only to know whether to go down. An index at a
    // type variable is such a part. Only "IS a variable that may be named" says yes there, and an instance keeps it.)
    let head = type_head_or_none(s, t.ty);
    let (head, elements) = leaves.asked(s, head, Premise::TypeHead, t)?;
    // 1a. The type has one element: every term of it converts with every variable of it, so the part's value tells
    // nothing, and is not read (2.3). What the TYPE hangs on has been read already: it is a declared telescope's type
    // at parameters and at earlier parts. (As at 7.1, it is not asked at a data type or a universe, which have no η.)
    let more_than_one = match elements {
        Elements::MoreThanOne(more) => more,
        Elements::NotAsked(of) => {
            let one = one_element(s, of);
            match leaves.asked(s, one, Premise::Index, t)? {
                Ok(_) => return Ok(None),
                Err(more) => more,
            }
        }
    };
    // 2. The type's head form is a record type: go on at each field.
    if let TypeHead::Record { fields, tele, .. } = &head {
        let mut earlier = Vec::new();
        for f in fields {
            let value = s.project(t.value, *f);
            let value = leaves.asked(s, value, Premise::Index, t)?;
            let ty = s.tele_type(tele, &earlier);
            let ty = leaves.asked(s, ty, Premise::Index, t)?;
            leaves.enter(TargetStep::Field(*f));
            let no = read_down(s, leaves, Typed { value, ty }, at)?;
            leaves.leave();
            if no.is_some() {
                return Ok(no);
            }
            earlier.push(value);
        }
        return Ok(None);
    }
    let value_head = value_head(s, t.value, &more_than_one);
    match leaves.asked(s, value_head, Premise::ValueHead, t)? {
        // 3. A constructor of a data type with no path constructor: go on at each argument.
        Head::Con { con, fields } => {
            let TypeHead::Data { sort, .. } = head else {
                return leaves.no(s, t);
            };
            let declared = s.declared(sort, at);
            if leaves
                .asked(s, declared, Premise::Declared, t)?
                .path_constructors
            {
                return leaves.no(s, t);
            }
            for (i, field) in fields.into_iter().enumerate() {
                leaves.enter(TargetStep::Con(con, i));
                let no = read_down(s, leaves, field, at)?;
                leaves.leave();
                if no.is_some() {
                    return Ok(no);
                }
            }
            Ok(None)
        }
        // 4. A bare variable, or a projection path on one, that a leaf may be.
        Head::Variable(x) | Head::Component { of: x, .. } if leaves.may_name(x) => Ok(None),
        // 5. Any other leaf.
        Head::Variable(_) | Head::Component { .. } | Head::Other => leaves.no(s, t),
    }
}
