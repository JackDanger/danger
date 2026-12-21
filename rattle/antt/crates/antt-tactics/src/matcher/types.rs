// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types of values, and values with notes put in.

use super::{Key, Var};
use crate::tc::{RIGID, Tc};
use antt_values::value::{META, OPEN};
use antt_values::{
    BlankId, Cx, FIELDS, Kind, Level, Machine, Map, Node, Reach, Ren, Run, Tag, Tm, Val, View,
};

/// How many constructors and records of a value are held to their types one by one.
const AT_SIGHT: u32 = 64;

/// What this file keeps for a call.
#[derive(Default)]
pub(super) struct Kept {
    reach: Reach,
}

/// Notes to be put into values. These are read under one more variable for each of a pattern's, and evaluated at what stands for it.
pub(super) struct Writing<'x> {
    ren: Ren,
    values: Vec<Val>,
    /// the blanks that have notes, each with the number of its own arguments and its place in `values`
    blanks: Vec<(BlankId, u32, u32)>,
    levels: &'x [(u32, Level)],
}

impl Writing<'_> {
    /// Of a term under its variables.
    pub fn value(&self, tc: &mut Tc, t: Tm) -> Val {
        tc.m.eval_with(self.ren.home().env, &self.values, t)
    }

    /// From now on this stands for variable number `k`.
    pub fn put(&mut self, k: usize, var: &Var, note: Val) {
        self.values[k] = note;
        if let Key::Blank(id) = var.key {
            self.blanks.push((id, var.own, k as u32));
        }
    }
}

impl<'h> Tc<'_, 'h> {
    /// The value as a term of `cx`; `None` if it names a variable that is not there, such as a rigid one.
    pub fn reading(&mut self, cx: Cx, v: Val) -> Option<Tm> {
        self.m.read(&Ren::own(cx), v).ok()
    }

    /// Whether a rigid variable stands in the value, with nothing computed.
    pub fn names_a_rigid(&mut self, v: Val) -> bool {
        let began = self.m.meter.spent();
        let reach = self.m.reach(v, &mut self.matcher.types.reach);
        // (each value that is new to the table has cost a unit)
        let new = (self.m.meter.spent() - began) as usize;
        self.m.holds_beside(size_of::<(Val, u32)>() * new);
        reach > RIGID
    }

    /// The value with the notes put in for variables and levels, evaluated in `cx`. A variable with no note stays. `None` if it names a rigid variable outside `vars`.
    pub fn written_in(
        &mut self,
        cx: Cx,
        v: Val,
        vars: &[Var],
        terms: &[(Key, Val)],
        levels: &[(u32, Level)],
    ) -> Option<Val> {
        if v.flags() & (OPEN | META) == 0 && levels.is_empty() {
            return Some(v);
        }
        let mut writing = self.writing(cx, vars, levels);
        for (k, var) in vars.iter().enumerate() {
            if let Some(&(_, note)) = terms.iter().find(|it| it.0 == var.key) {
                writing.put(k, var, note);
            }
        }
        self.write_in(&writing, v)
    }

    /// With no note yet.
    pub(super) fn writing<'x>(
        &mut self,
        cx: Cx,
        vars: &[Var],
        levels: &'x [(u32, Level)],
    ) -> Writing<'x> {
        let (mut ren, mut values) = (Ren::own(cx), Vec::new());
        for (var, at) in vars.iter().zip(cx.depth..) {
            values.push(match var.key {
                Key::Rigid(l) => {
                    ren.extra.level(l, at);
                    self.m.var(l as usize, var.ty)
                }
                Key::Blank(_) => Val::NONE,
            });
        }
        self.m.forget_renamings();
        (ren.dst, ren.stamp) = (cx.depth + values.len() as u32, self.m.stamp());
        Writing {
            ren,
            values,
            blanks: Vec::new(),
            levels,
        }
    }

    pub(super) fn write_in(&mut self, it: &Writing, v: Val) -> Option<Val> {
        let t = self.written_over(it, v)?;
        Some(it.value(self, t))
    }

    /// The value as a term under the writing's variables.
    pub(super) fn written_over(&mut self, it: &Writing, v: Val) -> Option<Tm> {
        let mut t = self.m.read(&it.ren, v).ok()?;
        if self.m.terms.hole(t) {
            t = without_blanks(self.m, t, &|id| {
                let blank = it.blanks.iter().find(|it| it.0 == id)?;
                Some((blank.1, it.values.len() as u32 - 1 - blank.2))
            });
        }
        Some(self.with_levels(t, it.levels))
    }

    /// The type that a folded call, a stuck value or a formal composite carries.
    pub fn own_type(&mut self, v: Val) -> Option<Val> {
        match self.m.kind_of(v)? {
            Kind::FHCom | Kind::HComType => Some(self.m.part(v, 2)),
            _ if v.neutral() => self.m.type_of(v).some(),
            _ => None,
        }
    }

    /// A type for any value that tells one: [`Tc::own_type`], the universe of a universe or a declared type, else by inference.
    /// `None` for λs, records, constructors, and what rests on an untyped variable.
    pub fn type_in(&mut self, cx: Cx, v: Val) -> Option<Val> {
        let v = self.fold(v);
        let told = self.own_type(v).or_else(|| self.universe_of(cx, v));
        let untold = matches!(
            self.m.view(v),
            View::Lam(..) | View::Rec(..) | View::Con(..)
        );
        if told.is_some() || untold || v.neutral() {
            return told;
        }
        let t = self.reading(cx, v).filter(|&t| self.m.infers(t))?;
        self.infer(cx, t).ok()
    }

    /// Of a universe or a declared type: the universe in which it lies.
    fn universe_of(&mut self, cx: Cx, v: Val) -> Option<Val> {
        let (View::Type(_) | View::Data(..) | View::Record(..)) = self.m.view(v) else {
            return None;
        };
        let l = self.m.sort_of(cx.depth, v).level().ok()?;
        Some(self.m.universe_at(l))
    }

    /// Whether the value has the type.
    pub fn is_of(&mut self, cx: Cx, v: Val, ty: Val) -> bool {
        let v = self.fold(v);
        if let Some(own) = self.own_type(v) {
            return self.m.conv_ty(cx.depth as usize, own, ty);
        }
        if self.universe_of(cx, v) == Some(self.m.force(ty)) {
            return true;
        }
        let t = self.m.read_at(&Ren::own(cx), v, ty, cx.depth);
        t.is_ok_and(|t| self.check(cx, t, ty).is_ok())
    }

    /// The same, made cheap for constructors and records, and true of what is headed by a variable that was bound without a type.
    pub fn held(&mut self, cx: Cx, v: Val, ty: Val) -> bool {
        self.held_at_sight(cx, v, ty)
            .unwrap_or_else(|| self.is_of(cx, v, ty))
    }

    /// The answer of [`Tc::held`], if the value need not be checked whole.
    fn held_at_sight(&mut self, cx: Cx, v: Val, ty: Val) -> Option<bool> {
        let v = self.fold(v);
        if self.is_untyped(v) {
            return Some(true);
        }
        self.held_by_fields(cx, (v, ty), &mut { AT_SIGHT })
    }

    /// Whether it is stuck on a variable that was bound without a type.
    fn is_untyped(&mut self, v: Val) -> bool {
        v.stuck() && self.m.type_of(v) == Val::NONE && {
            let head = self.head_of(v);
            head.tag() == Tag::Var && self.m.type_of(head) == Val::NONE
        }
    }

    /// Of what is built by record values and constructors with no index from literals and neutral values. `left`: how many more of
    /// the former may be gone into.
    fn held_by_fields(&mut self, cx: Cx, (v, ty): (Val, Val), left: &mut u32) -> Option<bool> {
        self.m.deeper();
        *left = left.checked_sub(1)?;
        let (ty, which, all) = self.fields_at(v, ty)?;
        // (a field's type is well formed once the fields before it are held)
        for k in 0..all.len() {
            let its = self.m.entry_type(ty, which, k, |_, j| all.get(j));
            let x = self.fold(all.get(k));
            let held = match x.tag() {
                Tag::Con | Tag::Con0 | Tag::Rec => self.held_by_fields(cx, (x, its), left)?,
                _ if Machine::is_literal(x) => self.is_of(cx, x, its),
                _ if self.is_untyped(x) => true,
                _ => {
                    let own = self.own_type(x)?;
                    self.m.conv_ty(cx.depth as usize, own, its)
                }
            };
            if !held {
                return Some(false);
            }
        }
        Some(true)
    }

    /// Of a record value, or a constructor with no index, that has the form which `ty` asks for: the head form of `ty`, which of its telescopes has the fields, and these.
    fn fields_at(&mut self, v: Val, ty: Val) -> Option<(Val, u32, Run<'h>)> {
        let (View::Rec(_, all) | View::Con(_, all)) = self.m.view(v) else {
            return None;
        };
        let ty = self.m.force(ty);
        match (self.m.view(v), self.m.view(ty)) {
            (View::Rec(labels, _), View::RecTy(..) | View::Record(..)) => {
                (labels == self.m.labels(ty)).then_some((ty, FIELDS, all))
            }
            (View::Con(c, _), View::Data(d, sort, ..)) => {
                let (its, _, con, _) = self.m.con_of(c);
                let fits = d == its && con.sort == sort && self.m.indices(ty).is_empty();
                fits.then(|| (ty, self.m.con_ref(c).at, all))
            }
            _ => None,
        }
    }

    /// [`Tc::held`] with a memory that the caller keeps: a value in `known` at a type that converts needs no check. If `notes`, and the value was found there
    /// or had to be checked whole, its fields are entered with their types, so that a long value is not checked again at each tail.
    pub fn held_in_turn(
        &mut self,
        cx: Cx,
        (v, ty): (Val, Val),
        known: &mut Map<Val, Val>,
        notes: bool,
    ) -> bool {
        let v = self.fold(v);
        let had = known.get(&v).copied();
        if !had.is_some_and(|had| self.m.conv_ty(cx.depth as usize, had, ty)) {
            if let Some(held) = self.held_at_sight(cx, v, ty) {
                return held;
            }
            if !self.is_of(cx, v, ty) {
                return false;
            }
        }
        if notes && let Some((ty, which, all)) = self.fields_at(v, ty) {
            for k in 0..all.len() {
                let its = self.m.entry_type(ty, which, k, |_, j| all.get(j));
                known.insert(self.fold(all.get(k)), its);
            }
        }
        true
    }

    /// Of a stuck head form: its type is a data type, or is headed by a variable.
    pub fn has_no_eta(&mut self, v: Val) -> bool {
        let Some(ty) = self.own_type(v) else {
            return false;
        };
        let ty = self.m.force(ty);
        ty.tag() == Tag::Data || ty.stuck() && self.head_of(ty).tag() == Tag::Var
    }
}

/// The term with a variable for each blank of which `put` gives the number of its own arguments, which go with it, and the variable's index.
fn without_blanks(m: &mut Machine, t: Tm, put: &dyn Fn(BlankId) -> Option<(u32, u32)>) -> Tm {
    m.meter.probe();
    m.rewrite(t, &mut |m, t, under| {
        if !m.terms.hole(t) {
            return Some(t);
        }
        let (head, args) = m.terms.applied(t);
        let Node::Blank(id) = m.node(head) else {
            return None;
        };
        let (own, x) = put(id)?;
        // (with none of its own it is met when the walk comes to the head)
        let rest = args.get(own as usize..).filter(|_| own > 0 || head == t)?;
        let further = |id| put(id).map(|(own, x)| (own, x + under));
        let rest = Vec::from_iter(rest.iter().map(|&it| without_blanks(m, it, &further)));
        let x = m.out().var(x + under);
        Some(m.out().app(x, &rest))
    })
}
