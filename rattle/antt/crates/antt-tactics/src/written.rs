// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values written as terms, in the forms that the tactics ask for (`read`); terms compared, measured and ordered (`order`);
//! what is still open in a value (`open`).

mod open;
mod order;
mod read;

use crate::tc::Tc;
use antt_tree::rows::Kernel;
use antt_values::{ConId, Cx, DefId, Held, Kind, Map, Reach, Ren, Tm, Val, View, Way};
pub use order::{parts, same_literal, same_node};
use read::{Form, Key, Reader};
use std::rc::Rc;

/// How far a value is computed before it is written. Every form computes β-redexes and projections of records and leaves out `let`s and ascriptions,
/// also under binders, and reads an introduction at the type of its place. What a form does not enter is left to the machine's read-back:
/// a path type with a face that is not one clause, a binder of a proof, and the other forms of the cube.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum How {
    /// For proofs, goals and messages: calls are not unfolded, nor are the cases of a stuck eliminator computed.
    /// Under `Ren::calls` such an eliminator can come out under the name of the function whose body holds it.
    Folded,
    /// `Folded` with every eliminator written as one. By this form `simp` tells whether a step changed its term.
    Letter,
    /// `Letter` with the cases computed too: what [`Written::order`] compares.
    Ordered,
    /// `Ordered` with functions unfolded, that is, definitions whose type is written as a Π. Any other definition stays, unless an unfolding has put it
    /// under an eliminator and the whole computes to something that is not neutral. `simp` orders by it in the rounds that see fired calls.
    Computed,
    /// Shows which variables from this level on a value needs once it has computed. Each λ, and each part that may name such a variable, has its head
    /// computed, calls included. The other parts are not looked at: `Node::Star` stands for them, or at level 0 their `Folded` form.
    From(u32),
}

/// What has been read, compared and measured so far, so that a shared part is paid for once.
#[derive(Default)]
pub struct Written {
    terms: Map<Key, Tm>,
    /// `Machine::moves` when `terms` was last used: the readings are dropped once a blank is solved
    moves: u32,
    reach: Reach,
    alike: Map<(Tm, Tm), bool>,
    sizes: Map<Tm, u64>,
    names: Map<Tm, Rc<str>>,
    unnamed: Map<Tm, Tm>,
    calls: Map<(Tm, Held), u64>,
}

impl Written {
    /// `v` as a term of `cx`. `ty` is its type; `NONE` will do for a type and for a value that tells its own.
    /// If some part has no reading in this form, the whole is quoted as it stands.
    pub fn of(&mut self, tc: &mut Tc, cx: Cx, (v, ty): (Val, Val), how: How) -> Tm {
        (self.if_any(tc, cx, (v, ty), how)).unwrap_or_else(|| tc.m.quote_at(cx, v, ty))
    }

    /// As `of`, but none if some part has no reading.
    pub fn if_any(&mut self, tc: &mut Tc, cx: Cx, it: (Val, Val), how: How) -> Option<Tm> {
        Reader::read(tc, (Some(self), None), cx, it, Form::As(how))
    }

    /// Whether a variable from `level` on, of a term, a dimension or a face, may occur in `v` as it stands. Nothing is computed, so `true` may say too much.
    pub fn may_name(&mut self, tc: &mut Tc, v: Val, level: u32) -> bool {
        use antt_values::value::{ATOMS, atom_bit};
        v.flags() & ATOMS >= atom_bit(level) || tc.m.reach(v, &mut self.reach) > level
    }
}

/// `cx` with its `let`s forgotten, so that no value is written as the variable of a `let`.
fn bare(mut cx: Cx) -> Cx {
    cx.lets = Val::NONE;
    cx
}

/// The renaming that names no `let` of `cx`, not even in the text of a closure.
fn without_lets(tc: &mut Tc, cx: Cx) -> Ren {
    match cx.lets {
        Val::NONE => Ren::own(cx),
        _ => Ren {
            env: Val::NONE,
            stamp: tc.m.stamp(),
            ..Ren::own(bare(cx))
        },
    }
}

impl Tc<'_, '_> {
    /// As `Tc::fold`, but it goes on past a waiting call of a definition that does not unfold under the symbols which the call itself holds.
    /// So it ends at a call that unfolds there, at a native operation, or at no call.
    pub fn fold_calls(&mut self, v: Val) -> Val {
        let mut v = self.fold(v);
        while v.waits()
            && let head = self.head_of(v)
            && let (Kind::Call, View::Call(d, lv, _)) = (self.m.kind(head), self.m.view(head))
            && !self.m.unfolds(d, lv.held())
        {
            let next = self.m.step(v);
            v = self.fold(next);
        }
        v
    }

    /// [`Tc::evaluated`] without the names of binders; `whole` unfolds every call as well. Callers use the term as a key: equal readings are one node.
    pub fn normal(&mut self, cx: Cx, v: Val, ty: Val, whole: bool) -> Option<Tm> {
        let form = if whole { Form::Whole } else { Form::Evaluated };
        let t = Reader::read(self, (None, None), cx, (v, ty), form)?;
        Some(self.unnamed(t))
    }

    /// `normal` under a bound. Each value that is new to the reading costs a step more than there. The reading gives up at the first new value past `steps`,
    /// and keeps the parts that it finished in time; at twice as many it is broken off, and `normals` is emptied.
    /// Without `whole` there is also no term if, as a tree, it holds more than `steps` calls that unfold in `cx`.
    pub fn normal_within(&mut self, steps: u64, cx: Cx, it: (Val, Val), whole: bool) -> Option<Tm> {
        let (began, form) = (
            self.steps(),
            if whole { Form::Whole } else { Form::Evaluated },
        );
        let until = began.saturating_add(steps);
        let read = |tc: &mut Self| Reader::read(tc, (None, Some(until)), cx, it, form);
        let Some(read) = self.within(steps.saturating_mul(2), read) else {
            self.normals = Written::default();
            return None;
        };
        let t = read?;
        (whole || self.calls_in(t, cx.held()) <= steps).then(|| self.unnamed(t))
    }

    /// How many references in `t`, as a tree, are to definitions that unfold where these symbols hold.
    fn calls_in(&mut self, t: Tm, held: Held) -> u64 {
        let root = (self.m.terms, t);
        order::upward(
            self,
            root,
            |tc, t| tc.normals.calls.get(&(t, held)).copied(),
            |tc, t, kids| {
                let own = (tc.m.terms.def(t)).is_some_and(|it| tc.m.unfolds(it.0, held));
                let all = (kids.iter()).fold(u64::from(own), |n, &it| n.saturating_add(it));
                tc.m.holds_beside(2 * size_of::<(Tm, Held, u64)>());
                tc.normals.calls.insert((t, held), all);
            },
        )
    }

    /// `v` computed further than `How::Folded` does: each head by [`Tc::fold_calls`], and also inside the cases of an eliminator, the line of a coercion
    /// and the term that a Kan operation moves. None if some part has no reading. `normals` keeps the readings.
    pub fn evaluated(&mut self, cx: Cx, v: Val, ty: Val) -> Option<Tm> {
        Reader::read(self, (None, None), cx, (v, ty), Form::Evaluated)
    }

    /// `v`, a value of `self.cx`, as a message shows it: computed by `Way::Normal`, with `let`s written out. Only the definitions in `through` unfold,
    /// and for a sealed one the definition that holds its body.
    pub fn computed(&mut self, v: Val, ty: Val, mut through: Vec<DefId>) -> Option<Tm> {
        let holders = Vec::from_iter(through.iter().filter_map(|&d| self.holder(d)));
        through.extend(holders);
        let by = Ren {
            way: Way::Normal,
            through,
            stamp: self.m.stamp(),
            ..without_lets(self, self.cx)
        };
        self.m.read_at(&by, v, ty, self.cx.depth).ok()
    }

    /// `ty` without open blanks and levels: itself, or else the value of its `How::Folded` form, where computing may have dropped them.
    /// The error is the first one that is left.
    pub fn determined(
        &mut self,
        cx: Cx,
        ty: Val,
    ) -> Result<Val, Result<antt_values::BlankId, u32>> {
        if !self.is_open(cx, ty) {
            return Ok(ty);
        }
        let t = Written::default().of(self, cx, (ty, Val::NONE), How::Folded);
        match self.m.first_in_term(t) {
            Some(open) => Err(open),
            None => Ok(self.m.eval_in(cx.env, t)),
        }
    }

    /// The session's row for a constructor, if it has one.
    pub fn item_of(&self, c: ConId) -> Option<antt_tree::Item> {
        let it = self.m.con_ref(c);
        let (data, con) = (self.m.outer_id(it.data.0).1, it.at);
        (self.looks).row_of(Kernel::Con(antt_tree::ids::Con { data, con }))
    }
}
