// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Derived definitions, and what is admitted or made once.

use super::tm::E;
use super::{Judge, K, SortId, T, V};
use crate::El;
use antt_matches::sem::*;
use antt_matches::stop::Stopped;
use antt_tree::ids;
use antt_values::{Binder, ConId, DefId, Held, Level, Levels, Node, Val};

#[derive(Default)]
pub struct State {
    /// closed terms, by what they are for
    made: Vec<((u8, ConId, Levels, Held), antt_values::Tm)>,
    /// what the compiled terms compute through: a question has these unfolded first
    pub first: Vec<DefId>,
}

impl State {
    fn computes_through(&mut self, d: DefId) {
        if !self.first.contains(&d) {
            self.first.push(d);
        }
    }

    pub fn mark(&self) -> usize {
        self.made.len()
    }

    pub fn back_to(&mut self, mark: usize) {
        self.made.truncate(mark);
    }
}

impl El<'_, '_> {
    pub fn wire_con(&self, c: ConId) -> ids::Con {
        let it = self.m.con_ref(c);
        let (data, con) = (self.m.outer_id(it.data.0).1, it.at);
        ids::Con { data, con }
    }
}

impl Judge<'_, '_, '_> {
    pub fn derived_tm(&mut self, s: SortId, which: Derived<K>, lv: &[Level]) -> Ask<T> {
        self.going()?;
        let row = self.el.looks.derived(antt_tree::ids::Sort {
            data: self.el.m.outer_id(s.0.0).1,
            sort: s.1,
        });
        let con = |c: ConId| self.el.m.con_ref(c).at;
        let found = row.and_then(|row| match which {
            Derived::NoConfusion => row.no_confusion_fn,
            Derived::NoConfusionAt(_) => row.diag.and(row.no_confusion_fn),
            Derived::Ap(c) => row.ap.iter().find(|it| it.0 == con(c)).map(|it| it.1),
            Derived::Below => row.below_ty,
            Derived::RecBelow => row.rec,
        });
        let (Some(row), Some(d)) = (row, found) else {
            return self.stop(Stopped::rests_on(s, which));
        };
        let d = self.el.m.def_id(d);
        Ok(match which {
            Derived::Ap(_) => self.written_out(d, lv, None),
            Derived::NoConfusionAt(c) => {
                let (refl, diag) = (self.refl(), row.diag.expect("looked for"));
                let refl = self.emit(refl, 0);
                let (k, all) = (self.el.mk(Node::Var(0)), self.con_decl(c).fields.len() + 1);
                let body = self.el.mk(Node::App(k, &vec![refl; all]));
                let k = self.el.m.name("k");
                let (diag, body) = (
                    self.el.m.def_id(diag),
                    self.el.m.out().lam(k, Binder::Term, body),
                );
                self.written_out(d, lv, Some((diag, body)))
            }
            _ => {
                let beside = [row.rec, row.below, row.no_confusion, row.diag, row.belows];
                for by in beside.into_iter().flatten() {
                    let by = self.el.m.def_id(by);
                    self.el.matches.below.computes_through(by);
                }
                let lv = self.levels(lv);
                self.constant(Node::Def(d, lv))
            }
        })
    }

    /// A step for each other sort: the one that is given, or `λ ȳ y H. record {}`.
    pub fn other_steps(&mut self, head: &ElimHead<K>, given: &[(SortId, T)]) -> Vec<T> {
        let sorts = &self.el.m.data(head.sort.0).sorts;
        let others = (0..sorts.len() as u32).filter(|&k| k != head.sort.1);
        let each = |k: u32| match given.iter().find(|it| it.0.1 == k) {
            Some(step) => step.1,
            None => {
                let none = self.places(0);
                let unit = self.el.mk(Node::Rec(none, &[]));
                let takes = sorts[k as usize].indices.len() as u32 + 2;
                let step = self.el.m.out().lams(takes, unit);
                self.closed(step)
            }
        };
        others.map(each).collect()
    }

    /// A function's part is a definition of its own; a local form's stays where it is.
    pub fn admitted_once(&mut self, term: T, ty: T) -> Ask<T> {
        self.going()?;
        let unserved = self.el.decls.apart || self.el.reads_blanks(self.cx);
        if self.text.local || self.drive.dry || unserved {
            return Ok(self.node(E::The(ty, term)));
        }
        let cx = self.text.outer;
        let [tm, of] = [term, ty].map(|t| self.emit(t, cx.depth()));
        let of = self.el.m.rewrite(of, &mut |m, t, _| match m.node(t) {
            Node::The(_, named) if m.terms.def(named).is_some() => Some(named),
            _ => None,
        });
        // (what names no variable needs no face)
        let closed = [tm, of].iter().all(|&t| self.el.m.terms.loose(t) == 0);
        let there = self
            .el
            .with_ambient(cx, |it| it.assumed *= u32::from(!closed));
        let lifted = self.el.lift_shared(there, of, tm, self.text.at);
        let tm = (self.outside(lifted)?).unwrap_or_else(|| self.el.mk(Node::The(of, tm)));
        Ok(self.node(E::At(antt_values::At { tm, cx: cx.k }, Val::NONE)))
    }

    pub fn once(
        &mut self,
        which: AtAFamily<K>,
        levels: &[Level],
        make: impl FnOnce(&mut Self) -> Ask<T>,
    ) -> Ask<T> {
        let (kind, c) = match which {
            AtAFamily::Is(c) => (0, c),
            AtAFamily::At(c) => (1, c),
            AtAFamily::Code(c) => (2, c),
        };
        let key = (kind, c, self.levels(levels), self.cx.k.held());
        if let Some(&(_, known)) = self.el.matches.below.made.iter().find(|it| it.0 == key) {
            return Ok(self.closed(known));
        }
        let made = make(self)?;
        let made = self.emit(made, 0);
        self.el.matches.below.made.push((key, made));
        Ok(self.closed(made))
    }

    fn of_layers(&mut self, name: &str, levels: &[Level]) -> Option<T> {
        let d = self
            .el
            .looks
            .built_in(&format!("Prim.Native.Nat.layers.{name}"))?;
        let (d, levels) = (self.el.m.def_id(d), self.levels(levels));
        Some(self.constant(Node::Def(d, levels)))
    }

    /// What two numerals share, if that is two layers or more (matches 7.12).
    pub fn layers(&mut self, target: V, scrutinee: V) -> Option<Layers<K>> {
        let [a, b] = [target, scrutinee].map(|v| self.el.m.force(v.val));
        let (count, a, b) = self.el.m.shared_layers(a, b)?;
        Some(Layers {
            count: count.into(),
            target: a.into(),
            scrutinee: b.into(),
            ap: self.of_layers("ap", &[])?,
            same: a == b,
        })
    }

    pub fn heads_of_layers(&mut self, layers: &Layers<K>, kappa: Level) -> T {
        let name = if layers.same { "same" } else { "heads" };
        self.of_layers(name, &[kappa]).expect("beside `ap`")
    }
}
