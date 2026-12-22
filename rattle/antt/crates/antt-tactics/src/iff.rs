// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The ↔ steps of `simp` (s4 §4.13), and what counts as `A ↔ B`.

mod carry;
mod congruence;
mod round;

pub use congruence::Congruence;
pub use round::{applied, round};

use crate::tc::Tc;
use antt_values::{Cx, Entry, Kind, Node, Scope, Tm, Val, View};

/// The form of a type's conclusion, once every term argument is supplied.
#[derive(Clone, Copy, PartialEq)]
pub enum End {
    /// over one dimension
    Path,
    Iff,
    Neither,
}

impl End {
    /// Of a type that takes no more arguments. Unless `reads_iff`, `A ↔ B` is not looked for.
    pub fn of(tc: &mut Tc, cx: Cx, end: Val, reads_iff: bool) -> End {
        let head = tc.m.force(end);
        match tc.m.view(head) {
            View::Ext(1, ..) => End::Path,
            View::RecTy(..) if reads_iff && tc.converse(cx, head).is_some() => End::Iff,
            _ => End::Neither,
        }
    }
}

pub trait Converses {
    fn ends_in(&mut self, cx: Cx, ty: Val) -> End;
    /// `A` and `B`, if the type is `A ↔ B`: a pair whose fields are written as function types, name nothing that they bind, and are
    /// converse up to conversion.
    fn converse(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val)>;
}

impl Converses for Tc<'_, '_> {
    fn ends_in(&mut self, cx: Cx, ty: Val) -> End {
        let (cx, end) = self.under_its_arguments(cx, ty, &[]);
        End::of(self, cx, end, true)
    }

    fn converse(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val)> {
        let head = self.m.force(ty);
        let View::RecTy(labels, &[there, back]) = self.m.view(head) else {
            return None;
        };
        (labels == self.m.out().positions(2) && !self.m.terms.mentions(back, 0, 1)).then_some(())?;
        let at = self.m.scope_of(head);
        let past = self.m.push_on(at, Val::DEAD);
        let (a, b) = written_as_an_arrow(self, at, there)?;
        let (c, d) = written_as_an_arrow(self, past, back)?;
        let depth = cx.depth as usize;
        (self.m.conv_ty(depth, a, d) && self.m.conv_ty(depth, b, c)).then_some((a, b))
    }
}

/// Domain and codomain, if the text is a function type over terms that names nothing it binds, or a variable that stands for such a text.
/// In a call with a goal, a system whose face holds, and `coe` or `hcom` from a point to itself, are looked through.
fn written_as_an_arrow(tc: &mut Tc, mut at: Scope, mut t: Tm) -> Option<(Val, Val)> {
    let looks_through = tc.goal != Val::NONE;
    loop {
        tc.m.tick();
        t = match tc.m.node(t) {
            Node::Pi(dom, cod) => {
                (!tc.m.terms.mentions(cod, 0, 1)).then_some(())?;
                let dom = tc.m.later_in(at, dom);
                let opened = tc.m.open(dom);
                let (class, _) = tc.m.variable(tc.cx.depth, opened);
                let cod = tc.m.later_with(at, &[Val::DEAD], cod);
                return (class == Entry::Var).then_some((dom, cod));
            }
            Node::The(_, it) | Node::Later(it) => it,
            Node::Let(_, it, body) => {
                let it = tc.m.later_in(at, it);
                at = tc.m.push_on(at, it);
                body
            }
            Node::Var(_) | Node::Blank(_) => {
                let mut v = tc.m.eval_in(at, t);
                // (a cell of `Machine::typed`)
                while tc.m.kind_of(v) == Some(Kind::Put) && tc.m.aux(v) == u32::MAX {
                    v = tc.m.part(v, 0);
                }
                if matches!(tc.m.kind_of(v), Some(Kind::Moved | Kind::Put)) {
                    v = tc.m.open(v);
                }
                matches!(tc.m.kind_of(v), Some(Kind::Pi | Kind::Thunk)).then_some(())?;
                at = tc.m.scope_of(v);
                tc.m.text_in(v)
            }
            Node::Sys(rows) if looks_through => {
                let holds = |row: &&[Tm; 2]| tc.m.atomic_in(at, row[0]) == Val::TOP;
                rows.iter().find(holds)?[1]
            }
            Node::Coe([r, s, _, it]) | Node::HCom([r, s, _, it], _) if looks_through => {
                (tc.m.atomic_in(at, r) == tc.m.atomic_in(at, s)).then_some(it)?
            }
            _ => return None,
        };
    }
}
