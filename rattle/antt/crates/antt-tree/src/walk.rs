// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms inside a term. Cofibrations, patterns and the bodies of `where` blocks are not entered.

use crate::syntax::{ArgKind, LamBinder, Step, Tm, TmId, Tree};

impl Tree {
    /// Each, in the order of the text; but the head of an operator or a section comes first, a call's own set last, and the name of a set
    /// not at all.
    pub fn kids(&self, t: TmId, mut each: impl FnMut(TmId)) {
        match self[t] {
            Tm::App(head, args) => {
                each(head);
                self[args].iter().for_each(|arg| match arg.kind {
                    ArgKind::Explicit(e) | ArgKind::Named(_, e) => each(e),
                    ArgKind::Levels(_) => {}
                });
            }
            Tm::Section(head, places) => {
                each(head);
                self[places].iter().flatten().for_each(|&e| each(e));
            }
            Tm::Lam(binders, body) => {
                self[binders].iter().for_each(|binder| match *binder {
                    LamBinder::Typed(_, ty) | LamBinder::Pattern(_, Some(ty)) => each(ty),
                    _ => {}
                });
                each(body);
            }
            Tm::Pi(binders, end) => {
                self[binders].iter().for_each(|b| each(b.ty));
                each(end);
            }
            Tm::Times(binders) => self[binders].iter().for_each(|b| each(b.ty)),
            Tm::RecTy(fields) => self[fields].iter().for_each(|f| each(f.ty)),
            Tm::Ext(_, ty, faces) | Tm::Sub(ty, faces) => {
                each(ty);
                self[faces].iter().for_each(|f| each(f.body));
            }
            Tm::Sys(faces) => self[faces].iter().for_each(|f| each(f.body)),
            Tm::Let { ty, val, body, .. } => ty.into_iter().chain([val, body]).for_each(each),
            Tm::Hole { contents, .. } => contents.into_iter().for_each(each),
            Tm::Proj(e, _)
            | Tm::ProjN(e, ..)
            | Tm::Unfold(_, e)
            | Tm::InS(e)
            | Tm::OutS(e)
            | Tm::Back(e) => each(e),
            Tm::Tuple(all) | Tm::Brought(_, all) => self[all].iter().for_each(|&e| each(e)),
            Tm::RecordLit(fields) => self[fields].iter().for_each(|f| each(f.1)),
            Tm::RecordUpdate(r, fields) => {
                each(r);
                self[fields].iter().for_each(|f| each(f.1));
            }
            Tm::Coe {
                r, s, line, body, ..
            } => [r, s, line, body].into_iter().for_each(each),
            Tm::Hcom { r, s, cap, tubes } => {
                [r, s, cap].into_iter().for_each(&mut each);
                self[tubes].iter().for_each(|t| each(t.body));
            }
            Tm::Com {
                r,
                s,
                line,
                cap,
                tubes,
                ..
            } => {
                [r, s, line, cap].into_iter().for_each(&mut each);
                self[tubes].iter().for_each(|t| each(t.body));
            }
            Tm::V(all) => all.into_iter().for_each(each),
            Tm::Vin(all) | Tm::Vproj(all) => all.into_iter().for_each(each),
            Tm::Call(call) => {
                let call = self[call];
                self[call.args]
                    .iter()
                    .copied()
                    .chain(call.own)
                    .for_each(each);
            }
            Tm::Elim {
                subject,
                motives,
                cases,
            } => {
                subject.into_iter().for_each(&mut each);
                self[motives].iter().for_each(|&e| each(e));
                self[cases].iter().for_each(|c| each(c.body));
            }
            Tm::Global(_, passes) | Tm::Derived { passes, .. } => {
                if let [Step::Let(x, _), ..] = self[passes.steps] {
                    each(x);
                }
            }
            Tm::Var(_)
            | Tm::FromOutside(_)
            | Tm::Con(_)
            | Tm::Sibling(_)
            | Tm::OwnCon(..)
            | Tm::Where(_)
            | Tm::Blank
            | Tm::Refused(_)
            | Tm::Type(_)
            | Tm::I
            | Tm::F
            | Tm::Prf(_)
            | Tm::End(_)
            | Tm::Numeral(_)
            | Tm::Text(_)
            | Tm::Cof(_) => {}
        }
    }

    /// All terms of the tree, each after those inside it.
    pub fn parts_first(&self, mut visit: impl FnMut(TmId)) {
        let mut seen = vec![false; self.tms()];
        for t in (0..self.tms()).map(TmId::new) {
            self.parts_first_in(t, &mut seen, &mut visit);
        }
    }

    /// `t` and all inside it, each after those inside it, but for those that are `seen`.
    pub fn parts_first_in(&self, t: TmId, seen: &mut [bool], mut visit: impl FnMut(TmId)) {
        let mut work = vec![(t, false)];
        while let Some((t, opened)) = work.pop() {
            if opened {
                visit(t);
            } else if !std::mem::replace(&mut seen[t.ix()], true) {
                work.push((t, true));
                let from = work.len();
                self.kids(t, |k| work.push((k, false)));
                work[from..].reverse();
            }
        }
    }

    /// `t` and all inside it, each before what is inside it; `false` passes that over.
    pub fn walk(&self, t: TmId, mut visit: impl FnMut(TmId) -> bool) {
        let mut work = vec![t];
        while let Some(t) = work.pop() {
            if visit(t) {
                let from = work.len();
                self.kids(t, |k| work.push(k));
                work[from..].reverse();
            }
        }
    }
}
