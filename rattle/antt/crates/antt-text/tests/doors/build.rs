// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A builder of terms over a session.

pub(crate) use crate::common::{self, Words};
pub use crate::judged::{Decides, judged};
pub use antt_terms::globals::Globals;
pub use antt_terms::level::Level;
pub use antt_terms::syntax::{DefId, Ix, Name, Terms, Tm, TmId};
use antt_terms::{globals::ItemRef, trace::ReadKind, trace::Trace};

pub trait Reads {
    fn contains(&self, item: ItemRef, kind: ReadKind) -> bool;
}

impl Reads for Trace {
    fn contains(&self, item: ItemRef, kind: ReadKind) -> bool {
        (self.reads.iter()).any(|it| it.item() == item && it.kind == kind)
    }
}

pub struct B {
    pub g: Globals,
}

pub const LIMITS: antt_terms::store::Limits =
    antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED);

pub fn globals() -> Globals {
    judged(Globals::with_limits(LIMITS))
}

impl B {
    pub fn new() -> B {
        B { g: globals() }
    }
    /// How many definitions, data declarations and records the session holds.
    pub fn held(&self) -> [usize; 3] {
        let g = &self.g;
        [
            g.defs().iter().flatten().count(),
            g.datas().iter().flatten().count(),
            g.records().iter().flatten().count(),
        ]
    }
    /// How many ids of each kind are spent: issued to a candidate that was refused, abandoned or
    /// withdrawn. Each keeps an empty row, and is not issued again.
    pub fn spent(&self) -> [usize; 3] {
        let (g, held) = (&self.g, self.held());
        [
            g.defs().len() - held[0],
            g.datas().len() - held[1],
            g.records().len() - held[2],
        ]
    }
    pub fn t(&self) -> &Terms {
        self.g.terms()
    }
    pub fn v(&self, i: u32) -> TmId {
        self.t().add(Tm::Var(Ix(i)))
    }
    pub fn ty(&self, n: u32) -> TmId {
        let l = self.t().level(Level::constant(n));
        self.t().add(Tm::Type(l))
    }
    pub fn ty_l(&self, l: Level) -> TmId {
        let l = self.t().level(l);
        self.t().add(Tm::Type(l))
    }
    pub fn name(&self, s: &str) -> Name {
        self.t().name(s)
    }
    pub fn pi(&self, x: &str, a: TmId, b: TmId) -> TmId {
        let x = self.name(x);
        self.t().add(Tm::Pi(x, a, b))
    }
    pub fn lam(&self, x: &str, b: TmId) -> TmId {
        let x = self.name(x);
        self.t().add(Tm::Lam(x, b))
    }
    pub fn lams(&self, xs: &[&str], mut b: TmId) -> TmId {
        for x in xs.iter().rev() {
            b = self.lam(x, b);
        }
        b
    }
    pub fn app(&self, f: TmId, x: TmId) -> TmId {
        self.t().add(Tm::App(f, x))
    }
    pub fn apps(&self, f: TmId, xs: &[TmId]) -> TmId {
        xs.iter().fold(f, |f, &x| self.app(f, x))
    }
    pub fn def(&self, d: DefId, levels: &[Level]) -> TmId {
        let ls: Vec<_> = levels.iter().map(|l| self.t().level(l.clone())).collect();
        let args = self.t().level_args(&ls);
        self.t().add(Tm::Def(d, args))
    }
    pub fn rec_ty(&self, fs: &[(&str, TmId)]) -> TmId {
        let fs: Vec<_> = fs.iter().map(|&(f, t)| (self.name(f), t)).collect();
        let fs = self.t().fields(&fs);
        self.t().add(Tm::RecTy(fs))
    }
}
