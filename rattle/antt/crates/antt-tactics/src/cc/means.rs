// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The means, in order, and the proofs that are tried once the sides are joined.
//!
//! Computing is what costs, so the equations as written come first, then all on small shares of steps, then what the goal needs,
//! then all on whole shares. What may change the way of a proof that these find comes after them.

use super::classes::{Classes, Why};
use super::proof::{Manner, Proof};
use super::{By, Cc};
use antt_values::{Node, Set, Tm, Val};

/// The steps for the proofs without one or another equation.
const FOR_OTHER_PROOFS: u64 = 1_000_000;

/// The proofs from one set of equations, in the order in which they are tried.
pub const MANNERS: [Manner; 8] = {
    const fn manner(by_parts: bool, at_once: bool, from_the_end: bool, carries: bool) -> Manner {
        Manner {
            by_parts,
            at_once,
            from_the_end,
            compares: false,
            carries,
        }
    }
    [
        manner(false, true, false, false),
        manner(true, true, false, false),
        manner(false, false, false, false),
        manner(true, false, false, false),
        manner(false, false, true, false),
        manner(true, false, true, false),
        manner(false, false, false, true),
        manner(true, false, false, true),
    ]
};

pub enum Came {
    Proof(Proof),
    Apart,
    /// the first proof, and what else was tried
    IllTyped(Proof, &'static str),
    /// an entry is at fault
    No(Box<crate::No>),
}

impl Cc<'_, '_, '_> {
    pub fn tries_the_means(&mut self) -> Came {
        self.in_order().err().unwrap_or(Came::Apart)
    }

    /// `Err`: what it has come to before the last means.
    fn in_order(&mut self) -> Result<(), Came> {
        self.tries(Self::close)?;
        self.tries(Self::cheaply)?;
        if self.for_search {
            return self.tries(Self::ahead);
        }
        if self.an_entry_waits() {
            self.tries(Self::in_full)?;
            self.tries_late()?;
            if self.seeks_instances_widely() {
                self.tries(Self::in_full)?;
                self.tries_late()?;
            }
            return Ok(());
        }
        let cut = self.shares.ran_out;
        if !cut {
            self.tries_late()?;
            self.by_lambdas()?;
        }
        self.tries(Self::ahead)?;
        if cut {
            self.outside_in()?;
        }
        self.tries(Self::in_full)?;
        self.tries_late()?;
        self.by_lambdas()?;
        self.last_try()
    }

    /// A means, which tells whether it has joined the sides.
    pub fn tries(&mut self, means: fn(&mut Self) -> bool) -> Result<(), Came> {
        match means(self).then(|| self.proof()) {
            None | Some(Came::Apart) => Ok(()),
            Some(Came::IllTyped(first, how)) => Err(match self.plain_proof(&first) {
                Some(it) => Came::Proof(it),
                None if self.s.late.has_run => Came::Apart,
                None => Came::IllTyped(first, how),
            }),
            Some(came) => Err(came),
        }
    }

    /// A means that counts only if its proof checks, and else leaves nothing behind.
    pub fn tries_aside(&mut self, steps: u64, means: fn(&mut Self) -> bool) -> Result<(), Came> {
        let before = (self.s.clone(), self.shares.clone());
        let work = |cc: &mut Self| cc.tries(means);
        if let Some(Err(proof @ Came::Proof(_))) = crate::tc::within(self, |cc| cc.tc, steps, work)
        {
            return Err(proof);
        }
        (self.s, self.shares) = before;
        Ok(())
    }

    fn cheaply(&mut self) -> bool {
        self.shares.anew(true);
        self.computing_fields_and_laws() || self.computes_the_sides()
    }

    fn in_full(&mut self) -> bool {
        let had_fields = (self.s.equations.iter()).any(|it| matches!(it.by, By::Field(_)));
        let met = self.shares.spent_ones();
        self.shares.anew(false);
        self.shares.reads_long_types = true;
        if self.close() || self.ahead_at_length() || self.computing_fields_and_laws() {
            return true;
        }
        // (the steps that fields bring have not come with them, if they came early)
        if had_fields && self.shares.spent_ones() > met && self.shares.once_more() {
            self.shares.anew(false);
            if self.computes_all() {
                return true;
            }
        }
        self.computes_the_sides()
    }

    fn computing_fields_and_laws(&mut self) -> bool {
        let (small, cut) = (self.shares.small, |cc: &Self| {
            cc.shares.small && cc.shares.ran_out
        });
        if self.computes_all() || cut(self) {
            return self.joined();
        }
        if self.takes_the_fields() {
            self.shares.anew(small);
            if self.close() || self.computes_all() || cut(self) {
                return self.joined();
            }
        }
        self.s.laws.on = true;
        let unions = self.s.classes.unions;
        self.close() || unions < self.s.classes.unions && self.computes_all()
    }

    /// The term, with its type written if the kernel would not infer it.
    pub fn inferred(&mut self, term: Tm, ty: Val) -> Tm {
        if self.tc.m.infers(term) {
            return term;
        }
        let ty = self.tc.m.quote(self.cx, ty);
        self.tc.mk(Node::The(ty, term))
    }

    /// The fields of hypotheses and listed terms that are paths, each with its type and the number of the listed term that has it.
    pub fn paths_among_fields(&mut self) -> &[(Tm, Val, Option<usize>)] {
        if self.fields.is_none() {
            let (listed, cx) = (self.listed.len(), self.cx);
            // (the walk has bounds, and what was bound last is nearest to the goal)
            let mut roots = self.listed.clone();
            roots.extend(self.hypotheses().into_iter().rev());
            let values = Vec::from_iter(
                roots
                    .iter()
                    .map(|it| (self.tc.m.eval_in(cx.env, it.0), it.1)),
            );
            let found = crate::fields::of(self.tc, cx.depth, &values);
            let mut paths = Vec::new();
            for it in &found.fields {
                if self.stated(it.ty).is_some() && !self.tc.is_open(cx, it.value) {
                    let root = self.inferred(roots[it.root].0, roots[it.root].1);
                    let term = found.projected(self.tc, it, root);
                    paths.push((term, it.ty, (it.root < listed).then_some(it.root)));
                }
            }
            (self.fields, self.missed) = (Some(paths), found.missed);
        }
        self.fields.as_deref().expect("walked")
    }

    /// Whether they gave an equation.
    pub fn takes_the_fields(&mut self) -> bool {
        if std::mem::replace(&mut self.s.has_fields, true) {
            return false;
        }
        let before = self.s.equations.len();
        for (term, ty, of) in self.paths_among_fields().to_vec() {
            if let Some(ends) = self.stated(ty) {
                self.takes(term, ends, By::Field(of));
            }
        }
        before < self.s.equations.len()
    }

    /// The classes anew, from the equations but the one that is left out, and from what was computed. Whether the sides are joined.
    pub fn closes_anew(&mut self) -> bool {
        let s = &mut self.s;
        s.classes = Classes::of(&s.graph);
        for (it, e) in s.equations.iter().zip(0..) {
            if it.is_given(s.left_out, s.plain) {
                s.classes.join(it.sides[0], it.sides[1], Why::By(e));
            }
        }
        (s.computed.iter()).for_each(|&[a, b]| s.classes.join(a, b, Why::Computes));
        s.forms.joined_by_eta = 0;
        self.close()
    }

    /// The first of the proofs in these manners that is new and checks; else the first.
    pub fn some_proof(&mut self, manners: &[Manner], tried: &mut Set<Tm>) -> Result<Proof, Proof> {
        let (ty, mut first) = (self.written(self.goal.ty, Val::NONE), None);
        for &manner in manners {
            let it = self.read_off(self.goal.sides, ty, manner);
            if tried.insert(it.body) {
                let path = self.tc.path(it.body);
                if (self.tc.check(self.cx, path, self.goal.path)).is_ok() {
                    return Ok(it);
                }
            }
            first.get_or_insert(it);
        }
        Err(first.expect("a manner"))
    }

    /// What `work` finds in the steps up to this count; if it finds nothing, it leaves nothing behind. `None`: it was broken off.
    pub fn aside<T>(
        &mut self,
        upto: u64,
        work: impl FnOnce(&mut Self) -> Option<T>,
    ) -> Option<Option<T>> {
        let (left, before) = (upto.saturating_sub(self.tc.steps()), self.s.clone());
        let done = crate::tc::within(self, |cc| cc.tc, left, work);
        if !matches!(done, Some(Some(_))) {
            self.s = before;
        }
        done
    }

    /// Whether a proof that the two are equal checks.
    pub fn are_shown_equal(&mut self, from: [super::Id; 2]) -> bool {
        let ty = self.ty(from[0]);
        let ty = self.written(ty, Val::NONE);
        let [family, a, b] = [ty, self.s.graph[from[0]].term, self.s.graph[from[1]].term];
        let family = self.tc.m.shift(family, 1);
        let stated = self.tc.path_type(family, a, b);
        let stated = self.tc.m.eval_in(self.cx.env, stated);
        [false, true].into_iter().any(|by_parts| {
            let manner = Manner {
                by_parts,
                at_once: false,
                ..Manner::FIRST
            };
            let body = self.read_off(from, ty, manner).body;
            let path = self.tc.path(body);
            self.tc.check(self.cx, path, stated).is_ok()
        })
    }

    /// The sides are joined.
    fn proof(&mut self) -> Came {
        if self.an_entry_waits() {
            return self.proof_with_instances();
        }
        let (mut tried, upto) = (Set::default(), self.tc.steps() + FOR_OTHER_PROOFS);
        let first = loop {
            let first = match self.some_proof(&MANNERS[..1], &mut tried) {
                Ok(it) => return Came::Proof(it),
                Err(first) => first,
            };
            match self.aside(upto, |cc| cc.some_proof(&MANNERS[1..], &mut tried).ok()) {
                Some(Some(it)) => return Came::Proof(it),
                Some(None) => {}
                None => return Came::IllTyped(first, "NotSinceTheStepsWereSpent"),
            }
            match self.gives_up_a_law(&first) {
                None => break first,
                Some(false) => return Came::Apart,
                Some(true) => {}
            }
        };
        let equation = |e: u32| &self.s.equations[e as usize];
        let given = |e: &u32| !matches!(equation(*e).by, By::Law { .. });
        let taken = first.takes().into_iter().filter(given);
        let taken = Vec::from_iter(taken.map(|e| equation(e).term));
        for &it in taken.iter().rev() {
            let without = |cc: &mut Self| {
                cc.s.left_out = Some(it);
                cc.closes_anew()
                    .then(|| cc.some_proof(&MANNERS, &mut tried).ok())?
            };
            match self.aside(upto, without) {
                Some(Some(it)) => return Came::Proof(it),
                Some(None) => {}
                None => return Came::IllTyped(first, "WithoutSome"),
            }
        }
        let comparing = MANNERS.map(|it| Manner {
            compares: true,
            ..it
        });
        if let Some(Some(it)) = self.aside(upto, |cc| cc.some_proof(&comparing, &mut tried).ok()) {
            return Came::Proof(it);
        }
        let how = if taken.is_empty() {
            "NothingToLeaveOut"
        } else {
            "WithoutEach"
        };
        Came::IllTyped(first, how)
    }

    /// A proof by the list, the hypotheses and computing alone, in the place of one through a field or a law that was refused.
    fn plain_proof(&mut self, refused: &Proof) -> Option<Proof> {
        let by = |e: &u32| {
            matches!(
                self.s.equations[*e as usize].by,
                By::Field(_) | By::Law { .. }
            )
        };
        (!self.for_search && refused.takes().iter().any(by)).then_some(())?;
        let (before, small) = (self.s.clone(), self.shares.small);
        (self.s.plain, self.s.laws.on) = (true, false);
        self.shares.anew(false);
        self.shares.reads_long_types = true;
        if (self.closes_anew() || self.computes_all())
            && let Came::Proof(it) = self.proof()
        {
            return Some(it);
        }
        (self.s, self.shares.small) = (before, small);
        None
    }
}
