// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The audit of the calls that are shown. Nothing at print time checks that a stuck eliminator is the call that it is
//! shown as. In a build for tests each application that is read as a call is held against it: both are read back with everything unfolded, and must be one term.

use super::read::{Q, Reader, Unfolding};
use crate::elab::shown_calls::{Read, may_be_a_call, one_term_but_for_names};
use crate::session::SHOWN_CALLS_AUDITED;
use antt_terms::syntax::{DefId, Terms, Tm, TmId};
use antt_values::{Scope, Val};
use std::sync::atomic::Ordering::Relaxed;

/// Whether the cofibration is made of equations between dimensions, `∧`, `∨`, `⊤` and `⊥` alone.
fn is_of_dimensions_alone(ts: &Terms, face: TmId) -> bool {
    let mut todo = vec![face];
    while let Some(part) = todo.pop() {
        match ts.get(part) {
            Tm::CofEq(..) | Tm::CofTop | Tm::CofBot => {}
            Tm::CofAnd(a, b) | Tm::CofOr(a, b) => todo.extend([a, b]),
            _ => return false,
        }
    }
    true
}

type CallOf<'a> = &'a dyn Fn(TmId) -> Option<Read>;

impl Reader<'_, '_> {
    /// None: it cannot be held. An argument `λ ȳ. g` is made a term only where `ȳ` are the innermost of the binders that `g` stands beneath, in order.
    fn is_that_call(&mut self, (env, depth): (Scope, u32), t: TmId, read: &Read) -> Option<bool> {
        let (ts, anonymous) = (self.ts, self.ts.name("_"));
        let levels = Vec::from_iter(read.levels.iter().map(|l| ts.level(l.clone())));
        let mut applied = self.eval(env, ts.add(Tm::Def(read.shown, ts.level_args(&levels))));
        let variable = |r: &mut Self, level: u32| r.m.var(level as usize, Val::NONE);
        for arg in &read.args {
            let value = match arg {
                // (the eliminator never uses it: a variable, since a tuple pattern projects from it on the way)
                None => variable(self, depth),
                Some(arg) => {
                    let bound = arg.bound.len() as u32;
                    let mut levels = arg.bound.iter().zip(0..);
                    levels
                        .all(|(it, j)| it.0 + bound == arg.beneath + j)
                        .then_some(())?;
                    let more = Vec::from_iter(
                        (bound..arg.beneath).map(|k| variable(self, depth + k - bound)),
                    );
                    let deeper = self.m.push_all(env, more);
                    let lambda =
                        |b, it: &(_, Option<_>)| ts.add(Tm::Lam(it.1.unwrap_or(anonymous), b));
                    self.eval(deeper, arg.bound.iter().rfold(arg.body, lambda))
                }
            };
            applied = self.m.app(applied, value);
        }
        // (a call that is short of its last arguments is a λ where the eliminator is stuck)
        let (mut both, end) = ([self.eval(env, t), applied], depth + 1 + read.short as u32);
        for level in depth + 1..end {
            let x = variable(self, level);
            both = both.map(|f| self.m.app(f, x));
        }
        let [raw, applied] = both.map(|v| self.quote_in(Q::new(end), v, Unfolding::Everything));
        // (a λ's variable has no type here, so a path does not compute at an end)
        let mut at_an_end = false;
        ts.for_each_reachable(&[raw, applied], |_, form| {
            at_an_end |= matches!(form, Tm::ExtApp(parts)
                if (1..parts.len()).any(|k| matches!(ts.get(ts.arg(parts, k)), Tm::I0 | Tm::I1)));
        });
        one_term_but_for_names(ts, self.g.limits().stack, raw, applied)
            .filter(|one| *one || !at_an_end)
    }

    /// It goes through no record type, `let` or face that holds a cofibration variable.
    ///
    /// # Panics
    /// If a call does not compute to its eliminator.
    pub(crate) fn audit_shown_calls(
        &mut self,
        cx @ (env, depth): (Scope, u32),
        (call, name): (CallOf<'_>, &dyn Fn(DefId) -> String),
        t: TmId,
    ) {
        self.m.deeper();
        let ts = self.ts;
        let form = ts.get(t);
        if let Tm::App(..) | Tm::Proj(..) = form
            && may_be_a_call(ts, t)
            && let Some(read) = call(t)
        {
            let one = self.is_that_call(cx, t, &read);
            assert!(
                one != Some(false),
                "a stuck eliminator would be shown as a call of `{}` that does not compute to it",
                name(read.shown)
            );
            SHOWN_CALLS_AUDITED[usize::from(one.is_none())].fetch_add(1, Relaxed);
        }
        let bound = match form {
            Tm::Pi(_, a, _) => ts.get(a),
            Tm::CLam(..) => Tm::CofType,
            Tm::Lam(..) | Tm::LamP(..) => Tm::Prf,
            Tm::RecTy(_) | Tm::Let(..) => return,
            _ => Tm::IType,
        };
        let parts = ts.children_under(t);
        let face_of = |k: usize| match form {
            Tm::Sys(_) if k % 2 == 1 => Some(parts[k - 1].0),
            Tm::HCom(_) | Tm::Cap(_) if k >= 4 && k % 2 == 1 => Some(parts[k - 1].0),
            Tm::Box(_) if k >= 4 && !(k - 4).is_multiple_of(3) => Some(parts[k - (k - 4) % 3].0),
            Tm::LamP(face, _) if k == 1 => Some(face),
            Tm::Pi(..) if let (1, Tm::PrfType(face)) = (k, bound) => Some(face),
            _ => None,
        };
        for (k, &(part, under)) in parts.iter().enumerate() {
            if face_of(k).is_some_and(|face| !is_of_dimensions_alone(ts, face)) {
                continue;
            }
            let x = match bound {
                _ if under == 0 => None,
                Tm::IType => Some(Val::dim(depth)),
                Tm::CofType => Some(Val::cof_var(depth)),
                _ => Some(self.m.var(depth as usize, Val::NONE)),
            };
            let env = self.m.push_all(env, x);
            self.audit_shown_calls((env, depth + under), (call, name), part);
        }
    }
}
