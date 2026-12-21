// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The unsolved blanks and levels of a value, and a value with a pattern's unknowns put in.

use crate::Tc;
use crate::matcher::Key;
use crate::motive::Pattern;
use antt_values::{Cx, Level, Opening, Tm, Val};

impl Tc<'_, '_> {
    /// Whether [`Tc::first_open`] finds one.
    pub fn is_open(&mut self, cx: Cx, v: Val) -> bool {
        self.first_open(cx, v).is_some()
    }

    /// An unsolved blank, or as `Err` an unsolved level, that `v` still names once it is written by [`Tc::without_lets`].
    /// A value that holds none is not written.
    pub fn first_open(&mut self, cx: Cx, v: Val) -> Option<Opening> {
        _ = self.m.first_open(v)?;
        let t = self.without_lets(cx, v);
        self.m.first_in_term(t)
    }

    /// `v` as a term of `cx` with the `let`s of `cx` written out; where that has no reading, the plain quotation.
    pub fn without_lets(&mut self, cx: Cx, v: Val) -> Tm {
        let by = super::without_lets(self, cx);
        let read = self.m.read_at(&by, v, Val::NONE, cx.depth);
        read.unwrap_or_else(|_| self.m.quote(cx, v))
    }

    /// `v` with what has been noted so far for the unknowns of `over` put in their places by `Tc::written_in`, which solves no blank.
    /// If nothing can be put in, or that fails, `v` stays.
    pub fn noted_in(
        &mut self,
        cx: Cx,
        v: Val,
        over: &Pattern,
        terms: &[(Key, Val)],
        levels: &[(u32, Level)],
    ) -> Val {
        if !v.meta() || terms.is_empty() && levels.is_empty() {
            return v;
        }
        (self.written_in(cx, v, &over.terms, terms, levels)).unwrap_or(v)
    }

    /// Whether an unknown's type `ty` is still a type after `noted_in`. It is checked only if the pattern has level unknowns, which alone can break it.
    pub fn is_a_sort(&mut self, cx: Cx, ty: Val, pattern: &Pattern) -> bool {
        pattern.levels.is_empty() || {
            let t = self.m.quote(cx, ty);
            self.sort(cx, t).is_ok()
        }
    }
}
