// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What an induction hypothesis gives, as a call (the matches specification, 20.7a). No text can name a hypothesis of a function by clauses, and each is the value of a call.

use crate::elab::shows::kcx::*;
use antt_terms::syntax::{Ix, Terms, Tm as K, TmId};

/// The hypotheses that stand at a leaf, or where a match is refused, with the call that each is.
pub(crate) struct Hypotheses {
    /// the function's level, and the pairs over so many variables
    told: (Lvl, u32, Vec<AsACall>),
    /// the levels of those that no pattern names
    pub(crate) levels: Vec<u32>,
}

/// A term that holds a hypothesis and the call that it is the value of: two terms over the place's variables and so many more.
pub(crate) type AsACall = ([TmId; 2], u32);

impl Hypotheses {
    pub(crate) fn as_told(levels: Vec<u32>, told: (Lvl, u32, Vec<AsACall>)) -> Hypotheses {
        Hypotheses { told, levels }
    }

    /// The level at which the function in hand has its variable. Where none was bound for it, another binder stands there.
    pub(crate) fn function(&self) -> Lvl {
        self.told.0
    }

    /// Each hypothesis at any arguments, the longest application first, at a place of `depth` variables.
    pub(crate) fn as_calls(&self, ts: &Terms, depth: u32) -> Vec<AsACall> {
        let (_, over, pairs) = &self.told;
        let here = |&(both, more): &AsACall| {
            (
                both.map(|t| crate::elab::termmap::shifted(ts, t, more, depth - over)),
                more,
            )
        };
        pairs.iter().map(here).collect()
    }
}

/// `t` moved out of its `innermost` variables, if it names none of them.
pub(crate) fn outside(ts: &Terms, t: TmId, innermost: u32) -> Option<TmId> {
    let moved = ts.rebuild_free_vars(t, &mut |ts, _, i, bound| {
        let i = i.checked_sub(innermost).ok_or(())?;
        Ok::<_, ()>(ts.add(K::Var(Ix(i + bound))))
    });
    moved.ok()
}
