// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The mark `pattern` on a definition (s4 §4.10).

use crate::decl::Stated;
use crate::{El, Res};
use antt_tree::finding::parts::NoPattern;
use antt_tree::finding::{Scope, Thing};
use antt_tree::syntax::DeclId;

impl El<'_, '_> {
    fn no_pattern(&self, d: DeclId, why: NoPattern) -> antt_tree::Finding {
        Scope::DefinitionIsNoPattern {
            definition: Thing::Decl(d),
            why,
        }
        .at(self.tree[d].name.at)
    }

    pub fn may_be_a_pattern(&self, d: DeclId, in_a_block: bool) -> Res {
        let it = self.tree[d].sealing;
        match it.pattern && (it.opaque || in_a_block) {
            true => Err(self.no_pattern(d, NoPattern::NoAbbrevByItself)),
            false => Ok(()),
        }
    }

    /// The call of `f` comes to constructors and tuples over its arguments, and matching forces each argument that stands again.
    pub fn is_a_pattern(&mut self, it: &Stated, shared: usize, f: u32) -> Res {
        let d = self.m.def_id(f);
        let written = (it.places.implicit.iter().enumerate())
            .map(|(k, place)| place.is_none() && k >= shared);
        let (top, line) = (self.empty_cx(), self.decls.line.clone());
        let top = self.unfolding(top, &line);
        let written = Vec::from_iter(written);
        let spelled =
            (self.spelling(top, d, &written)).map_err(|why| self.no_pattern(it.d, why))?;
        let it = (Thing::Decl(it.d), self.tree[it.d].name.at);
        self.repeats_are_forced(top, it, (d, spelled), (written, shared))
    }
}
