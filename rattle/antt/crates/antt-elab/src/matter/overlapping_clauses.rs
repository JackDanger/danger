// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `OverlappingClauses`: an earlier clause takes all that a later one matches, as found by the compiler of matches (the matches specification, 18.3).

use super::matches::{Clause, Form, Of};
use super::{NamedItem, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in OverlappingClauses {
    /// A clause takes all that later clauses match (the matches specification, 4.4).
    MatchOverlap = "match-overlap" {
        of: Box<Of>,
        /// the clause that takes the case, and those later ones
        clauses: Vec<Clause>,
        /// a name in the first of them that may have been meant for a constructor
        meant: Option<Box<Meant>>,
    },
}
}

shaped! {
/// A pattern's variable that is spelled like a constructor of its type, or nearly.
pub struct Meant {
    /// the variable
    pub variable: NamedItem,
    /// the constructor, as the file can write it
    pub constructor: NamedItem,
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::MatchOverlap { of, clauses, meant } => {
                let an_elim = matches!(of.written_as, Form::LocalElim);
                to.words(if an_elim { "cases " } else { "clauses " })
                    .list(clauses, ", ", |to, c| {
                        to.number(u64::from(c.number));
                    })
                    .words(" all match `")
                    .clause(&of.label)
                    .words("`: the first takes it, so the others can never apply")
                    .advice();
                match meant {
                    None => to.words("take out all but one, or put the narrower patterns first"),
                    Some(meant) => (to.words("`").name(&meant.variable))
                        .words("` names no constructor here, so it is a variable and matches every value; for the constructor write `")
                        .name(&meant.constructor)
                        .words("`"),
                };
            }
        }
    }
}

impl Finding {
    /// Of which match it is a refusal ([`super::Matter::of_a_match`]).
    pub(super) fn of_a_match(&self) -> Option<&Of> {
        match self {
            Finding::MatchOverlap { of, .. } => Some(of),
        }
    }
}
