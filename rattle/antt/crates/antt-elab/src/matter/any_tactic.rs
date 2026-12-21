// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What antt itself finds of a call of ANY tactic, its own or a plug-in's, while the tactic runs. This file is the home of no kind: these go by the arm [`super::Matter::ByATactic`], as what a
//! tactic's own code finds does, and are declared by the form of `shaped!` that a plug-in's author uses.

use super::{NamedItem, NotYet, Worded, Wording, WordsOfATactic};

shaped! {
/// What antt itself finds of a call of any tactic, its own or a plug-in's, while the tactic runs.
pub enum Finding of a tactic {
    /// The call's own work met its ceiling in steps, and the call broke off. The task is gone, and the goal with it.
    BrokeOffAtItsCeiling = "tactic-broke-off-at-its-ceiling" in TacticRefused, BoundMet {
        called: NamedItem,
        /// how many steps the work of one call may take
        ceiling: u64,
        /// what it was deciding when it stopped
        deciding: Option<Box<NotYet>>,
        /// what is told about that question
        about: Option<Box<NotYet>>,
    },
    /// The call's own work nested deeper than a call's may, and the call broke off. The task is gone, and the goal with it.
    NestedTooDeep = "tactic-nested-too-deep" in TacticRefused, BoundMet {
        called: NamedItem,
        /// a function in which it nests, if one is known
        recurs: Option<Box<Recurs>>,
        /// the call could begin with `only`
        takes_only: bool,
        /// what it was deciding when it stopped
        deciding: Option<Box<NotYet>>,
    },
    /// The tactic refused in words alone (`No::in_words`).
    SaidInWordsAlone = "tactic-said-in-words-alone" in TacticRefused, NotSaid {
        called: NamedItem,
        said: WordsOfATactic,
    },
}
}

shaped! {
/// A function that was being computed.
pub struct Recurs {
    pub function: NamedItem,
    /// it is no `abbrev`: an `unfolding` line or an `unfold … in` has opened it
    pub opened: bool,
    pub of_another_library: bool,
}
}

impl Worded for Recurs {
    /// The advice, behind other advice.
    fn word(&self, to: &mut Wording) {
        let (before, after) = match self.opened {
            true => ("; or do not unfold `", "` here"),
            false if self.of_another_library => return,
            false => (
                "; or take `abbrev` off `",
                "` (write `unfoldable` if other modules must open it)",
            ),
        };
        (to.words(before).name(&self.function).words(after))
            .words(", and prove what you need of it as lemmas");
    }
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::BrokeOffAtItsCeiling {
                called,
                ceiling,
                deciding,
                about,
            } => {
                to.words("`")
                    .name(called)
                    .words("` broke off: the call's work took more than ")
                    .number(*ceiling)
                    .words(" steps, not counting the elaboration of the terms that you wrote inside the call.");
                if let Some(deciding) = deciding {
                    to.words(" It stopped while ").not_yet(deciding).words(".");
                }
                to.words(match *ceiling {
                    crate::elab::TACTIC_STEPS => " No `--step-limit` changes this count, but `steps n` at the end of the call may",
                    antt_tactics::MOST_STEPS.. => " No call may take more",
                    _ => " The call's own `steps` sets this count, and a larger number may prove the goal",
                });
                if let Some(about) = about {
                    to.words(" — about that question: ").not_yet(about);
                }
                to.advice().words(
                    "give the call less to do: list the lemma that is meant, state the step in between, or write the term",
                );
            }
            Finding::NestedTooDeep {
                called,
                recurs,
                takes_only,
                deciding,
            } => {
                to.words("`")
                    .name(called)
                    .words("` broke off: what it computed nests too deep");
                if let Some(it) = recurs {
                    to.words(", in `").name(&it.function).words("`");
                }
                to.words(".");
                if let Some(deciding) = deciding {
                    to.words(" It stopped while ").not_yet(deciding).words(".");
                }
                to.words(" No option changes that");
                to.advice().words("a tactic computes the terms that it sees, in hypotheses and their fields too: ");
                if *takes_only {
                    to.words("list what the call needs after `only`, or ");
                }
                to.words("prove the goal as a lemma with a variable in place of the large term");
                if let Some(it) = recurs {
                    to.clause(&**it);
                }
            }
            Finding::SaidInWordsAlone { called, said } => {
                to.words("`")
                    .name(called)
                    .words("`: ")
                    .words_of_a_tactic(said);
            }
        }
    }
}
