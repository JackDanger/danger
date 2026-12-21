// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a refusal at a limit tells of the task that met it: where it stood, and where its steps had gone. The finding is `kernel_rejected`'s.

use super::{NotYet, Wording};
use crate::elab::error::{Limit, LimitMet};
use crate::message::Place;

const TOIL_OF_A_LONG_CONTEXT: &str = " — in an elaboration, this count also includes the entries of a long context: all of them, `let`s included, are gone over for each thing that antt leaves to be filled in beneath them (a `_`, an omitted implicit argument, a hole), for each `where` function, and in some rarer places";

const WORK_ON_THE_CLAUSES: &str = ": that is work on this declaration's clauses: a match that is genuinely large, or a computation in an index of a type it matches on";

const AFTER_THE_KERNEL_STOPPED: &str =
    "in the kernel's check of it (a second elaboration, cut short, found no fault";

shaped! {
/// Where a declaration's elaboration stood when a limit stopped it, and where its steps had gone.
pub struct WhereATaskStopped {
    /// the steps that the task had taken; fewer than the finding's `met` names, if the kernel's check met the step limit and this task is a second elaboration, cut short
    pub steps: u64,
    /// the text that was being elaborated; none: no place was kept
    pub at: Option<Stretch>,
    /// what the task was deciding
    pub deciding: Option<Question>,
    /// the steps of the task that stopped, by what they were spent on: all six kinds, in the order signature, terms, unification, clauses, confirmation, zonking; empty: the task kept none, or they
    /// do not add up to its steps. (The report's `steps.phases` adds up all the declaration's tasks, so it can hold more.)
    pub phases: Vec<SpentOn>,
    /// the comparison that it stopped in: its two types, and two calls that it had gone on to compute; before it, what the kernel's check had unfolded that holds a recursion
    pub compared: Option<NotYet>,
}
}

shaped! {
/// A stretch of the text, as antt writes one: `3:1–3:20`.
pub struct Stretch {
    /// where it begins; the place has the whole range
    pub from: Place,
    /// where it ends, one past its last character; none: a host's ticket, which is one place
    pub to: Option<Place>,
}
}

impl Stretch {
    pub(super) fn word(&self, to: &mut Wording) {
        to.place(self.from);
        if let Some(end) = self.to {
            to.words("–").place(end);
        }
    }
}

/// "a", "a and b", "a, b and c".
pub(super) fn listed<T>(to: &mut Wording, items: &[T], one: impl Fn(&mut Wording, &T)) {
    for (k, item) in items.iter().enumerate() {
        match k {
            0 => {}
            _ if k + 1 == items.len() => drop(to.words(" and ")),
            _ => drop(to.words(", ")),
        }
        one(to, item);
    }
}

shaped! {
/// What a task was deciding when it stopped.
pub struct Question {
    /// the question, as it stands after "it stopped while"
    pub doing: NotYet,
    /// what is told about that question
    pub about: NotYet,
}
}

shaped! {
/// So many of a task's steps went into one kind of work.
pub struct SpentOn {
    /// the kind of work
    pub phase: Phase,
    /// the steps that went into it
    pub steps: u64,
}
}

shaped! {
/// What an elaboration's steps are spent on (`elab::Phase`).
pub enum Phase {
    /// the signature
    Signature,
    /// terms, and whatever no other kind claims
    Terms,
    /// every run of the unifier, with the solving that it sets off
    Unification,
    /// the clause compiler
    Clauses,
    /// the check that the written clauses hold of what they were compiled to
    Confirmation,
    /// putting solutions in the places of solved metavariables
    Zonking,
}
}

impl WhereATaskStopped {
    /// The whole sentence of a declaration whose elaboration met `met`, or whose check by the kernel did.
    pub(super) fn word(&self, to: &mut Wording, met: LimitMet) {
        // (what the task was deciding is named beside the place and explained at the end; with no place kept, both at the end)
        // (`met` has this task's own count, unless the task was given a part of the limit: then it has the whole limit, which the kernel's check met)
        let after_the_kernel = self.steps < met.figures().steps;
        let more = self.at.is_some();
        to.words(match (after_the_kernel, more) {
            (false, false) => "in its elaboration",
            (false, true) => "in its elaboration (",
            (true, _) => AFTER_THE_KERNEL_STOPPED,
        });
        if after_the_kernel && more {
            to.words(": ");
        }
        if let Some(at) = &self.at {
            at.word(to.words("it was elaborating the text at "));
            if let Some(question) = &self.deciding {
                to.words("; it stopped while ").not_yet(&question.doing);
            }
        }
        if after_the_kernel || more {
            to.words(")");
        }
        if (met.limit(), met.figures().limit)
            == (Limit::Ids, antt_values::level::MOST_PARAMETERS.into())
        {
            to.words(
                ": this declaration has 32,768 level parameters or more, and antt takes fewer",
            );
            return;
        }
        to.words(": ").limit_met(met);
        // (of what the elaborator meters as toil, one thing is not on the list of the limit's own sentence: a context's entries)
        if met.limit() == Limit::Toil {
            to.words(TOIL_OF_A_LONG_CONTEXT);
        }
        self.where_the_steps_went(to, after_the_kernel);
        if let Some(question) = &self.deciding {
            match more {
                true => to.words(" — about that question: "),
                false => to
                    .words(" — it stopped while ")
                    .not_yet(&question.doing)
                    .words("; about that question: "),
            };
            to.not_yet(&question.about);
        }
        if let Some(compared) = &self.compared {
            to.not_yet(compared);
        }
    }

    /// Each kind of work that took 1 % or more of the steps (shares are rounded down), the largest first, and what follows where one kind took nine tenths.
    fn where_the_steps_went(&self, to: &mut Wording, after_the_kernel: bool) {
        if self.phases.is_empty() {
            return;
        }
        let steps = self.steps;
        let of = |phase: Phase| -> u64 {
            (self.phases.iter())
                .filter(|spent| spent.phase == phase)
                .map(|spent| spent.steps)
                .sum()
        };
        let mut shares: Vec<&SpentOn> = self.phases.iter().collect();
        shares.sort_by_key(|spent| std::cmp::Reverse(spent.steps));
        shares.retain(|spent| spent.steps * 100 >= steps);
        to.words(match after_the_kernel {
            true => " — of that elaboration's ",
            false => " — of its ",
        });
        to.number(steps).words(" steps, ");
        for (nth, spent) in shares.into_iter().enumerate() {
            if nth > 0 {
                to.words(", ");
            }
            to.number(spent.steps * 100 / steps).words(match nth {
                0 => "% went to ",
                _ => "% to ",
            });
            to.words(match spent.phase {
                Phase::Signature => "the signature",
                Phase::Terms => "elaborating terms",
                Phase::Unification => "comparisons (unification)",
                Phase::Clauses => "compiling the clauses",
                Phase::Confirmation => "confirming the compiled clauses",
                Phase::Zonking => "putting solutions in place (zonking)",
            });
        }
        // (no colon before the list: a summary is cut back to the last clause that fits, and would end in the colon)
        to.words(" (antt's JSON report has the figures, under `steps.phases`)");
        let most = |spent: u64| spent * 10 >= steps * 9;
        if most(of(Phase::Clauses) + of(Phase::Confirmation)) {
            to.words(WORK_ON_THE_CLAUSES);
        } else if most(of(Phase::Unification)) {
            to.words(": the cost is in comparing two terms or types, which is where a computation that blows up shows");
        } else if most(of(Phase::Zonking)) {
            to.words(": what antt filled in is long to write out. Where a chain's terms grow link by link, state a part of it as a lemma of its own");
        }
    }
}
