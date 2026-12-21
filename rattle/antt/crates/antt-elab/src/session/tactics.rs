// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tactics that the core is given.

use super::*;
use crate::tactic::{Runs, STEPS};
use antt_tree::call::{Answer, Around, Form, Reads, Said, Shape, Tactic, Tactics, Takes, Task};
use antt_tree::looks::Looks;
use antt_tree::syntax::{CallId, Tm, TmId};
use antt_tree::{Item, Tree};
use std::cell::RefCell;

/// The prelude's tactics that may make a last attempt.
const TRY_AGAIN: [&str; 7] = ["rw", "rw⁻¹", "simp", "search", "grw", "cc", "omega"];

pub(super) struct Calls<'h> {
    /// with whether it is one of [`TRY_AGAIN`]
    rows: Vec<(
        Item,
        Tactic,
        std::sync::Arc<dyn crate::tactic::Tactic>,
        bool,
    )>,
    /// of each call
    nodes: Vec<TmId>,
    ours: antt_tactics::Tactics<'h>,
    /// each call that was made, in any run, with its steps and whether it gave a term
    made: RefCell<Vec<(TmId, u64, bool)>>,
    took: &'h std::cell::Cell<u64>,
}

fn row_of(name: &str, code: &dyn crate::tactic::Tactic) -> Option<Tactic> {
    use crate::tactic::{Mode, ONLY, Place};
    let (form, subjects, reads, matches, leaves_unread) = match code.runs()? {
        Runs::FirstOf => (Form::FirstOf, &[][..], Reads::OfTheRest, false, false),
        Runs::Cap => (
            Form::Cap,
            &[&[true][..]][..],
            Reads::OfTheRest,
            false,
            false,
        ),
        Runs::OrElse => (Form::OrElse, &[][..], Reads::OfTheRest, false, true),
        Runs::Code {
            subjects,
            reads,
            matches,
            leaves_unread,
        } => (Form::Task, subjects, reads, matches, leaves_unread),
    };
    let shape = |(k, it): (usize, &crate::tactic::Shape)| {
        let mut terms = subjects.get(k).copied().unwrap_or_default().iter();
        let takes = |place: &Place| match place {
            Place::Word(_) => None,
            Place::List => Some(Takes::List),
            Place::Term => Some(if terms.next() == Some(&true) {
                Takes::Subject
            } else {
                Takes::Rest
            }),
        };
        Shape {
            takes: it.places.iter().filter_map(takes).collect(),
            only: it.places.first() == Some(&ONLY),
            states: it.mode == Mode::Synth,
        }
    };
    let shapes = Vec::from_iter(code.shapes().iter().enumerate().map(shape));
    Some(Tactic {
        name: name.into(),
        by_hypotheses: shapes.iter().any(|it| it.only),
        shapes,
        form,
        reads,
        matches,
        asks_for_its_goal: code.asks_for_its_goal(),
        takes_constructors: code.takes_constructors(),
        leaves_unread,
        chooses_nothing: code.chooses_nothing(),
        sees_all: code.sees_all(),
        passes_over: code.passes_over_what_is_open(),
    })
}

impl<'h> Calls<'h> {
    pub(super) fn new(
        host: &'h host::Host<'_>,
        tree: &Tree,
        ours: antt_tactics::Tactics<'h>,
    ) -> Calls<'h> {
        let (mut rows, mut nodes) = (
            Vec::<(Item, _, _, _)>::new(),
            vec![TmId::new(0); tree.calls()],
        );
        for node in (0..tree.tms()).map(TmId::new).filter(|_| tree.calls() > 0) {
            let Tm::Call(call) = tree[node] else {
                continue;
            };
            let item = tree[call].tactic;
            nodes[call.ix()] = node;
            if rows.iter().all(|it| it.0 != item)
                && let row = host.row(item)
                && let antt_tree::rows::Kernel::Tactic(number) = row.kernel
            {
                let el = host.el().borrow();
                let ours = el.table.tactic_identity(number).is_empty();
                let again = ours && !el.door.holds_calls && TRY_AGAIN.contains(&&*row.name);
                let code = el.table.tactic(number).clone();
                rows.extend(row_of(&row.name, &*code).map(|row| (item, row, code, again)));
            }
        }
        let made = Default::default();
        Calls {
            rows,
            nodes,
            ours,
            made,
            took: &host.took,
        }
    }
}

impl Calls<'_> {
    /// The dearest calls, one row for a call of the text; none for a call in the header of a block around.
    pub(super) fn dearest(&self, tree: &Tree) -> Vec<crate::elab::DearCall> {
        let from = tree[tree.root()].name.at.start;
        let mut all = self.made.take();
        all.retain(|it| tree.at(it.0).start >= from);
        all.sort_by_key(|it| (std::cmp::Reverse(it.1), tree.at(it.0).start));
        let mut rows = Vec::<crate::elab::DearCall>::new();
        for (node, steps, gave_the_term) in all {
            let at = crate::elab::shows::told::span(tree.at(node));
            if let Tm::Call(call) = tree[node]
                && let Some(row) = self.tactic(tree[call].tactic)
            {
                let room = rows.len() < crate::elab::Spent::SHOWN;
                match (rows.iter_mut()).find(|it| it.at == at && it.tactic == row.name) {
                    Some(had) => had.gave_the_term |= gave_the_term,
                    None if room => rows.push(crate::elab::DearCall {
                        tactic: row.name.clone(),
                        at,
                        steps,
                        gave_the_term,
                    }),
                    None => {}
                }
            }
        }
        rows
    }
}

impl Tactics for Calls<'_> {
    fn tactic(&self, of: Item) -> Option<&Tactic> {
        self.rows.iter().find(|it| it.0 == of).map(|it| &it.1)
    }

    fn row_ends(&self, row: u32) {
        self.ours.row_ends(row);
    }

    fn run(&self, tree: &Tree, call: CallId, task: &Task, around: &mut dyn Around) -> Answer {
        let (_, row, code, again) =
            (self.rows.iter().find(|it| it.0 == tree[call].tactic)).expect("a tactic");
        let node = self.nodes[call.ix()];
        let code = antt_tactics::Code {
            options: code.options().iter().map(|it| it.default).collect(),
            steps: (code.options().iter())
                .position(|it| (it.word, it.says) == (STEPS.word, STEPS.says) && it.default > 0),
            always_ends: code.always_ends(),
            unread: code.hands_back_its_proof_unread(),
            tries_again: *again,
            run: &|tc, given| code.answer(tc, given),
        };
        let answer = (self.ours).answer((tree, call, tree.at(node)), (row, &code), task, around);
        let gave = matches!(answer.said, Said::Term(_));
        (self.made.borrow_mut()).push((node, self.took.take(), gave));
        answer
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// How the core reads a call of each of the prelude's tactics: its form, how entries are read, and `m`atches, `a`sks for its goal, takes `c`onstructors, by `h`ypotheses, chooses `n`othing,
    /// always `e`nds, leaves its proof `u`nread, `p`asses over what is open; of each shape, `o`nly, `L`ist, `S`ubject, `R`est, and `!` if it states its type.
    #[test]
    fn the_rows_of_the_preludes_tactics() {
        use {Form::*, Reads::*};
        let lists = "L - oL o-";
        let all = [
            ("assumption", Task, OfTheRest, "che", lists),
            ("cap", Cap, OfTheRest, "n", "S!"),
            ("cc", Task, Applied, "mhp", lists),
            ("first_of", FirstOf, OfTheRest, "", "L"),
            ("grind", Task, OfTheRest, "ch", lists),
            ("grind_qf", Task, OfTheRest, "h", lists),
            ("grw", Task, Applied, "", "LR L"),
            ("hlevel", Task, OfTheRest, "chep", lists),
            ("omega", Task, Applied, "hp", lists),
            ("reify", Task, OfTheRest, "c", "L -"),
            ("rw", Task, Applied, "map", "LS! LR L"),
            ("rw⁻¹", Task, Applied, "map", "LR L"),
            ("simp", Task, OfTheRest, "acp", "LS! LR L"),
            ("search", Task, OfTheRest, "ch", lists),
        ];
        let calls = Vec::from_iter(prim_tactics().filter(|it| it.1.runs().is_some()));
        assert_eq!(calls.len(), all.len());
        for ((name, code), (is, form, reads, flags, shapes)) in calls.into_iter().zip(all) {
            let row = row_of(name, &*code).expect(name);
            let said = [
                row.matches,
                row.asks_for_its_goal,
                row.takes_constructors,
                row.by_hypotheses,
                row.chooses_nothing,
                code.always_ends(),
                code.hands_back_its_proof_unread(),
                row.passes_over,
            ];
            let said = String::from_iter(
                "machneup"
                    .chars()
                    .zip(said)
                    .filter(|it| it.1)
                    .map(|it| it.0),
            );
            assert_eq!(
                (name, row.form, row.reads, &*said),
                (is, form, reads, flags)
            );
            assert!(!(row.leaves_unread || row.sees_all), "{name}");
            let shape = |it: &Shape| {
                let takes =
                    String::from_iter(it.takes.iter().map(|it| ['L', 'S', 'R'][*it as usize]));
                [
                    if it.only { "o" } else { "" },
                    if takes.is_empty() { "-" } else { &takes },
                    if it.states { "!" } else { "" },
                ]
                .concat()
            };
            assert_eq!(
                Vec::from_iter(row.shapes.iter().map(shape)).join(" "),
                shapes,
                "{name}"
            );
        }
    }

    /// A name that is lost would read as "nothing found".
    #[test]
    fn the_prelude_has_the_lemmas_that_tactics_name() {
        for whole in antt_tactics::lemmas_named() {
            let name = whole.strip_prefix(PRIM_PREFIX).expect("of the prelude");
            let (text, name) = name
                .strip_prefix("Derive.")
                .map_or((PRIM_SRC, name), |it| (DERIVE_SRC, it));
            assert!(text.contains(&format!("\nabbrev pub {name} ")), "{whole}");
        }
    }
}
