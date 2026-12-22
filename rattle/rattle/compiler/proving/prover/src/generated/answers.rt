// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Answers a function's goals one at a time, from `proofs/` or by a tactic.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use crate::generated::marks::WrittenMarks;
use crate::generated::refused::Refused;
use crate::generated::skeletons::Skeleton;
use crate::generated::tactics::{default_tactic, how_to_ask};
use crate::hiding::Hiding;
use crate::{Crate, Error};
use antt::{Fields, File, Location, Module, Signature, Term};
use base::{ItemId, ItemPath, Name, Span};
use goals::{Library, Plan, Planned};
use proof_terms::{Goal, Proof, SharedGoal};
use statements::Inferred;
use std::collections::{BTreeMap, BTreeSet};

/// A goal of a function whose goals are answered one at a time.
#[derive(Drop)]
struct Tried {
    /// Where antt reports the tactic's call.
    key: Location,
    known_text: String,
    text: String,
    /// Its name and whether it takes a record, unless `proofs/` or the generator has its answer.
    open: Option<(String, bool)>,
    /// antt's reason, once the call has failed.
    refusal: Option<String>,
    /// Whether antt found no tactic for the call.
    lacks_tactic: bool,
}

#[derive(Drop)]
struct Attempt {
    name: Name,
    location: Location,
    given_text: String,
    goals: Vec<Tried>,
    /// A static has none.
    skeleton: Option<Skeleton>,
}

#[derive(Drop)]
pub struct Answers {
    /// What `proofs/` declares, each with its module.
    written: BTreeMap<String, ItemPath>,
    calls: Module,
    attempts: Vec<Attempt>,
    call_count: u32,
    /// The names of the answers that tactics give to goals that functions share, and those calls.
    answered: BTreeSet<String>,
    shared_attempts: Vec<Attempt>,
    /// Where each of the crate's statics is written.
    statics: BTreeMap<ItemId, Location>,
    marks: WrittenMarks,
    pub(super) refused: Refused,
}

impl Answers {
    pub fn new(krate: &str, proofs: &[File], locations: &BTreeMap<ItemId, Location>) -> Self
        panics_only_if { AnttMayPanic }
    {
        let mut written = BTreeMap::new();
        for file in proofs {
            let module = module_of(krate, file.path());
            for name in file.public_functions() {
                written.insert(name, module.clone());
            }
        }

        let mut statics = BTreeMap::new();
        for (id, location) in locations {
            statics.insert(*id, *location);
            statics.insert(lower::value_id(*id), *location);
        }

        let calls = statements::module_for_any_target();
        Answers {
            written,
            calls,
            attempts: Vec::new(),
            call_count: 0,
            answered: BTreeSet::new(),
            shared_attempts: Vec::new(),
            statics,
            marks: WrittenMarks::none(),
            refused: Refused::new(proofs),
        }
    }

    pub fn read_marks(&mut self, source: &Crate<'_>) {
        self.marks = WrittenMarks::of(source);
    }

    /// States each goal, and has the proof cite `NAME-GOAL` for it, unless `NAME` answers them all.
    #[never_panics]
    pub fn fill(
        &mut self,
        plan: &Plan<'_>,
        function: &Planned,
        location: Location,
        is_proved: bool,
        proof: &mut Proof,
        needs: &mut Module,
    ) {
        let (id, name) = (function.id(), function.name());
        let is_whole = self.written.contains_key(&String::from(name));
        let answers_any = self.answers_any(name, &proof.each_goal);

        if !proof.each_goal.is_empty() && keeps_goals_unasked(plan, id) {
            proof.goals = format!("{KEPT_INSIDE}{}", proof.goals);
            proof.given_text = format!("{KEPT_INSIDE}{}", proof.given_text);
        }

        needs.set_signature(plan.signature_of(id));
        self.calls.set_signature(plan.signature_of(id));

        let (opaque, mut goals) = (plan.opaque_below(id), Vec::new());
        for it in std::mem::replace(&mut proof.each_goal, Vec::new()) {
            let Goal {
                name: goal,
                claim,
                has_record,
                by_default,
                known_text,
                text,
            } = it;
            let (answer, key) = (format!("{name}-{goal}"), self.next_key(location));

            let sort = if proof.parameters.contains(&"generics") {
                Term::UniverseAboveLevel(1)
            } else {
                Term::UniverseOfBody
            };
            needs.define(
                &format!("{answer}-goal"),
                plan.for_any(&opaque, sort),
                claim,
                Some(location),
            );
            if is_whole || !is_proved {
                continue;
            }

            let (mut module, mut open) = (Library::Proofs.path(plan.krate()), None);
            if let Some(written) = self.written.get(&answer) {
                module = written.clone();
            } else {
                if answers_any {
                    proof.goals.push_str(&format!("-- `{answer}` is missing\n"));
                }

                if by_default.is_none() {
                    open = Some((goal.clone(), has_record));
                }

                let mut call = match take_shared(&mut proof.shared_goals, &goal) {
                    Some(shared) => self.answer_once(plan.krate(), location, shared),
                    None => default_tactic(plan.krate(), name),
                };
                self.calls.set_signature(plan.signature_of(id));
                if has_record {
                    call = Term::lambda("known", call);
                }
                for parameter in proof.parameters.iter().rev() {
                    call = Term::lambda(parameter, call);
                }

                let ty = plan.for_any(
                    &opaque,
                    function.cite(Library::Needs, &format!("{goal}-goal")),
                );
                self.calls
                    .define_opaque(&answer, ty, by_default.unwrap_or(call), Some(key));
                module = Library::Answers.path(plan.krate());
            }

            proof.answered_in.push((goal, module));

            // Copies, so that the pool's threads can give back the memory where they made these.
            goals.push(Tried {
                key,
                known_text: known_text.clone(),
                text: text.clone(),
                open,
                refusal: None,
                lacks_tactic: false,
            });
        }

        self.attempts.push(Attempt {
            name: Name::new(name),
            location,
            given_text: proof.given_text.clone(),
            goals,
            skeleton: Some(Skeleton::of(function, proof)),
        });
    }

    /// The answer in `proofs/`, or else one from a call for each part. Another crate's static is reported at
    /// the first function that borrows it.
    #[never_panics]
    fn answer_once(&mut self, krate: &str, borrower: Location, shared: SharedGoal) -> Term {
        if let Some(module) = self.written.get(&shared.answer) {
            return Term::global(module, &shared.answer);
        }
        let cited = Library::Answers.cite(krate, &shared.answer);
        if !self.answered.insert(shared.answer.clone()) {
            return cited;
        }

        self.calls.set_signature(Signature::plain());
        let location = self
            .statics
            .get(&shared.subject)
            .copied()
            .unwrap_or(borrower);
        let (mut products, mut goals) = (Vec::new(), Vec::new());
        let SharedGoal { answer, parts, .. } = shared;
        for claims in parts {
            let mut each = Vec::new();
            for part in claims {
                let ((claim, text), key) = (part, self.next_key(location));
                let name = format!("{answer}-{}-{}", products.len(), each.len());
                let call = default_tactic(krate, &answer);
                self.calls.define_opaque(&name, claim, call, Some(key));
                each.push(Library::Answers.cite(krate, &name));
                goals.push(Tried {
                    key,
                    known_text: String::new(),
                    text: format!("  {text}\n"),
                    open: None,
                    refusal: None,
                    lacks_tactic: false,
                });
            }
            products.push(nested(each));
        }

        let all = nested(products);
        let ty = Library::Needs.cite(krate, &format!("{answer}-goal"));
        self.calls.define_opaque(&answer, ty, all, Some(location));
        self.shared_attempts.push(Attempt {
            name: Name::new(&answer),
            location,
            given_text: String::new(),
            goals,
            skeleton: None,
        });
        cited
    }

    #[never_panics]
    pub fn take_calls(&mut self) -> Module {
        std::mem::replace(&mut self.calls, Module::new())
    }

    /// Makes one error of each function's failed calls.
    #[never_panics]
    pub fn explain(&mut self, errors: Vec<Error>) -> Vec<Error> {
        let mut explained = Vec::new();
        for error in self.refused.without_mentions(errors) {
            if let Some(advice) = self.advise_on_unexported(&error) {
                explained.push(advice);
            } else if let Some(advice) = self.advise_on_namesake(&error) {
                explained.push(advice);
            }
            if !self.note_refusal(&error) {
                explained.push(error);
            }
        }

        for attempt in &self.attempts {
            let left = attempt.goals_left();
            if !left.is_empty() {
                explained.push(Error::TacticFailed(attempt.location, attempt.name.clone(), left));
            }
        }
        for attempt in &self.shared_attempts {
            let (left, name) = (attempt.goals_left(), attempt.name.as_str());
            if !left.is_empty() {
                let text = format!(
                    "these invariants of its values aren't proved\n{left}answer them all in proofs/, as `pub {name} : {name}-goal`"
                );
                explained.push(Error::NoRule(attempt.location, text));
            }
        }
        explained
    }

    /// For a name that a file of `proofs/` declares, and that antt didn't find.
    #[never_panics]
    fn advise_on_unexported(&self, error: &Error) -> Option<Error> {
        let Error::Antt(antt::Error::Undefined { location, message }) = error else {
            return None;
        };
        let (_, rest) = message.split_once(".crate.proofs` doesn't export `")?;
        let (name, _) = rest.split_once("`")?;
        self.written.get(&String::from(name))?;

        let text = format!(
            "`pub {name}` in proofs/ counts as a proof of this, but Lib.antt doesn't export it; export it, or rename it if it is something else"
        );
        Some(Error::NoRule(*location, text))
    }

    /// For a lemma that has a function's name, and not its answer's type.
    #[never_panics]
    fn advise_on_namesake(&self, error: &Error) -> Option<Error> {
        let Error::Antt(antt::Error::Rejected { location, message }) = error else {
            return None;
        };
        for attempt in &self.attempts {
            let name = attempt.name.as_str();
            if attempt.location.file() == location.file()
                && attempt.location.span().start() == location.span().start()
                && self.written.contains_key(&String::from(name))
                && message.contains(format!("{name}-needs").as_str())
            {
                let text = format!(
                    "`pub {name}` in proofs/ counts as the answer to this function's goals; rename it if it is something else"
                );
                return Some(Error::NoRule(*location, text));
            }
        }
        None
    }

    /// Ends each report of a function's goals with what its author could write first.
    #[never_panics]
    pub fn add_skeletons(&self, errors: &mut [Error], plan: &Plan<'_>, hiding: &Hiding) {
        for error in errors {
            match error {
                Error::Unanswered(_, name, text) | Error::TacticFailed(_, name, text) => {
                    for attempt in &self.attempts {
                        if attempt.name == *name {
                            text.push_str(&attempt.skeletons(plan, hiding, &self.marks));
                        }
                    }
                }
                _ => {}
            }
        }
    }

    #[never_panics]
    fn answers_any(&self, function: &str, goals: &[Goal]) -> bool {
        for goal in goals {
            if self
                .written
                .contains_key(&format!("{function}-{}", goal.name))
            {
                return true;
            }
        }
        false
    }

    /// A location that is longer than any of a function's own parts numbers a call.
    #[never_panics]
    fn next_key(&mut self, function: Location) -> Location {
        self.call_count = self.call_count.saturating_add(1);
        let len = self.call_count.saturating_add(super::LONGEST_PART);
        Location::new(function.file(), Span::new(function.span().start(), len))
    }

    /// Whether the error is a call's.
    #[never_panics]
    fn note_refusal(&mut self, error: &Error) -> bool {
        match error {
            Error::Antt(antt::Error::Rejected { location, message }) => {
                note_among(&mut self.attempts, *location, message)
                    || note_among(&mut self.shared_attempts, *location, message)
            }
            // No function's debt covers a static that has no tactic.
            Error::Antt(antt::Error::Undefined { location, message }) => {
                note_no_tactic(&mut self.attempts, *location);
                note_among(&mut self.shared_attempts, *location, message)
            }
            _ => false,
        }
    }
}

#[never_panics]
fn note_among(attempts: &mut [Attempt], key: Location, message: &String) -> bool {
    for attempt in attempts {
        for goal in &mut attempt.goals {
            if goal.key == key {
                goal.refusal = Some(message.clone());
                return true;
            }
        }
    }
    false
}

fn note_no_tactic(attempts: &mut [Attempt], key: Location) {
    for attempt in attempts {
        for goal in &mut attempt.goals {
            goal.lacks_tactic |= goal.key == key && goal.open.is_some();
        }
    }
}

impl Attempt {
    #[never_panics]
    fn goals_left(&self) -> String {
        let (mut text, mut known) = (String::new(), self.given_text.clone());
        for goal in &self.goals {
            known.push_str(&goal.known_text);
            if let Some(reason) = &goal.refusal {
                text.push_str(&std::mem::replace(&mut known, String::new()));
                text.push_str(&goal.text);

                // Any other reason is only that of the first call.
                if reason.contains("does not follow") {
                    for line in reason.lines() {
                        text.push_str(&format!("  -- {}\n", line.trim()));
                    }
                }
            }
        }
        text
    }

    #[never_panics]
    fn skeletons(&self, plan: &Plan<'_>, hiding: &Hiding, marks: &WrittenMarks) -> String {
        let Some(skeleton) = &self.skeleton else {
            return String::new();
        };
        let (mut unpromised, mut first) = (Vec::new(), None);
        for open in self.open_goals() {
            match skeleton.unpromised(&open.0) {
                Some(it) => unpromised.push(it),
                None => first = first.or(Some(open)),
            }
        }

        let mut text = skeleton.marks(plan, marks, &unpromised);
        text.push_str(&skeleton.given(plan, hiding));
        if let Some((goal, has_record)) = first {
            if self.goals.iter().any(|it| it.lacks_tactic)
                && let Some(advice) = how_to_ask(plan)
            {
                text.push_str(&format!("{advice}or "));
            } else if self.goals.iter().any(|it| it.refusal.is_some()) {
                text.push_str("if a goal is false, fix the code, its contract or an invariant\n");
                text.push_str("otherwise ");
            }
            let each = if unpromised.is_empty() {
                "each"
            } else {
                "each other"
            };
            text.push_str(&format!("answer {each} goal in proofs/, like this:\n"));
            text.push_str(&skeleton.answer(plan, hiding, goal, *has_record));
        }
        text
    }

    /// With no tactic, none is refused.
    #[never_panics]
    fn open_goals(&self) -> Vec<&(String, bool)> {
        let (mut all, mut refused) = (Vec::new(), Vec::new());
        for goal in &self.goals {
            if let Some(open) = &goal.open {
                all.push(open);
                if goal.refusal.is_some() {
                    refused.push(open);
                }
            }
        }
        if refused.is_empty() { all } else { refused }
    }
}

const KEPT_INSIDE: &str =
    "-- this closure is passed as `Unconditional`, as to `map` or `filter`, or has a `prove!`, so its goals have to hold at any argument\n-- a `for` loop or `fold` knows which items it is given\n";

/// Whether it is a closure with no clause, of which only the `post` is inferred.
#[never_panics]
fn keeps_goals_unasked(plan: &Plan<'_>, id: ItemId) -> bool {
    let summaries = plan.summaries();
    let Some(item) = plan.closed().find(id) else {
        return false;
    };
    statements::inferred_of(summaries, item) == Some(Inferred::Post)
        && summaries.find(id).is_some_and(|it| it.written.is_empty())
}

#[never_panics]
fn nested(mut parts: Vec<Term>) -> Term {
    let mut all = Term::record_value(Fields::Empty);
    while let Some(part) = parts.pop() {
        all = Term::pair(part, all);
    }
    all
}

#[never_panics]
fn take_shared(shared: &mut Vec<SharedGoal>, goal: &str) -> Option<SharedGoal> {
    let (mut found, mut others) = (None, Vec::new());
    while let Some(it) = shared.pop() {
        if it.goal == goal {
            found = Some(it);
        } else {
            others.push(it);
        }
    }
    *shared = others;
    found
}

/// The module of a file in `proofs/`.
#[never_panics]
pub(crate) fn module_of(krate: &str, file: &str) -> ItemPath {
    let mut module = Library::Proofs.path(krate);
    for name in file.strip_suffix(".antt").unwrap_or(file).split('/') {
        if name != "Lib" {
            module = module.child(name);
        }
    }
    module
}
