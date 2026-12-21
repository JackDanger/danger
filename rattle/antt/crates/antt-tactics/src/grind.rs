// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `grind` and `grind_qf` (s4 §4.13): one search over equality, arithmetic on ℕ, cases and instances of lemmas.
//!
//! A *call* (courses.rs) makes searches. A *search* reads values as terms (terms.rs) and types as statements (says.rs), takes the
//! goal apart (goal.rs), and in each *case* goes through its *means*, its ways of making progress, in a fixed order (search.rs).
//! What a case adds is undone when it is left (trail.rs). A proof is noted as a graph (proof.rs), and written as a term at the end
//! (write.rs).
//!
//! *The text* is what the author wrote: the goal, the list and the hypotheses. A proof is *at hand* if it is among the facts of the
//! case. A term is *in sight* once the case counts it among those that lemmas, splits and arithmetic may use. *The values* are
//! numbers that satisfy all constraints known in the case. A *try* is work on a share of the steps whose failure does not end the
//! search. A *count* is a limit, of steps, splits, instances and the like (told.rs).

mod anew;
mod asked;
mod cases;
mod check;
mod chosen;
mod closed;
mod code;
mod compute;
mod courses;
mod equal;
mod factors;
mod facts;
mod forced;
mod goal;
mod instances;
mod keys;
mod learn;
mod levels;
mod lines;
mod list;
mod matching;
mod near;
mod numbers;
mod plain;
mod powers;
mod premises;
mod probe;
mod products;
mod proof;
mod propositions;
mod read;
mod returns;
mod says;
mod search;
mod sets;
mod shown;
mod sought;
mod splits;
mod sums;
mod terms;
mod told;
mod trail;
mod witness;
mod write;

use crate::lemma::Lemma;
use crate::matcher::HeldBack;
use crate::omega::kit::{Kit, Piece};
use crate::{Given, Made, No, Res, Tc};
use antt_tree::syntax::TmId;
use antt_values::{Cx, Tm, Val};
use courses::{How, Met};
use std::rc::Rc;

pub use plain::{asks_for_no_value, is_plainly_a_proposition};
pub use told::nested_too_deep;

/// How many steps a search has if the call names none. A question of `search`'s never has more.
pub const STEPS: u64 = 4_000_000;

/// What a call's options are when left out. There is one, `steps`, which is read from `tc.options[0]`.
pub const OPTIONS: [u64; 1] = [STEPS];

/// How long a chain of instances may grow, where each lemma is taken at a term that the instance before it has brought.
/// `search` passes its own depth instead if that is less.
pub const GENERATIONS: u8 = 5;

/// The prelude's lemmas that a proof may use without their being listed. `Tc::built_in` finds them by these names.
pub(crate) const FOR_PROPOSITIONS: [&str; 2] = ["Prim.∥∥₁_rec", "Prim.Derive.is_prop→PathP"];

/// What all searches of a call start from.
struct Call {
    kit: Kit,
    pieces: Vec<Piece>,
    cx: Cx,
    goal: Val,
    /// it is a call of `grind_qf`
    ground: bool,
    for_search: bool,
    /// the steps of one search, which a refusal at that count names
    steps: u64,
    list: Vec<list::Listed>,
    /// the answer of `takes_any_term`, once it is asked
    any_term: std::cell::OnceCell<bool>,
    /// the same of `is_plain`
    plain: std::cell::OnceCell<bool>,
    /// a value was tried after work on an earlier one had been broken off, of which a note tells
    chose_past_a_cut: std::cell::Cell<bool>,
}

/// Why work ended short of a proof.
enum Stop {
    Count(told::Count),
    Outside(told::Outside),
    /// A case is left open. There is no refusal where none would be told, as in a try.
    Open(Option<Box<told::Left>>),
}

impl Stop {
    /// Values have been checked at which the goal fails, so nothing more is tried.
    fn is_final(&self) -> bool {
        matches!(self, Stop::Open(Some(it)) if it.0.goal_fails)
    }
}

type Try<T = ()> = Result<T, Stop>;

/// One search.
struct Search<'c, 'a, 'h> {
    tc: &'c mut Tc<'a, 'h>,
    call: &'c Call,
    kit: Kit,
    ground: bool,
    how: How,
    met: Met,
    /// the count of steps at which the call ends, and at which the work in hand ends
    ceiling: u64,
    until: u64,
    /// the counts of steps at which the order of splits in hand began, and past which no split is made in it (`begun_anew`); how much
    /// it had closed when `gets_on` last asked
    round: (u64, u64, u64),
    /// `until` outside all tries, and by how much tries were let run longer
    ends: u64,
    allowed: u64,
    /// the address of the stack when the search began
    began_at: usize,
    /// the bytes of its tables of which the machine has been told
    held: usize,
    /// how many tries stand around the work in hand
    tries: u32,
    /// `tries` inside the innermost try of a late stage, and the steps that each stage has taken in vain
    stages: u32,
    spent_late: [u64; 5],
    /// the steps of the turns at a whole equation that failed
    lost_whole: u64,
    /// how often the classes of terms that are alike may have changed
    changes: u64,
    used: search::Used,
    broken: told::Broken,
    /// a try was broken off inside one computation, which ends the search
    ran_on: bool,
    /// `where_nothing_waits`
    hurries: [bool; 3],
    /// bookkeeping that is not yet paid for, in looks
    toiled: std::cell::Cell<u64>,
    /// the value by which a refusal shows a term
    spellings: antt_values::Map<terms::N, Val>,
    chain: facts::Chain,
    /// the steps that checks of values ahead of the late means have taken; `MAX` once they are given up
    checked_early: u64,
    /// in a probe, the instances that were concluded
    uses: Vec<probe::Use>,
    /// the refusal for a case that was closed by more means, which stands if the search fails after all
    first_no: Option<Box<No>>,
    // What lasts for the search.
    terms: terms::Terms,
    statements: says::Statements,
    proofs: proof::Proofs,
    of_lines: lines::Kept,
    /// a proof of an equation whose parts are being proved, by the place at which that began
    whole: Option<(proof::Under, proof::P)>,
    of_premises: premises::Kept,
    of_witnesses: witness::Kept,
    of_propositions: propositions::Kept,
    of_numbers: numbers::Kept,
    of_products: products::Kept,
    of_lemmas: keys::Kept,
    of_instances: instances::Kept,
    of_matching: matching::Kept,
    of_sought: sought::Kept,
    of_splits: splits::Kept,
    lessons: learn::Lessons,
    distances: near::Distances,
    // What a case changes.
    cx: Cx,
    way: search::Way,
    cuts: told::Cuts,
    equal: equal::Equal,
    computed: compute::Computed,
    lines: lines::Lines,
    sought: sought::Sought,
    facts: facts::Facts,
    premises: premises::Premises,
    propositions: propositions::Propositions,
    witnesses: witness::Witnesses,
    numbers: numbers::Numbers,
    products: products::Products,
    lemmas: keys::InUse,
    instances: instances::Instances,
    splits: splits::Splits,
}

impl<'c, 'a, 'h> Search<'c, 'a, 'h> {
    fn new(tc: &'c mut Tc<'a, 'h>, call: &'c Call, how: How) -> Self {
        macro_rules! with_the_default_for {
            ($($field:ident)*) => {
                Search {
                    ceiling: tc.ceiling(),
                    until: tc.steps() + how.steps,
                    tc,
                    call,
                    kit: call.kit.clone(),
                    ground: call.ground,
                    how,
                    cx: call.cx,
                    began_at: antt_values::limit::stack_address(),
                    round: (0, u64::MAX, 0),
                    $($field: Default::default(),)*
                }
            };
        }
        with_the_default_for! {
            met held ends allowed tries stages changes spent_late lost_whole used broken ran_on hurries toiled spellings chain checked_early
            uses first_no terms statements proofs of_lines whole of_premises of_witnesses
            of_propositions of_numbers of_products of_lemmas of_instances of_matching of_sought
            of_splits lessons distances way cuts equal computed lines sought facts premises
            propositions witnesses numbers products lemmas instances splits
        }
    }

    /// A term of the goal, not yet checked.
    fn run(&mut self) -> Try<(proof::P, Tm)> {
        self.terms.brought.by_the_text = true;
        self.hurries = self.where_nothing_waits();
        let goal = self.stated(self.call.goal);
        self.know_the_text()?;
        let proof = self.prove(goal)?;
        self.cx = self.call.cx;
        Ok((proof, self.written(proof)?))
    }
}

/// Runs a call written in the text: of `grind_qf` if `ground`, else of `grind`. The members of `arith` come in `given.list` or,
/// if the module has the set in scope, in `given.own`.
pub fn grind(tc: &mut Tc, given: Given, ground: bool) -> Res<Made> {
    let outer = std::mem::replace(&mut tc.m.comparisons_nest, true);
    let work = || courses::of_the_text(tc, given, ground);
    let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(work));
    tc.m.comparisons_nest = outer;
    done.unwrap_or_else(|it| std::panic::resume_unwind(it))
}

/// What `closes` answers.
pub enum Closed {
    /// a proof in the given context, which `search` may use unchecked
    Proof(Tm),
    /// no search was made: the goal is data such as ℕ or a list and no statement, or members of `arith` are missing
    NotRead,
    /// the refusal, for `search` to quote; `goal_fails` marks a false goal, and `Class::BoundMet` a search that ended at a limit
    Refused(Box<No>),
    /// a single computation ran far past the steps, and was broken off
    RanOn,
}

/// An entry of `search`'s list that is a function: the lemma; for each argument, whether it stands in `⦃ ⦄`; the type, with pattern
/// levels (`Tc::pattern_level`) for the lemma's own; the number of those levels; the text of the entry, if it has no mark `←`.
pub type ForASearch = (Lemma, Rc<[bool]>, Val, usize, Option<TmId>);

/// The limits of a question: its steps, the longest chain of instances, and the thousandths of every other count that it has.
pub type Bounds = (u64, u8, u64);

/// Answers a question of `search`'s: a proof of the type in its context (`at`), from the hypotheses in `tc.reach` and the listed
/// functions. The first switch turns on `Means::more` from the start, the second the reading of code up to the parts that name no
/// binder. `wanted` is set on a switch whose means might serve.
pub fn closes(
    tc: &mut Tc,
    at: (Cx, Val),
    given: (&[Piece], &[ForASearch]),
    switches: [&HeldBack; 2],
    bounds: Bounds,
) -> Res<Closed> {
    courses::for_a_search(tc, at, given, switches, bounds)
}
