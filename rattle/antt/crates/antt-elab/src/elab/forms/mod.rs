// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt's own tactics (spec §4.13): `rw`, `rw⁻¹`, `simp`, `search`, `grw`, `cc`, `omega`, `grind`, `grind_qf`, `hlevel`, `assumption`, `reify`, `first_of` and `cap`, which `Prim` exports ([`prim`]):
//! their shapes, options and words. What they do is `antt_tactics::ours`. They are rows like a plug-in's, and name only what is public: `tests/our_tactics_from_outside.rs` compiles these files as another crate.

pub mod cc;
pub mod fields;
pub mod grind;
pub mod grw;
pub mod omega;
pub mod rw;
mod several;
pub mod simp;

pub use several::{Finding, GoesBy, Rewritten, StuckForm, TypeOrValue};

use antt_elab::matter::clauses::{KernelsRefusal, OnlyLines, Undetermined};
use antt_elab::matter::reason::Reason;
use antt_elab::matter::{HeldMessage, NamedItem, NotYet, Quoted, ShownTerm, Worded, Wording};
use antt_elab::message::Import;
use antt_elab::tactic::on_values::{Given, Made, Res, Tc, ours};
use antt_elab::tactic::{Mode, Opt, Place, Reads, Runs, STEPS, Shape, Tactic};
use fields::{NotLookedInto, Shut};
use rw::LeftOpen;
use simp::BoundMet;

/// `L t`
static ON_THE_GOAL: [Shape; 1] = [Shape {
    places: &[Place::List, Place::Term],
    mode: Mode::Check,
    shown: "L t",
}];

/// `L t`, and `L` alone
static ON_THE_GOAL_OR_TO_ITS_END: [Shape; 2] = [ON_THE_GOAL[0], A_LIST_OR_NOTHING[0]];

/// `L at h`, which states its own type; `L t` and `L` alone, which are checked against the goal
static ON_A_HYPOTHESIS_THE_GOAL_OR_TO_ITS_END: [Shape; 3] = [
    Shape {
        places: &[Place::List, Place::Word("at"), Place::Term],
        mode: Mode::Synth,
        shown: "L at h",
    },
    ON_THE_GOAL[0],
    A_LIST_OR_NOTHING[0],
];

/// `L` or nothing, with or without `only` before it
static A_LIST_OR_NOTHING: [Shape; 4] = [
    Shape {
        places: &[Place::List],
        mode: Mode::Check,
        shown: "L",
    },
    Shape {
        places: &[],
        mode: Mode::Check,
        shown: "",
    },
    Shape {
        places: &[antt_elab::tactic::ONLY, Place::List],
        mode: Mode::Check,
        shown: "only L",
    },
    Shape {
        places: &[antt_elab::tactic::ONLY],
        mode: Mode::Check,
        shown: "only",
    },
];

/// a list of calls
static CALLS: [Shape; 1] = [Shape {
    places: &[Place::List],
    mode: Mode::Check,
    shown: "(c₁, …, cₙ)",
}];

/// `u`, which states its own type
static AN_ELEMENT: [Shape; 1] = [Shape {
    places: &[Place::Term],
    mode: Mode::Synth,
    shown: "u",
}];

/// In `L at h`, `h` states its type.
const ON_A_HYPOTHESIS: &[&[bool]] = &[&[true]];

/// A tactic that has every text read: what it does not ask for goes to the kernel.
fn code(subjects: &'static [&'static [bool]], reads: Reads, matches: bool) -> Option<Runs> {
    Some(Runs::Code {
        subjects,
        reads,
        matches,
        leaves_unread: false,
    })
}

struct Cap;
struct Cc;
struct FirstOf;
struct Grind;
struct GroundFacts;
struct Grw;
struct Omega;
struct Rw;
struct RwInv;
struct Simp;
struct Search;
struct Hlevel;
struct Assumption;
struct Reify;

impl Tactic for Cap {
    fn runs(&self) -> Option<Runs> {
        Some(Runs::Cap)
    }

    fn takes_constructors(&self) -> bool {
        false
    }

    fn sees_all(&self) -> bool {
        false
    }

    fn shapes(&self) -> &'static [Shape] {
        &AN_ELEMENT
    }

    fn chooses_nothing(&self) -> bool {
        true
    }

    fn summary(&self) -> &'static str {
        "the cap of `u`, an element of a composite type `hcom r s A [ φ ↦ z. B ]`: an element of `A`"
    }
}

impl Tactic for Cc {
    fn passes_over_what_is_open(&self) -> bool {
        true
    }

    fn runs(&self) -> Option<Runs> {
        code(&[], Reads::Applied, true)
    }

    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
        ours::cc(tc, given)
    }

    fn takes_constructors(&self) -> bool {
        false
    }

    fn sees_all(&self) -> bool {
        false
    }

    fn shapes(&self) -> &'static [Shape] {
        &A_LIST_OR_NOTHING
    }

    fn options(&self) -> &'static [Opt] {
        &STEPS_ALONE
    }

    fn summary(&self) -> &'static str {
        "proves the goal `a ≡ b` from the equations of `L`, each with its arguments written, and the hypotheses that are paths, by congruence closure: in any order, either way round; and any goal, if they make two constructors equal"
    }
}

impl Tactic for Grw {
    fn runs(&self) -> Option<Runs> {
        code(&[], Reads::Applied, false)
    }

    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
        ours::grw(tc, given)
    }

    fn takes_constructors(&self) -> bool {
        false
    }

    fn sees_all(&self) -> bool {
        false
    }

    fn shapes(&self) -> &'static [Shape] {
        &ON_THE_GOAL_OR_TO_ITS_END
    }

    fn options(&self) -> &'static [Opt] {
        &STEPS_ALONE
    }

    fn summary(&self) -> &'static str {
        "rewrites the goal `R a b` by the rules of `L` in order, each at one instance, for a relation `R` that need be no path: `L` also lists the congruences that it may go under, and `R`'s transitivity and reflexivity; `t` proves what is left, or the reflexivity does"
    }
}

impl Tactic for Rw {
    fn passes_over_what_is_open(&self) -> bool {
        true
    }

    fn runs(&self) -> Option<Runs> {
        code(ON_A_HYPOTHESIS, Reads::Applied, true)
    }

    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
        ours::rw(tc, given, false)
    }

    fn takes_constructors(&self) -> bool {
        false
    }

    fn sees_all(&self) -> bool {
        false
    }

    fn shapes(&self) -> &'static [Shape] {
        &ON_A_HYPOTHESIS_THE_GOAL_OR_TO_ITS_END
    }

    fn asks_for_its_goal(&self) -> bool {
        true
    }

    fn options(&self) -> &'static [Opt] {
        &STEPS_ALONE
    }

    fn summary(&self) -> &'static str {
        "rewrites the goal (`rw L t`; `rw L` when what is left holds by reflexivity) or the type of `h` (`rw L at h`) by the equations of `L` in order, each at one instance, left side to right"
    }
}

impl Tactic for RwInv {
    fn passes_over_what_is_open(&self) -> bool {
        true
    }

    fn runs(&self) -> Option<Runs> {
        code(&[], Reads::Applied, true)
    }

    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
        ours::rw(tc, given, true)
    }

    fn takes_constructors(&self) -> bool {
        false
    }

    fn sees_all(&self) -> bool {
        false
    }

    fn shapes(&self) -> &'static [Shape] {
        &ON_THE_GOAL_OR_TO_ITS_END
    }

    fn asks_for_its_goal(&self) -> bool {
        true
    }

    fn options(&self) -> &'static [Opt] {
        &STEPS_ALONE
    }

    fn summary(&self) -> &'static str {
        "rewrites the goal by the equations of `L` in order, each at one instance, right side to left (`rw⁻¹ L t`; `rw⁻¹ L` when what is left holds by reflexivity)"
    }
}

impl Tactic for Simp {
    fn passes_over_what_is_open(&self) -> bool {
        true
    }

    fn runs(&self) -> Option<Runs> {
        code(ON_A_HYPOTHESIS, Reads::OfTheRest, false)
    }

    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
        ours::simp(tc, given)
    }

    fn sees_all(&self) -> bool {
        false
    }

    fn shapes(&self) -> &'static [Shape] {
        &ON_A_HYPOTHESIS_THE_GOAL_OR_TO_ITS_END
    }

    fn asks_for_its_goal(&self) -> bool {
        true
    }

    fn options(&self) -> &'static [Opt] {
        &STEPS_ALONE
    }

    fn summary(&self) -> &'static str {
        "rewrites the goal (`simp L t`; `simp L` when what is left holds by reflexivity) or the type of `h` (`simp L at h`) by the equations of `L`, all together, until none applies"
    }
}

/// `search`'s bounds
static BOUNDS_OF_SEARCH: [Opt; 4] = [
    Opt {
        word: "depth",
        default: ours::OF_SEARCH[0],
        says: "how many lemmas deep a branch of the search may go",
    },
    Opt {
        word: "fits",
        default: ours::OF_SEARCH[1],
        says: "how many lemmas may fit before the search stops",
    },
    Opt {
        word: "parts",
        default: ours::OF_SEARCH[2],
        says: "how many levels of a record's or a pair's parts are searched for by themselves",
    },
    STEPS,
];

/// The bound of a tactic that has no other.
static STEPS_ALONE: [Opt; 1] = [STEPS];

/// Whether `word` is an option of one of the prelude's tactics.
pub(crate) fn is_an_options_word(word: &str) -> bool {
    (BOUNDS_OF_SEARCH.iter().chain(&BOUND_OF_GRIND)).any(|o| o.word == word)
}

impl Tactic for Search {
    fn runs(&self) -> Option<Runs> {
        code(&[], Reads::OfTheRest, false)
    }

    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
        ours::search(tc, given)
    }

    fn sees_all(&self) -> bool {
        false
    }

    fn shapes(&self) -> &'static [Shape] {
        &A_LIST_OR_NOTHING
    }

    fn options(&self) -> &'static [Opt] {
        &BOUNDS_OF_SEARCH
    }

    fn summary(&self) -> &'static str {
        "proves the goal by applying the hypotheses and the lemmas of `L` backward; with no list, by the hypotheses alone"
    }
}

impl Tactic for Hlevel {
    fn passes_over_what_is_open(&self) -> bool {
        true
    }

    fn runs(&self) -> Option<Runs> {
        code(&[], Reads::OfTheRest, false)
    }

    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
        ours::hlevel(tc, given)
    }

    fn sees_all(&self) -> bool {
        false
    }

    fn shapes(&self) -> &'static [Shape] {
        &A_LIST_OR_NOTHING
    }

    fn always_ends(&self) -> bool {
        true
    }

    fn summary(&self) -> &'static str {
        "proves `IsProp T`, `IsSet T` or `Discrete T` from the parts of `T`, the hypotheses and the lemmas of `L`"
    }
}

impl Tactic for Assumption {
    fn runs(&self) -> Option<Runs> {
        code(&[], Reads::OfTheRest, false)
    }

    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
        ours::assumption(tc, given)
    }

    fn sees_all(&self) -> bool {
        false
    }

    fn shapes(&self) -> &'static [Shape] {
        &A_LIST_OR_NOTHING
    }

    fn always_ends(&self) -> bool {
        true
    }

    fn summary(&self) -> &'static str {
        "proves the goal by its parts from the terms of `L`, the hypotheses and their fields"
    }
}

impl Tactic for Reify {
    fn runs(&self) -> Option<Runs> {
        code(&[], Reads::OfTheRest, false)
    }

    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
        ours::reify(tc, given)
    }

    fn sees_all(&self) -> bool {
        false
    }

    fn shapes(&self) -> &'static [Shape] {
        &A_LIST_OR_NOTHING[..2]
    }

    fn options(&self) -> &'static [Opt] {
        &STEPS_ALONE
    }

    fn summary(&self) -> &'static str {
        "finds the expressions `e` for a record of paths `run … e ≡ t`; `L` names the constructor for atoms"
    }
}

/// The set that lists the kit.
const ARITH: &str = "Prim.Native.Nat.Arith.arith";

/// The `use` line that brings [`ARITH`].
pub(crate) fn the_kits_line() -> Box<Import> {
    let (module, set) = ARITH.rsplit_once('.').expect("a whole name");
    Box::new(Import::of(module, set))
}

impl Tactic for FirstOf {
    fn runs(&self) -> Option<Runs> {
        Some(Runs::FirstOf)
    }

    fn takes_constructors(&self) -> bool {
        false
    }

    fn sees_all(&self) -> bool {
        false
    }

    fn shapes(&self) -> &'static [Shape] {
        &CALLS
    }

    fn summary(&self) -> &'static str {
        "makes the calls of its list in turn, until one finds a proof"
    }
}

impl Tactic for Omega {
    fn passes_over_what_is_open(&self) -> bool {
        true
    }

    fn runs(&self) -> Option<Runs> {
        code(&[], Reads::Applied, false)
    }

    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
        ours::omega(tc, given)
    }

    fn takes_constructors(&self) -> bool {
        false
    }

    fn sees_all(&self) -> bool {
        false
    }

    fn shapes(&self) -> &'static [Shape] {
        &A_LIST_OR_NOTHING
    }

    fn its_own_set(&self) -> Option<&'static str> {
        Some(ARITH)
    }

    fn options(&self) -> &'static [Opt] {
        &STEPS_ALONE
    }

    fn summary(&self) -> &'static str {
        "proves an order or an equation between natural numbers, or `⊥`, from the hypotheses and the facts of `L` by linear arithmetic, and a record, a pair or a function of such part by part"
    }
}

/// `grind`'s bound
static BOUND_OF_GRIND: [Opt; 1] = [Opt {
    default: ours::OF_GRIND[0],
    ..STEPS
}];

impl Tactic for Grind {
    fn runs(&self) -> Option<Runs> {
        code(&[], Reads::OfTheRest, false)
    }

    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
        ours::grind(tc.hands_the_call_on(), given, false)
    }

    fn sees_all(&self) -> bool {
        false
    }

    fn shapes(&self) -> &'static [Shape] {
        &A_LIST_OR_NOTHING
    }

    fn its_own_set(&self) -> Option<&'static str> {
        Some(ARITH)
    }

    fn options(&self) -> &'static [Opt] {
        &BOUND_OF_GRIND
    }

    fn summary(&self) -> &'static str {
        "proves a goal of linear arithmetic, equality, cases of data types and what the lemmas of `L` say of other operations, or gives values at which it fails"
    }
}

impl Tactic for GroundFacts {
    fn runs(&self) -> Option<Runs> {
        code(&[], Reads::OfTheRest, false)
    }

    fn answer(&self, tc: &mut Tc<'_, '_>, given: Given) -> Res<Made> {
        ours::grind(tc.hands_the_call_on(), given, true)
    }

    fn takes_constructors(&self) -> bool {
        false
    }

    fn sees_all(&self) -> bool {
        false
    }

    fn shapes(&self) -> &'static [Shape] {
        &A_LIST_OR_NOTHING
    }

    fn its_own_set(&self) -> Option<&'static str> {
        Some(ARITH)
    }

    fn options(&self) -> &'static [Opt] {
        &BOUND_OF_GRIND
    }

    fn summary(&self) -> &'static str {
        "decides whether the goal follows from the hypotheses and the facts of `L` alone, by equality, constructors, cases and linear arithmetic; it looks for no instance of a lemma"
    }
}

/// What the code of one of antt's own tactics found, by the file that found it: a view over [`antt_elab::matter::ByATactic::as_a`], which a plug-in's author can write for its own enums just so.
/// antt's tactics share code, so the file need not be that of the tactic which was called ([`antt_elab::matter::ByATactic::tactic`]).
#[non_exhaustive]
pub enum Failure<'a> {
    /// of any tactic's call: what antt itself finds while a tactic runs
    OfAnyCall(&'a antt_elab::matter::any_tactic::Finding),
    /// found by the code of `cc.rs`
    Cc(&'a cc::Finding),
    /// found by the code of `grind/`
    Grind(&'a grind::told::Finding),
    /// found by the code of `grw.rs`
    Grw(&'a grw::Finding),
    /// found by the code of `omega.rs`
    Omega(&'a omega::Finding),
    /// found by the code of `rw.rs`, which is `rw`'s and `rw⁻¹`'s
    Rw(&'a rw::Finding),
    /// found by the code of `simp.rs`, which is `simp`'s and `search`'s
    Simp(&'a simp::Finding),
    /// found by the code of `elab/forms/mod.rs`, which several tactics share
    OfSeveral(&'a Finding),
}

/// `by` as one of antt's own enums, whichever it is of. `None`: what a plug-in's tactic found.
pub fn failure(by: &antt_elab::matter::ByATactic) -> Option<Failure<'_>> {
    None.or_else(|| by.as_a().map(Failure::OfAnyCall))
        .or_else(|| by.as_a().map(Failure::Cc))
        .or_else(|| by.as_a().map(Failure::Grind))
        .or_else(|| by.as_a().map(Failure::Grw))
        .or_else(|| by.as_a().map(Failure::Omega))
        .or_else(|| by.as_a().map(Failure::Rw))
        .or_else(|| by.as_a().map(Failure::Simp))
        .or_else(|| by.as_a().map(Failure::OfSeveral))
}

/// The tactics that `Prim` exports, each under its name there.
pub(crate) fn prim() -> [(&'static str, std::sync::Arc<dyn Tactic>); 14] {
    [
        ("assumption", std::sync::Arc::new(Assumption)),
        ("cap", std::sync::Arc::new(Cap)),
        ("cc", std::sync::Arc::new(Cc)),
        ("first_of", std::sync::Arc::new(FirstOf)),
        ("grind", std::sync::Arc::new(Grind)),
        ("grind_qf", std::sync::Arc::new(GroundFacts)),
        ("grw", std::sync::Arc::new(Grw)),
        ("hlevel", std::sync::Arc::new(Hlevel)),
        ("omega", std::sync::Arc::new(Omega)),
        ("reify", std::sync::Arc::new(Reify)),
        ("rw", std::sync::Arc::new(Rw)),
        ("rw⁻¹", std::sync::Arc::new(RwInv)),
        ("simp", std::sync::Arc::new(Simp)),
        ("search", std::sync::Arc::new(Search)),
    ]
}
