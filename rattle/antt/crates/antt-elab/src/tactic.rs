// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The place where a tactic slots in (spec §4.13).
//!
//! A TACTIC is an item of a module that stands for Rust code. To the scope checker it is a row with SHAPES, by which its
//! name takes the items after it at the head of an application ([`Shape`]; `scope/tactic_calls.rs`, `tactic_call`). To the elaborator it is a [`Tactic`]: the core
//! reads all the text of a call, as [`Tactic::runs`] says, and makes of it a closed task. The tactic is a function from that task to a term ([`Tactic::answer`]), which the
//! kernel checks like any other. This is cooltt's cut (`src/core/Tactic.mli`): a rule takes the goal and gives a term, or gives a term and its type, and reads no syntax.
//!
//! A running tactic is handed the call's arguments ([`on_values::Given`]) and one handle ([`on_values::Tc`]), and nothing else of the session. antt's own tactics
//! (`antt_tactics::ours`) go by the same two, and by this trait. `tests/a_tactic_from_outside.rs` does each of these from another crate:
//! - *the goal and the context:* `tc.goal`, `tc.cx`; a variable's type is `tc.m.type_at(cx, level)`, and the variable as a term `tc.var(cx, level)`;
//! - *a term's value, a value's term, a term's type:* `tc.m.eval_in(cx.env, term)`, `tc.m.quote(cx, value)`, `tc.infer(cx, term)`;
//! - *are two types equal, with nothing solved:* `tc.m.conv_ty`; two terms at a type: `tc.m.conv`. Ask it only of what is determined (`tc.m.first_open`, `first_in_term`).
//!   `tc.unify` is for solving blanks. These three tell two elements of an empty type apart by how they are written; `tc.check`, `tc.infer` and `tc.sort` do so only in `tc.by_spelling`;
//! - *an entry of a list:* a name (`tc.definition`, `tc.def`), or a term over what its reading left open (`tc.opened`, `tc.function`). One that was read and does not stand in the answer goes to `tc.dropped`;
//! - *a term of the call that has not been read:* `tc.checked` has it checked now, `tc.rest` after the task.
//!
//! **How a tactic fails.** A run gives a code and fields ([`on_values::No`], [`on_values::Part`]), and no sentence. Nothing is printed until it is known that the refusal stands. Then
//! [`Tactic::finding`] makes DATA of them: a value of an enum that the tactic's own crate declares by [`crate::shaped!`], in the form `pub enum Name of a tactic { … }`, whose doc has the
//! syntax. The author writes the enum and its English ([`crate::matter::Worded`]). The run writes a value of the enum's [`Draft`], so that rustc holds the variant and its fields;
//! [`crate::matter::of_code`] fills the enum from it, and [`At::found`] makes the error.
//! - *What a field may be:* a [`crate::matter::Datum`]. A value or a term to show (`Part::Val`, `Part::Tm`; `Part::Clipped` shows less of it), a piece of the call's text (`Part::Text`), a name
//!   (`Part::Item`, `Part::Name`), a number, a flag. One of a few things: a small enum by `shaped!` (`Part::Word`, `Part::Form`). A row of a list: a struct by `shaped!` (`Part::Row`). Several, perhaps none: `Part::List`, `Part::Absent`.
//! - *The words.* `word` reads its own fields and nothing else, and says the same each time: where messages are audited (debug builds, by default) antt words a finding a second time and
//!   panics if the two differ. antt puts nothing before the sentence: say the tactic's name yourself, as it is exported, whatever name the call wrote. `quoted`, `name` and `term` add no
//!   backticks: write them by `words`. What was found ends with no full stop. What to write instead comes after `advice()`: an imperative, with no capital and no full stop. In one string the
//!   two are joined by `; `. To test the words, check a text and read `error.message.finding()`, as that test file does.
//! - *The kind and the class.* Each variant names both. The KIND is the error's: `TacticRefused`, or `NoProofFound` for a tactic whose whole business is to find a proof and that found none
//!   ([`crate::matter::KindOfATactics`]: the others are there for antt's own tactics). The CLASS says what sort of failure it is, for a caller that does not
//!   know the tactic ([`crate::matter::Class`]).
//! - *What is not determined yet.* Refuse by `No::not_determined`, or with the class `NotDeterminedYet`, and name the blank by `No::about`. `Part::Open` holds the elaborator's words on it.
//! - *Another refusal, held as a field:* the kernel's by `Part::Kernel`, a tactic's by `Part::No`. `word` quotes what it found by [`crate::matter::Wording::what_it_found`], which leaves its advice out.
//! - *A note:* `tc.note`, with a sentence in which `{field}` stands for a field. The field `@kind`, `read-by-others` or `idle-entry`, makes it a note of that kind.
//! - *So that a call which breaks off can say what it was doing:* `tc.doing`. It is told if the call's work meets its ceiling.
//! - `No::in_words` is the poor way, for a tactic that has only words: its caller learns whose failure it is, and no more.
//!
//! **How a host reads it.** It gets errors from what a check gives ([`crate::session::Checked`]: each declaration's `errors`, and `stopped`). `error.message.matter()?.by_a_tactic()` is `Some`
//! for what came through [`At::found`] or `No::in_words`, and for what antt itself finds of a call ([`crate::matter::any_tactic`]: the call's work met its ceiling).
//! [`crate::matter::ByATactic`] gives whose call it was, the class, the code, the typed enum to whoever knows the type (`as_a`; the enum is `#[non_exhaustive]`, so a `match` in another crate
//! than the tactic's has a `_` arm), and the fields by name to whoever does not (`finding().fields(…)`, then [`crate::matter::Datum::data`]; `Option` and `Box` give what they hold, or
//! `Data::Absent`). A term as text: [`crate::matter::ShownTerm::print`]. The report's JSON of it: [`crate::report::matter_json`], after `terms_json`.
//! - As with any matter, ask [`ElabError::reclassed`] first: if later code has classed the error otherwise, the matter no longer says what the error means.
//! - Later code may add to a message. [`crate::message::Message::added`] has what of that is data, each entry a `Datum` like a field. [`crate::message::Message::since`] tells of the rest:
//!   `SaysMore`, and the words hold something that the data do not, so show `error.words()` too; `SaysOther`, and the words go before the matter.
//! - A bound of a tactic's own (`Class::BoundMet`, the ceiling's among them) is a refusal like any other: [`ElabError::at_a_limit`] is false of it. The class alone tells it from a failed search.

use antt_terms::syntax::MetaId;

use crate::elab::error::{ElabError, ElabErrorKind};
use crate::span::Span;

/// What stands at one place after a tactic's name.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Place {
    /// a term: one atom
    Term,
    /// a list: one atom, which is one entry or a parenthesized list of entries; an entry between the parentheses may
    /// begin with the mark [`BACK_MARK`]
    List,
    /// this word, written bare. It is a word only at this place of this shape, and a name everywhere else.
    Word(&'static str),
}

/// A call whose shape begins with this word has no variable of the text in reach, so it goes by its list alone.
pub const ONLY: Place = Place::Word("only");

/// The mark at the head of an entry of a [`Place::List`]: the entry taken the other way.
pub const BACK_MARK: &str = "←";

/// Whether a call is given its type or gives it.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Mode {
    /// The call is checked against the type that it stands at, the goal. Where nothing supplies one it is refused.
    Check,
    /// The call states its own type.
    Synth,
}

/// One way to write a call of a tactic: what follows the name. The call's arguments are the places but for the words, in
/// the order written.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Shape {
    pub places: &'static [Place],
    pub mode: Mode,
    /// What follows the name, with the places named, for messages and hover: `L at h`.
    pub shown: &'static str,
}

impl Shape {
    /// How many arguments a call of this shape has.
    pub fn arity(&self) -> usize {
        (self.places.iter())
            .filter(|p| !matches!(p, Place::Word(_)))
            .count()
    }
}

/// An option of a tactic: a number that a call may give, by this word and a numeral, after its places: `search L depth 7`. A call gives
/// any of its tactic's options, in any order, each at most once. One that it does not give has its default.
///
/// The word is a word only there: after the places of a call of this tactic, written bare, with a numeral after it. It is a name everywhere else, so
/// a lemma may be called `depth`. (`search depth 7` gives the option and has no list; `search (depth) 7` has the list `depth`.) Where the word could
/// also go on from the call, it is refused (spec §4.13).
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Opt {
    /// It reads as one name, with no `◌`.
    pub word: &'static str,
    pub default: u64,
    /// What the number bounds or sets, for hover: "how many lemmas deep a branch may go".
    pub says: &'static str,
}

/// The option that sets a call's ceiling (spec R4.13.11), for any tactic that lists it, be it with another default. Above the default the tactic
/// may be run twice; the second run is handed the default, in longer steps. Another option of that name is the tactic's own.
pub const STEPS: Opt = Opt {
    word: "steps",
    default: antt_tactics::CEILING,
    says: "how many steps its work may take",
};

/// What a call is read by, besides its tactic's shapes: [`Tactic::options`] and [`Tactic::its_own_set`].
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Besides {
    pub options: &'static [Opt],
    pub set: Option<&'static str>,
}

/// Whether `word`, written alone, lexes as one name, and has no argument place: what a tactic's name and an option's word must be.
pub(crate) fn reads_as_one_name(word: &str) -> bool {
    !word.is_empty()
        && word.chars().all(crate::token::is_name_char)
        && !word.contains(antt_text::atoms::HOLE)
        && crate::token::not_a_name(word).is_none()
}

/// What is wrong with `options` as the options of a tactic with these `shapes`, if anything.
pub fn ill_optioned(shapes: &[Shape], options: &[Opt]) -> Option<&'static str> {
    let words_of_shapes = || shapes.iter().flat_map(|s| s.places);
    for (k, o) in options.iter().enumerate() {
        if !reads_as_one_name(o.word) {
            return Some("an option's word must read as one name, with no `◌`");
        }
        if options[..k].iter().any(|earlier| earlier.word == o.word) {
            return Some("two options have one word");
        }
        if words_of_shapes().any(|p| *p == Place::Word(o.word)) {
            return Some("an option's word is also a word of a shape");
        }
    }
    None
}

/// What hover adds to the ways of writing a call, for a tactic with these options: "; then any of `depth n` (how many lemmas deep a branch of the search may go;
/// 5 if it is not given)". Empty if there are none.
pub fn options_shown(options: &[Opt]) -> String {
    let shown: Vec<String> = (options.iter())
        .map(|o| {
            format!(
                "`{} n` ({}; {} if it is not given)",
                o.word, o.says, o.default
            )
        })
        .collect();
    match shown.is_empty() {
        true => String::new(),
        false => format!("; then any of {}", shown.join(", ")),
    }
}

/// What is wrong with `shapes` as the shapes of one tactic, if anything.
///
/// HOW A CALL IS READ: place by place. Where a shape has a word, it goes on if the word stands there with an item for each place
/// still to come, and the shapes without the word drop out; if not, it drops out itself. Then, if an item stands there that does not end the call and a
/// shape that is left has a place for it, the item is taken, and the shapes that have ended drop out. So of the shapes without a
/// word THE LONGEST THAT THE ITEMS FILL is taken: with `L` and nothing, `search x` takes `x` as its list, and
/// `search ∙ x` ends at the `∙`. A name that stands among arguments takes nothing. Where a shape can end and an option stands ([`Opt`]), the places end.
///
/// For that to leave one shape always: a tactic has a shape. A shape has at most one word.
/// At least one shape has no word; each after the first of those is a beginning of
/// the one before it, and shorter; the last may be empty.
/// A shape with a word differs from each later such shape, and from each without a word, first at its word, unless the other is a shorter
/// beginning of it. And the first shape without a word is as long as what stands before any word: where the word is looked
/// for and does not stand, that shape is still there.
pub fn ill_shaped(shapes: &[Shape]) -> Option<&'static str> {
    let has_word = |s: &Shape| s.places.len() != s.arity();
    let (with, without): (Vec<Shape>, Vec<Shape>) = shapes.iter().partition(|s| has_word(s));
    if without.is_empty() {
        return Some("it needs a shape without a word");
    }
    for (k, s) in with.iter().enumerate() {
        if s.places.len() - s.arity() > 1 {
            return Some("a shape has at most one word");
        }
        for later in with[k + 1..].iter().chain(&without) {
            let differ = (s.places.iter().zip(later.places)).find(|(a, b)| a != b);
            let word = s.places.iter().position(|p| matches!(p, Place::Word(_)));
            let begins_it = differ.is_none() && later.places.len() < s.places.len();
            if !matches!(differ, Some((Place::Word(_), _))) && !begins_it {
                return Some(
                    "a shape with a word differs first at its word from each later such shape and from each without a word, unless the other is a shorter beginning of it",
                );
            }
            if Some(without[0].places.len()) < word {
                return Some(
                    "the first shape without a word is at least as long as what stands before the word of any other shape",
                );
            }
        }
    }
    for pair in without.windows(2) {
        if pair[1].places.len() >= pair[0].places.len()
            || !pair[0].places.starts_with(pair[1].places)
        {
            return Some("a shape without a word is a beginning of the one before it, and shorter");
        }
    }
    None
}

/// The position in `shapes` of the shape with exactly these `places`, which is the number that [`crate::build::Group::tactic`] takes, so that a host need not keep that number.
/// `None` if no shape has them. [`ill_shaped`] refuses two shapes with the same places.
pub fn shape_with(shapes: &[Shape], places: &[Place]) -> Option<usize> {
    shapes.iter().position(|shape| shape.places == places)
}

/// The shapes as they are written under the name `written`, for messages: "`rw L at h`, `rw L t` or `rw L`".
pub fn shapes_shown(shapes: &[Shape], written: &str) -> String {
    let shown: Vec<String> = (shapes.iter())
        .map(|s| match s.shown {
            "" => format!("`{written}`"),
            places => format!("`{written} {places}`"),
        })
        .collect();
    match shown.split_last() {
        Some((last, rest)) if !rest.is_empty() => format!("{} or {last}", rest.join(", ")),
        _ => shown.concat(),
    }
}

/// A tactic: Rust code that stands behind an item of a module.
///
/// THE CONTRACT. What a run gives must be a function of its task. So a tactic keeps no state between runs; reads no clock, file or environment; uses only the
/// arguments and ids that this run was handed, and makes up none; decides nothing by the numbers of this run (an id's number or order, an address, a place in the
/// text); hands on every refusal that its handle gave it; catches no limit's unwinding; and does work for words alone only where `tc.stands.seeks` is set. If a tactic
/// breaks this, the kernel's yes is still right, since the kernel checks the finished term; but a check over the cache may then differ from a fresh one.
pub trait Tactic: Send + Sync {
    /// The ways to write a call. They satisfy [`ill_shaped`], which is asked where the tactic's row is entered.
    fn shapes(&self) -> &'static [Shape];

    /// The options that a call may give after its places, in whatever shape it is written. They satisfy [`ill_optioned`], which is asked where
    /// [`ill_shaped`] is. None, unless the tactic says otherwise.
    fn options(&self) -> &'static [Opt] {
        &[]
    }

    /// The whole name of a set that a call is handed without writing it ([`on_values::Given::own`]). A call in a file imports it, as the set's whole path would. If it cannot be had, the file is stopped, but for a call in a probe.
    /// In the set's own library a call has no set, nor has it in a host's term if the host states nothing of that library (of a built-in set: not its module). Else the host is to state the set's module, or a line of the term's scope is to lead to it by rows.
    fn its_own_set(&self) -> Option<&'static str> {
        None
    }

    /// Whether the tactic neither evaluates a term of the call's own goal nor builds on it: it hands it back as it is, refuses, or drops it.
    /// If so, the term may lack that type, since its last comparisons are left to the kernel as they would be in the call's place (spec §4.1).
    fn hands_back_its_proof_unread(&self) -> bool {
        false
    }

    /// Whether a call ends whatever it is given, but for what its goal and its list compute. If so it has no ceiling in steps.
    fn always_ends(&self) -> bool {
        false
    }

    /// Whether a call is a form of the theory, which its text determines as a rule of typing does. If so it never waits for its context (spec §4.13, "Where others read the term").
    fn chooses_nothing(&self) -> bool {
        false
    }

    /// Whether a call is refused while its goal is not determined, before it solves or chooses anything. If so the words of that refusal are left to the tactic, also where others read the term.
    fn asks_for_its_goal(&self) -> bool {
        false
    }

    /// Whether the bare name of a constructor in a list is handed as a name. If not, it is read as a term.
    fn takes_constructors(&self) -> bool {
        true
    }

    /// Whether a call may look at variables that are not in its reach. If not, it is handed only those that something in reach names, and of many
    /// hypotheses at first only those that its text names: it calls `Tc::needs_the_hypotheses` before it reads `Tc::reach`.
    fn sees_all(&self) -> bool {
        true
    }

    /// Whether a call whose goal is no data may go by what is known, once nothing more can be waited for. If not, it is refused while something that it goes by is open.
    fn passes_over_what_is_open(&self) -> bool {
        false
    }

    /// How it is run. `None`: it is no call, since the scope checker makes a form's own node of it.
    fn runs(&self) -> Option<Runs>;

    /// One call, as a closed task. Asked only of [`Runs::Code`]. If it ends in `ours::grind` and tries nothing after that, it says so by
    /// `Tc::hands_the_call_on`; that counts if it has a shape with `only`;
    /// else the courses that are made only where a refusal stands are left out (spec §4.13).
    fn answer(
        &self,
        _tc: &mut on_values::Tc<'_, '_>,
        _given: on_values::Given,
    ) -> on_values::Res<on_values::Made> {
        Err(on_values::No::declined(
            "this tactic's plug-in has no code for a call: report it to the plug-in's authors",
        ))
    }

    /// The refusal of this code, with these fields ([`crate::matter::of_code`], [`At::found`]).
    fn finding(
        &self,
        _code: &str,
        _fields: &[(String, crate::matter::Part)],
        _by: &mut dyn crate::matter::Makes,
        _at: At,
    ) -> Option<ElabError> {
        None
    }

    /// One line for hover: what a call does.
    fn summary(&self) -> &'static str;
}

pub use antt_tactics as on_values;
pub use antt_tree::call::Reads;
pub use antt_tree::finding::Kind;

/// A type of [`crate::shaped!`]'s as a running tactic writes it: the same variants and fields, each field a [`on_values::Part`]. Of `pub enum Name of a tactic`,
/// `Draft::<Name>::Variant { … }.at(place)` is the refusal, with its code, kind and class; of a small enum or a struct, `.part()` is the field. The TYPE of a field is not held: a part of which the field cannot be made leaves the refusal untold.
pub type Draft<T> = <T as Drafted>::Draft;

#[doc(hidden)]
pub trait Drafted {
    type Draft;
}

#[doc(hidden)]
#[macro_export]
macro_rules! drafted {
    (@enum $name:ident; $($variant:ident $({ $($field:ident),+ })?),+; $($makes:tt)+) => {
        #[allow(dead_code, clippy::large_enum_variant, clippy::enum_variant_names)]
        const _: () = {
            use $crate::tactic::on_values as v;
            pub enum Draft {
                $($variant $({ $($field: v::Part),+ })?),+
            }
            impl $crate::tactic::Drafted for $name {
                type Draft = Draft;
            }
            impl Draft {
                $($makes)+
            }
        };
    };
    ($name:ident; $($variant:ident = $code:literal in $kind:ident, $class:ident $({ $($field:ident),+ })?),+) => {
        $crate::drafted!(@enum $name; $($variant $({ $($field),+ })?),+;
            #[inline]
            pub fn at(self, at: v::Place) -> ::std::boxed::Box<v::No> {
                match self {
                    $(Draft::$variant $({ $($field),+ })? => v::No::new(v::Kind::$kind, v::Class::$class, $code, at) $($(.with(stringify!($field), $field))+)?,)+
                }
            }
        );
    };
    ($name:ident; $($variant:ident $({ $($field:ident),+ })?),+) => {
        $crate::drafted!(@enum $name; $($variant $({ $($field),+ })?),+;
            #[inline]
            pub fn part(self) -> v::Part {
                match self {
                    $(Draft::$variant $({ $($field),+ })? => v::Part::Form(stringify!($variant), ::std::vec![$($((stringify!($field), $field)),+)?]),)+
                }
            }
        );
    };
    (struct $name:ident { $($field:ident),+ }) => {
        #[allow(dead_code, clippy::large_enum_variant, clippy::enum_variant_names)]
        const _: () = {
            use $crate::tactic::on_values as v;
            pub struct Draft {
                $(pub $field: v::Part),+
            }
            impl $crate::tactic::Drafted for $name {
                type Draft = Draft;
            }
            impl Draft {
                #[inline]
                pub fn part(self) -> v::Part {
                    v::Part::Row(::std::vec![$((stringify!($field), self.$field)),+])
                }
            }
        };
    };
}

/// How a tactic is run: the core reads all text, and the code is a function of a closed task.
pub enum Runs {
    /// a list of calls, which are made in turn until one finds a proof
    FirstOf,
    /// the cap of an element of a composite type
    Cap,
    /// two terms: the first is tried, and the second is read if a call in the first finds nothing
    OrElse,
    /// [`Tactic::answer`]
    Code {
        /// Of each shape's term places, whether each states its type and is read before the run. Else it is read if the run asks for it.
        subjects: &'static [&'static [bool]],
        reads: Reads,
        /// its match solves the blanks of entries
        matches: bool,
        /// a text for which it has not asked is not read; else it is inferred, and put to the kernel
        leaves_unread: bool,
    },
}

impl Runs {
    /// It reads each text when it asks for it, but for these.
    pub const fn asking(subjects: &'static [&'static [bool]]) -> Option<Runs> {
        let (reads, matches, leaves_unread) = (Reads::OnDemand, false, false);
        Some(Runs::Code {
            subjects,
            reads,
            matches,
            leaves_unread,
        })
    }
}

/// The place in the text at which a refusal stands.
#[derive(Copy, Clone)]
pub struct At(pub(crate) Span);

impl At {
    /// An error of the kind `kind` at this place; [`ElabErrorKind::TacticRefused`] if no other fits. What says that a limit was met,
    /// that the kernel refused or that another declaration failed is the elaborator's alone to say. The message is shown as it
    /// is: the tactic's name is not put before it. A new tactic fails by [`At::found`].
    pub fn error(
        self,
        kind: ElabErrorKind,
        message: impl Into<crate::message::Message>,
    ) -> ElabError {
        ElabError::new(kind, self.0, message)
    }

    /// The error of what the tactic's code has found, at this place: its kind and its words are the finding's. Whose call it was is said by the elaborator.
    pub fn found(self, finding: impl crate::matter::OfATactic) -> ElabError {
        ElabError::of(self.0, crate::matter::Matter::of_a_tactic(finding))
    }

    /// The second form of [`At::found`]: `error`, one that the elaborator answered the tactic with, told anew as the tactic's own failure. `finding` is given its message, whole, to hold as a
    /// field ([`crate::matter::HeldMessage`]; its `word` says it by [`crate::matter::Wording::held`]), and what it gives is the error's matter from here on: the kind and the words are that
    /// finding's. All else stays the error's ([`ElabError::told_anew`]): its place, and the unknown that it waits for, so that a call which could wait still can.
    pub(crate) fn told_anew<F: crate::matter::OfATactic>(
        error: ElabError,
        finding: impl FnOnce(crate::matter::HeldMessage) -> F,
    ) -> ElabError {
        error.told_anew(|held| crate::matter::Matter::of_a_tactic(finding(held)))
    }

    /// The third form of [`At::found`], for a finding that shows a value with unknowns in it: `finding` is given the clause that says whose they are, as data, to
    /// hold as a field; its `word` says it by [`crate::matter::Wording::clause`], after the sentence that shows the value. The error carries the places that the clause names.
    pub(crate) fn found_with<F: crate::matter::OfATactic>(
        self,
        legend: crate::elab::error::Legend,
        finding: impl FnOnce(crate::matter::reason::Reason) -> F,
    ) -> ElabError {
        legend.finds(self.0, |whose| {
            crate::matter::Matter::of_a_tactic(finding(whose))
        })
    }

    /// The fourth form of [`At::found`], for a finding that something's type is an open unknown: `finding` is given which unknown it is and what decides it, to hold as a
    /// field. The error is about that unknown, so that the call can wait for it, and carries the place where it was introduced.
    pub(crate) fn found_about<F: crate::matter::OfATactic>(
        self,
        unknown: Unknown,
        finding: impl FnOnce(Box<crate::matter::clauses::Undetermined>) -> F,
    ) -> ElabError {
        let Unknown { meta, is, place } = unknown;
        self.found(finding(is))
            .about(meta)
            .with_related(vec![place])
    }
}

/// An open unknown, shut: which it is, what decides it, and where it was introduced. [`At::found_about`] takes it.
pub(crate) struct Unknown {
    pub(crate) meta: MetaId,
    pub(crate) is: Box<crate::matter::clauses::Undetermined>,
    pub(crate) place: crate::elab::error::Related,
}

/// The kernel's refusal of a question that a tactic asked, apart: where it stands, the kernel's words, and the clause on the variables that those words show and the text at
/// the place cannot write.
#[derive(Clone)]
pub(crate) struct KernelSaid {
    pub(crate) at: At,
    pub(crate) said: crate::message::Parts,
    pub(crate) whose: crate::elab::error::Legend,
}

impl KernelSaid {
    /// [`At::found`] for a finding that quotes the kernel's refusal. The error stands at the place of the kernel's, and names the places that the clause on its variables names.
    pub fn found<F: crate::matter::OfATactic>(
        self,
        finding: impl FnOnce(crate::matter::clauses::KernelsRefusal) -> F,
    ) -> ElabError {
        use crate::matter::{NotYet, Outstanding};
        let sentence = NotYet::of(Outstanding::SentenceOfTheKernel, self.said);
        self.at.found_with(self.whose, |whose| {
            finding(crate::matter::clauses::KernelsRefusal { sentence, whose })
        })
    }
}

/// What a tactic is doing, noted for the refusal that a limit raises meanwhile. It owns what it holds: the
/// note outlives the task. Its words are asked for only once a limit has struck.
pub(crate) trait Doing: std::fmt::Debug {
    /// The words after "it stopped while deciding".
    fn what(&self) -> String;
    /// What that costs and the ways round it, for the end of the message.
    fn about(&self) -> String;
}

/// The least room of a print of which only the beginning is wanted.
pub(crate) const A_BEGINNING: usize = 1_024;

/// A form of the kernel's that binds nothing, under a name of `Prim`, or a connective of `Prim.Cof`. It is read as a tactic's call is, and the scope checker makes the form's own node of it.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Former {
    V,
    Vin,
    Vproj,
    InS,
    OutS,
    /// The connectives of cofibrations, which are written between or before their parts: the scope checker reads them in a way of their own.
    And,
    Or,
    Forall,
}

/// The shape of each [`Former`], in the order of its variants.
static FORMERS: [[Shape; 1]; 8] = {
    const fn of(places: &'static [Place], mode: Mode, shown: &'static str) -> [Shape; 1] {
        [Shape {
            places,
            mode,
            shown,
        }]
    }
    const T: Place = Place::Term;
    [
        of(&[T, T, T, T], Mode::Synth, "r A B e"),
        of(&[T, T, T], Mode::Check, "r a b"),
        of(&[T, T, T], Mode::Synth, "r v e"),
        of(&[T], Mode::Check, "a"),
        of(&[T], Mode::Synth, "t"),
        of(&[T, T], Mode::Synth, "(between two cofibrations)"),
        of(&[T, T], Mode::Synth, "(between two cofibrations)"),
        of(&[T], Mode::Synth, "i. φ"),
    ]
};

impl Former {
    /// Each under its name in `Prim`.
    pub(crate) const ALL: [(&'static str, Former); 8] = [
        ("V", Former::V),
        ("vin", Former::Vin),
        ("vproj", Former::Vproj),
        ("in_s", Former::InS),
        ("out_s", Former::OutS),
        ("∧", Former::And),
        ("∨", Former::Or),
        ("∀", Former::Forall),
    ];

    pub(crate) fn is_a_connective(self) -> bool {
        matches!(self, Former::And | Former::Or | Former::Forall)
    }

    /// The one whose shapes these are.
    pub(crate) fn of(shapes: &'static [Shape]) -> Option<Former> {
        (Former::ALL.into_iter().map(|(_, f)| f)).find(|f| std::ptr::eq(f.shapes(), shapes))
    }
}

impl Tactic for Former {
    fn runs(&self) -> Option<Runs> {
        None
    }

    fn shapes(&self) -> &'static [Shape] {
        &FORMERS[*self as usize]
    }

    fn summary(&self) -> &'static str {
        match self {
            Former::V => {
                "the type that is `A` at `r = 0` and `B` at `r = 1`, for an equivalence `e`"
            }
            Former::Vin => "an element of `V r A B e`",
            Former::Vproj => "the element of `B` under an element `v` of `V r A B e`",
            Former::InS => {
                "an element of `A` as one of a subtype `A [ φ ↦ u ]`: antt puts it in, and one does not write it"
            }
            Former::OutS => {
                "an element of a subtype `A [ φ ↦ u ]` as one of `A`: antt puts it in, and one does not write it"
            }
            Former::And => "the cofibration that holds where both do",
            Former::Or => "the cofibration that holds where either does",
            Former::Forall => "the cofibration that holds where `φ` does at every `i`",
        }
    }
}

/// Whether `Prim` has a tactic, or a form that is read as one, under `name`. The kernel knows no such item.
pub(crate) fn is_the_preludes(name: &str) -> bool {
    crate::session::prim_tactics().any(|it| it.0 == name)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `Prim`'s tactics: a name lexes as one name run, is no reserved word and repeats nowhere, and the shapes are well made.
    #[test]
    fn prims_tactics_are_well_made() {
        let all: Vec<_> = crate::session::prim_tactics().collect();
        for (name, tactic) in &all {
            assert!(
                !name.is_empty()
                    && name.chars().all(crate::token::is_name_char)
                    && !name.chars().all(|c| c.is_ascii_digit())
                    && !name.starts_with('?')
                    && !name.starts_with("--"),
                "the tactic's name `{name}` does not lex as one name run"
            );
            assert!(
                crate::token::Rw::lookup(name).is_none(),
                "the tactic's name `{name}` is a reserved word"
            );
            assert_eq!(all.iter().filter(|(n, _)| n == name).count(), 1, "{name}");
            assert_eq!(ill_shaped(tactic.shapes()), None, "{name}");
            assert_eq!(
                ill_optioned(tactic.shapes(), tactic.options()),
                None,
                "{name}"
            );
        }
    }

    /// An option's word is one that a call can write.
    #[test]
    fn an_options_word_reads_as_one_name() {
        let ill = |word: &'static str| {
            ill_optioned(
                &[],
                &[Opt {
                    word,
                    default: 0,
                    says: "",
                }],
            )
        };
        for word in ["", "7", "two words", "a.b", "let", "?x", "a◌b"] {
            assert!(ill(word).is_some(), "{word:?}");
        }
        assert_eq!(ill("depth"), None);
    }

    /// What [`ill_shaped`] takes and what it refuses: each of the latter is a table on which the scope checker's reading of a
    /// call could be left with no shape, or with two.
    #[test]
    fn ill_made_shapes_are_told() {
        const fn shape(places: &'static [Place]) -> Shape {
            Shape {
                places,
                mode: Mode::Check,
                shown: "",
            }
        }
        use Place::{List, Term, Word};
        for good in [
            &[shape(&[List, Word("at"), Term]), shape(&[List, Term])][..],
            &[shape(&[List])],
            &[shape(&[])],
            &[shape(&[List]), shape(&[])],
            &[shape(&[List, Term]), shape(&[List]), shape(&[])],
            &[shape(&[List, Term]), shape(&[])],
            &[shape(&[List, Word("at"), Term]), shape(&[List])],
            &[shape(&[List, Word("at"), Term]), shape(&[List]), shape(&[])],
            &[shape(&[Word("at"), Term]), shape(&[])],
            &[shape(&[List, Term]), shape(&[List, Word("at"), Term])],
            &[shape(&[Word("at")]), shape(&[])],
            &[shape(&[Word("at"), Term]), shape(&[Word("at")]), shape(&[])],
            &[
                shape(&[List, Word("at"), Term]),
                shape(&[List, Term]),
                shape(&[]),
            ],
        ] {
            assert_eq!(ill_shaped(good), None, "{good:?}");
        }
        let shown = |shown| Shape {
            shown,
            ..shape(&[])
        };
        assert_eq!(
            shapes_shown(&[shown("L"), shown("")], "search"),
            "`search L` or `search`"
        );
        assert_eq!(
            ill_shaped(&[shape(&[List, Word("at"), Term]), shape(&[Term])]),
            Some(
                "a shape with a word differs first at its word from each later such shape and from each without a word, unless the other is a shorter beginning of it"
            )
        );
        for bad in [
            &[][..],
            &[shape(&[Word("at")])],
            &[shape(&[Word("at")]), shape(&[Word("at"), Term]), shape(&[])],
            &[shape(&[List, Term]), shape(&[Term])],
            &[shape(&[]), shape(&[])],
            &[shape(&[]), shape(&[List])],
            // (the word stands past the end of every shape without one: `foo x` would be left with no shape)
            &[shape(&[List, Word("at"), Term]), shape(&[])],
            &[shape(&[Term, Word("at"), Term]), shape(&[])],
            &[shape(&[List, Term, Word("at"), Term]), shape(&[List])],
            &[shape(&[List, Word("at"), Term])],
            &[shape(&[List, Term]), shape(&[List, Term])],
            &[shape(&[List]), shape(&[List, Term])],
            &[
                shape(&[List, Word("at"), Term, Word("by"), Term]),
                shape(&[List, Term]),
            ],
            &[shape(&[Term, Word("at"), Term]), shape(&[List, Term])],
        ] {
            assert!(ill_shaped(bad).is_some(), "{bad:?}");
        }
    }
}
