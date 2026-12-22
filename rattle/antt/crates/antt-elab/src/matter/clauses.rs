// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Clauses that findings of more than one kind hold, and that are no part of a reason ([`super::reason`]). This file is the home of no kind.

use super::reason::{Reason, StandsFor};
use super::{MetaName, NamedItem, NotYet, ShownLevel, ShownTerm, Worded, Wording};
use crate::elab::error::LimitMet;

shaped! {
/// One of the three sorts that may only be a binder's domain. None of them is a type.
pub enum BinderSort {
    /// `𝕀`, the interval
    Interval,
    /// `𝔽`, the cofibrations
    Cofibrations,
    /// `[φ]`, the proofs of a cofibration
    Proofs,
}
}

shaped! {
/// What a tube or a face was written under (`unify::Former`).
pub enum Former {
    /// an `hcom`, whose parts are tubes
    Hcom,
    /// a `com`, whose parts are tubes
    Com,
    /// a system, whose parts are faces
    System,
    /// a cubical subtype, whose parts are faces
    Subtype,
    /// an extension type, whose parts are faces
    ExtensionType,
    /// no former: a term at `[φ ∨ ψ] → A`, which is elaborated once in each branch
    PartialElement,
}
}

impl Former {
    /// "an `hcom`", "a system": with its article.
    pub(super) fn with_article(&self, to: &mut Wording) {
        to.words(match self {
            Former::Hcom => "an `hcom`",
            Former::Com => "a `com`",
            Former::System => "a system",
            Former::Subtype => "a cubical subtype",
            Former::ExtensionType => "an extension type",
            Former::PartialElement => "a partial element",
        });
    }

    /// What one of its parts is called.
    pub(super) fn part(&self, to: &mut Wording) {
        to.words(match self {
            Former::Hcom | Former::Com => "tube",
            Former::System | Former::Subtype | Former::ExtensionType => "face",
            Former::PartialElement => "part",
        });
    }
}

shaped! {
/// How a binder is written that is not explicit.
pub enum NotExplicit {
    /// `{x : A}`
    Implicit,
    /// `⦃x : A⦄`
    Instance,
    /// `[φ]`, the proofs of a cofibration
    Proofs,
}
}

shaped! {
/// What alone makes a type a pretype, where that is functions from `𝕀`: the refusal then says how the type of lines is written (`elab::only_lines`).
pub enum OnlyLines {
    /// functions from `𝕀`
    Lines,
    /// functions from `𝕀` into a subtype with no faces
    LinesIntoASubtypeWithNoFaces,
}
}

shaped! {
/// The operator of a section, where antt holds its name, `◌+◌`: a `mod _` parameter's it does not. Said as "`◌+◌`", or as "this operator".
pub struct Operator(pub Option<NamedItem>);
}

shaped! {
/// A metavariable that is not determined yet, and that a refusal is about: `?3 (the implicit argument {A} of `f`)`. (It has no line and column: some of these refusals are
/// caught, and the check waits, so they are made in right texts too, and a line and a column are read off the whole text.)
pub struct Open {
    pub shown_as: MetaName,
    pub stands_for: StandsFor,
    /// the text that it was introduced for; at a ticket, where a host built it: read it with `Span::placed`
    pub introduced_at: crate::span::Span,
}
}

shaped! {
/// A type that is, or waits for, a metavariable not determined yet, with what decides it (`Elab::undetermined_as_data`).
pub struct Undetermined {
    pub which: Open,
    /// what it waits for, if it stands in for a term that waits for its type
    pub waits_for: Option<Open>,
    /// the edit that decides it, or what it waits for
    pub decided_by: NotYet,
}
}

shaped! {
/// The kernel's refusal of something that a tactic built, as the tactic's own finding quotes it ([`crate::tactic::KernelSaid::found`]).
pub struct KernelsRefusal {
    /// the kernel's sentence
    pub sentence: NotYet,
    /// whose the variables and unknowns are that the sentence shows and the text at the place cannot write
    pub whose: Reason,
}
}

shaped! {
/// The first thing in a term that is not determined yet (`meta::Undetermined`).
pub enum FirstOpen {
    /// a metavariable
    Metavariable { which: Box<Open> },
    /// a level metavariable
    Level {
        shown_as: MetaName,
        stands_for: NotYet,
        /// the text that it was introduced for; at a ticket, where a host built it: read it with `Span::placed`
        introduced_at: crate::span::Span,
    },
}
}

/// The advice of a refusal of a tuple pattern at a record.
pub(super) fn a_record_is_taken_apart_so(to: &mut Wording) {
    to.advice().words(
        "bind a name and project its fields, or write a record's pattern, `record { f = a; .. }`",
    );
}

/// After a record type has been quoted: the labels of all its fields. `wanted`: as for [`labels`].
pub(super) fn its_fields_are(to: &mut Wording, fields: &[NamedItem], wanted: Option<&NamedItem>) {
    match fields.is_empty() {
        true => to.words(" — it has no fields"),
        false => labels(to.words(" — its fields are "), fields, wanted),
    };
}

/// " (did you mean `f`?)", where `f` is the one of `fields` that is strictly nearest to `wanted`, if there is one.
pub(super) fn the_nearest_field(to: &mut Wording, fields: &[NamedItem], wanted: &NamedItem) {
    let labels = fields.iter().map(|field| (field.spelled(), field));
    if let Some((_, _, field)) = crate::nearest::nearest(wanted.spelled(), labels) {
        to.words(" (did you mean `").name(field).words("`?)");
    }
}

/// The labels of `fields`. `wanted`: the label that the refusal is about. Of many fields only those are then listed whose labels begin most like it.
pub(super) fn labels<'w>(
    to: &'w mut Wording,
    fields: &[NamedItem],
    wanted: Option<&NamedItem>,
) -> &'w mut Wording {
    const MOST: usize = 40;
    let mut listed: Vec<&NamedItem> = fields.iter().collect();
    if let Some(wanted) = wanted.filter(|_| fields.len() > MOST) {
        let alike = |field: &&NamedItem| {
            let pairs = field.spelled().chars().zip(wanted.spelled().chars());
            std::cmp::Reverse(pairs.take_while(|(a, b)| a == b).count())
        };
        listed.sort_by_key(alike);
        listed.truncate(MOST);
    }
    to.list(&listed, ", ", |to, field| {
        to.words("`").name(field).words("`");
    });
    if listed.len() < fields.len() {
        let more = (fields.len() - listed.len()) as u64;
        to.words(", and ").number(more).words(" more");
    }
    to
}

/// `n` names of dimensions for a message's example: `i j k i3 …`.
pub(super) fn dimension_names(to: &mut Wording, n: usize) {
    for x in 0..n {
        if x > 0 {
            to.words(" ");
        }
        match x {
            0 => to.words("i"),
            1 => to.words("j"),
            2 => to.words("k"),
            _ => to.words("i").number(x as u64),
        };
    }
}

impl Worded for FirstOpen {
    fn word(&self, to: &mut Wording) {
        match self {
            FirstOpen::Metavariable { which } => {
                to.clause(&**which);
            }
            FirstOpen::Level {
                shown_as,
                stands_for,
                ..
            } => {
                to.meta(shown_as).words(" (").not_yet(stands_for).words(")");
            }
        }
    }
}

impl Worded for Operator {
    fn word(&self, to: &mut Wording) {
        match &self.0 {
            Some(named) => to.words("`").name(named).words("`"),
            None => to.words("this operator"),
        };
    }
}

impl Worded for OnlyLines {
    fn word(&self, to: &mut Wording) {
        to.words(crate::elab::only_lines_in_words(Some(self)));
    }
}

impl Worded for Open {
    fn word(&self, to: &mut Wording) {
        to.meta(&self.shown_as)
            .words(" (")
            .clause(&self.stands_for)
            .words(")");
    }
}

impl Undetermined {
    /// " — it depends on ?1 (…)", after what was found.
    pub fn which_it_is(&self, to: &mut Wording) {
        to.words(" — it depends on ");
        self.which(to);
    }

    /// "?1 (…)", and what it waits for, if for anything.
    pub(super) fn which(&self, to: &mut Wording) {
        to.clause(&self.which);
        if let Some(other) = &self.waits_for {
            to.words(", which waits for ").clause(other);
        }
    }

    /// The advice, whole: what decides it.
    pub(super) fn decides(&self, to: &mut Wording) {
        to.advice().not_yet(&self.decided_by);
    }

    /// Opens the advice: what decides it, and ", or " before what the finding itself advises.
    pub fn or_else(&self, to: &mut Wording) {
        to.advice().not_yet(&self.decided_by).words(", or ");
    }
}

impl KernelsRefusal {
    /// The kernel's sentence.
    pub fn sentence(&self, to: &mut Wording) {
        to.not_yet(&self.sentence);
    }

    /// The clause on what the sentence shows, and what joins the next sentence to it: a dash, or a full stop where there is no clause. (The clause goes before a motive or a line, which may be
    /// long: every surface cuts a long message at its end.)
    pub fn whose_and_then(&self, to: &mut Wording) {
        to.clause(&self.whose).words(match self.whose.0.is_empty() {
            true => ". ",
            false => " — ",
        });
    }
}

shaped! {
/// The names under which a refusal's terms show induction hypotheses that no pattern has named. No text names one, so a term that shows one does not paste back.
pub struct UnnamedHypotheses(pub Vec<NamedItem>);
}

impl Worded for UnnamedHypotheses {
    /// " (`h` is the induction hypothesis of a field whose pattern leaves it unnamed)"; nothing, if there is none.
    fn word(&self, to: &mut Wording) {
        let ticked = |to: &mut Wording, h: &NamedItem| {
            to.words("`").name(h).words("`");
        };
        match &self.0[..] {
            [] => {}
            [h] => {
                to.words(" (");
                ticked(to, h);
                to.words(
                    " is the induction hypothesis of a field whose pattern leaves it unnamed)",
                );
            }
            [first @ .., last] => {
                to.words(" (").list(first, ", ", ticked).words(" and ");
                ticked(to, last);
                to.words(" are induction hypotheses of fields whose patterns leave them unnamed)");
            }
        }
    }
}

shaped! {
/// A comparison had failed, so that the refusal's kind and place were known, and a limit was met while antt made the two sides ready to print: so they are not shown.
pub struct PrintingMetALimit {
    /// the steps of the task within which the comparison had failed
    pub failed_within: u64,
    /// the limit, of which its own sentence is said
    pub met: LimitMet,
}
}

impl PrintingMetALimit {
    /// `on_a_face`: the two sides are values, which were compared on a face; else they are types.
    pub(super) fn word(&self, to: &mut Wording, on_a_face: bool) {
        let both = |to: &mut Wording| {
            to.words(match on_a_face {
                true => "values",
                false => "types",
            });
        };
        to.words(" antt met a limit while it made the two ");
        both(to);
        to.words(" ready to print, so they are not shown (the comparison had failed within ")
            .number(self.failed_within)
            .words(" steps). No larger limit admits the declaration; a larger one only lets this refusal show both ");
        both(to);
        to.words(".");
        if on_a_face {
            to.words(" Look at that face.");
        }
        to.words(" The limit, whose own advice serves only to see the two ");
        both(to);
        to.words(": ").limit_met(self.met);
    }
}

shaped! {
/// Binders that no text binds at the refusal's place, beneath which all its terms stand.
pub struct Beneath(pub Vec<UnwrittenBinder>);
}

shaped! {
/// A binder that no text binds at the refusal's place.
pub struct UnwrittenBinder {
    /// as antt prints the variable
    pub name: NamedItem,
    /// whether it is a dimension
    pub dimension: bool,
}
}

impl Worded for Beneath {
    /// "beneath `n (i : 𝕀)`, "
    fn word(&self, to: &mut Wording) {
        to.words("beneath `")
            .list(&self.0, " ", |to, binder| {
                match binder.dimension {
                    true => to.words("(").name(&binder.name).words(" : 𝕀)"),
                    false => to.name(&binder.name),
                };
            })
            .words("`, ");
    }
}

shaped! {
/// What is said of a comparison that had to wait for a metavariable, and failed once that was solved, or when it was run again at the end of the declaration. The finding that holds this has
/// the solver's reason alone as its own `reason`: what follows is said after a remark on the wait, each as a passage of its own.
pub struct Waited {
    /// what the metavariables that the sentence shows stand for, and which variables it shows that the text cannot name
    pub shown: Reason,
    /// the definitions among the terms shown that stand by their signatures alone, or do not unfold here
    pub holed: Reason,
}
}

shaped! {
/// The two sides of a comparison that had to wait, as the solver recorded them: either way round.
pub struct PairThatWaited {
    /// the binders that conversion went under on its way to the pair, if one of them stands in the pair
    pub beneath: Option<Box<Beneath>>,
    pub sides: SidesThatWaited,
}
}

shaped! {
/// What was compared.
pub enum SidesThatWaited {
    /// two terms, or two types
    Values { left: ShownTerm, right: ShownTerm },
    /// two universe levels
    Levels { left: ShownLevel, right: ShownLevel },
    /// the universe of a metavariable's solution, and the universe that it must lie in
    Universe {
        /// the metavariable
        of: MetaName,
        /// the level of the universe that is wanted
        level: ShownLevel,
    },
}
}

impl Worded for PairThatWaited {
    /// "beneath `n`, `l` ≟ `r`"
    fn word(&self, to: &mut Wording) {
        if let Some(beneath) = &self.beneath {
            to.clause(&**beneath);
        }
        match &self.sides {
            SidesThatWaited::Values { left, right } => {
                to.words("`")
                    .term(left)
                    .words("` ≟ `")
                    .term(right)
                    .words("`");
            }
            SidesThatWaited::Levels { left, right } => {
                to.words("`")
                    .level(left)
                    .words("` ≟ `")
                    .level(right)
                    .words("`");
            }
            SidesThatWaited::Universe { of, level } => {
                to.words("the universe of ")
                    .meta(of)
                    .words("'s solution ≟ ");
                super::reason::universe(to, level);
            }
        }
    }
}

impl PairThatWaited {
    /// What `reason`, the solver's, says beyond naming this pair's own two levels over again, if that is how it opens: the sentence has just shown the two, and says them once.
    pub(super) fn said_once<'r>(
        &self,
        reason: &'r Reason,
    ) -> Option<&'r [super::reason::LevelShown]> {
        match &self.sides {
            SidesThatWaited::Levels { left, right } => reason.of_these_levels_alone(left, right),
            _ => None,
        }
    }
}
