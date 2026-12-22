// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The clauses that a refusal quotes after its own sentence (`elab::error::Legend`): why the solver answered "different", what each metavariable that the sentence shows stands for,
//! which variables it shows that the text cannot name, which definitions stand by their signatures alone. No kind's home: a finding of any kind may hold a [`Reason`] as a field.

use super::{MetaName, NamedItem, NotYet, Quoted, ShownLevel, Worded, Wording};
use crate::message::Place;

shaped! {
/// The clauses of a reason, in the order in which they are said. None of them is empty. The first opens with a dash, and each further one is joined by a semicolon, so that they read
/// as one passage (`Legend::then`).
pub struct Reason(pub Vec<Clause>);
}

shaped! {
/// One clause of a reason.
pub enum Clause {
    /// why the solver answered "different": a fact that no later information can change (`Elab::because`)
    WhyDifferent { why: Box<Solvers> },
    /// what the metavariables that the sentence shows stand for, and where each written `_` whose value it shows got that value (`Elab::whose_blanks`). ALL of them: the words stop
    /// at four and at three, and say how many more there are.
    WhatIsShown { shown: Vec<Shown>, decided: Vec<Decided> },
    /// the variables that the sentence's terms show and that the text cannot name where the refusal stands
    NotInScope { variables: Vec<Unnamed> },
    /// the definitions behind the refusal's terms that were admitted without their bodies, since they or their `mutual` blocks have holes: a hint that may not bear. `refused`: the body of one of them was refused
    StandBySignature {
        definitions: Vec<NamedItem>,
        refused: bool,
    },
    /// The definitions that do not unfold where the refusal was made, with what to do about each sort of them: up to four hints that may not bear, one of them on proofs that `omega` found (`Elab::shut_among`). They are
    /// those among the refusal's terms; or, where its terms were not written out, those that the declaration's text has mentioned so far.
    DoNotUnfold {
        /// those that this module may unfold, in the order in which they are told. Two that read alike (one name from two modules) are told once, and both are here
        may_be_unfolded: Vec<Shut>,
        /// the same by their whole names, in the order in which they were met: what a trial run adds to the `unfolding` line
        a_trial_unfolds: Vec<NamedItem>,
        /// the refusal stands in a function's body, where an `unfolding` line helps; else in a signature or a `data` or `record` declaration
        in_a_body: bool,
        /// operations of native extensions, which nobody can mark, by their modules
        native: Vec<OfAModule>,
        /// which laws to rewrite those by, if there are any
        laws: Option<NativeLaws>,
        /// those that this module may not unfold, by the modules that declare them
        barred: Vec<OfAModule>,
    },
    /// The definition that a type, or a value, waits on, which a computation has come to: a hint that may not bear (`Elab::waits_on`).
    WaitsOn {
        /// what waits on it
        of: Waits,
        definition: NamedItem,
        remedy: Remedy,
        /// this module may unfold it, so a trial run can try
        a_trial_unfolds_it: bool,
    },
    /// a stuck constant among the refusal's terms that an `unfold … in` stands for: a hint that may not bear.
    ConstantOfAForm {
        /// the constant, or the `let` by which the terms show it
        named: NamedItem,
        by_a_let: bool,
        /// the definitions that must unfold for it to compute where the refusal was made, which a trial run adds to the `unfolding` line
        waits_for: Vec<NamedItem>,
    },
    /// Another module's `abbrev` that has an `unfolding` line and does not unfold where the refusal was made, though this module may unfold all that it waits for: a hint that may not bear.
    AbbreviationWithALine {
        named: NamedItem,
        /// the definitions that must unfold for it to unfold there, which a trial run adds to the `unfolding` line
        waits_for: Vec<NamedItem>,
        /// one of those is named through this module, so the name serves only if the module passes it on as `unfoldable`
        passed_on_by: Option<NamedItem>,
        /// the refusal stands in a function's body, where an `unfolding` line helps; else in a signature or a `data` or `record` declaration
        in_a_body: bool,
    },
    /// What the kinds of the two types of a mismatch suggest: a hint that may not bear (`Elab::what_the_two_types_suggest`).
    OfTheseKinds { kinds: Kinds },
    /// The first argument in which the two types of a mismatch differ is, in the expected one, an implicit argument that an earlier text has decided: a hint that may not bear.
    DecidedEarlier {
        implicit: StandsFor,
        /// that text, abridged
        by: Quoted,
        /// that argument is an end of a path
        an_end: bool,
        /// that text is headed by the bare name of a constructor of a block around: its whole path
        whole: Option<Quoted>,
    },
    /// a clause that is not converted yet
    InWords { said: NotYet },
}
}

shaped! {
/// The kinds of the type that a term has and of the one that is expected of it ([`Clause::OfTheseKinds`]).
pub enum Kinds {
    /// An order between native numbers is expected; or an equation with a variable, where it or the term's own has an operation on them at an end; or `⊥`, of a term that proves an order or such an equation.
    AFactAboutNumbers {
        /// the term proves an equation, and none is expected
        an_equation_for_none: bool,
    },
    /// a function type is expected, and the term's type is none
    NoFunctionForAFunction,
    /// the term has a function type, and none is expected
    AFunctionForNone,
    /// one of the two is a path type, and the other the prelude's `Id`
    APathAndAnId,
    /// a path type is expected, and the term's type is no extension type
    NoProofForAnEquation,
    /// the term has a path type, and no extension type is expected
    AProofOfAnEquationForNone,
    /// as printed, the two are of one data type, not a built-in one, and first differ at an index where an operation on native numbers has a variable in it
    ArithmeticInAnIndex,
}
}

shaped! {
/// What waits on a definition ([`Clause::WaitsOn`]).
pub enum Waits {
    /// a type, which was wanted in head form
    AType,
    /// a value, which was wanted in head form
    AValue,
}
}

shaped! {
/// A definition that does not unfold here and that this module may unfold.
pub struct Shut {
    pub named: NamedItem,
    /// the functions of its abstract `mutual` block, itself among them, if it is one of several: the block unfolds as a whole
    pub block: Vec<NamedItem>,
}
}

shaped! {
/// Definitions of one module.
pub struct OfAModule {
    pub module: NamedItem,
    pub definitions: Vec<NamedItem>,
}
}

shaped! {
/// By which laws to rewrite what a native operation does not compute (`report::native_laws`).
pub enum NativeLaws {
    /// the set `unary_clauses` has clauses of one of the operations
    UnaryClauses,
    /// one of the operations is the native numbers', and the set has clauses of none
    OfTheNumbers,
    /// those that the operation's own module states
    OfItsModule,
}
}

shaped! {
/// What to do about one definition that does not unfold.
pub enum Remedy {
    /// name it on an `unfolding` line, or in a signature write `unfold … in`
    Unfold { in_a_body: bool },
    /// use a lemma: this module may not unfold it
    ALemma,
    /// rewrite by a native operation's laws
    Native { laws: NativeLaws },
    /// antt found no name for this file to unfold it by
    NoNameToUnfoldItBy,
    /// it can be unfolded by the name given only if that module passes it on as `unfoldable`
    IfPassedOn { by: NamedItem },
}
}

shaped! {
/// Why the solver answered "different" (spec §5.3 steps 4 to 6).
pub enum Solvers {
    /// The value of `subject` would have to mention `variable`, which it cannot see.
    OutOfScope {
        subject: Who,
        variable: NamedItem,
        /// the metavariables whose scopes narrowed the subject's by pruning: its value enters theirs
        seen_also_by: Vec<Who>,
        /// two of its uses, at different arguments, had to be equal, so it cannot use the arguments where they differed
        intersected: bool,
        /// where to write a term by hand, if one without the variable is meant
        edit: Option<Edit>,
    },
    /// The value of `subject` would have to contain itself.
    Occurs { subject: Who },
    /// The kernel refuses the only candidate for `subject`.
    CandidateRefused { subject: Who, said: NotYet },
    /// The only candidate for `subject`, a path, differs on a face from what the path's type states there.
    OffItsBoundary { subject: Who },
    /// Two universe levels have no common solution.
    Levels { one: ShownLevel, other: ShownLevel, stand_for: Vec<LevelShown> },
    /// What was found for `subject` lies in another universe than the one that is wanted.
    Universe {
        subject: Who,
        /// it is a family of types, and the universe is that of its values
        family: bool,
        wants: ShownLevel,
        has: ShownLevel,
        stand_for: Vec<LevelShown>,
    },
    /// What was found for `subject` lies in no universe.
    NoUniverse { subject: Who, family: bool, found: Sortless, hint: NotYet },
}
}

shaped! {
/// What lies in no universe.
pub enum Sortless {
    /// a pretype
    Pretype,
    /// `𝕀`
    Interval,
    /// `𝔽`
    Cofibrations,
    /// a proof sort `[φ]`
    Proofs,
}
}

shaped! {
/// A metavariable that a reason is about.
pub struct Who {
    pub stands_for: StandsFor,
    pub shown_as: MetaName,
    /// where it was introduced
    pub at: Place,
}
}

shaped! {
/// Where to write by hand what a metavariable stands for.
pub enum Edit {
    /// `{binder = …}` at that `head`
    Implicit { binder: NamedItem, head: NamedItem },
    /// `{field = …}` at that constructor
    Field { field: NamedItem, constructor: NamedItem },
    /// the term for that `_`
    Blank,
}
}

shaped! {
/// What a metavariable stands for.
pub struct StandsFor {
    /// It is what is left of that one after pruning, refining or splitting: "a part of …". Only where a sentence's metavariables are listed ([`Shown::Introduced`]): a reason
    /// of the solver's ([`Who`]) describes such a remainder by the words that were kept when it was made ([`Origin::InWords`]), and never sets this.
    pub a_part: bool,
    pub of: Origin,
}
}

shaped! {
/// Where a metavariable came from (`meta::Origin`).
pub enum Origin {
    /// a hole
    Hole,
    /// a written `_`
    Blank,
    /// a term whose type antt has not confirmed; `written`: the term, abridged, if it stands in a text
    TermThatWaits { written: Option<Quoted> },
    /// an omitted implicit argument
    Implicit { binder: NamedItem, head: NamedItem },
    /// a `where`-bound function
    WhereBound { function: NamedItem },
    /// a part of what a function or a `mutual` block was compiled to, kept as a definition of its own; `of`: the function in hand when it was made
    Compiled { of: NamedItem },
    /// an omitted implicit field of a constructor
    Field { field: NamedItem, constructor: NamedItem },
    /// one field of a record-typed metavariable that was split
    Component { field: NamedItem, of: NotYet },
    /// put into words when the metavariable was made
    InWords { said: NotYet },
}
}

shaped! {
/// A level metavariable that a sentence shows.
pub struct LevelShown {
    pub shown_as: MetaName,
    /// it has been solved since, to a compound level, and a text that is printed as recorded still writes it
    pub solved_to: Option<ShownLevel>,
    pub stands_for: NotYet,
    /// where it was introduced
    pub at: Place,
}
}

shaped! {
/// A metavariable that a sentence shows.
pub enum Shown {
    /// a `_` that the author wrote
    Blank { shown_as: MetaName, at: Place },
    /// a hole
    Hole { shown_as: MetaName, at: Place },
    /// what the elaborator introduced
    Introduced { shown_as: MetaName, stands_for: StandsFor, at: Place },
    /// a level
    Level { level: LevelShown },
}
}

shaped! {
/// A written `_` whose value is part of what the sentence shows.
pub struct Decided {
    pub blank: Place,
    /// the text at whose check it was given its value, where that is known
    pub when: Option<Stretch>,
}
}

shaped! {
/// A stretch of the text, which antt writes `3:1–3:20`.
pub struct Stretch {
    /// the whole of it
    pub whole: Place,
    /// its end, one past its last character; none for a host's ticket, which is one place
    pub end: Option<Place>,
}
}

shaped! {
/// A variable that a term shows and that the text cannot name.
pub enum Unnamed {
    /// what a nested action `(← t)` of a `do` statement gave
    GivenByAnAction { shown_as: NamedItem, action: Quoted, to_name_it: NotYet },
    /// a function whose clause is being read, which a nearer binder of its spelling hides
    HiddenFunction { shown_as: NamedItem, function: NamedItem },
    /// An induction hypothesis that no pattern has named, where antt could not show the recursive call in its place. `field`: the field whose hypothesis it is; none for the record of
    /// hypotheses by which a recursion goes more than one constructor down. `can_be_named`: a pattern can name it, `(y → hy)`, as in a case of an `elim` expression.
    InductionHypothesis { shown_as: NamedItem, field: Option<NamedItem>, can_be_named: bool },
    /// the open place of a section, `(◌⊕ b)`, for which the text has no binder
    PlaceOfASection { shown_as: NamedItem },
    /// a variable that a front end binds around its user's text, and for which no name can be written there
    NotLent { shown_as: NamedItem },
    /// what the text binds as `_`, at `at`
    BoundAsABlank { shown_as: NamedItem, at: Place },
    /// a field for which `..` stands in the record's pattern at `at`
    LeftToARest { shown_as: NamedItem, at: Place },
    /// An argument of a function defined by clauses, the `argument`-th counting from 1 and including implicit ones, that the clauses match on. It is shown where the match has not reached it yet;
    /// the clauses write patterns in its place, so the text has no name for it.
    MatchedByTheClauses { shown_as: NamedItem, argument: u32 },
    /// A variable that is shown under a name other than its own; `written`: the name as the text writes it elsewhere, for example further out, in the clause around a `where` block. No pattern passes it over.
    /// `hidden_by_a_nearer`: a nearer binder of that spelling, which the text can write, hides it here; this is checked, not assumed.
    WrittenElsewhere { shown_as: NamedItem, written: NamedItem, hidden_by_a_nearer: bool },
    /// a dimension for which the text has no binder
    Dimension { shown_as: NamedItem },
    /// any other
    Variable { shown_as: NamedItem },
}
}

impl Worded for Reason {
    fn word(&self, to: &mut Wording) {
        for (k, clause) in self.0.iter().enumerate() {
            clause.word_at(to, k == 0);
        }
    }
}

impl Reason {
    /// Says it after a clause of the finding's own that stands where a reason's first clause would: each clause is joined by a semicolon, the first too.
    pub(super) fn word_on(&self, to: &mut Wording) {
        for clause in &self.0 {
            clause.word_at(to, false);
        }
    }

    /// It begins with the solver's own reason.
    pub(super) fn begins_with_the_solvers(&self) -> bool {
        matches!(self.0.first(), Some(Clause::WhyDifferent { .. }))
    }

    /// The solver's reason, if it comes first and is that a solution lies in another universe; and the other clauses.
    pub(super) fn of_a_universe(&self) -> Option<(&Solvers, Reason)> {
        match self.0.split_first()? {
            (Clause::WhyDifferent { why }, rest) if matches!(**why, Solvers::Universe { .. }) => {
                Some((why, Reason(rest.to_vec())))
            }
            _ => None,
        }
    }

    /// If this is the solver's reason that the levels `left` and `right` cannot be made equal, either way round, and nothing more: what the level metavariables in the two stand for, which
    /// is all that it says beyond naming them. For a finding whose sentence has just shown the two, and says them once (`clauses::PairThatWaited::said_once`); what is given goes to
    /// [`where_the_levels`].
    pub(super) fn of_these_levels_alone(
        &self,
        left: &ShownLevel,
        right: &ShownLevel,
    ) -> Option<&[LevelShown]> {
        let [Clause::WhyDifferent { why }] = &self.0[..] else {
            return None;
        };
        match &**why {
            Solvers::Levels {
                one,
                other,
                stand_for,
            } if (one, other) == (left, right) || (one, other) == (right, left) => Some(stand_for),
            _ => None,
        }
    }
}

/// What `clauses` say, as parts: `Legend`'s text. No clause sets advice apart: `done`'s second value is none.
pub(crate) fn in_words(clauses: &[Clause]) -> crate::message::Parts {
    let mut to = Wording::default();
    for (k, clause) in clauses.iter().enumerate() {
        clause.word_at(&mut to, k == 0);
    }
    let (found, advice, _) = to.done();
    assert!(advice.is_none(), "a reason has set advice apart");
    let mut parts = crate::message::Parts::default();
    for part in found {
        parts.push(part);
    }
    parts
}

/// " — ", or "; " for a clause that is not the first.
fn open(to: &mut Wording, first: bool) {
    to.words(if first { " — " } else { "; " });
}

fn ticked(to: &mut Wording, item: &NamedItem) {
    to.words("`").name(item).words("`");
}

impl Clause {
    fn word_at(&self, to: &mut Wording, first: bool) {
        match self {
            Clause::WhyDifferent { why } => {
                open(to, first);
                to.clause(&**why);
            }
            Clause::WhatIsShown { shown, decided } => {
                let mut first = first;
                if !shown.is_empty() {
                    open(to, first);
                    to.words("here ");
                    first = false;
                    to.list(&shown[..shown.len().min(4)], ", ", |to, one| {
                        to.clause(one);
                    });
                    if shown.len() > 4 {
                        to.words(", and ")
                            .number(shown.len() as u64 - 4)
                            .words(" more");
                    }
                }
                // (those of the first three whose value came from one text are told together)
                let mut by_text: Vec<(&Stretch, Vec<Place>)> = Vec::new();
                for one in decided.iter().take(3) {
                    let Some(when) = &one.when else {
                        continue;
                    };
                    match by_text.iter_mut().find(|(text, _)| *text == when) {
                        Some((_, blanks)) => blanks.push(one.blank),
                        None => by_text.push((when, vec![one.blank])),
                    }
                }
                if by_text.is_empty() && decided.len() <= 3 {
                    return;
                }
                open(to, first);
                to.list(&by_text, "; ", |to, (when, blanks)| {
                    to.words("the `_` at ");
                    let (last, rest) = blanks.split_last().expect("made with one");
                    if !rest.is_empty() {
                        to.list(rest, ", ", |to, at| {
                            to.place(*at);
                        });
                        to.words(" and ");
                    }
                    to.place(*last);
                    to.words(match rest.is_empty() {
                        true => " was given its value when the text at ",
                        false => " were given their values when the text at ",
                    });
                    to.clause(*when).words(" was checked");
                });
                if decided.len() > 3 {
                    if !by_text.is_empty() {
                        to.words("; ");
                    }
                    to.words("and ")
                        .number(decided.len() as u64 - 3)
                        .words(" more `_`");
                }
            }
            Clause::NotInScope { variables } => {
                let mut first = first;
                let mut open = |to: &mut Wording| {
                    // (within the clause each sentence has its own dash: only the first gives way to the semicolon)
                    open(to, first);
                    first = true;
                };
                for one in variables {
                    if let Unnamed::GivenByAnAction {
                        shown_as,
                        action,
                        to_name_it,
                    } = one
                    {
                        open(to);
                        ticked(to, shown_as);
                        to.words(" is what the nested action `")
                            .quoted(action)
                            .words("` gave, which has no name in the text: to give it one, ")
                            .not_yet(to_name_it);
                    }
                }
                for one in variables {
                    if let Unnamed::HiddenFunction { shown_as, function } = one {
                        open(to);
                        ticked(to, shown_as);
                        to.words(" is the function ");
                        ticked(to, function);
                        to.words(", which a nearer ");
                        ticked(to, function);
                        to.words(" hides here, so what is shown does not paste back as it stands: give the nearer one another name");
                    }
                }
                for one in variables {
                    if let Unnamed::InductionHypothesis {
                        shown_as,
                        field,
                        can_be_named,
                    } = one
                    {
                        open(to);
                        ticked(to, shown_as);
                        match (field, can_be_named) {
                            (Some(field), true) => {
                                to.words(" is the induction hypothesis of ");
                                ticked(to, field);
                                to.words(", which no pattern names, so what is shown does not paste back as it stands: name it first, `(")
                                    .name(field)
                                    .words(" → ")
                                    .name(shown_as)
                                    .words(")`");
                            }
                            (Some(field), false) => {
                                to.words(" is what the recursive call on ");
                                ticked(to, field);
                                to.words(" gives, and has no name in the text, so what is shown does not paste back as it stands: write the call in its place");
                            }
                            (None, _) => {
                                to.words(" holds what the recursion gives at the smaller parts of its argument, and has no name in the text, so what is shown does not paste back as it stands: write the recursive call for what is read out of it");
                            }
                        }
                    }
                }
                for one in variables {
                    if let Unnamed::WrittenElsewhere {
                        shown_as,
                        written,
                        hidden_by_a_nearer,
                    } = one
                    {
                        // (It opens as its siblings do. What follows is a statement: the clause stands in the finding, where nothing is told to the author to do.)
                        open(to);
                        ticked(to, shown_as);
                        to.words(" is not in scope here, so what is shown does not paste back as it stands: it is ");
                        match hidden_by_a_nearer {
                            true => {
                                to.words("the variable that the text writes ");
                                ticked(to, written);
                                to.words(" further out, and a nearer ");
                                ticked(to, written);
                                to.words(" hides it; once the nearer one has another name, it can be written");
                            }
                            false => {
                                to.words("a variable that the text writes ");
                                ticked(to, written);
                                to.words(" elsewhere, and it cannot be named here");
                            }
                        }
                    }
                }
                let places: Vec<&NamedItem> = (variables.iter())
                    .filter_map(|one| match one {
                        Unnamed::PlaceOfASection { shown_as } => Some(shown_as),
                        _ => None,
                    })
                    .collect();
                if !places.is_empty() {
                    open(to);
                    to.list(&places, ", ", |to, item| ticked(to, item));
                    to.words(match places.len() {
                        1 => " stands for the open place of a section, which has no name in the text, so what is shown does not paste back as it stands: to name it, write the section as a λ",
                        _ => " stand for open places of sections, which have no names in the text, so what is shown does not paste back as it stands: to name one, write its section as a λ",
                    });
                }
                let around: Vec<&NamedItem> = (variables.iter())
                    .filter_map(|one| match one {
                        Unnamed::NotLent { shown_as } => Some(shown_as),
                        _ => None,
                    })
                    .collect();
                if !around.is_empty() {
                    open(to);
                    to.list(&around, ", ", |to, item| ticked(to, item));
                    to.words(match around.len() {
                        1 => " is not in scope here, so what is shown does not paste back as it stands: it is bound around this text, and no name for it can be written here",
                        _ => " are not in scope here, so what is shown does not paste back as it stands: they are bound around this text, and no name for them can be written here",
                    });
                }
                let blanks: Vec<(&NamedItem, Place)> = (variables.iter())
                    .filter_map(|one| match one {
                        Unnamed::BoundAsABlank { shown_as, at } => Some((shown_as, *at)),
                        _ => None,
                    })
                    .collect();
                if let Some((last, rest)) = blanks.split_last() {
                    open(to);
                    to.list(&blanks, ", ", |to, (item, _)| ticked(to, item));
                    to.words(match rest.is_empty() {
                        true => " is not in scope here, so what is shown does not paste back as it stands: the text binds it as `_`, at ",
                        false => " are not in scope here, so what is shown does not paste back as it stands: the text binds them as `_`, at ",
                    });
                    if !rest.is_empty() {
                        to.list(rest, ", ", |to, (_, at)| {
                            to.place(*at);
                        });
                        to.words(" and ");
                    }
                    to.place(last.1);
                    to.words(match rest.is_empty() {
                        true => "; write a name there first",
                        false => "; write names there first",
                    });
                }
                let left_out: Vec<(&NamedItem, Place)> = (variables.iter())
                    .filter_map(|one| match one {
                        Unnamed::LeftToARest { shown_as, at } => Some((shown_as, *at)),
                        _ => None,
                    })
                    .collect();
                if let Some((_, at)) = left_out.first() {
                    open(to);
                    to.list(&left_out, ", ", |to, (item, _)| ticked(to, item));
                    to.words(match left_out.len() {
                        1 => " is not in scope here, so what is shown does not paste back as it stands: it is a field that `..` leaves out of the pattern at ",
                        _ => " are not in scope here, so what is shown does not paste back as it stands: they are fields that a `..` leaves out, the first of the pattern at ",
                    });
                    to.place(*at).words(
                        "; name such a field there first, or, if it is private, bind a name for the whole record",
                    );
                }
                let matched: Vec<(&NamedItem, u32)> = (variables.iter())
                    .filter_map(|one| match one {
                        Unnamed::MatchedByTheClauses { shown_as, argument } => {
                            Some((shown_as, *argument))
                        }
                        _ => None,
                    })
                    .collect();
                if !matched.is_empty() {
                    open(to);
                    to.list(&matched, "; ", |to, (item, argument)| {
                        ticked(to, item);
                        to.words(" stands for argument ")
                            .number(u64::from(*argument))
                            .words(", which the clauses match");
                    });
                    to.words(match matched.len() {
                        1 => ": it has no name in the text, so what is shown does not paste back as it stands; put one of the patterns that the clauses write there in its place",
                        _ => ": they have no names in the text, so what is shown does not paste back as it stands; put one of the patterns that the clauses write there in the place of each",
                    });
                }
                let dimensions: Vec<&NamedItem> = (variables.iter())
                    .filter_map(|one| match one {
                        Unnamed::Dimension { shown_as } => Some(shown_as),
                        _ => None,
                    })
                    .collect();
                if !dimensions.is_empty() {
                    open(to);
                    to.list(&dimensions, ", ", |to, item| ticked(to, item));
                    to.words(match dimensions.len() {
                        1 => " is not in scope here, so what is shown does not paste back as it stands: it is a dimension for which the text has no binder; a λ or a clause of its own binds it",
                        _ => " are not in scope here, so what is shown does not paste back as it stands: they are dimensions for which the text has no binders; a λ or a clause of their own binds them",
                    });
                }
                let plain: Vec<&NamedItem> = (variables.iter())
                    .filter_map(|one| match one {
                        Unnamed::Variable { shown_as } => Some(shown_as),
                        _ => None,
                    })
                    .collect();
                if plain.is_empty() {
                    return;
                }
                open(to);
                to.list(&plain, ", ", |to, item| ticked(to, item));
                to.words(match plain.len() {
                    1 => " is not in scope here, so what is shown does not paste back as it stands; if its clause passes it over on the left, as `_` or an implicit argument, name it there first: ",
                    _ => " are not in scope here, so what is shown does not paste back as it stands; those that their clause passes over on the left, as `_` or implicit arguments, name there first: ",
                });
                let instances = plain.iter().filter(|it| it.is_instance()).count();
                to.words(match (instances, plain.len() - instances) {
                    (0, _) => "`{name = …}`",
                    (_, 0) => "`⦃name = …⦄`",
                    _ => "`{name = …}` or `⦃name = …⦄`",
                });
            }
            Clause::StandBySignature {
                definitions,
                refused,
            } => {
                if !first {
                    to.words("; ");
                }
                to.may_do(&[], false, |to| {
                    if first {
                        to.words(" — ");
                    }
                    to.list(definitions, ", ", ticked);
                    to.words(match definitions.len() {
                        1 if *refused => " stands by its signature alone, since it was refused or left something undetermined, and it does not compute until that is mended",
                        _ if *refused => " stand by their signatures alone, since they have holes, were refused or left something undetermined, and they do not compute until that is mended",
                        1 => " stands by its signature alone, since it or its `mutual` block has holes, and nothing of its body computes until they are filled",
                        _ => " stand by their signatures alone, since they or their `mutual` blocks have holes, and nothing of their bodies computes until they are filled",
                    });
                });
            }
            Clause::DoNotUnfold {
                may_be_unfolded,
                a_trial_unfolds,
                in_a_body,
                native,
                laws,
                barred,
            } => {
                // (One part each: a trial run can bear out only the first. Each has its own dash; where the clause is not the reason's first, its first hint has the semicolon in
                // place of the dash.)
                let mut dash = first;
                let by_module = |to: &mut Wording, all: &[OfAModule]| {
                    to.list(all, ", ", |to, one| {
                        to.list(&one.definitions, ", ", ticked);
                        to.words(" (of ");
                        ticked(to, &one.module);
                        to.words(")");
                    });
                };
                let count = |all: &[OfAModule]| -> usize {
                    all.iter().map(|one| one.definitions.len()).sum()
                };
                if !may_be_unfolded.is_empty() {
                    if !dash {
                        to.words("; ");
                    }
                    to.may_do(a_trial_unfolds, true, |to| {
                        if dash {
                            to.words(" — ");
                        }
                        // (those that read alike stand side by side, and are told once)
                        let mut told: Vec<&Shut> = Vec::new();
                        for one in may_be_unfolded {
                            if !told.last().is_some_and(|last| last.reads_as(one)) {
                                told.push(one);
                            }
                        }
                        to.list(&told, ", ", |to, one| {
                            to.clause(*one);
                        });
                        let one = told.len() == 1;
                        to.words(if one {
                            " does not unfold here: "
                        } else {
                            " do not unfold here: "
                        });
                        to_unfold(to, *in_a_body, one);
                    });
                    dash = true;
                }
                if (barred.iter()).any(|one| one.module.spelled().ends_with("Nat.Arith")) {
                    if !dash {
                        to.words("; ");
                    }
                    to.may_do(&[], true, |to| {
                        if dash {
                            to.words(" — ");
                        }
                        to.words("if the two types ")
                            .words(crate::report::DIFFER_IN_PROOFS);
                    });
                    dash = true;
                }
                if !native.is_empty() {
                    if !dash {
                        to.words("; ");
                    }
                    to.may_do_about_natives(|to| {
                        if dash {
                            to.words(" — ");
                        }
                        by_module(to, native);
                        to.words(if count(native) == 1 {
                            " does not unfold here: "
                        } else {
                            " do not unfold here: "
                        });
                        if let Some(laws) = laws {
                            to.words(crate::report::native_laws_in_words(laws));
                        }
                    });
                    dash = true;
                }
                if !barred.is_empty() {
                    if !dash {
                        to.words("; ");
                    }
                    to.may_do(&[], true, |to| {
                        if dash {
                            to.words(" — ");
                        }
                        by_module(to, barred);
                        let one = count(barred) == 1;
                        to.words(if one {
                            " does not unfold here: if that is in the way, "
                        } else {
                            " do not unfold here: if that is in the way, "
                        });
                        a_lemma(to, one);
                    });
                }
            }
            Clause::WaitsOn {
                of,
                definition,
                remedy,
                a_trial_unfolds_it,
            } => {
                if !first {
                    to.words("; ");
                }
                let tried = std::slice::from_ref(definition);
                let native = matches!(remedy, Remedy::Native { .. });
                to.may_do(
                    if *a_trial_unfolds_it { tried } else { &[] },
                    native,
                    |to| {
                        if first {
                            to.words(" — ");
                        }
                        to.words(match of {
                            Waits::AType => {
                                "to compute this type further antt would have to unfold "
                            }
                            Waits::AValue => {
                                "to compute this value further antt would have to unfold "
                            }
                        });
                        ticked(to, definition);
                        to.words(", which does not unfold here: ").clause(remedy);
                    },
                );
            }
            Clause::ConstantOfAForm {
                named,
                by_a_let,
                waits_for,
            } => {
                if !first {
                    to.words("; ");
                }
                to.may_do(waits_for, false, |to| {
                    if first {
                        to.words(" — ");
                    }
                    ticked(to, named);
                    to.words(match by_a_let {
                        true => " holds an `unfold … in`, which computes only where ",
                        false => " is the constant that an `unfold … in` stands for: it computes only where ",
                    });
                    super::at_a_limit::listed(to, waits_for, ticked);
                    to.words(match waits_for.len() {
                        1 => " is unfolded",
                        _ => " are unfolded",
                    });
                });
            }
            Clause::AbbreviationWithALine {
                named,
                waits_for,
                passed_on_by,
                in_a_body,
            } => {
                if !first {
                    to.words("; ");
                }
                to.may_do(waits_for, true, |to| {
                    if first {
                        to.words(" — ");
                    }
                    ticked(to, named);
                    to.words(" is an `abbrev` with an `unfolding` line, and unfolds only where ");
                    super::at_a_limit::listed(to, waits_for, ticked);
                    let one = waits_for.len() == 1;
                    to.words(if one { " does: " } else { " do: " });
                    let that = if one { "that" } else { "those" };
                    match in_a_body {
                        true => to.words("name ").words(that).words(" on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block)"),
                        false => to.words("in a definition's signature, write `unfold … in` with ").words(that).words(" named around the part that has to compute, in brackets (if that leaves a blank open, as on the left of `≡`, around the whole equation); or define what you need in a separate definition that has an `unfolding` line, and use its name"),
                    };
                    if let Some(by) = passed_on_by {
                        to.words("; that serves only if ");
                        ticked(to, by);
                        to.words(" passes the name on by a line marked `unfoldable pub`, else use a lemma");
                    }
                });
            }
            Clause::OfTheseKinds { kinds } => {
                if !first {
                    to.words("; ");
                }
                to.may_do(&[], false, |to| {
                    to.words(if first { " — " } else { "" }).clause(kinds);
                });
            }
            Clause::DecidedEarlier {
                implicit,
                by,
                an_end,
                whole,
            } => {
                if !first {
                    to.words("; ");
                }
                to.may_do(&[], false, |to| {
                    to.words(if first { " — " } else { "" });
                    to.words("the slip may lie here, or in `").quoted(by);
                    to.words("`, which decided ").clause(implicit);
                    if *an_end {
                        to.words(" (a path library's `sym` turns a path round)");
                    }
                    if let Some(whole) = whole {
                        to.words(" (inside its block a bare constructor has the block's parameters: at others write `");
                        to.quoted(whole).words("`)");
                    }
                });
            }
            Clause::InWords { said } => match (first, said.without_prefix(" — ")) {
                (true, _) => {
                    to.not_yet(said);
                }
                (false, Some(rest)) => {
                    to.words("; ").not_yet(&rest);
                }
                (false, None) => {
                    to.words("; ").not_yet(said);
                }
            },
        }
    }
}

/// What to do about a definition, or several, that does not unfold where a declaration needs it. What to write comes first and the reason after it in brackets, since readers cut long
/// lines.
fn to_unfold(to: &mut Wording, in_a_body: bool, one: bool) {
    let it = if one { "it" } else { "them" };
    match in_a_body {
        true => to.words("if the body needs ").words(it).words(", name ").words(it).words(" on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block; a definition unfolds by itself only if it is marked `abbrev` and unfolds nothing itself; a line can name it in its own module and those below it, and everywhere if it is marked `unfoldable`)"),
        false => to.words("in a definition's signature, write `unfold … in` with ").words(it).words(" named around the part that has to compute, in brackets (if that leaves a blank open, as on the left of `≡`, around the whole equation); or mark `abbrev` what the type has to compute with; or define the type you need in a separate definition that has an `unfolding` line, and use its name (a signature, a `data` or a `record` declaration is read with nothing unfolded, whatever the `unfolding` line under it says; a definition unfolds by itself only if it is marked `abbrev` and unfolds nothing itself)"),
    };
}

/// What to do about a definition, or several, that this module may not unfold.
fn a_lemma(to: &mut Wording, one: bool) {
    let it = if one { "it" } else { "them" };
    to.words("use a lemma about ")
        .words(it)
        .words(", or unfold `K`, if the library has a list `pub unfolding K = …` for ")
        .words(it)
        .words(" (this module may not unfold ")
        .words(it)
        .words(" by name: not marked `unfoldable`)");
}

impl Shut {
    /// Whether the two are told in the same words.
    fn reads_as(&self, other: &Shut) -> bool {
        fn spelled(one: &Shut) -> impl Iterator<Item = &str> {
            std::iter::once(&one.named)
                .chain(&one.block)
                .map(NamedItem::spelled)
        }
        spelled(self).eq(spelled(other))
    }
}

impl Worded for Shut {
    fn word(&self, to: &mut Wording) {
        ticked(to, &self.named);
        if let Some((last, rest)) = self.block.split_last() {
            to.words(" (which belongs to the `mutual` block of ");
            to.list(rest, ", ", ticked);
            to.words(" and ");
            ticked(to, last);
            to.words(": to name one of them on an `unfolding` line unfolds them all)");
        }
    }
}

impl Worded for Kinds {
    fn word(&self, to: &mut Wording) {
        const NONE_IS_WANTED: &str = "this proves an equation, and none is wanted here";
        let last = match self {
            Kinds::AFactAboutNumbers {
                an_equation_for_none,
            } => {
                if *an_equation_for_none {
                    to.words(NONE_IS_WANTED).words(": ");
                }
                to.words("`omega` may prove what is wanted");
                "; `omega h` also reads a term `h`"
            }
            Kinds::NoFunctionForAFunction => {
                "a function is wanted here: an argument may stand at the wrong place; if this is a clause's whole body, name the function's argument left of the `=`"
            }
            Kinds::AFunctionForNone => {
                "this is a function: an argument may be missing, or parentheses around a call, as in `f (g x)`"
            }
            Kinds::APathAndAnId => {
                "`Id` and a path type are two kinds of equation: `path_to_id` and `id_to_path` of `std.Identity` turn one into the other; `Prim.refl` and `J` are for `Id`, and `refl` and `path_j` of `std.Path` for paths"
            }
            Kinds::NoProofForAnEquation => {
                "an equation is to be proved here, and this proves none: a path library's `refl` proves `a ≡ a`, and its chain of `≡⟨ ⟩` ends in `∎`"
            }
            Kinds::AProofOfAnEquationForNone => NONE_IS_WANTED,
            Kinds::ArithmeticInAnIndex => {
                "if values of this type are to compute, index it by an `abbrev` of your own that is defined by clauses, not by a native operation: else each value must be transported, and `refl` no longer proves equations about it"
            }
        };
        to.words(last);
    }
}

impl Worded for Remedy {
    fn word(&self, to: &mut Wording) {
        match self {
            Remedy::Unfold { in_a_body } => to_unfold(to, *in_a_body, true),
            Remedy::ALemma => a_lemma(to, true),
            Remedy::Native { laws } => {
                to.words(crate::report::native_laws_in_words(laws));
            }
            Remedy::NoNameToUnfoldItBy => {
                to.words("antt found no name for this file to unfold it by (no path leads from here to its module; antt can miss a module that passes it on, if this file does not import that module); use a lemma about it");
            }
            Remedy::IfPassedOn { by } => {
                to.words("it can be unfolded by that name only if ");
                ticked(to, by);
                to.words(
                    " passes it on by a line marked `unfoldable pub`; else use a lemma about it",
                );
            }
        }
    }
}

impl Worded for Stretch {
    fn word(&self, to: &mut Wording) {
        to.place(self.whole);
        if let Some(end) = self.end {
            to.words("–").place(end);
        }
    }
}

impl Worded for Who {
    fn word(&self, to: &mut Wording) {
        to.clause(&self.stands_for)
            .words(" (`")
            .meta(&self.shown_as)
            .words("`, introduced at ")
            .place(self.at)
            .words(")");
    }
}

impl Worded for StandsFor {
    fn word(&self, to: &mut Wording) {
        if self.a_part {
            to.words("a part of ");
        }
        to.clause(&self.of);
    }
}

impl Worded for Origin {
    fn word(&self, to: &mut Wording) {
        match self {
            Origin::Hole => {
                to.words("a hole");
            }
            Origin::Blank => {
                to.words("`_`");
            }
            Origin::TermThatWaits { written: None } => {
                to.words("a term whose type antt has not confirmed");
            }
            Origin::TermThatWaits {
                written: Some(text),
            } => {
                to.words("the term `")
                    .quoted(text)
                    .words("`")
                    .words(crate::report::NOT_CONFIRMED);
            }
            Origin::Implicit { binder, head } => {
                to.words("the implicit argument ")
                    .braced(binder)
                    .words(" of ");
                ticked(to, head);
            }
            Origin::WhereBound { function } => {
                to.words("the `where`-bound function ");
                ticked(to, function);
            }
            Origin::Compiled { of } => {
                to.words("a part of what ");
                ticked(to, of);
                to.words(
                    " was compiled to, kept as a definition of its own because several places refer to it",
                );
            }
            Origin::Field { field, constructor } => {
                to.words("the implicit field ")
                    .braced(field)
                    .words(" of constructor ");
                ticked(to, constructor);
            }
            Origin::Component { field, of } => {
                to.words("the `.")
                    .name(field)
                    .words("` component of ")
                    .not_yet(of);
            }
            Origin::InWords { said } => {
                to.not_yet(said);
            }
        }
    }
}

impl Worded for LevelShown {
    fn word(&self, to: &mut Wording) {
        to.words("`").meta(&self.shown_as).words("`");
        if let Some(now) = &self.solved_to {
            to.words(" (since solved to `").level(now).words("`)");
        }
        to.words(" is ")
            .not_yet(&self.stands_for)
            .words(" (introduced at ")
            .place(self.at)
            .words(")");
    }
}

impl Worded for Shown {
    fn word(&self, to: &mut Wording) {
        match self {
            Shown::Blank { shown_as, at } => {
                to.words("`")
                    .meta(shown_as)
                    .words("` is the `_` written at ")
                    .place(*at);
            }
            Shown::Hole { shown_as, at } => {
                to.words("`")
                    .meta(shown_as)
                    .words("` is the hole at ")
                    .place(*at);
            }
            Shown::Introduced {
                shown_as,
                stands_for,
                at,
            } => {
                to.words("`")
                    .meta(shown_as)
                    .words("` is ")
                    .clause(stands_for)
                    .words(" (introduced at ")
                    .place(*at)
                    .words(")");
            }
            Shown::Level { level } => {
                to.clause(level);
            }
        }
    }
}

/// ", where `?ℓ0` is …, …": what the level metavariables in the levels just printed stand for. (Called by [`Solvers`]'s own words, and by the two findings of a comparison that waited, where
/// they say a pair of levels once: [`Reason::of_these_levels_alone`].)
pub(super) fn where_the_levels(to: &mut Wording, stand_for: &[LevelShown]) {
    if !stand_for.is_empty() {
        to.words(", where ").list(stand_for, ", ", |to, one| {
            to.clause(one);
        });
    }
}

/// `Type ℓ`, or `Type (ℓ ⊔ κ)`.
pub(super) fn universe(to: &mut Wording, level: &ShownLevel) {
    match level.as_str().contains(' ') {
        true => to.words("`Type (").level(level).words(")`"),
        false => to.words("`Type ").level(level).words("`"),
    };
}

impl Worded for Solvers {
    fn word(&self, to: &mut Wording) {
        match self {
            Solvers::OutOfScope {
                subject,
                variable,
                seen_also_by,
                intersected,
                edit,
            } => {
                to.clause(subject)
                    .words(" must be one term over the variables in scope there");
                if let Some((last, rest)) = seen_also_by.split_last() {
                    to.words(" that ");
                    if !rest.is_empty() {
                        to.list(rest, ", ", |to, who| {
                            to.clause(who);
                        });
                        to.words(" and ");
                    }
                    to.clause(last).words(match rest.is_empty() {
                        true => " can also see (its value enters that one's)",
                        false => " can also see (its value enters theirs)",
                    });
                }
                if *intersected {
                    to.words(" that its value can still depend on (two of its uses, at different arguments, had to be equal, so it cannot use the arguments where they differed)");
                }
                to.words(", and ");
                ticked(to, variable);
                to.words(" is not among them, so no value for it can make the two sides agree");
                if let Some(edit) = edit {
                    to.words("; if a term without ");
                    ticked(to, variable);
                    to.words(" is meant, write ");
                    match edit {
                        Edit::Implicit {
                            binder: given,
                            head: at,
                        }
                        | Edit::Field {
                            field: given,
                            constructor: at,
                        } => {
                            to.words("`").braced_given(given).words("` at that ");
                            ticked(to, at);
                        }
                        Edit::Blank => {
                            to.words("the term for that `_`");
                        }
                    }
                }
            }
            Solvers::Occurs { subject } => {
                to.clause(subject).words(" would have to contain itself");
            }
            Solvers::CandidateRefused { subject, said } => {
                to.words("the only candidate for ")
                    .clause(subject)
                    .words(" is refused by the kernel: ")
                    .not_yet(said);
            }
            Solvers::OffItsBoundary { subject } => {
                to.words("the only candidate for ")
                    .clause(subject)
                    .words(" differs on a face from what its type states there (fill in the blanks and holes to see the two terms)");
            }
            Solvers::Levels {
                one,
                other,
                stand_for,
            } => {
                to.words("the universe levels `")
                    .level(one)
                    .words("` and `")
                    .level(other)
                    .words("` cannot be made equal");
                where_the_levels(to, stand_for);
            }
            Solvers::Universe {
                subject,
                family,
                wants,
                has,
                stand_for,
            } => {
                to.clause(subject).words(if *family {
                    " must be a family of types in "
                } else {
                    " must be a type in "
                });
                universe(to, wants);
                to.words(", but the one found for it is in ");
                universe(to, has);
                where_the_levels(to, stand_for);
            }
            Solvers::NoUniverse {
                subject,
                family,
                found,
                hint,
            } => {
                to.clause(subject).words(if *family {
                    " must be a family of types in some `Type ℓ`, but "
                } else {
                    " must be a type in some `Type ℓ`, but "
                });
                let sort = match found {
                    Sortless::Pretype => None,
                    Sortless::Interval => Some("`𝕀`"),
                    Sortless::Cofibrations => Some("`𝔽`"),
                    Sortless::Proofs => Some("a proof sort `[φ]`"),
                };
                match (sort, family) {
                    (Some(sort), _) => {
                        to.words(if *family { "every value of what" } else { "what" }).words(" was found for it is ").words(sort).words(", which is not a type: `𝕀`, `𝔽` and `[φ]` may only be a function's domain, as in `(i : 𝕀) → A`");
                    }
                    (None, true) => {
                        to.words("the values of the one found for it are pretypes, which are in no universe");
                    }
                    (None, false) => {
                        to.words("the one found for it is a pretype, which is in no universe");
                    }
                }
                // (the hint says what makes this one a pretype; with none, say what makes any one)
                match sort.is_none() && hint.is_empty() {
                    true => to.words(crate::elab::A_PRETYPE_IS),
                    false => to.not_yet(hint),
                };
            }
        }
    }
}
