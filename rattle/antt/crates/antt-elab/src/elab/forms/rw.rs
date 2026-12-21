// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `rw` finds, as data and in words.

pub use super::Rewritten;
use super::*;

antt_elab::shaped! {
/// What the code of `rw.rs` finds, of a call of `rw` or of `rw⁻¹`. `tactic`: which of the two it was, by the name that `Prim` exports it under.
pub enum Finding of a tactic {
    /// Neither what is rewritten nor the list settles an argument that the equation leaves open. The error's place is the equation.
    ArgumentIsNotSettled = "rw-argument-is-not-settled" in RewriteUndetermined, EntryUnusable { what: Box<NotSettled> },
    /// The type of the equation, once its arguments are given, is an open unknown. The error's place is the equation.
    EquationHasAnUnknownType = "rw-equation-has-an-unknown-type" in RewriteUndetermined, NotDeterminedYet { tactic: NamedItem, its_type: Box<Undetermined> },
    /// The cases of a stuck eliminator, with the occurrences in them abstracted, come to more than so many nodes. The error's place is the call.
    CasesAreTooLarge = "rw-cases-are-too-large" in TacticRefused, BoundMet { nodes: u64 },
    /// The type of the equation, once its arguments are given, is no path type. The error's place is the equation.
    EquationIsNoPath = "rw-equation-is-no-path" in RewriteNeedsPath, EntryUnusable {
        tactic: NamedItem,
        its_type: ShownTerm,
        it_is: NoPath,
        /// whose the unknowns are that `its_type` shows
        whose: Reason,
    },
    /// The equation is a path over a line of types that varies, so its endpoints are not of one type. The error's place is the equation.
    EquationLiesOverALineThatVaries = "rw-equation-lies-over-a-line-that-varies" in RewriteNeedsPath, EntryUnusable {
        tactic: NamedItem,
        its_type: ShownTerm,
        /// whose the unknowns are that `its_type` shows
        whose: Reason,
    },
    /// The type of the equation is an extension type over one dimension whose boundary does not give both endpoints. The error's place is the equation.
    EquationShowsNotBothEnds = "rw-equation-shows-not-both-ends" in RewriteNeedsPath, EntryUnusable {
        tactic: NamedItem,
        its_type: ShownTerm,
        /// whose the unknowns are that `its_type` shows
        whose: Reason,
    },
    /// The first part of what is rewritten that looks like an instance of the equation's side was taken, and what stands there for an argument cannot be that argument: it is not of the
    /// argument's type, or something else stands for the argument already. The error's place is the equation.
    FirstInstanceDoesNotFit = "rw-first-instance-does-not-fit" in RewriteNoOccurrence, NothingFound {
        tactic: NamedItem,
        rewrites: Rewritten,
        stands_there: ShownTerm,
        argument: LeftOpen,
    },
    /// An entry of the list was taken for an argument that the equation leaves open, since its type looked fitting, and comparing it with the argument failed. The error's place is the
    /// equation.
    GivenDoesNotFit = "rw-given-does-not-fit" in RewriteUndetermined, EntryUnusable {
        given: ShownTerm,
        /// the argument's type
        wanted: ShownTerm,
    },
    /// No entry of the list has a type that ends in a path. The error's place is the list.
    ListHasNoEquation = "rw-list-has-no-equation" in RewriteNeedsPath, CallIllFormed { tactic: NamedItem },
    /// The kernel refuses the motive that the call builds: with the occurrences abstracted, what is rewritten is no well-typed family. The error's place is the term that the kernel blames, or else the call.
    MotiveIsIllTyped = "rw-motive-is-ill-typed" in RewriteMotiveIllTyped, KernelRefusedWhatWasBuilt { motive: Box<IllTypedMotive> },
    /// The endpoint of the path that the call is to replace occurs at no position of what is rewritten. The error's place is the call.
    NoOccurrenceOfTheEndpoint = "rw-no-occurrence-of-the-endpoint" in RewriteNoOccurrence, NothingFound { what: Box<NoOccurrence> },
    /// No part of what is rewritten is an instance of the equation's side. The error's place is the equation.
    NoPartIsAnInstance = "rw-no-part-is-an-instance" in RewriteNoOccurrence, NothingFound {
        tactic: NamedItem,
        rewrites: Rewritten,
        /// what is rewritten
        whole: ShownTerm,
        /// the side that is looked for, with `?n …` for each argument that the equation leaves open
        side: ShownTerm,
        /// a part is an instance of the other side
        the_other_side_fits: Option<Box<Turned>>,
    },
    /// A part of what is rewritten looks like an instance of the equation's side, and what stands there for an argument cannot be checked against that argument's type: nothing has settled
    /// what the type turns on. The error's place is the equation. (The refusal is final: it holds no refusal of the elaborator's, and the call does not wait.)
    PartCannotBeCheckedYet = "rw-part-cannot-be-checked-yet" in RewriteUndetermined, NotDeterminedYet { looks_like: Box<LooksLikeAnInstance> },
    /// A part of what is rewritten looks like an instance of the equation's side, and what stands there for an argument is not of that argument's type. The error's place is the equation.
    PartIsNotOfTheArgumentsType = "rw-part-is-not-of-the-arguments-type" in RewriteNoOccurrence, NothingFound { looks_like: Box<LooksLikeAnInstance> },
    /// The type of the equation's path, or the endpoint that is to be replaced, is not determined yet. The elaborator's own refusal says which unknown is open. The error's place is the equation.
    PathIsNotDetermined = "rw-path-is-not-determined" in RewriteUndetermined, NotDeterminedYet {
        tactic: NamedItem,
        rewrites: Rewritten,
        part: OfThePath,
        refusal: HeldMessage,
    },
    /// The side of the equation that is to be found is a bare variable, one of the arguments that the equation leaves open, which every part fits. The error's place is the equation. (`simp` finds the like of an
    /// entry of its list: `simp-side-to-find-is-a-bare-variable`.)
    SideToFindIsABareVariable = "rw-side-to-find-is-a-bare-variable" in RewriteUndetermined, EntryUnusable { tactic: NamedItem, rewrites: Rewritten },
    /// What the call is to rewrite is not determined yet. The elaborator's own refusal says which unknown is open. The error's place is the call.
    WhatItRewritesIsNotDetermined = "rw-what-it-rewrites-is-not-determined" in RewriteUndetermined, NotDeterminedYet {
        tactic: NamedItem,
        rewrites: Rewritten,
        /// It looks like a path type one of whose ends is an unknown, as a step of a chain `p ∙ q` does. The refusal says so only of the goal.
        an_end_is_open: bool,
        refusal: HeldMessage,
    },
}
}

antt_elab::shaped! {
/// A motive that the kernel refuses.
pub struct IllTypedMotive {
    /// `rw` or `rw⁻¹`, by the name that `Prim` exports it under
    pub tactic: NamedItem,
    pub rewrites: Rewritten,
    pub refusal: KernelsRefusal,
    /// the name by which the motive's variable is shown; none where the motive is shown whole
    pub variable: Option<NamedItem>,
    /// the motive's body, beneath `variable`; or the whole motive, as a λ
    pub shown: ShownTerm,
    /// how many occurrences the variable stands in place of
    pub occurrences: usize,
    /// the search for those of them that can be rewritten ran out of steps
    pub gave_up: bool,
    pub where_they_stand: NotYet,
    /// what is said of the positions that the search left unsearched or untested, if there are any
    pub left_unsearched: Option<NotYet>,
    /// What is assumed where the call stands, as in [`NoOccurrence::under`].
    pub under: Vec<ShownTerm>,
}
}

antt_elab::shaped! {
/// What the type of an equation is that is no path type.
pub enum NoPath {
    /// an extension type over another number of dimensions than one
    ACube { dimensions: usize },
    /// the identity family `Prim.Id`
    TheIdentityFamily,
    /// another data type
    ADataType,
    /// a function type of terms alone that ends in no extension type and not in `Prim.Id`
    AFunctionType,
    /// any other type
    SomethingElse,
}
}

antt_elab::shaped! {
/// A part of an equation's path `a ≡ b`.
pub enum OfThePath {
    /// the type of its two endpoints
    Type,
    /// the endpoint that the call is to replace
    Endpoint,
}
}

impl OfThePath {
    pub(crate) fn in_words(&self) -> &'static str {
        match self {
            OfThePath::Type => "the path's type",
            OfThePath::Endpoint => "the path's endpoint",
        }
    }
}

antt_elab::shaped! {
/// An argument that an equation of the list leaves open, by its place among those.
pub struct LeftOpen {
    /// which of them, from 1, implicit ones counted
    pub nth: u32,
    /// how many the equation leaves open
    pub among: u32,
    /// its binder's name, where known
    pub named: Option<Box<NamedItem>>,
}
}

antt_elab::shaped! {
/// A search for an endpoint of a path that found no occurrence, and what was found out besides.
pub struct NoOccurrence {
    /// `rw` or `rw⁻¹`, by the name that `Prim` exports it under
    pub tactic: NamedItem,
    pub rewrites: Rewritten,
    /// which endpoint of the path was looked for
    pub side: Endpoint,
    /// The endpoint that was looked for. It and `whole` are printed by one assignment of names, and with every implicit argument written if that is what tells them apart.
    pub endpoint: ShownTerm,
    /// what is rewritten
    pub whole: ShownTerm,
    /// `whole`, as it is printed, shows `endpoint` all the same: the sentence says how that can be
    pub the_whole_shows_the_endpoint: bool,
    /// What is assumed where the call stands: the face of each branch of a system or of an extension type that it stands in.
    pub under: Vec<ShownTerm>,
    /// the definitions that the search looked inside, first opened first: the first five at most
    pub looked_inside: Vec<NamedItem>,
    /// how many it looked inside in all
    pub looked_inside_in_all: u32,
    /// how many positions the search did not go into, since it does not search a shape such as a `box`
    pub left_as_they_stand: u32,
    /// how many positions were searched inside and not tested themselves, since the search could not derive their type
    pub not_tested: u32,
    /// The sentence's clause on the positions that `left_as_they_stand` and `not_tested` count, not yet data; `None` if both are 0.
    pub said_of_those: Option<NotYet>,
    /// A definition whose call the search left shut, and inside which the endpoint does stand. Looked for after the refusal was made, among the first four such definitions, for a list of one
    /// equation. `None` does not say that there is none: a limit may have cut that search short.
    pub stands_inside_a_call_of: Option<ShutCall>,
    /// The path's other endpoint does occur. Looked for after the refusal was made. `None` does not say that it does not: a limit may have cut that search short.
    pub the_other_endpoint_occurs: Option<Turned>,
}
}

antt_elab::shaped! {
/// An endpoint of a path.
pub enum Endpoint {
    /// at `0`
    Left,
    /// at `1`
    Right,
}
}

antt_elab::shaped! {
/// A definition whose calls a search has left as calls.
pub struct ShutCall {
    /// the definition; `to_write` is what to put in the list
    pub item: NamedItem,
    /// how the text can write it as an entry of the list, which opens its calls
    pub to_write: Quoted,
}
}

antt_elab::shaped! {
/// How the entry of the list is written that takes the equation the other way round.
pub struct Turned {
    /// the equation, as the list has it, without its `←` if it has one
    pub entry: Quoted,
    pub by: TurnedBy,
}
}

antt_elab::shaped! {
/// What turns an entry round.
pub enum TurnedBy {
    /// a `←` is written before it
    WritingTheArrow,
    /// its `←` is left out
    DroppingTheArrow,
}
}

antt_elab::shaped! {
/// An argument that an equation leaves open, and that nothing settles.
pub struct NotSettled {
    /// `rw` or `rw⁻¹`, by the name that `Prim` exports it under
    pub tactic: NamedItem,
    pub rewrites: Rewritten,
    pub argument: LeftOpen,
    /// The argument's type. A long one may be shown computed. `None`: it is not known, and the sentence has nothing between its backticks.
    pub of_type: Option<ShownTerm>,
    /// whether a proof of it was looked for, as a side condition
    pub sought: SoughtAsASideCondition,
    /// Whether a term of its type, added to the list, could fill it, so that the sentence offers that too. Not where the argument is itself a type, since every type of its universe would fit,
    /// nor where its type is not known.
    pub a_listed_term_could_fill_it: bool,
}
}

antt_elab::shaped! {
/// Whether a proof of an argument was looked for among the hypotheses and the list, as `simp` looks for a side condition.
pub enum SoughtAsASideCondition {
    /// it is no side condition
    No,
    /// it was, and none was found
    InVain {
        /// the bound that cut the search short, if one did
        cut_short_by: Option<BoundMet>,
    },
}
}

antt_elab::shaped! {
/// A part of what is rewritten that looks like an instance of an equation's side, and is not known to be one.
pub struct LooksLikeAnInstance {
    /// `rw` or `rw⁻¹`, by the name that `Prim` exports it under
    pub tactic: NamedItem,
    pub rewrites: Rewritten,
    /// what is rewritten
    pub whole: ShownTerm,
    /// the side that is looked for, with `?n …` for each argument that the equation leaves open
    pub side: ShownTerm,
    /// what stands in that part for `argument`
    pub stands_there: ShownTerm,
    pub argument: LeftOpen,
}
}

/// The tactic's name, in backticks.
pub(crate) fn ticked(to: &mut Wording, tactic: &NamedItem) {
    to.words("`").name(tactic).words("`");
}

/// " under the hypothesis `i = 0`" where the call stands in a branch of the context's cofibration, so that a refusal in one branch says which; else nothing.
pub(crate) fn under_the_hypothesis(to: &mut Wording, faces: &[ShownTerm]) {
    if !faces.is_empty() {
        to.words(" under the hypothesis `")
            .list(faces, " ∧ ", |to, face| {
                to.term(face);
            })
            .words("`");
    }
}

impl Worded for IllTypedMotive {
    /// The kernel's reason, what to do and the clause on what the reason shows come first. Every surface cuts a long message at its end, and the list of occurrences and the motive can be
    /// thousands of bytes long.
    fn word(&self, to: &mut Wording) {
        ticked(to, &self.tactic);
        to.words(": the motive that it builds is not a well-typed family: ");
        self.refusal.sentence(to);
        if self.gave_up {
            to.words(". The search for the occurrences that can be rewritten ran out of steps; `simp` with the same list (`simp (← e)` for `rw⁻¹ e`) may find them");
        }
        match self.rewrites {
            // (only a goal can take a hypothesis in)
            Rewritten::TheGoal => to
                .words(". If a hypothesis in the context has a type mentioning the rewritten term, move it into the goal through a typed `let` (`let r : (v : …) → … = ")
                .name(&self.tactic)
                .words(" e q in r v`); if"),
            Rewritten::TheTypeOfAHypothesis => to.words(". If"),
        };
        to.words(" a face of a square in ")
            .words(self.rewrites.in_words())
            .words(" is a path out of the rewritten endpoint, transport with `coe`/`com` and a written line instead; otherwise write the motive yourself with `subst`");
        self.refusal.whose_and_then(to);
        to.words("The motive, with its variable");
        if let Some(variable) = &self.variable {
            to.words(" ");
            ticked(to, variable);
        }
        to.words(" in place of the ")
            .number(self.occurrences as u64)
            .words(match self.occurrences {
                1 => " occurrence [",
                _ => " occurrences [",
            })
            .not_yet(&self.where_they_stand)
            .words("]");
        if let Some(said) = &self.left_unsearched {
            to.words(" [").not_yet(said).words("]");
        }
        under_the_hypothesis(to, &self.under);
        to.words(": `").term(&self.shown).words("`");
    }
}

/// The elaborator's `refusal`, and that `tactic` needs `what` determined.
pub(crate) fn needs_determined(
    to: &mut Wording,
    tactic: &NamedItem,
    refusal: &HeldMessage,
    what: &'static str,
    rewrites: &Rewritten,
) {
    ticked(to, tactic);
    to.words(": ").held(refusal).words(". ");
    ticked(to, tactic);
    to.words(" needs ")
        .words(what)
        .words(" fully determined before it searches ")
        .words(rewrites.in_words());
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::CasesAreTooLarge { nodes } => {
                to.words("the term to be rewritten occurs in the cases of a stuck eliminator, and rewritten they come to more than ")
                    .number(*nodes)
                    .words(" nodes");
                to.advice().words("use `simp`, rewrite in a smaller type, or write the family yourself and transport with `subst`");
            }
            Finding::ArgumentIsNotSettled { what } => {
                ticked(to, &what.tactic);
                to.words(": neither ")
                    .words(what.rewrites.in_words())
                    .words(" nor the list settles ");
                what.argument.which(to);
                to.words(" that this equation leaves open (implicit ones counted), of type `");
                if let Some(of_type) = &what.of_type {
                    to.term(of_type);
                }
                to.words("`");
                if let SoughtAsASideCondition::InVain { cut_short_by } = &what.sought {
                    to.words(", and no proof of it was found among the hypotheses and the list");
                    // (of rules, where `simp` speaks of lemmas: here the hypotheses are among them)
                    match cut_short_by {
                        Some(BoundMet::Depth { most }) => {
                            to.words(" (the search stopped ").number((*most).into());
                            to.words(" rules deep, with rules still to try)");
                        }
                        Some(BoundMet::Count { most }) => {
                            to.words(" (the search stopped after ");
                            to.number((*most).into()).words(" rules had fitted)");
                        }
                        None => {}
                    }
                }
                to.words(match what.a_listed_term_could_fill_it {
                    true => "; write it, or list a term of that type",
                    false => "; write it",
                });
            }
            Finding::EquationHasAnUnknownType { tactic, its_type } => {
                ticked(to, tactic);
                to.words(": the type of this path is not yet determined");
                its_type.which_it_is(to);
                its_type.or_else(to);
                to.words("name the path with a typed `let`");
            }
            // (What to do comes before the type: the type stands last, next to the clause that explains its unknowns.)
            Finding::EquationIsNoPath {
                tactic,
                its_type,
                it_is,
                whose,
            } => {
                ticked(to, tactic);
                to.words(" needs a homogeneous path `e : a ≡ b` for an equation");
                match it_is {
                    NoPath::ACube { dimensions } => to
                        .words(", and its type ends in a ")
                        .number(*dimensions as u64)
                        .words("-dimensional cube: rewrite along one dimension at a time, with `coe`/`com` by hand; the type is `"),
                    NoPath::TheIdentityFamily => to.words(", and its type ends in the identity family `Prim.Id`, not in a cubical path: `rw` along `Id` is not supported, so go through its path form; the type is `"),
                    NoPath::ADataType | NoPath::AFunctionType | NoPath::SomethingElse => to.words("; this has type `"),
                };
                to.term(its_type).words(match it_is {
                    NoPath::ACube { .. } | NoPath::TheIdentityFamily => "`",
                    NoPath::ADataType => "`, a data type, not a path type",
                    NoPath::AFunctionType => "`, which ends in no path type",
                    NoPath::SomethingElse => "`, not a path type",
                });
                to.clause(whose);
            }
            Finding::EquationLiesOverALineThatVaries {
                tactic,
                its_type,
                whose,
            } => {
                ticked(to, tactic);
                to.words(" needs a homogeneous path `a ≡ b` (both endpoints in one type), and this path lies over a line of types that varies: transport with `coe`/`com` and a line of types you write yourself; its type is `");
                to.term(its_type).words("`").clause(whose);
            }
            Finding::EquationShowsNotBothEnds {
                tactic,
                its_type,
                whose,
            } => {
                ticked(to, tactic);
                to.words(" needs a path with both endpoints, `a ≡ b`; this has type `");
                to.term(its_type)
                    .words("`, whose boundary does not give both endpoints")
                    .clause(whose);
            }
            Finding::MotiveIsIllTyped { motive } => {
                to.clause(&**motive);
            }
            Finding::PathIsNotDetermined {
                tactic,
                rewrites,
                part,
                refusal,
            } => needs_determined(to, tactic, refusal, part.in_words(), rewrites),
            Finding::WhatItRewritesIsNotDetermined {
                tactic,
                rewrites,
                an_end_is_open,
                refusal,
            } => {
                needs_determined(to, tactic, refusal, rewrites.in_words(), rewrites);
                // (`rw L at h`, whatever the tactic: `rw⁻¹` has no such form)
                if let Rewritten::TheGoal = rewrites {
                    to.words(" (`rw L at h` needs no goal: it rewrites the type of a term `h` that you already have, each equation's left side to its right");
                    // (the commonest cause by far, in a rewriting of a math library: 36 of the 56 refusals of this kind)
                    if *an_end_is_open {
                        to.words("; and if this call is a step of a chain, `p ∙ q`, beside another such call, nothing states the point between the two: one call with both equations in its list, `");
                        to.name(tactic).words(" (e₁, e₂) t`, needs none");
                    }
                    to.words(")");
                }
            }
            Finding::FirstInstanceDoesNotFit {
                tactic,
                rewrites,
                stands_there,
                argument,
            } => {
                ticked(to, tactic);
                to.words(": the first part of ")
                    .words(rewrites.in_words())
                    .words(
                        " that looks like an instance of this equation's side does not fit it: `",
                    )
                    .term(stands_there)
                    .words("` stands there for ");
                argument.word(to);
                to.words(", and cannot be that argument");
                to.advice().words("write the equation's arguments");
            }
            Finding::GivenDoesNotFit { given, wanted } => {
                to.words("the listed `")
                    .term(given)
                    .words("` looks as if it fitted an argument of type `")
                    .term(wanted)
                    .words("` that this equation leaves open, and does not");
                to.advice().words("write that argument");
            }
            Finding::ListHasNoEquation { tactic } => {
                ticked(to, tactic);
                to.words(" needs an equation in its list: none of these entries has a type that ends in a path `a ≡ b`");
            }
            Finding::NoOccurrenceOfTheEndpoint { what } => what.word(to),
            Finding::NoPartIsAnInstance {
                tactic,
                rewrites,
                whole,
                side,
                the_other_side_fits,
            } => {
                ticked(to, tactic);
                to.words(": no part of ")
                    .words(rewrites.in_words())
                    .words(" `")
                    .term(whole)
                    .words("` is an instance of `")
                    .term(side)
                    .words("`, where each `?n …` is an argument that the equation leaves open");
                if let Some(turned) = the_other_side_fits {
                    to.words(". A part does fit the equation's other side");
                    turned.word(to, "looks for that one");
                }
            }
            Finding::PartCannotBeCheckedYet { looks_like } => {
                looks_like.word(to);
                to.words(", cannot be checked until what its type turns on is known");
                to.advice().words("write the equation's arguments");
            }
            Finding::PartIsNotOfTheArgumentsType { looks_like } => {
                looks_like.word(to);
                to.words(", is not of that argument's type");
                to.advice().words("write the equation's arguments");
            }
            Finding::SideToFindIsABareVariable { tactic, rewrites } => {
                ticked(to, tactic);
                to.words(": the side of this equation that is to be found in ")
                    .words(rewrites.in_words())
                    .words(" is a bare variable, which every part of ")
                    .words(rewrites.in_words())
                    .words(" fits");
                to.advice().words("give the equation its arguments");
            }
        }
    }
}

impl LooksLikeAnInstance {
    /// As far as "…, which stands there for argument 2 of the 3 that the equation leaves open (implicit ones counted)".
    pub(crate) fn word(&self, to: &mut Wording) {
        ticked(to, &self.tactic);
        to.words(": a part of ")
            .words(self.rewrites.in_words())
            .words(" `")
            .term(&self.whole)
            .words("` looks like an instance of `")
            .term(&self.side)
            .words("`, but `")
            .term(&self.stands_there)
            .words("`, which stands there for ");
        self.argument.word(to);
    }
}

impl Worded for NoOccurrence {
    /// (What to do comes before the endpoint, the goal and the list of what was unfolded, which are long: a message is cut at its cap from the end.)
    fn word(&self, to: &mut Wording) {
        let (whole, on_the_goal) = (
            self.rewrites.in_words(),
            matches!(self.rewrites, Rewritten::TheGoal),
        );
        ticked(to, &self.tactic);
        to.words(": no occurrence of the path's ")
            .words(match self.side {
                Endpoint::Left => "left",
                Endpoint::Right => "right",
            })
            .words(" endpoint in ")
            .words(whole)
            .words(".");
        if let Some(shut) = &self.stands_inside_a_call_of {
            to.words(" The endpoint stands inside a call of `")
                .quoted(&shut.to_write)
                .words("`, which the search left shut: put `")
                .quoted(&shut.to_write)
                .words("` in the list as well, and that call is opened.");
        }
        if let Some(turned) = &self.the_other_endpoint_occurs {
            to.words(" The path's other endpoint does occur in ")
                .words(whole);
            turned.word(to, "rewrites that one.");
        }
        let a_cure =
            self.stands_inside_a_call_of.is_some() || self.the_other_endpoint_occurs.is_some();
        to.words(if a_cure { " Else write" } else { " Write" })
            .words(" the family yourself and transport, ")
            .words(match (&self.side, on_the_goal) {
                (Endpoint::Left, true) => "`subst (λ x. …) (sym e) t`",
                (Endpoint::Right, true) => "`subst (λ x. …) e t`",
                (Endpoint::Left, false) => "`subst (λ x. …) e h`",
                (Endpoint::Right, false) => "`subst (λ x. …) (sym e) h`",
            })
            .words(".");
        if self.the_whole_shows_the_endpoint {
            let (it, shows) = match on_the_goal {
                true => (" The goal", "the goal"),
                false => (" That type", "the type"),
            };
            to.words(it).words(" as printed shows that endpoint, but it is printed as written: either the endpoint stands under a call that computes, and what that computes to keeps only its parts or drops it (a projection of a pair or record has fired, a function by cases has taken a step, a definition does not use that argument), or it stands at a place that is not searched (a dimension, a face, a constructor's parameter), or what ").words(shows).words(" shows is another term that is written alike (a path at the dimension `0` is written as a function at the number `0` is).");
        }
        to.words(" The search is in what ")
            .words(whole)
            .words(" computes to. A call of which no clause has fired shows only its arguments, unless the list names its definition, as in `")
            .name(&self.tactic)
            .words(match on_the_goal {
                true => " (e, d) t`",
                false => " (e, d) at h`",
            });
        if let Some(said) = &self.said_of_those {
            to.words(" [").not_yet(said).words("]");
        }
        to.words(". Looked for `")
            .term(&self.endpoint)
            .words("` in ")
            .words(whole)
            .words(" `")
            .term(&self.whole)
            .words("`");
        under_the_hypothesis(to, &self.under);
        let shown = LOOKED_SHOWN as u32;
        if self.looked_inside_in_all > 0 {
            to.words(" (looked inside ")
                .list(&self.looked_inside, ", ", ticked);
            if self.looked_inside_in_all > shown {
                to.words(" and ")
                    .number(u64::from(self.looked_inside_in_all - shown))
                    .words(" more definitions");
            }
            to.words(")");
        }
    }
}

/// How many of the definitions a search looked inside a refusal names.
pub(crate) const LOOKED_SHOWN: usize = 5;

impl LeftOpen {
    /// "argument 2 (`n`) of the 3 that the equation leaves open (implicit ones counted)"
    pub(crate) fn word(&self, to: &mut Wording) {
        self.which(to);
        to.words(" that the equation leaves open (implicit ones counted)");
    }

    /// "argument 2 (`n`) of the 3"
    pub(crate) fn which(&self, to: &mut Wording) {
        to.words("argument ").number(u64::from(self.nth));
        if let Some(named) = &self.named {
            to.words(" (`").name(named).words("`)");
        }
        to.words(" of the ").number(u64::from(self.among));
    }
}

impl Turned {
    pub(crate) fn word(&self, to: &mut Wording, does: &'static str) {
        let (before, after) = match self.by {
            TurnedBy::WritingTheArrow => (": `← ", "` in the list "),
            TurnedBy::DroppingTheArrow => (": `", "` in the list, without the `←`, "),
        };
        to.words(before)
            .quoted(&self.entry)
            .words(after)
            .words(does);
    }
}
