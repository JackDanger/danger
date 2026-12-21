// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `omega` finds, as data and in words.

use super::*;

antt_elab::shaped! {
/// What `omega`'s own code finds.
pub enum Finding of a tactic {
    /// An entry of the list that is no part of the kit, and is neither read as a fact nor as a rule. The name of a definition is told beside the call's own refusal, unless a term is unread too.
    EntryIsNotRead = "omega-entry-is-not-read" in TacticRefused, EntryUnusable {
        entry: Quoted,
        its_type: ShownTerm,
        fields: NotLookedInto,
    },
    /// The goal does not follow from what was read: all of that holds, and the goal fails, at these values of the atoms.
    GoalDoesNotFollow = "omega-goal-does-not-follow" in TacticRefused, NothingFound {
        /// Atoms with their values: all of them, if there are few enough; else the first so many that are not 0.
        fails_at: Vec<AtomAt>,
        /// how many atoms there are, but for the monomials that the reading writes for itself
        atoms: usize,
        /// how many of them are at 0
        at_zero: usize,
        /// The goal, unfolded as far as its statement, if no atom was read and it is short. Left out for `search` and for a tried call.
        closed: Option<ShownTerm>,
        /// An atom that names a variable which is an atom too, so that the values may be no real counterexample. Left out likewise.
        untied: Option<Box<Untied>>,
        read: Box<Reading>,
    },
    /// The goal has more than `parts` parts, and from there on the call has taken more than `steps` steps.
    GoalHasTooManyParts = "omega-goal-has-too-many-parts" in TacticRefused, BoundMet { parts: u32, steps: u64 },
    /// The goal, or a part of it, is none of the forms that `omega` reads.
    GoalIsNotRead = "omega-goal-is-not-read" in TacticRefused, CallIllFormed {
        /// the way to the part; empty of the whole goal
        way: Vec<WayStep>,
        shown: ShownTerm,
        /// its head form, where that prints otherwise than the part itself
        computes_to: Option<ShownTerm>,
        /// what it is by its head form, where `omega` can say
        is: Option<Box<NotRead>>,
        /// of a part: what kind of type the whole goal is
        whole_is: Option<Box<KindOfType>>,
        /// the variables in those two prints that stand for proofs of earlier parts
        stand_ins: Vec<StandsIn>,
    },
    /// The goal is not determined yet. The elaborator's own refusal says which unknown is open.
    GoalIsNotDetermined = "omega-goal-is-not-determined" in CannotInfer, NotDeterminedYet { refusal: HeldMessage },
    /// The call does not have the theorems of the `nat` extension, from which `omega` builds its proofs.
    NoKit = "omega-has-no-kit" in TacticRefused, CallIllFormed {
        /// the `use` line that brings them
        add: Box<Import>,
    },
    /// The mark `←` stands on an entry: `omega` takes a fact either way round.
    MarkOnAnEntry = "omega-mark-on-an-entry" in TacticRefused, EntryUnusable { entry: Quoted },
    /// The reading of the goal and the hypotheses met a bound.
    ReadingStopped = "omega-reading-stopped" in TacticRefused, BoundMet {
        met: Bound,
        /// the part of the goal that was to be proved, if it is not the whole
        part: Option<Box<PartOfTheGoal>>,
        /// what a listed rule has turned the goal, or that part, into. (No word says it. The counts of what was read are not kept: a reading that stopped has not counted.)
        turned: Option<ShownTerm>,
    },
    /// To decide whether all that was read can hold while the goal fails took more steps than one question to the solver may take.
    SolvingStopped = "omega-solving-stopped" in TacticRefused, BoundMet {
        most: u64,
        read: Box<Reading>,
    },
}
}

antt_elab::shaped! {
/// What a goal, or a part of one, that `omega` does not read is.
pub enum NotRead {
    /// a type of this kind
    OfAKind { kind: KindOfType },
    /// A record one of whose fields is private to another module: no proof of it can be written where the call stands.
    HasAPrivateField {
        /// what kind of type it is, where that is known
        kind: Option<KindOfType>,
        field: NamedItem,
    },
    /// stuck on a native operation, which computes at literals alone
    StuckOnANativeOperation { operation: NamedItem },
    /// Stuck on a definition that does not unfold where the call stands.
    StuckOnWhatDoesNotUnfold {
        definition: NamedItem,
        /// the call stands in a signature, which is read with nothing unfolded
        in_a_signature: bool,
    },
    /// Stuck on a variable.
    StuckOnAVariable {
        variable: NamedItem,
        /// it is the variable itself that is eliminated, and a text can write it: so it computes once the variable is split into its cases
        splitting_helps: bool,
    },
}
}

antt_elab::shaped! {
/// What kind of type a type is, by its head form.
pub enum KindOfType {
    /// a universe
    Universe,
    /// a function of a dimension, of a cofibration or of a face's proof
    FunctionOfADimension,
    /// a function of a term
    Function,
    /// a path, and not between native numbers; `ends_in`: the type of its ends, if they have one and it is not the native numbers
    Path { ends_in: Option<ShownTerm> },
    /// an extension type of several dimensions
    Extension,
    /// a structural product of so many types
    Product { of: usize },
    /// a structural record type with so many fields
    RecordType { fields: usize },
    /// a declared data type
    DataType { name: NamedItem },
    /// a declared record
    Record { name: NamedItem },
    /// a cubical subtype
    CubicalSubtype,
}
}

antt_elab::shaped! {
/// A variable that stands for a proof of an earlier part of the goal, where a later part that mentions that proof is looked at.
pub struct StandsIn {
    pub variable: NamedItem,
    /// the way to the part whose proof it stands for
    pub way: Vec<WayStep>,
}
}

impl Worded for KindOfType {
    fn word(&self, to: &mut Wording) {
        match self {
            KindOfType::Universe => to.words("a universe"),
            KindOfType::FunctionOfADimension => to.words("a function of a dimension, of a cofibration or of a face's proof, which it does not enter"),
            KindOfType::Function => to.words("a function"),
            KindOfType::Path { ends_in: None } => to.words("a path, and not between native numbers"),
            KindOfType::Path { ends_in: Some(it) } => to.words("a path with its ends in `").term(it).words("`, and not between native numbers"),
            KindOfType::Extension => to.words("an extension type of several dimensions"),
            KindOfType::Product { of: 2 } => to.words("a pair"),
            KindOfType::Product { of } => to.words("a product of ").number(*of as u64).words(" types"),
            KindOfType::RecordType { fields: 0 } => to.words("a record type with no field"),
            KindOfType::RecordType { fields: 1 } => to.words("a record type with one field"),
            KindOfType::RecordType { fields } => to
                .words("a record type with ")
                .number(*fields as u64)
                .words(" fields"),
            KindOfType::DataType { name } => to.words("the data type `").name(name).words("`"),
            KindOfType::Record { name } => to.words("the record `").name(name).words("`"),
            KindOfType::CubicalSubtype => to.words("a cubical subtype"),
        };
    }
}

antt_elab::shaped! {
/// An atom, a term that `omega` does not look into, with its value in a model.
pub struct AtomAt {
    pub atom: ShownTerm,
    pub value: i128,
}
}

antt_elab::shaped! {
/// A bound that the reading met.
pub enum Bound {
    /// more atoms than `most`
    Atoms { most: usize },
    /// more facts about numbers than `most`
    Facts { most: usize },
    /// more case splits in the goal than `most`
    Splits { most: usize },
    /// more cases that had to be split than `most`
    Cases { most: usize },
    /// more steps than `most`, which is what `search` gives the attempt that it makes; `search` goes on, and does not show this refusal
    Share { most: u64 },
}
}

antt_elab::shaped! {
/// A bound that the attempt which takes sums apart met: more of these than `most`.
pub enum BoundOfTheLastAttempt {
    /// atoms
    Atoms { most: usize },
    /// facts about numbers
    Facts { most: usize },
    /// case splits that the goal brings
    SplitsRead { most: usize },
    /// case splits to make
    SplitsMade { most: usize },
    /// steps for one question to the solver
    Steps { most: usize },
}
}

antt_elab::shaped! {
/// A part of the goal: a field of a record or of a pair, or what a function ends in.
pub struct PartOfTheGoal {
    /// what one writes after a proof of the goal to come to it
    pub way: Vec<WayStep>,
    pub shown: ShownTerm,
    /// its number among the statements that the goal comes to, from 1
    pub statement: usize,
    /// how many those are
    pub statements: usize,
    /// it lies under a binder of the goal's own
    pub under_a_binder: bool,
}
}

antt_elab::shaped! {
/// A step of the way to a part of the goal.
pub enum WayStep {
    /// into a field
    Field { name: NamedItem },
    /// under a binder of the goal's own
    Under { binder: NamedItem },
}
}

antt_elab::shaped! {
/// What `omega` read before it found no proof.
pub struct Reading {
    /// the part of the goal that was to be proved, if it is not the whole
    pub part: Option<PartOfTheGoal>,
    /// what a listed rule has turned the goal, or that part, into
    pub turned: Option<ShownTerm>,
    /// hypotheses in reach, binders of the goal's own and entries of the list that were read
    pub hypotheses_read: usize,
    /// how many of those come from the fields of hypotheses that are records, if there was a field or a seal at all
    pub from_fields: Option<usize>,
    /// How many case splits it made; what is told is one case of them. (Which case of each is not kept: a case's number says nothing without its split, which is no datum yet.)
    pub splits: usize,
    /// hypotheses that were read and share no atom with the goal, directly or through others
    pub apart: usize,
    /// groups of those of which it did not find out whether they are absurd by themselves
    pub untried: usize,
    /// hypotheses in reach that are no numbers and that it does not read
    pub unread: usize,
    /// hypotheses that were left out because a bound was met in them
    pub beyond: usize,
    /// what the walk over the fields of records could not look into, if there was a field or a seal at all
    pub fields: Option<NotLookedInto>,
    /// The attempt with the products multiplied out stopped at its bound of so many atoms: what is told is an attempt without that.
    pub multiplying_stopped_at: Option<usize>,
    /// A product came to more than so many monomials, and was not multiplied out.
    pub a_product_was_left_past: Option<usize>,
    /// The attempt that takes sums apart stopped at this bound: what is told is the attempt before it.
    pub splitting_stopped_at: Option<BoundOfTheLastAttempt>,
    /// what came of the listed lemmas that are taken at an atom, if one fitted an atom
    pub at_atoms: Option<AtAtoms>,
}
}

antt_elab::shaped! {
/// An atom, and a variable that it names.
pub struct Untied {
    pub atom: ShownTerm,
    pub variable: ShownTerm,
}
}

antt_elab::shaped! {
/// What came of the listed lemmas that are taken at an atom.
pub struct AtAtoms {
    /// how many facts they brought
    pub facts: usize,
    /// the first few premises that were not proved, so that a lemma which fits an atom was not taken there
    pub wanted: Vec<ShownTerm>,
    /// how many more there are
    pub more_wanted: usize,
    /// one of these bounds was met, or the steps for the hypotheses that are functions or for the deep parts of lemmas were spent
    pub cut_at: Option<TakenAndTried>,
    /// The attempt with those facts stopped at this bound: what is told is the attempt before it.
    pub stopped_at: Option<BoundOfTheLastAttempt>,
}
}

antt_elab::shaped! {
/// How often the lemmas at an atom may be taken for one statement, how often they may lead on to a larger atom, and how many statements of their premises may be tried.
pub struct TakenAndTried {
    pub taken: usize,
    pub grown: usize,
    pub tried: usize,
}
}

impl BoundOfTheLastAttempt {
    /// "more than 64 atoms."
    pub(crate) fn say(&self, to: &mut Wording) {
        use BoundOfTheLastAttempt::*;
        let (most, what) = match self {
            Atoms { most } => (most, " atoms."),
            Facts { most } => (most, " facts."),
            SplitsRead { most } => (most, " case splits in the goal."),
            SplitsMade { most } => (most, " case splits to make."),
            Steps { most } => (most, " steps for one question to its solver."),
        };
        to.words("more than ").number(*most as u64).words(what);
    }
}

impl AtAtoms {
    pub(crate) fn say(&self, to: &mut Wording) {
        match &self.stopped_at {
            None if self.facts == 0 => {}
            None => {
                to.words(" Of what it read, ")
                    .number(self.facts as u64)
                    .words(" fact(s) are what lemmas of the list, or hypotheses that are functions, say of its atoms.");
            }
            Some(met) => {
                to.words(" An attempt with what lemmas of the list, or hypotheses that are functions, say of its atoms stopped at a bound of its own: ");
                met.say(to);
            }
        }
        if !self.wanted.is_empty() {
            to.words(" A lemma of the list, or a hypothesis that is a function, fits an atom and was not taken there, since `omega` did not prove its premise: ");
            to.list(&self.wanted, ", ", |to, premise| {
                to.words("`").term(premise).words("`");
            });
            if self.more_wanted > 0 {
                to.words(", and ")
                    .number(self.more_wanted as u64)
                    .words(" more");
            }
            to.words(".");
        }
        if let Some(most) = &self.cut_at {
            to.words(" It takes lemmas at atoms at most ")
                .number(most.taken as u64)
                .words(" times, follows them at most ")
                .number(most.grown as u64)
                .words(" times to a larger atom, and tries at most ")
                .number(most.tried as u64)
                .words(" statements of their premises. It has met one of these bounds, or spent the steps that it has for hypotheses that are functions, or for what lies deep in a lemma.");
        }
    }
}

/// What stands before each step of a way from a proof of the goal: `p.1.fits`, `(p κs).0`. Unless `named`, the proof is left out where no bracket holds it: `.1.fits`.
pub(crate) fn before_the_steps(way: &[WayStep], named: bool) -> Vec<Vec<&'static str>> {
    let a_field = |k: usize| matches!(way[k], WayStep::Field { .. });
    let closes = |k: usize| k > 0 && a_field(k) && !a_field(k - 1);
    let brackets = (0..way.len()).filter(|k| closes(*k)).count();
    let proof = match named || brackets > 0 {
        true => the_proofs_name(way),
        false => "",
    };
    let before = |k: usize| {
        let joint = match a_field(k) {
            true if closes(k) => ").",
            true => ".",
            false if k == 0 && proof.is_empty() => "",
            false => " ",
        };
        match k {
            0 => [vec!["("; brackets], vec![proof, joint]].concat(),
            _ => vec![joint],
        }
    };
    (0..way.len()).map(before).collect()
}

/// A way as one writes it ([`before_the_steps`]).
pub(crate) fn say_the_way(way: &[WayStep], named: bool, to: &mut Wording) {
    for (step, before) in way.iter().zip(before_the_steps(way, named)) {
        let (WayStep::Field { name } | WayStep::Under { binder: name }) = step;
        before.into_iter().fold(&mut *to, Wording::words).name(name);
    }
}

/// A name for a proof of the goal that no step of the way has.
pub(crate) fn the_proofs_name(way: &[WayStep]) -> &'static str {
    let taken = |p: &str| {
        (way.iter()).any(|step| matches!(step, WayStep::Under { binder } if binder.spelled() == p))
    };
    (["p", "q", "r", "s"].into_iter())
        .find(|p| !taken(p))
        .unwrap_or("p")
}

/// What a way means.
pub(crate) fn say_what_the_way_means(way: &[WayStep], to: &mut Wording) {
    let p = the_proofs_name(way);
    to.words("what `");
    say_the_way(way, true, to);
    to.words("` proves if `")
        .words(p)
        .words("` proves the goal");
}

/// " in the part `…` of the goal", or nothing of the whole goal.
pub(crate) fn say_in_which_part(part: Option<&PartOfTheGoal>, to: &mut Wording) {
    if let Some(part) = part {
        to.words(" in the part `");
        say_the_way(&part.way, false, to);
        to.words("` of the goal");
    }
}

pub(crate) const SMALLER: &str =
    "Prove a part of the goal as a lemma of its own, with fewer hypotheses in reach";

impl Reading {
    /// How a further fact is listed. (The list stands outside a binder that `omega` has entered.)
    fn listing(&self) -> &'static str {
        match self.part.as_ref().is_some_and(|part| part.under_a_binder) {
            false => "`omega h`",
            true => {
                "`omega h`; for one that mentions a binder of the goal's own, write the binder: `λ x. omega (h x)`"
            }
        }
    }

    /// Where the walk over the fields met its bound.
    fn advise(&self, to: &mut Wording) {
        if (self.fields.as_ref()).is_some_and(|fields| fields.bound.is_some()) {
            to.advice_that_may_not_bear().words(
                "`grind` with the same list opens more records, and may find the fact by itself",
            );
        }
    }

    /// What the sentences around call the goal, and what was read. `with_values`: the refusal shows values, and has shown what a rule turned the goal into.
    fn say(&self, to: &mut Wording, with_values: bool) {
        match (&self.part, &self.turned) {
            (None, None) => {}
            (None, Some(_)) if with_values => {}
            (None, Some(turned)) => {
                to.words("By \"the goal\" is meant `")
                    .term(turned)
                    .words("`, from which a listed rule or a hypothesis proves the goal as it is written. ");
            }
            (Some(part), None) => {
                to.words("By \"the goal\" is meant that part, `")
                    .term(&part.shown)
                    .words("` (");
                say_what_the_way_means(&part.way, to);
                to.words("). ");
            }
            (Some(part), Some(_)) if with_values => {
                to.words(
                    "By \"the goal\" is meant what the rule proves that part from. The part is ",
                );
                say_what_the_way_means(&part.way, to);
                to.words(". ");
            }
            (Some(part), Some(turned)) => {
                to.words("By \"the goal\" is meant `")
                    .term(turned)
                    .words("`, from which a listed rule or a hypothesis proves that part (");
                say_what_the_way_means(&part.way, to);
                to.words("). ");
            }
        }
        to.words("It read ")
            .number(self.hypotheses_read as u64)
            .words(match self.hypotheses_read {
                1 => " hypothesis about numbers",
                _ => " hypotheses about numbers",
            });
        if let Some(fields) = self.from_fields.filter(|fields| *fields > 0) {
            to.words(", ")
                .number(fields as u64)
                .words(" of them from the fields of hypotheses that are records");
        }
        if self.splits > 0 {
            to.words(", and split ")
                .number(self.splits as u64)
                .words(" time(s), of which this is one case");
        }
        to.words(".");
        if self.apart > 0 {
            let (have, are) = match self.apart {
                1 => (" of them has", ", and is not absurd by itself."),
                _ => (" of them have", ", and are not absurd by themselves."),
            };
            to.words(" ")
                .number(self.apart as u64)
                .words(have)
                .words(" no atom in common with the goal, directly or through others");
            match self.untried {
                0 => {
                    to.words(are);
                }
                n => {
                    to.words("; for ").number(n as u64).words(
                        " group(s) of those it did not find out whether they are absurd by themselves.",
                    );
                }
            }
        }
        if self.unread > 0 {
            to.words(" It passed over ")
                .number(self.unread as u64)
                .words(" in reach that it does not read.");
        }
        if self.beyond > 0 {
            to.words(" It left out ")
                .number(self.beyond as u64)
                .words(" in which it met a bound of its own.");
            if with_values {
                to.words(" The values may break those, so the goal may hold: ")
                    .words("prove a part as a lemma of its own, with fewer hypotheses in reach.");
            }
        }
        if let Some(fields) = &self.fields {
            to.clause(fields);
        }
        if let Some(most) = self.multiplying_stopped_at {
            to.words(" In all that, each product of two unknowns counted as an unknown of its own. `omega` also tried with the products multiplied out, and stopped at a bound of its own: each monomial is then an atom, and it takes at most ")
                .number(most as u64)
                .words(" atoms. Prove the equation between the products as a lemma of its own, or hand it over in the list.");
        }
        if let Some(most) = self.a_product_was_left_past {
            to.words(" A product that comes to more than ")
                .number(most as u64)
                .words(" monomials was not multiplied out. If the goal turns on it, state what a part of it comes to as a lemma, and rewrite by that first.");
        }
        if let Some(met) = &self.splitting_stopped_at {
            to.words(" A last attempt, which takes a `⊎` apart and knows a division by an unknown, stopped at a bound of its own: ");
            met.say(to);
            to.words(" Prove a part as a lemma of its own, or take a `⊎` apart yourself.");
        }
        if let Some(at_atoms) = &self.at_atoms {
            at_atoms.say(to);
        }
        if let Some(part) = self.part.as_ref().filter(|part| part.statements > 1) {
            to.words(" That part is statement ")
                .number(part.statement as u64)
                .words(" of the ")
                .number(part.statements as u64)
                .words(" that the whole goal comes to")
                .words(match part.statement > 1 {
                    true => "; those before it are proved.",
                    false => ".",
                });
        }
    }
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::EntryIsNotRead {
                entry,
                its_type,
                fields,
            } => {
                to.words("`omega` does not read the entry `")
                    .quoted(entry)
                    .words("`, whose type is `")
                    .term(its_type)
                    .words("`: it reads `≤`, `<`, `≡` and `≢` between native numbers, `¬ (a ≤ b)` and `¬ (a < b)`, `⊥`, a record that has such a field, a `⊎` of such, and a rule: a function whose last argument or whose result is such a statement or a pair of such, and not both, where nothing depends on that last argument and every other argument shows in the one of the two that is not read. It also takes a function that ends in what it reads at each term that fits it, if one term of that result, such as `f a b`, shows every argument but the premises, and the premises come last. Any other lemma is listed with its arguments, `lemma x`.")
                    .clause(fields);
            }
            Finding::GoalDoesNotFollow {
                fails_at,
                atoms,
                at_zero,
                closed,
                untied,
                read,
            } => {
                match (&read.part, &read.turned) {
                    (None, None) => {
                        to.words("`omega`: the goal does not follow from what it read. All of that holds, and the goal fails");
                    }
                    (None, Some(turned)) => {
                        to.words("`omega`: a listed rule or a hypothesis proves the goal from `")
                            .term(turned)
                            .words("`, and that does not follow from what it read. All of that holds, and it fails");
                    }
                    (Some(part), None) => {
                        to.words("`omega`: the part `");
                        say_the_way(&part.way, false, to);
                        to.words("` of the goal does not follow from what it read. All of that holds, and the part fails");
                    }
                    (Some(part), Some(turned)) => {
                        to.words("`omega`: a listed rule or a hypothesis proves the part `");
                        say_the_way(&part.way, false, to);
                        to.words("` of the goal from `")
                            .term(turned)
                            .words("`, and that does not follow from what it read. All of that holds, and it fails");
                    }
                }
                if let Some(goal) = closed {
                    to.words(": it has no unknown, and computes to `")
                        .term(goal)
                        .words("`");
                }
                for (i, AtomAt { atom, value }) in fails_at.iter().enumerate() {
                    to.words(if i == 0 { ", at `" } else { ", `" })
                        .term(atom)
                        .words("` = ")
                        .signed(*value);
                }
                // (of many atoms those at 0 were left out, with what a message cannot hold; and any whose value is too long)
                if *atoms > fails_at.len() {
                    let rest = atoms - fails_at.len();
                    let at_zero = at_zero - fails_at.iter().filter(|at| at.value == 0).count();
                    if fails_at.is_empty() && rest == at_zero {
                        to.words(", at 0 for every atom");
                    } else if fails_at.is_empty() {
                        to.words(", at values of which some are too long to tell");
                    } else if rest == at_zero {
                        to.words(", and 0 for every other atom");
                    } else {
                        to.words(", and others: ")
                            .number(rest as u64)
                            .words(" in all, ")
                            .number(at_zero as u64)
                            .words(" of them at 0");
                    }
                }
                to.words(". ");
                if let Some(it) = untied {
                    to.words("These values may be no real counterexample: `omega` takes `")
                        .term(&it.atom)
                        .words("` for a number of its own, and may not know how it depends on `")
                        .term(&it.variable)
                        .words("`. ");
                }
                read.say(to, true);
                to.words(
                    " A fact that it needs may stand in no hypothesis: hand it over in the list, ",
                )
                .words(read.listing());
                to.advice_that_may_not_bear().words("`grind` with the same list may prove it: it also splits on the premise of a hypothesis, opens more records and compares products by their factors");
            }
            Finding::GoalHasTooManyParts { parts, steps } => {
                to.words("`omega` stopped at a bound of its own: for a goal of more than ")
                    .number(u64::from(*parts))
                    .words(" parts it takes at most ")
                    .number(*steps)
                    .words(" steps. Prove a part of the goal as a lemma of its own. (A part is a field of a record or of a pair, what a function ends in, or a case of a `⊎`; the parts of a part count too.)");
            }
            Finding::GoalIsNotRead {
                way,
                shown,
                computes_to,
                is,
                whole_is,
                stand_ins,
            } => {
                // (What it is, and what to do, stand first and in words: the prints are long, a long print is cut in the middle, and authors cut the lines: spec §7.2, "What to put first".)
                match way.is_empty() {
                    true => {
                        to.words("`omega` does not read the goal");
                    }
                    false => {
                        to.words("`omega` does not read the part `");
                        say_the_way(way, false, to);
                        to.words("` of the goal");
                    }
                }
                let by_hand = match way.is_empty() {
                    true => "",
                    false => {
                        " Write the record or the λ yourself, with `omega` at the parts that it reads."
                    }
                };
                match is.as_deref() {
                    None => {
                        to.words(".").words(by_hand);
                    }
                    Some(NotRead::OfAKind { kind }) => {
                        to.words(": it is ").clause(kind).words(".").words(by_hand);
                    }
                    Some(NotRead::HasAPrivateField { kind, field }) => {
                        if let Some(kind) = kind {
                            to.words(": it is ")
                                .clause(kind)
                                .words(", whose field `")
                                .name(field)
                                .words("` is private to another module: no proof of it can be written here");
                        }
                        to.words(". Prove it by a lemma of the module that declares the record.");
                    }
                    Some(NotRead::StuckOnANativeOperation { operation }) => {
                        to.words(": it is stuck on the native operation `")
                            .name(operation)
                            .words("`, which computes at literals alone. List a rule that says what the statement means: `omega lemma`.");
                    }
                    Some(NotRead::StuckOnWhatDoesNotUnfold {
                        definition,
                        in_a_signature,
                    }) => {
                        to.words(": it is stuck on `")
                            .name(definition)
                            .words("`, which does not unfold here.");
                        match in_a_signature {
                            false => to
                                .words(" If this module may unfold `")
                                .name(definition)
                                .words("`, name it on an `unfolding` line under the signature; if not, use a lemma about it."),
                            true => to
                                .words(" A signature is read with nothing unfolded: use a lemma about `")
                                .name(definition)
                                .words("`."),
                        };
                    }
                    Some(NotRead::StuckOnAVariable {
                        variable,
                        splitting_helps,
                    }) => {
                        to.words(": it is stuck on the variable `")
                            .name(variable)
                            .words("`.");
                        if *splitting_helps {
                            to.words(" It computes once `")
                                .name(variable)
                                .words("` is split into its cases.");
                        }
                        to.words(by_hand);
                    }
                }
                match way.is_empty() {
                    true => {
                        to.words(" The goal is `");
                    }
                    false => {
                        to.words(" That part (");
                        say_what_the_way_means(way, to);
                        if let Some(whole) = whole_is {
                            to.words(", ").clause(&**whole);
                        }
                        to.words(") is `");
                    }
                }
                to.term(shown).words("`");
                if let Some(computed) = computes_to {
                    to.words(", which computes to `").term(computed).words("`");
                }
                for StandsIn { variable, way } in stand_ins {
                    to.words(", where `")
                        .name(variable)
                        .words("` stands for a proof of the part `");
                    say_the_way(way, false, to);
                    to.words("`");
                }
                to.words(". `omega` proves `a ≤ b`, `a < b`, `a ≡ b` and `a ≢ b` between native numbers (`Prim.Native.Nat`), `¬ (a ≤ b)` and `¬ (a < b)`, `⊥`, what a listed rule makes of one of these (`lt→ltb : (m n : ℕ) → m < n → T (ltb m n)`), a record, a pair or a function whose every part is one of these, and a `⊎` of which a side holds");
            }
            Finding::GoalIsNotDetermined { refusal } => {
                to.words("`omega`: ").held(refusal).words(". `omega` proves a statement that is known where the call stands; here the statement would have to come from its proof. Give that argument, or state the fact by itself, in a `let` with its type or as a lemma");
            }
            Finding::NoKit { add } => has_no_kit(to.words("`omega`"), add),
            Finding::MarkOnAnEntry { entry } => {
                to.words("`omega` takes a fact either way round, so its list has no use for the mark in `")
                    .quoted(entry)
                    .words("`: take it off");
            }
            Finding::ReadingStopped { met, part, .. } => {
                to.words("`omega` stopped at a bound of its own");
                say_in_which_part(part.as_deref(), to);
                to.words(", having met ");
                match met {
                    Bound::Atoms { most } => {
                        to.words("more than ").number(*most as u64).words(" atoms (an atom is a term that it does not look into: a variable, a call, a product of two unknowns)");
                    }
                    Bound::Facts { most } => {
                        to.words("more than ")
                            .number(*most as u64)
                            .words(" facts about numbers");
                    }
                    Bound::Splits { most } => {
                        to.words("more than ").number(*most as u64).words(" case splits in the goal (each `-`, `pred`, `min` and `max` makes one)");
                    }
                    Bound::Cases { most } => {
                        to.words("more than ").number(*most as u64).words(" cases that still had to be split (each `-`, `pred`, `min`, `max` and `≢` splits, and the cases multiply)");
                    }
                    Bound::Share { most } => {
                        to.words("the end of the ")
                            .number(*most)
                            .words(" steps that `search` gives it");
                    }
                }
                to.words(". ").words(SMALLER);
                if let Some(part) = part {
                    to.words(". That part is `").term(&part.shown).words("` (");
                    say_what_the_way_means(&part.way, to);
                    to.words(")");
                }
            }
            Finding::SolvingStopped { most, read } => {
                to.words("`omega` stopped at a bound of its own");
                say_in_which_part(read.part.as_ref(), to);
                to.words(": to decide whether all that it read can hold while the goal fails took more than ")
                    .number(*most)
                    .words(" steps. ");
                read.say(to, false);
                to.words(" ").words(SMALLER);
                read.advise(to);
            }
        }
    }
}

/// What a tactic that needs the kit says without it, after its name.
pub(crate) fn has_no_kit(to: &mut Wording, add: &Import) {
    to.words(" builds its proofs from theorems that come with the native extension `nat`, and this call does not have them");
    to.advice()
        .words("if `nat` is on, add `")
        .import(add)
        .words("`; if it is off, write `\"native-extensions\": [\"nat\"]` in the project file, or pass `--allow-native-ext nat`");
}
