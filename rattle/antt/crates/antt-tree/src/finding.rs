// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refusals as data: a kind, a place and parts. The host makes the words.
//!
//! `TypeMismatch::OfATerm { .. }.at(place)` makes a [`Finding`]. A term, a level and a blank are handles into the [`Told`] of the group,
//! filled when the refusal is made final, so that a refusal that is caught or dropped reads nothing back.

pub mod matter;
pub mod of_match;
pub mod parts;

use crate::Item;
pub use crate::Place;
use crate::syntax::{DeclId, Name, TmId, Var};
pub use matter::*;
use parts::{InACall, SidesThatWaited, Solvers};

/// The kind of a refusal, as a report and a fixture's header name it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    Parse,
    Layout,
    ResourceLimit,
    NoModule,
    Scope,
    ImplicitRequired,
    ImplicitNotDetermined,
    CannotInfer,
    ExpectedFunctionType,
    ExpectedRecord,
    ExpectedType,
    ConstructorOfWrongType,
    TypeMismatch,
    BoundaryMismatch,
    LevelTooLarge,
    NumeralTooLarge,
    NotStrictlyPositive,
    NotASignature,
    NestedRecursion,
    KernelRejected(KernelKind),
    DependsOnUnadmitted,
    NotYetSupported,
    Unsupported,
    NotExactSplit,
    OverlappingClauses,
    MissingCases,
    NotStructural,
    ConstructorArity,
    ExpectedDataType,
    UnreachableClause,
    IndexEquationNotSolved,
    ClauseNotConfirmed,
    ScrutineeInCase,
    RewriteNoOccurrence,
    RewriteMotiveIllTyped,
    RewriteUndetermined,
    RewriteNeedsPath,
    RewriteIntoPretype,
    TacticRefused,
    NoProofFound,
    Internal,
}

/// The kind of a refusal of the kernel's.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum KernelKind {
    MetaInKernel,
    UnboundVariable,
    UnknownDefinition,
    LevelArity,
    LevelScope,
    LevelTooLarge,
    DuplicateDefinition,
    ExpectedType,
    ExpectedFunction,
    ExpectedRecord,
    InvalidRecordType,
    FieldMismatch,
    UnknownField,
    CannotInfer,
    TypeMismatch,
    NotYetSupported,
    InvalidSignature,
    UnknownData,
    ExpectedDataType,
    ConstructorArity,
    IndexMismatch,
    InvalidLiteral,
    Internal,
    ResourceLimit,
    ExpectedDimension,
    ExpectedCofibration,
    NotKan,
    BoundaryMismatch,
    ExpectedPath,
    ExtBoundaryScope,
    AnnotationMismatch,
    CofibrationNotEntailed,
    IllSorted,
    InvalidSeal,
    ExpectedVType,
    ExpectedComposite,
}

impl Kind {
    /// The kind of that name; where the kernel has one of the same name, the elaborator's own.
    pub fn named(name: &str) -> Option<Kind> {
        use {KernelKind as K, Kind::*};
        let own = [
            Parse,
            Layout,
            ResourceLimit,
            NoModule,
            Scope,
            ImplicitRequired,
            ImplicitNotDetermined,
            CannotInfer,
            ExpectedFunctionType,
            ExpectedRecord,
            ExpectedType,
            ConstructorOfWrongType,
            TypeMismatch,
            BoundaryMismatch,
            LevelTooLarge,
            NumeralTooLarge,
            NotStrictlyPositive,
            NotASignature,
            NestedRecursion,
            DependsOnUnadmitted,
            NotYetSupported,
            Unsupported,
            NotExactSplit,
            OverlappingClauses,
            MissingCases,
            NotStructural,
            ConstructorArity,
            ExpectedDataType,
            UnreachableClause,
            IndexEquationNotSolved,
            ClauseNotConfirmed,
            ScrutineeInCase,
            RewriteNoOccurrence,
            RewriteMotiveIllTyped,
            RewriteUndetermined,
            RewriteNeedsPath,
            RewriteIntoPretype,
            TacticRefused,
            NoProofFound,
            Internal,
        ];
        let kernels = [
            K::MetaInKernel,
            K::UnboundVariable,
            K::UnknownDefinition,
            K::LevelArity,
            K::LevelScope,
            K::DuplicateDefinition,
            K::ExpectedFunction,
            K::InvalidRecordType,
            K::FieldMismatch,
            K::UnknownField,
            K::InvalidSignature,
            K::UnknownData,
            K::IndexMismatch,
            K::InvalidLiteral,
            K::ExpectedDimension,
            K::ExpectedCofibration,
            K::NotKan,
            K::ExpectedPath,
            K::ExtBoundaryScope,
            K::AnnotationMismatch,
            K::CofibrationNotEntailed,
            K::IllSorted,
            K::InvalidSeal,
            K::ExpectedVType,
            K::ExpectedComposite,
        ];
        (own.into_iter().chain(kernels.map(KernelRejected))).find(|it| it.name() == name)
    }

    /// The name in a report: a refusal of the kernel's goes by the kernel's kind.
    pub fn name(self) -> String {
        match self {
            Kind::KernelRejected(kind) => format!("{kind:?}"),
            kind => format!("{kind:?}"),
        }
    }
}

/// One refusal. One word wide, so that it widens no frame.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Finding(Box<Found>);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Found {
    pub at: Place,
    /// the innermost text that was being read
    pub text: Option<crate::syntax::TmId>,
    pub matter: Matter,
    /// the blank or level that the refusal names as still open: a check that may wait is parked on it
    pub open: Option<Meta>,
    /// the abstract definitions that the refused comparison or head form was stuck on
    pub waits_on: Vec<Item>,
    /// the calls, innermost first, through whose arguments it came out
    pub within: Vec<InACall>,
    /// the recursive call and the column for whose blank it is refused: the blanks are then read (matches §11.2a)
    pub blank_of_a_call: Option<(crate::syntax::TmId, u32)>,
    /// of a comparison that waited: the written blanks for which it did
    pub decided: Vec<Blank>,
    /// of the cases and clauses out of which it came, the innermost first
    pub asides: Vec<Aside>,
    /// further refusals of the same declaration: other wrong fields or components, comparisons that waited and failed
    pub also: Vec<Finding>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Aside {
    /// the text is read in each case that a catch-all covers, and this is one
    InACopy(of_match::Whole),
    /// of the kernel's refusal of dropped text: something was open where that was read
    WasKept(Place),
    /// the type of the case names the subject of its `elim`, which has no motive
    GoalNamesTheSubject(Var),
    /// the types are those of this parameter of a block, which the name takes
    OfABlocksParameter(Var),
    /// the constructor is short of so many fields, and so a function whose parameters name no binder; its λ would fit
    ItsLambdaFits(Thing, u32),
    /// The recursive call at this place leaves out this argument of the function (`Thing::None`: it writes `_` at the argument of that
    /// number, from 1), and what is forced there may be another thing at an instance. So none of the calls' blanks is read.
    BlankIsNotFixed(Place, Thing, Thing, u32),
}

impl std::ops::Deref for Finding {
    type Target = Found;
    fn deref(&self) -> &Found {
        &self.0
    }
}

impl Finding {
    #[cold]
    pub fn new(at: Place, matter: impl Into<Matter>) -> Finding {
        let matter = matter.into();
        Finding(Box::new(Found {
            at,
            text: None,
            matter,
            open: None,
            waits_on: Vec::new(),
            within: Vec::new(),
            blank_of_a_call: None,
            decided: Vec::new(),
            asides: Vec::new(),
            also: Vec::new(),
        }))
    }

    /// The run ends with no verdict on the text. `why` is fixed and short, and nothing goes by it.
    #[cold]
    pub fn declined(at: Place, why: &'static str) -> Finding {
        Finding::new(at, Matter::Declined(why))
    }

    #[cold]
    pub fn internal(at: Place, what: &'static str) -> Finding {
        Internal::Invariant { what }.at(at)
    }

    /// It came out of this text, unless it names one further in.
    #[cold]
    pub fn in_text(mut self, text: Option<crate::syntax::TmId>) -> Finding {
        self.0.text = self.0.text.or(text);
        self
    }

    pub fn moved_to(mut self, at: Place) -> Finding {
        self.0.at = at;
        self
    }

    pub fn about(mut self, open: Meta) -> Finding {
        self.0.open = Some(open);
        self
    }

    pub fn for_a_blank(mut self, of: Option<(crate::syntax::TmId, u32)>) -> Finding {
        self.0.blank_of_a_call = of;
        self
    }

    pub fn waiting_on(mut self, items: Vec<Item>) -> Finding {
        self.0.waits_on = items;
        self
    }

    pub fn within(mut self, call: InACall) -> Finding {
        self.0.within.push(call);
        self
    }

    pub fn decided_by(mut self, blanks: Vec<Blank>) -> Finding {
        self.0.decided = blanks;
        self
    }

    pub fn aside(mut self, it: Aside) -> Finding {
        self.0.asides.push(it);
        self
    }

    pub fn and_also(mut self, others: impl IntoIterator<Item = Finding>) -> Finding {
        for mut it in others {
            let further = std::mem::take(&mut it.0.also);
            self.0.also.extend([it].into_iter().chain(further));
        }
        self
    }

    /// It and the further ones.
    pub fn each_alone(mut self) -> Vec<Finding> {
        let mut all = std::mem::take(&mut self.0.also);
        all.insert(0, self);
        all
    }

    pub fn kind(&self) -> Kind {
        self.matter.kind()
    }

    pub fn code(&self) -> &'static str {
        self.matter.code()
    }

    /// Whether it is a comparison that waited and then failed.
    pub fn is_late(&self) -> bool {
        use BoundaryMismatch as B;
        match &self.matter {
            Matter::TypeMismatch(TypeMismatch::ComparisonFailedAfterWaiting { .. }) => true,
            Matter::BoundaryMismatch(it) => match it {
                B::BoundaryConditionFailedAfterWaiting { .. } => true,
                B::DiffersFromTheBoundaryOfItsExtensionType { waited, .. }
                | B::DiffersFromTheFacesOfItsSubtype { waited, .. }
                | B::PartsDisagree { waited, .. }
                | B::TextDiffersBetweenAlternatives { waited, .. }
                | B::TubeDoesNotStartAtTheCap { waited, .. } => *waited,
                _ => false,
            },
            _ => false,
        }
    }

    pub fn is_declined(&self) -> bool {
        matches!(self.matter, Matter::Declined(_))
    }
}

/// A term, type, face or dimension that a finding shows: a number in [`Told::shown`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Shown(pub u32);

/// A level that a finding shows: a number in [`Told::levels`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ShownLevel(pub u32);

/// A blank of the task, by its number; [`Told::blanks`] says what it stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Blank(pub u32);

/// A blank or a level blank.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Meta {
    Blank(Blank),
    Level(u32),
}

/// What the kernel said of a part that it refused: the number of its answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Said(pub u32);

impl Said {
    /// The kernel was not asked: the limit was met as the part was written.
    pub const NOTHING: Said = Said(u32::MAX);
}

/// A name of the core's own table: a binder, label or level parameter of an item outside the group; [`Told::names`] spells it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Sym(pub u32);

/// What a finding names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Thing {
    /// a definition, data type, constructor, record, projection or tactic outside the group
    Item(Item),
    Decl(DeclId),
    /// a constructor of a data type of the group
    OwnCon(DeclId, u32),
    Var(Var),
    /// a declared record's field, by its row, as this projection takes it
    Field(Item, TmId),
    /// a name as the text writes it at this place
    Written(Place),
    /// a label or level parameter of the group's text
    Text(Name),
    Bare(Sym),
    /// a written `{x …}`, or with `true` `⦃x …⦄`
    Label(Name, bool),
    /// the binder of an implicit argument, `{x}`
    Implicit(Sym),
    /// the binder of an instance argument, `⦃x⦄`
    Instance(Sym),
    /// a numbered component, `.3`
    Position(u32),
    /// a binder that has no name
    None,
}

/// Why the unifier answered "different", where that is more than two rigid heads apart.
pub type Why = Option<Box<Solvers>>;

/// What meets the boundary of an extension type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Meets {
    LambdasBody,
    ClausesBody,
    Section,
    /// a path constructor that the expected type's binders expand
    PathConstructorExpanded,
}

/// What a task ran out of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    Steps,
    /// work beside evaluation, as `antt-terms` counts it
    Toil,
    /// of values
    Bytes,
    /// of one of a task's tables
    Rows,
    Stack,
    /// a count has no number left
    Ids,
    /// the store of terms of `antt-terms`
    Arena,
    /// the system gives no more
    Memory,
    /// a definition's body is needed, and has not been given yet
    Body,
    /// of the work on the types of a data declaration, which is done once for all tasks; no option raises it
    ForAll,
}

/// Where a task stood when a limit stopped it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stopped {
    pub steps: u64,
    pub at: Option<Place>,
    /// the type expected of that text and its own, if they were being compared
    pub comparing: Option<(Shown, Shown)>,
    /// blanks stood in them, which are shown as they are solved by now
    pub with_blanks: bool,
    /// two calls that the comparison had gone on to compute, the expected side first, and the steps that it took
    pub computing: Option<(Shown, Shown, u64)>,
    /// the text of the comparison that had been put off and was being run again
    pub again: Option<Place>,
    /// what a tactic was deciding, by its number in `Made::remarks`
    pub doing: Option<u32>,
}

/// What a blank stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlankOrigin {
    /// `?`, `?name` or `{! e !}`
    Hole,
    /// `_`
    Written,
    /// the stand-in for the term at the blank's place, whose check waits
    StandIn,
    /// an omitted implicit or instance argument; `by_result`: only the result type determines it
    Implicit {
        head: Thing,
        binder: Thing,
        by_result: bool,
    },
    /// an omitted implicit field
    Field { con: Thing, field: Thing },
    /// a parameter or index of the type that a constructor states for itself; `applied`: as it is applied, not for its whole type
    StatedByCon {
        con: Thing,
        part: Thing,
        applied: bool,
    },
    /// a parameter, index or component of the type to which `from` was refined
    Refined { from: Blank, part: Thing },
    /// what is left of `from` after pruning; `on_behalf`: the blank whose scope forced it, none for an intersection
    Pruned {
        from: Blank,
        on_behalf: Option<Blank>,
    },
    /// a field of `from`, which was split
    Component { from: Blank, field: Thing },
    /// the term of a tactic's call
    Called { tactic: Thing },
    /// the type of an unannotated binder, or of a `let` or `where` binding
    TypeOfBinder { binder: Thing },
}

/// What a level blank stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LevelOrigin {
    /// an omitted level argument
    Argument { head: Thing, param: Thing },
    /// a level parameter of the data type `of`, in the type that a constructor states for itself
    StatedByCon { con: Thing, of: Thing, param: Thing },
    /// `_` in a level
    Written,
    /// the universe of this blank or hole, which stands for a type
    UniverseOf(Blank),
    /// the universe in which a written motive lands
    OfAMotive,
    /// the universe of a form that stands as a type: "system", "`elim`", "composition"
    OfAForm(&'static str),
}

/// Why a comparison still waits at the horizon (spec 5.3, 5.7).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Blocked {
    Hole,
    NotAPattern,
    NonLinear,
    UnderFace(Shown),
    UnfoldedSince,
    Occurs,
    Scope,
    ScopeUnread,
    OccursUnread,
    PruningTypeIllFormed,
    LevelNonUnitary,
    FlexFlex,
    TermWaits,
    TypeNotKnown,
    StuckElimination,
    NotInvertible,
}

/// A comparison that still waits at the horizon.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Waiting {
    pub at: Place,
    pub sides: SidesThatWaited,
    pub why: Blocked,
    pub on: Vec<Meta>,
    /// of a boundary: those of `on` that only the demanded side names
    pub demanded: Vec<Meta>,
    /// the stand-in that is let through when it has held
    pub guards: Option<Blank>,
    /// the text whose rule asked for it
    pub by: Option<Place>,
    /// it holds something against a boundary
    pub of_a_boundary: bool,
    /// it comes of a tactic's choice, which may not decide what it waits for
    pub chosen: bool,
}

/// What is still open at the horizon. A declaration with one is `Unsolved`, at the first one's place.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unsolved {
    pub open: Meta,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlankTold {
    pub at: Place,
    pub origin: BlankOrigin,
    /// its type, in the context where it was made; none if it is solved, not shown, and no part of it is open
    pub ty: Option<Shown>,
    /// how many of the last entries there are lets, for which a term that names the blank gives nothing
    pub lets: u32,
    /// of one that is solved, and stands in a refusal's terms for its solution
    pub solution: Option<Shown>,
    /// it is open, and the text owes it
    pub owed: bool,
    /// a written blank that is still open, whose type and context were not handed over, because many blanks stand as types
    pub one_of_many: bool,
    /// the levels of that context which it does not read, rising
    pub dead: Vec<u32>,
    /// the text at whose check it was solved
    pub solved_at: Option<Place>,
    /// of a stand-in, what its check waits for
    pub waits_for: Option<Meta>,
    /// whether a comparison of that check has failed
    pub failed: bool,
    /// and the term for which it stands, if that is built
    pub behind: Option<Shown>,
}

/// A context in which terms are shown: the number of its last step in [`Told::steps`]; none for the empty one.
pub type Context = Option<u32>;

/// How a context comes from the one before it. The terms of a step are over the context before it. A level counts the `Bind`s from the
/// outermost.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step<T> {
    /// One more entry; with a value, a `let`. `name`: what the kernel's binder is called. `var`: the written binder, if there is one.
    Bind {
        var: Option<Var>,
        name: Sym,
        ty: T,
        value: Option<T>,
        /// the type is the term that the text wrote
        stated: bool,
        /// a `⦃x⦄` that the text does not write
        inserted: bool,
    },
    /// the written variable is that entry
    Rename { var: Var, level: u32 },
    /// the written variable stands for a term, with no entry of its own
    Solved { var: Var, term: T, ty: T },
    /// the written variable has no entry here
    NoEntry { var: Var },
    /// the written variable is the subject of an `elim` around, which its cases may not name
    OutOfReach { var: Var },
    /// one clause of a cofibration, or symbols, is assumed
    Assume { face: T },
    /// for display alone
    Mark(Mark<T>),
}

/// What is told of entries so that goals and refusals read as the text does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mark<T> {
    /// the names of a clause or case have just been bound
    Leaf(Box<Leaf<T>>),
    /// what the hypotheses give
    Calls(Calls<T>),
    /// a function of a `where` block is in scope from here on, as this term: a definition, or an ascription, at variables and proofs
    Helper { decl: DeclId, call: T },
    /// an `open` line of a `where` block: the value, its type, and the projection for each name
    Opened {
        decl: DeclId,
        value: T,
        ty: T,
        fields: Vec<T>,
    },
    /// the `_` of a pattern at this place passes over the entry, which may be among the next
    PassedOver(u32, Place),
    /// the entry stands for the open place of a section
    SectionsPlace(u32),
    /// the entry stands for this function of the group while its clauses are read
    Function { level: u32, decl: DeclId },
    /// the signature's name for the argument that is bound next
    Argument(Sym),
    /// the text has come into the term of this node, which was read for a host
    Guest(TmId),
    /// the symbols that are assumed next are those of an `unfold … in`
    Form,
    /// the text is the type of a parameter of the block of this number
    Header(u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Leaf<T> {
    /// the level of the match's first own binder, and of the first `let` of a name
    pub own: [u32; 2],
    /// the binders that the match has left behind
    pub gone: Vec<u32>,
    /// The levels of the hypotheses that no pattern names. `Some(Some(x))`: it is of the field `x`; `Some(None)`: it is the record of
    /// hypotheses.
    pub unnamed: Vec<(u32, Option<Option<Sym>>)>,
    /// the `let`s that name a hypothesis
    pub named: Vec<u32>,
    /// where a `_` passes over a binder
    pub blanks: Vec<(u32, Place)>,
    /// what the signature calls the function's arguments, each with the variable that it is here; none in a case of an `elim`
    pub arguments: Option<Vec<(Sym, Option<u32>)>>,
    /// the catch-all of which this is a copy
    pub copy_of: Option<Place>,
    /// of binders that are gone and still named: the variable, and what it is now
    pub now: Vec<[T; 2]>,
}

/// Each hypothesis at any arguments, with the call whose value it is: two terms, each under so many λs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Calls<T> {
    pub function: u32,
    pub hypotheses: Vec<u32>,
    pub pairs: Vec<([T; 2], u32)>,
}

impl<T> Calls<T> {
    pub fn map<U>(self, mut f: impl FnMut(T) -> U) -> Calls<U> {
        let pairs = self.pairs.into_iter().map(|(it, n)| (it.map(&mut f), n));
        Calls {
            function: self.function,
            hypotheses: self.hypotheses,
            pairs: pairs.collect(),
        }
    }
}

impl<T> Mark<T> {
    pub fn map<U>(self, mut f: impl FnMut(T) -> U) -> Mark<U> {
        match self {
            Mark::Leaf(it) => Mark::Leaf(Box::new(Leaf {
                own: it.own,
                gone: it.gone,
                unnamed: it.unnamed,
                named: it.named,
                blanks: it.blanks,
                arguments: it.arguments,
                copy_of: it.copy_of,
                now: it.now.into_iter().map(|it| it.map(&mut f)).collect(),
            })),
            Mark::Calls(it) => Mark::Calls(it.map(f)),
            Mark::Helper { decl, call } => Mark::Helper {
                decl,
                call: f(call),
            },
            Mark::Opened {
                decl,
                value,
                ty,
                fields,
            } => Mark::Opened {
                decl,
                value: f(value),
                ty: f(ty),
                fields: fields.into_iter().map(f).collect(),
            },
            Mark::PassedOver(level, at) => Mark::PassedOver(level, at),
            Mark::SectionsPlace(level) => Mark::SectionsPlace(level),
            Mark::Function { level, decl } => Mark::Function { level, decl },
            Mark::Argument(name) => Mark::Argument(name),
            Mark::Guest(node) => Mark::Guest(node),
            Mark::Form => Mark::Form,
            Mark::Header(k) => Mark::Header(k),
        }
    }
}

/// What the handles of a group's findings, goals and open blanks stand for. `T`: a term as the group hands it back; `L`: a level.
#[derive(Clone, Debug)]
pub struct Told<T, L> {
    /// each with the context before it
    pub steps: Vec<(Context, Step<T>)>,
    /// each term with its context, and how many more binders, which have no names, it stands under
    pub shown: Vec<(T, Context, u32)>,
    /// of those binders: each that is a dimension or, with the mark, a cofibration, the outermost as 0
    pub atoms: Vec<(Shown, u32, bool)>,
    pub levels: Vec<L>,
    /// by their numbers
    pub blanks: Vec<BlankTold>,
    /// by their numbers, each with whether it is open
    pub level_blanks: Vec<(Place, LevelOrigin, bool)>,
    /// what those that are not open have come to
    pub solved_levels: Vec<(u32, L)>,
    /// of each head for one of whose omitted level arguments a blank was made, all of those
    pub level_lists: Vec<(Place, Vec<L>)>,
    /// how the implicit places of the `where` functions are determined
    pub determined: Vec<(DeclId, Vec<Option<crate::rows::How>>)>,
    /// each level blank that was made for the data type by which this blank was solved
    pub refined_levels: Vec<(u32, Blank)>,
    /// each blank that was pruned, with the blank whose scope forced it; none for an intersection
    pub narrowed: Vec<(Blank, Option<Blank>)>,
    /// of an `elim` with no subject, the binders of the signature from there on; none for an explicit one
    pub ahead: Vec<(TmId, Vec<Option<Thing>>)>,
    pub names: Vec<(Sym, Box<str>)>,
    /// the comparisons that still wait, in the order of posting
    pub waiting: Vec<Waiting>,
    /// what was served for a recursive call, and the call as it is written
    pub served: Vec<[Shown; 2]>,
    /// what text in the place of a hole may decide, each with that hole
    pub of_holes: Vec<(Meta, Blank)>,
    /// a guess for each blank that is open, if with them nothing is left open
    pub fits: Vec<(Blank, Shown)>,
    /// the definitions whose bodies were read, by their ids on the wire
    pub bodies_read: Vec<u32>,
    /// each omitted `⦃binder⦄` of a head that was filled: what with, where, the head and the binder
    pub looked_up: Vec<(Shown, Place, [Thing; 2])>,
}

impl<T, L> Default for Told<T, L> {
    fn default() -> Self {
        let (steps, shown, levels) = (Vec::new(), Vec::new(), Vec::new());
        let (blanks, level_blanks, names) = (Vec::new(), Vec::new(), Vec::new());
        Told {
            steps,
            shown,
            atoms: Vec::new(),
            levels,
            blanks,
            level_blanks,
            solved_levels: Vec::new(),
            level_lists: Vec::new(),
            determined: Vec::new(),
            refined_levels: Vec::new(),
            narrowed: Vec::new(),
            ahead: Vec::new(),
            names,
            waiting: Vec::new(),
            served: Vec::new(),
            of_holes: Vec::new(),
            fits: Vec::new(),
            bodies_read: Vec::new(),
            looked_up: Vec::new(),
        }
    }
}

/// A handle that a finding holds.
#[derive(Clone, Copy)]
pub enum Held {
    Shown(Shown),
    Level(ShownLevel),
    Meta(Meta),
    Sym(Sym),
}

pub trait Holds {
    /// Each handle in it.
    fn each(&self, f: &mut dyn FnMut(Held));
}

macro_rules! holds {
    (nothing: $($plain:ty),*; within: $($box:ident),*; $($ty:ty, $it:ident, $f:ident => $each:expr;)*) => {
        $(impl Holds for $plain {
            fn each(&self, _: &mut dyn FnMut(Held)) {}
        })*
        $(impl<T: Holds> Holds for $box<T> {
            fn each(&self, f: &mut dyn FnMut(Held)) {
                self.iter().for_each(|it| it.each(f))
            }
        })*
        $(impl Holds for $ty {
            fn each(&self, $f: &mut dyn FnMut(Held)) {
                let $it = self;
                $each
            }
        })*
    };
}

holds! {
    nothing: u32, u64, bool, &'static str, str, Place, Said, Limit, Meets, KernelKind;
    within: Option, Vec;
    Shown, it, f => f(Held::Shown(*it));
    Stopped, it, f => { it.comparing.each(f); it.computing.map(|it| (it.0, it.1)).each(f) };
    ShownLevel, it, f => f(Held::Level(*it));
    Blank, it, f => f(Held::Meta(Meta::Blank(*it)));
    Meta, it, f => f(Held::Meta(*it));
    Thing, it, f => if let Thing::Bare(n) | Thing::Implicit(n) | Thing::Instance(n) = *it { f(Held::Sym(n)) };
    Finding, it, f => { it.matter.each(f); it.open.each(f); it.within.each(f); it.decided.each(f); it.asides.each(f); it.also.each(f) };
    Aside, it, f => if let Aside::InACopy(it) = it { it.each(f) };
    Blocked, it, f => if let Blocked::UnderFace(face) = it { face.each(f) };
    Waiting, it, f => { it.sides.each(f); it.why.each(f); it.on.each(f); it.guards.each(f) };
    Unsolved, it, f => it.open.each(f);
    BlankOrigin, it, f => match it {
        BlankOrigin::Hole | BlankOrigin::Written | BlankOrigin::StandIn => {}
        BlankOrigin::Implicit { head: a, binder: b, .. }
        | BlankOrigin::Field { con: a, field: b }
        | BlankOrigin::StatedByCon { con: a, part: b, .. } => { a.each(f); b.each(f) }
        BlankOrigin::Refined { from, part: b } | BlankOrigin::Component { from, field: b } => { from.each(f); b.each(f) }
        BlankOrigin::Pruned { from, on_behalf } => { from.each(f); on_behalf.each(f) }
        BlankOrigin::Called { tactic: a } | BlankOrigin::TypeOfBinder { binder: a } => a.each(f),
    };
    LevelOrigin, it, f => match it {
        LevelOrigin::Argument { head: a, param: b } => { a.each(f); b.each(f) }
        LevelOrigin::StatedByCon { con, of, param } => { con.each(f); of.each(f); param.each(f) }
        LevelOrigin::UniverseOf(b) => b.each(f),
        LevelOrigin::Written | LevelOrigin::OfAMotive | LevelOrigin::OfAForm(_) => {}
    };
}

impl<T: Holds + ?Sized> Holds for Box<T> {
    fn each(&self, f: &mut dyn FnMut(Held)) {
        (**self).each(f)
    }
}

impl<A: Holds, B: Holds> Holds for (A, B) {
    fn each(&self, f: &mut dyn FnMut(Held)) {
        self.0.each(f);
        self.1.each(f)
    }
}

macro_rules! shapes {
    () => {};
    ($(#[$doc:meta])* struct $name:ident { $($(#[$fdoc:meta])* $field:ident : $ty:ty,)* } $($rest:tt)*) => {
        $(#[$doc])*
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct $name { $($(#[$fdoc])* pub $field: $ty,)* }
        impl super::Holds for $name {
            fn each(&self, f: &mut dyn FnMut(super::Held)) {
                $(self.$field.each(f);)*
            }
        }
        super::shapes! { $($rest)* }
    };
    ($(#[$doc:meta])* copy enum $name:ident { $($(#[$vdoc:meta])* $variant:ident,)* } $($rest:tt)*) => {
        $(#[$doc])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum $name { $($(#[$vdoc])* $variant,)* }
        impl super::Holds for $name {
            fn each(&self, _: &mut dyn FnMut(super::Held)) {}
        }
        super::shapes! { $($rest)* }
    };
    ($(#[$doc:meta])* enum $name:ident { $($(#[$vdoc:meta])* $variant:ident $({ $($field:ident : $ty:ty),* })?,)* } $($rest:tt)*) => {
        $(#[$doc])*
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub enum $name { $($(#[$vdoc])* $variant $({ $($field: $ty),* })?,)* }
        impl super::Holds for $name {
            fn each(&self, _f: &mut dyn FnMut(super::Held)) {
                match self { $($name::$variant $({ $($field),* })? => { $($($field.each(_f);)*)? })* }
            }
        }
        super::shapes! { $($rest)* }
    };
}

macro_rules! matters {
    ($($kind:ident { $($(#[$doc:meta])* $variant:ident = $code:literal $({ $($field:ident : $ty:ty),* })?,)* })*) => {
        $(
            #[derive(Clone, Debug, PartialEq, Eq)]
            pub enum $kind { $($(#[$doc])* $variant $({ $($field: $ty),* })?,)* }

            impl $kind {
                pub fn code(&self) -> &'static str {
                    match self { $($kind::$variant { .. } => $code,)* }
                }

                #[cold]
                pub fn at(self, at: Place) -> Finding {
                    Finding::new(at, self)
                }
            }

            impl super::Holds for $kind {
                fn each(&self, _f: &mut dyn FnMut(super::Held)) {
                    match self { $($kind::$variant $({ $($field),* })? => { $($($field.each(_f);)*)? })* }
                }
            }

            impl From<$kind> for Matter {
                fn from(it: $kind) -> Matter {
                    Matter::$kind(it)
                }
            }
        )*

        /// What was found.
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub enum Matter {
            $($kind($kind),)*
            /// what a tactic's own code found, by its number in `Made::nos`
            ByATactic { kind: Kind, answer: u32 },
            /// the scope pass's refusal of this number ([`crate::syntax::Tm::Refused`]); whoever words it has its own kind
            BySession(u32),
            /// a refusal of the match compiler's
            OfAMatch { kind: Kind, code: &'static str, whole: Option<super::of_match::Whole> },
            /// the run ends with no verdict on the text
            Declined(&'static str),
        }

        impl super::Holds for Matter {
            fn each(&self, f: &mut dyn FnMut(super::Held)) {
                match self {
                    $(Matter::$kind(it) => it.each(f),)*
                    Matter::OfAMatch { whole, .. } => whole.each(f),
                    _ => {}
                }
            }
        }

        impl Matter {
            pub fn kind(&self) -> Kind {
                match self {
                    $(Matter::$kind(_it) => super::kind_of!($kind, _it),)*
                    Matter::ByATactic { kind, .. } | Matter::OfAMatch { kind, .. } => *kind,
                    Matter::BySession(_) => Kind::Scope,
                    Matter::Declined(_) => Kind::NotYetSupported,
                }
            }

            pub fn code(&self) -> &'static str {
                match self {
                    $(Matter::$kind(it) => it.code(),)*
                    Matter::ByATactic { .. } => "by-a-tactic",
                    Matter::BySession(_) => "by-the-session",
                    Matter::OfAMatch { code, .. } => code,
                    Matter::Declined(_) => "declined",
                }
            }
        }
    };
}

macro_rules! kind_of {
    (KernelRejected, $it:ident) => {
        Kind::KernelRejected($it.kernel_kind())
    };
    ($kind:ident, $it:ident) => {
        Kind::$kind
    };
}

use {kind_of, matters, shapes};
