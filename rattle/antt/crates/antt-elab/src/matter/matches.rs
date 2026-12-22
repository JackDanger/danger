// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the refusals of a match share (the matches specification, 18.2 and 18.3): the structs and the small enums that ride on their findings, the words that those have in common, and
//! [`CODES`], the list of the codes. The findings themselves lie in their kinds' homes, beside this file; most have `of` for their first field.
//!
//! A field's name is promised as a code is (18.3, rule C, 4). A field may be added. A form's name, the name of a variant of one of the small enums here, may still change, with a notice: it is
//! not promised as a code is (docs/elaborator/codes/README.md).

use super::reason::Reason;
use super::{NamedItem, Quoted, ShownTerm};
use crate::span::Span;

pub(super) use super::matches_words::{
    hangs_on, in_the_case, stuck, the_sides_are_one, what_it_hangs_on, where_it_arose,
};

shaped! {
/// Of which match a refusal is: every finding's first field, boxed. Whether a refusal is a match's is asked of [`super::Matter::of_a_match`], and never of a code's first letters.
pub struct Of {
    /// `f p̄` as it stood where the premise failed
    pub label: Skeleton,
    /// Which form of text the match is. Section 18.2 of the matches specification calls this field `form`, a name that the JSON keeps for itself ([`super::may_name_a_field`]).
    pub written_as: Form,
}
}
shaped! {
/// The three forms of text that are a match (the matches specification, sections 4, 12, 13).
pub enum Form {
    /// a function's clauses
    Clauses,
    /// an `elim` expression
    LocalElim,
    /// the statement of a clause
    Statement,
}
}
shaped! {
/// A label as a clause's left-hand side (the matches specification, 3.5, 4.8). It is FLAT: a pattern nests as deep as its author likes, and no type here nests with it, so that every walk over one is a loop.
pub struct Skeleton {
    /// The function, as a clause that stands where its clauses stand writes it before its arguments: `f`, `◌+◌`, and `(x)` where the bare word would be read as a part of an operator's name. None at
    /// an `elim` expression. SPELLED ONLY: it has no whole name here, since a `where` function is no item of its module, and whether the function is one is not known where a refusal is
    /// made.
    pub head: Option<NamedItem>,
    /// Whether the function's name is an operator's that is sure to be read in operator form there: `a + b`.
    pub operator: bool,
    /// how many arguments there are, the implicit ones counted (a missing case of an `elim` can leave out the implicit binders that the form opens)
    pub arguments: u32,
    /// The places IN PREORDER: each argument, and after a place that has parts, its parts, each again followed by its own.
    pub places: Vec<SkeletonPlace>,
}
}
shaped! {
/// A case that no clause covers (the matches specification, 4.8), as the clause that is to be written for it.
pub struct Missing {
    /// the clause's left-hand side; of an `elim` expression, the case's pattern
    pub case: Skeleton,
    /// An argument of that case, as `case` names it, whose type has no constructor that fits there: `elim y [ ]` will do for the clause's body. None: an absurd split was tried of each variable
    /// that `case` can name, and none is admitted.
    pub empty: Option<NamedItem>,
    /// For a case missing from a clause or case whose whole body is `elim y [ ]`: the index in `case.places` of the pattern for `y`. None if no place is `y`'s.
    pub split: Option<u32>,
}
}
shaped! {
/// An argument's place in a [`Skeleton`].
pub struct SkeletonPlace {
    /// at an implicit argument or field, its binder's name: it is written `{x = …}`
    pub implicit: Option<NamedItem>,
    /// what stands there
    pub holds: SkeletonHolds,
}
}
shaped! {
/// What stands at a place of a [`Skeleton`].
pub enum SkeletonHolds {
    /// a live variable; no name where no pattern names it
    Variable { name: Option<NamedItem> },
    /// A split put `c Δc` there (the matches specification, 5.1): so many of the places that follow are its fields. In a missing case it may be a definition marked `pattern`, and those places its arguments. `constructor` is spelled as a PATTERN at that place of the text writes it: `(x)`, `D.c`. `operator`: its name is an
    /// operator's that is sure to be read in operator form there.
    Con { constructor: NamedItem, parts: u32, operator: bool },
    /// an opening put a tuple there (the matches specification, 8.1): so many of the places that follow are its components
    Tuple { parts: u32 },
    /// an opening put a record there that takes no tuple pattern: one of the places that follow for each label
    Record { labels: Vec<NamedItem> },
    /// a dimension
    Dimension { name: Option<NamedItem> },
    /// the equations decided it: a clause writes a blank there
    Decided { value: ShownTerm },
}
}
shaped! {
/// What a refused comparison compared: the owned twin of a conversion's no (the matches specification, 18.2).
pub struct ComparedAt {
    /// the two values
    pub sides: Sides,
    /// the type at which they were compared; none where two types were
    pub ty: Option<ShownTerm>,
    /// The clauses after the sentence, at a comparison of the text's: what each `?N` that the two sides show stands for, which variables the text cannot name, which definitions stand by
    /// their signatures alone. Empty at any other comparison.
    pub reason: Reason,
}
}
shaped! {
/// The two sides of a [`ComparedAt`].
pub enum Sides {
    /// the text at the span gives one, and its surroundings demand the other
    Demanded { expected: ShownTerm, actual: ShownTerm },
    /// neither is the expected one
    EitherWay { one: ShownTerm, other: ShownTerm },
}
}
shaped! {
/// An entry of the state.
pub struct Entry {
    /// as the message's terms show it; none where nothing can name it
    pub name: Option<NamedItem>,
    /// none at a cube, and where the crate told no more of the entry than its variable
    pub ty: Option<ShownTerm>,
    /// what kind of entry it is
    pub kind: EntryKind,
    /// where it stands in the text's patterns; none for what stands at no pattern place (a hypothesis, an equation), and in a refusal that is made with no function's clauses in hand
    pub stands: Option<Stands>,
}
}
shaped! {
/// Where an entry of the state stands in the patterns of the function's clauses (the matches specification, 11.1).
pub struct Stands {
    /// which argument of the function, from 1, the implicit ones counted
    pub argument: u32,
    /// Whether it is that argument whole, which the signature declares. Otherwise it is a part of it: a field of a constructor pattern, a component of a tuple.
    pub whole: bool,
    /// Whether the entry's name is one that a clause of the text writes at that place. Otherwise it is the signature's or a declaration's name for it, or is made up.
    pub named_in_the_text: bool,
    /// Where the text has a variable and the match has taken its value apart (an opening in the equations, 8.2): that variable, as the text names it.
    pub part_of: Option<NamedItem>,
}
}
shaped! {
/// What kind of entry it is.
pub enum EntryKind {
    /// a variable
    Variable,
    /// an induction hypothesis, or the record of the hypotheses at every smaller part
    Hypothesis,
    /// an equation
    Equation,
    /// a cube: dimensions with their faces
    Cube,
}
}
shaped! {
/// A value with its type.
pub struct Valued {
    /// the value
    pub value: ShownTerm,
    /// its type
    pub ty: ShownTerm,
}
}
shaped! {
/// A call of the function in a clause's body.
pub struct Call {
    /// the function that is called: the caller itself, or another member of its block; none in an `elim` expression, where the "call" is a hypothesis's name (the matches specification, 12.4)
    /// Spelled only, as [`Skeleton::head`] is.
    pub callee: Option<NamedItem>,
    /// where the call is written
    pub at: Span,
    /// the call as it is written
    pub written: Quoted,
}
}
shaped! {
/// A clause, or a case of an `elim` expression.
pub struct Clause {
    /// the whole clause, or the whole case
    pub at: Span,
    /// from 1, as a reader counts
    pub number: u32,
}
}
shaped! {
/// An equation `Id T v u` of a case: by the side, and never as left and right (the matches specification, 3.6).
pub struct Equation {
    /// T
    pub ty: ShownTerm,
    /// v, the side of the constructor's declared target
    pub target: ShownTerm,
    /// u, the side of the type that is matched on
    pub scrutinee: ShownTerm,
    /// the index position that it descends from, from 1
    pub index: u32,
    /// where v stands in the constructor's declared type, beneath that index: the way down; an equation that a recursion puts has none
    pub path: Option<Vec<TargetStep>>,
}
}
shaped! {
/// A place in a constructor's declared target (the matches specification, 3.6).
pub struct TargetPlace {
    /// the index position, from 1
    pub index: u32,
    /// the way down from that index, through constructors and records
    pub path: Vec<TargetStep>,
}
}
shaped! {
/// A step of a [`TargetPlace`].
pub enum TargetStep {
    /// a field of a constructor, from 1
    Con { constructor: NamedItem, field: u32 },
    /// a record's field, by its name
    Field { name: NamedItem },
}
}
shaped! {
/// A hypothesis of the recursion that a refusal's terms show, by the name that they show it by. A clause names none: its author writes the recursive call.
pub struct Hypothesis {
    /// the name by which the refusal's terms show it
    pub shown_as: NamedItem,
    /// what it is a hypothesis of
    pub what: HypothesisOf,
}
}
shaped! {
/// What a [`Hypothesis`] is one of.
pub enum HypothesisOf {
    /// of one field of the constructor that the recursion has split on: what the function gives there; `field`: the field as it now stands, where that is known
    Field { field: Option<ShownTerm> },
    /// The record of the hypotheses at every smaller part, by which a recursion more than one constructor deep goes.
    Record,
}
}
shaped! {
/// A place in the patterns (the matches specification, 11.1): an argument of the function, and a path down through its pattern.
pub struct PatPlace {
    /// which argument, from 1, the implicit ones counted
    pub argument: u32,
    /// the way down from that argument, through its pattern; empty: the argument itself
    pub path: Vec<PatStep>,
}
}
shaped! {
/// A step of a [`PatPlace`].
pub enum PatStep {
    /// a field of a constructor pattern
    Con {
        /// the constructor
        constructor: NamedItem,
        /// among all that the constructor declares, its implicit fields counted, and then its dimensions; from 1
        field: u32,
        /// how a pattern writes that field
        written: WrittenAs,
    },
    /// a component of a tuple pattern, from 1
    Tuple { component: u32 },
    /// a field of a record's pattern, whose label is not its place
    Field { field: NamedItem },
}
}
shaped! {
/// How a pattern writes a field of a constructor.
pub enum WrittenAs {
    /// without braces: which, from 1, among the explicit fields and then the dimensions
    Nth { nth: u32 },
    /// in braces, by its name: it is an implicit field
    Named { name: NamedItem },
}
}
shaped! {
/// What is told where a type or a value was to depend on nothing from a certain variable on (to "live before" it), and does depend on something there (the matches specification, section 6).
pub struct NotBefore {
    /// whether the type or the value was asked about
    pub asked_of: TypeOrValue,
    /// the value and its copy at fresh variables
    pub compared: ComparedAt,
    /// the variable that it was to live before
    pub before: Entry,
    /// the rule that asked
    pub asked: Asked,
    /// On what it hangs. Sought in the second run of a refused declaration (the matches specification, 18.2): none until then, and none where nothing was found.
    pub hangs_on: Option<HangsOn>,
}
}
shaped! {
/// The last entry after `before` that a value or a type depends on, so that it does not live before `before` ([`NotBefore`]).
pub struct HangsOn {
    /// the entry
    pub entry: Entry,
    /// The entry's own type, read back, names `before`: as the two are declared, the entry cannot be bound before it.
    pub typed_over_before: bool,
}
}
shaped! {
/// Whether the type or the value was asked about.
pub enum TypeOrValue {
    /// the type
    Type,
    /// the value
    Value,
}
}
shaped! {
/// Which rule was asking, and which of its premises (the matches specification, 18.3, rule C, 5).
pub struct Asked {
    /// the rule
    pub rule: Rule,
    /// the premise
    pub premise: Premise,
}
}
shaped! {
/// A rule of the specification, by the step's name.
pub enum Rule {
    /// the initial state (the matches specification, 3.8)
    Root,
    /// the choice of a column (the matches specification, 4.5)
    Column,
    /// a pattern at an indirect slot (the matches specification, 4.7)
    IndirectSlot,
    /// a split (the matches specification, 5.1)
    Split,
    /// an absurd split (the matches specification, 4.8)
    AbsurdSplit,
    /// an opening at a tuple pattern (the matches specification, 8.1)
    Opening,
    /// One element (the matches specification, 7.1)
    OneElement,
    /// Record (the matches specification, 7.2)
    Record,
    /// Refute (the matches specification, 7.4)
    Refute,
    /// Field (the matches specification, 7.5)
    Field,
    /// Binder (the matches specification, 7.6)
    Binder,
    /// Heads (the matches specification, 7.7)
    Heads,
    /// a leaf (the matches specification, 9.7)
    Leaf,
    /// the lowering (the matches specification, section 9)
    Lowering,
    /// the search for recursion nodes (the matches specification, 11.3)
    Search,
    /// what a node generalizes (the matches specification, 11.5)
    Reach,
    /// `ind y` (the matches specification, 11.6)
    Ind,
    /// `rec y` (the matches specification, 11.7)
    Rec,
    /// how a call is served (the matches specification, 11.8)
    Call,
    /// functions declared together (the matches specification, 11.9)
    Mutual,
    /// the `elim` expression (the matches specification, section 12)
    LocalElim,
    /// the statement of a clause (the matches specification, section 13)
    Statement,
    /// a split after a cube (the matches specification, 14.4)
    InsideACube,
    /// the face check (the matches specification, 14.5)
    Face,
    /// an absurd subtree (the matches specification, 14.6)
    AbsurdSubtree,
}
}
shaped! {
/// A premise of a rule, by what it asks.
pub enum Premise {
    /// the rule's guard (the matches specification, 7.0)
    Guard,
    /// the head form of a type (the matches specification, 2.2)
    TypeHead,
    /// the head form of the type that an `elim [ … ]` is checked against (the matches specification, 12.2)
    GoalHead,
    /// the head form of a value (the matches specification, 2.3)
    ValueHead,
    /// the goal is a Kan type (the matches specification, 15.4)
    GoalSort,
    /// the sort of an entry's type (the matches specification, 15.1)
    EntrySort,
    /// no cube with a face is crossed (the matches specification, 14.4)
    Wall,
    /// the type of what stays lives before the variable in hand (the matches specification, 15.2)
    Stays,
    /// the type of what the step leaves out lives before the solved variable (the matches specification, 6.3)
    LeftOut,
    /// the equation's type lives before the solved variable (the matches specification, 7.5, 7.6)
    Type,
    /// the other side lives before the solved variable (the matches specification, 7.5, 7.6)
    OtherSide,
    /// the parameters live before the reach (the matches specification, 11.5)
    Parameters,
    /// an index is read down (the matches specification, 11.5)
    Index,
    /// a conversion (the matches specification, 2.4)
    Conversion,
    /// the witness (the matches specification, 17.2)
    Witness,
    /// a declaration is read (the matches specification, 19.5)
    Declared,
    /// a state is carried through a substitution (the matches specification, 7.9)
    Carrying,
    /// a term is built (the matches specification, 19.6)
    Emission,
    /// a clause's body is read (the matches specification, 9.7)
    Body,
    /// an invariant of the state (the matches specification, 3.9)
    Invariant,
}
}
shaped! {
/// Where an equation arose.
pub enum Arose {
    /// in the case of a constructor: between an index of the constructor's declared type and that of the type that is matched on (the matches specification, 5.2, 12.2, 13.4)
    Case,
    /// where the recursion goes more than one constructor deep: between an index of the type that is recursed on and its copy (the matches specification, 11.7)
    RecNode,
    /// out of an equation at a record type, which was taken apart: with the way down to the component, by the fields' names (the matches specification, 8.2)
    Opening { path: Vec<NamedItem> },
}
}
shaped! {
/// A side of an [`Equation`].
pub enum Side {
    /// the side of the constructor's declared type
    Target,
    /// the side of the type that is matched on
    Scrutinee,
}
}
shaped! {
/// A part of a side of an equation that may compute further.
pub struct FreePart {
    /// the part
    pub term: ShownTerm,
    /// why it may compute further, as far as its head says
    pub by: MayComputeBy,
}
}
shaped! {
/// Why a stuck value may compute further: what stands at its head.
pub enum MayComputeBy {
    /// a variable that is bound outside the match: it computes at other values of that variable
    AnOuterVariable { variable: NamedItem },
    /// a definition that does not unfold here: it computes where that is unfolded; the finding's `reason` says what to do about it
    ASealedDefinition { definition: NamedItem },
    /// a definition that stands by its signature alone, since it, or its `mutual` block, has holes: it computes once they are filled
    ADefinitionWithHoles { definition: NamedItem },
    /// none of these is seen at its head
    SomethingElse,
}
}
shaped! {
/// What is near an equation that no step solves.
pub enum Near {
    /// the two sides are one variable, or one component of one: deletion, which is not taken (the matches specification, 7.10)
    SidesAreOne,
    /// one head constructor on both sides, of an indexed family, which is not invertible (the matches specification, 7.3)
    HeadsAtAnIndexedFamily,
    /// a head constructor on each side, at a type with path constructors (the matches specification, 14.7)
    HeadsAtPathConstructors,
    /// a cycle at no live variable (the matches specification, 7.4)
    CycleAtNoLiveVariable,
    /// the sides convert (the matches specification, 7.10)
    SidesConvert,
}
}
shaped! {
/// The head form of a type.
pub enum HeadKind {
    /// a data type
    Data,
    /// a record type with no name: a `×` type
    Record,
    /// a declared record
    DeclaredRecord,
    /// a function type
    Pi,
    /// a path or extension type
    Ext,
    /// a universe
    Universe,
    /// a cubical subtype
    Subtype,
    /// another former
    Former,
    /// none: it is stuck
    Stuck,
}
}
shaped! {
/// A variable at a record type that an equation has solved whole.
pub struct SolvedWhole {
    pub variable: Entry,
    /// the head form of its type: a `×` type, or a declared record
    pub at: HeadKind,
}
}
shaped! {
/// The head form of a value.
pub enum ValueKind {
    /// a point constructor
    Con,
    /// a path constructor
    PathCon,
    /// a live variable of the match
    Variable,
    /// a component of one
    Component,
    /// anything else
    Other,
}
}
shaped! {
/// What a cube came from (the matches specification, 14.1).
pub enum CubeOrigin {
    /// a path constructor's case
    Constructor { constructor: Box<NamedItem> },
    /// a goal that is an extension type, for whose dimensions the clauses write patterns
    Goal,
    /// a dimension argument of the declared type
    Argument,
}
}
shaped! {
/// The kind of a face that is no earlier constructor's value (the matches specification, 14.1).
pub enum FaceKind {
    /// a recursive field, bare or applied
    Hypothesis,
    /// a composition
    Composite,
    /// a coercion
    Coercion,
    /// the goal's own boundary
    Goal,
}
}
shaped! {
/// What a call does at a place of the patterns (the matches specification, 11.2).
pub struct Column {
    /// the place
    pub place: PatPlace,
    /// what the call does there
    pub does: Descent,
    /// Where the call gets smaller there: another call that neither does so nor passes its pattern again, so that no recursion there serves both. Sought in the second run of a refused declaration.
    pub barred_by: Option<Box<Call>>,
}
}
shaped! {
/// What a call does at a place.
pub enum Descent {
    /// its argument is a proper part of the pattern
    Descends,
    /// its argument is the pattern again
    Repeats,
    /// neither
    Neither,
}
}
shaped! {
/// A variable on which the function might have recursed, and was passed over (the matches specification, 11.3).
pub struct Passed {
    /// the variable
    pub candidate: Entry,
    /// why it was passed over
    pub why: PassedWhy,
}
}
shaped! {
/// Why it was passed over.
pub enum PassedWhy {
    /// its type is no data type, or is stuck
    NoHeadForm,
    /// it is not the variable that is matched on at that point, and its type supports no recursion deeper than one constructor
    NoBelow { closed_by: ClosedBy },
}
}
shaped! {
/// Why a function of a `mutual` block cannot recurse on one of its arguments, whatever the block's calls do (the matches specification, 11.9.2).
pub enum Bar {
    /// no clause of the function writes a constructor there
    NoConstructor,
    /// its type is no data type
    NoDataType,
    /// a recursion on it would have to be the function's first match, and is not
    NoBelow {
        /// why it would have to be
        closed_by: ClosedBy,
        /// every clause writes a constructor there, and at an earlier argument too, which is matched first; else: some clause writes none there
        in_every_clause: bool,
    },
}
}
shaped! {
/// An argument at which some clause of a function of a `mutual` block writes a constructor, and on which it cannot recurse.
pub struct Barred {
    /// which argument, from 1, the implicit ones counted
    pub argument: u32,
    /// why not
    pub bar: Bar,
}
}
shaped! {
/// Where a call in a `mutual` block gets smaller: what it passes at an argument of the function that it calls is a proper part of the pattern at an argument of the function in whose clause it
/// stands (the matches specification, 11.9.1).
pub struct Across {
    /// the argument of the function in whose clause the call stands, from 1, the implicit ones counted
    pub from: u32,
    /// why that function cannot recurse on it, if it cannot
    pub from_barred: Option<Bar>,
    /// the argument of the function that is called, counted likewise
    pub to: u32,
    /// why that function cannot recurse on it, if it cannot
    pub to_barred: Option<Bar>,
}
}
shaped! {
/// A call in a `mutual` block, with where it gets smaller.
pub struct Pulls {
    /// the call
    pub call: Call,
    /// the function in whose clause it stands
    pub caller: NamedItem,
    /// it calls another function of the block than that one
    pub of_a_sibling: bool,
    /// every pair of arguments between which it gets smaller
    pub descends: Vec<Across>,
    /// if the function that is called never calls the caller: the cut that puts it first
    pub parted: Option<Box<Cut>>,
}
}
shaped! {
/// How a `mutual` block can be cut in two, going by the calls that its clauses write.
pub struct Cut {
    /// the functions that can be declared first: none of them calls one of `then`. In both lists functions that call each other stand together, after the others that they call.
    pub first: Vec<NamedItem>,
    /// the other functions
    pub then: Vec<NamedItem>,
}
}
shaped! {
/// Why a declaration's shape has no such derived definition (the matches specification, 18.6).
pub enum ClosedBy {
    /// the type has an index
    Index,
    /// the type has a path constructor
    PathConstructor,
    /// the type stands in a `mutual` block
    Mutual,
    /// the host that declared the type asked for no derived definitions
    Host,
}
}
shaped! {
/// Why a recursion generalizes from the argument from which it does (the matches specification, 11.5).
pub enum ReachStart {
    /// a call that counts writes something other than the argument's own variable at this place
    Call {
        /// the call
        call: Call,
        /// the place
        place: PatPlace,
        /// The argument's type has one element, so what the call writes there converts with the variable. Sought in the second run of a refused declaration (the matches specification, 18.2): `false` means either that it
        /// has not one element or that this has not yet been sought.
        one_element: bool,
    },
    /// an index of the type of the argument that is recursed on names it
    Index { place: TargetPlace },
    /// in a block of functions the recursion generalizes all that stands before the argument that is recursed on (the matches specification, 11.9)
    Block,
}
}
shaped! {
/// The invariants of a state (the matches specification, 3.9).
pub enum Invariant {
    /// the context is a well-typed telescope, and the goal a type over it
    Telescope,
    /// no value names a variable that has left
    NamesWhatHasLeft,
    /// every slot's value has its slot's type
    Slots,
    /// the state's order is the order in which the term binds
    Order,
}
}
shaped! {
/// A derived definition of a data type (the matches specification, 9.6).
pub enum Derived {
    /// `Y.no_confusion`
    NoConfusion,
    /// `Y.ap_c`
    Ap { constructor: Box<NamedItem> },
    /// `Y.Below`
    Below,
    /// `Y.rec_below`
    RecBelow,
}
}
shaped! {
/// For whom a witness was wanted (the matches specification, 17.3).
pub enum Client {
    /// the solution of Field or Binder
    Solution,
    /// the type of what a step leaves out
    LeftOut,
    /// the type of an argument at a pretype
    Stays,
    /// the parameters of the type of the argument that is recursed on
    Parameters,
}
}

impl Skeleton {
    /// The position after the place at `at` and all that stands beneath it.
    pub(crate) fn after(&self, at: usize) -> usize {
        let (mut owed, mut next) = (1_usize, at);
        while owed > 0 && next < self.places.len() {
            owed -= 1;
            owed += self.places[next].holds.parts() as usize;
            next += 1;
        }
        next
    }

    /// Puts a tuple of variables, or a record of them with `labels`, under the names `parts` (none: no name), at the place that holds the variable `variable`. Nothing, where no place holds it.
    pub(crate) fn has_a_tuple_for(
        &mut self,
        variable: &NamedItem,
        parts: Vec<Option<NamedItem>>,
        labels: Option<Vec<NamedItem>>,
    ) {
        let holds_it = |place: &SkeletonPlace| matches!(&place.holds, SkeletonHolds::Variable { name: Some(name) } if name.spelled() == variable.spelled());
        let Some(at) = self.places.iter().position(holds_it) else {
            return;
        };
        self.places[at].holds = match labels {
            Some(labels) => SkeletonHolds::Record { labels },
            None => SkeletonHolds::Tuple {
                parts: parts.len() as u32,
            },
        };
        let components = parts.into_iter().map(|name| SkeletonPlace {
            implicit: None,
            holds: SkeletonHolds::Variable { name },
        });
        self.places.splice(at + 1..at + 1, components);
    }

    /// The same with `_` where it holds the variable `variable`: for an advice, which is printed before the sentence that says what a name that antt has made up stands for.
    pub(crate) fn with_a_blank_for(&self, variable: &NamedItem) -> Skeleton {
        let mut blanked = self.clone();
        for place in &mut blanked.places {
            if let SkeletonHolds::Variable { name } = &mut place.holds
                && (name.as_ref()).is_some_and(|name| name.spelled() == variable.spelled())
            {
                *name = None;
            }
        }
        blanked
    }

    /// The n-th argument, from 1, is shown under `name`, where the equations have decided its value: a clause that writes a name there writes the name still. Nothing, where it holds anything else.
    pub(crate) fn shows_the_decided_argument_as(&mut self, n: u32, name: NamedItem) {
        let Some(k) = n.checked_sub(1).filter(|k| *k < self.arguments) else {
            return;
        };
        let at = (0..k).fold(0, |at, _| self.after(at));
        if let Some(place) = self.places.get_mut(at)
            && let SkeletonHolds::Decided { .. } = place.holds
        {
            place.holds = SkeletonHolds::Variable { name: Some(name) };
        }
    }

    /// The place of the n-th argument, from 1, as all the data here count.
    pub fn argument(&self, n: u32) -> Option<&SkeletonPlace> {
        let k = n.checked_sub(1)?;
        let at = (0..k).fold(0, |at, _| self.after(at));
        (k < self.arguments).then(|| self.places.get(at)).flatten()
    }
}

impl ComparedAt {
    /// The same with this reason.
    pub(crate) fn because(&self, reason: Reason) -> Box<ComparedAt> {
        Box::new(ComparedAt {
            reason,
            ..self.clone()
        })
    }
}

/// Every code under which the compiler of matches tells a refusal: so that no test picks them out of a home by a prefix. Those that do not begin `match-` stood before this compiler, for the same
/// facts. Not listed: the elaborator's findings on the labels of a record's pattern, which the compiler makes as they are, with nothing of the match in them.
pub const CODES: &[&str] = &[
    "match-clauses-differ-in-their-number-of-patterns",
    "pattern-at-no-function-type",
    "clause-binds-too-few-dimensions",
    "match-not-exact-split",
    "match-name-bound-twice",
    "match-hypothesis-named-in-a-clause",
    "match-hypothesis-on-a-nested-pattern",
    "match-blank-of-a-hypothesis-undecided",
    "match-overlap",
    "match-wrong-constructor",
    "match-constructor-of-two-types",
    "match-constructor-arity",
    "match-no-such-implicit-field",
    "implicit-named-again",
    "match-implicit-field-named-out-of-order",
    "match-hypothesis-of-no-recursive-field",
    "match-hypothesis-where-no-motive-is-written",
    "match-missing-case",
    "match-elim-with-no-cases-is-missing-a-case",
    "match-no-case-for-a-constructor-under-a-written-motive",
    "match-unreachable-clause",
    "match-clause-covers-nothing",
    "match-on-no-data-type",
    "match-tuple-pattern-at-no-record",
    "match-records-pattern-at-no-record",
    "tuple-pattern-of-another-length",
    "match-constructor-pattern-at-a-decided-value",
    "match-goal-is-a-pretype",
    "match-goal-is-no-function",
    "match-goal-has-no-argument-to-match-on",
    "match-argument-at-a-pretype-depends-on-what-is-matched-on",
    "match-equation-changes-the-type-of-an-argument-at-a-pretype",
    "match-equation-sides-are-the-same",
    "match-equation-solves-a-field-by-what-stands-after-it",
    "match-solving-an-equation-leaves-behind-what-depends-on-it",
    "match-equation-solves-across-a-dimension-with-faces",
    "match-type-of-an-equation-depends-on-what-it-solves",
    "match-equation-solves-a-variable-by-what-stands-after-it",
    "match-side-of-an-equation-at-a-record-type-may-become-a-variable",
    "match-no-step-solves-the-equation",
    "match-split-inside-a-cube",
    "match-pattern-at-a-pretype",
    "match-pattern-at-a-dimension",
    "match-proof-among-the-arguments",
    "match-call-beside-a-dimension-or-an-argument-at-a-pretype",
    "match-mutual-functions-recurse-on-unrelated-types",
    "match-mutual-functions-differ-in-parameters",
    "match-mutual-functions-differ-in-level-arguments",
    "match-mutual-functions-differ-in-the-kind-of-a-parameter",
    "match-mutual-function-has-a-dimension-or-an-argument-at-a-pretype",
    "match-mutual-function-has-no-argument-to-recurse-on",
    "mutual-functions-in-different-universes",
    "match-not-structural",
    "match-no-choice-of-arguments-serves-the-calls",
    "match-call-too-deep-for-its-type",
    "match-parameter-depends-on-what-the-recursion-generalizes",
    "match-recursion-generalizes-a-dimension-or-an-argument-at-a-pretype",
    "match-index-of-the-recursion-is-neither-fixed-nor-a-variable",
    "match-call-lacks-the-constructor-of-the-pattern",
    "match-argument-of-a-call-is-at-no-record-type",
    "match-call-changes-an-argument-that-the-recursion-keeps",
    "match-call-leaves-to-a-tactic-an-argument-that-the-recursion-keeps",
    "match-equation-of-a-call-fails",
    "match-no-expected-type",
    "match-needs-what-is-still-open",
    "match-clause-does-not-hold-by-computation",
    "match-face-not-met",
    "match-needs-derived-definitions-that-were-not-admitted",
    "match-internal-rejected-by-the-kernel",
    "match-internal-state-breaks-an-invariant",
    "match-internal-no-witness-found",
    "match-internal-witness-names-what-it-avoids",
    "match-internal-witness-differs-from-its-value",
    "match-internal-value-ill-typed-at-a-judgment",
    "match-internal-derived-definition-wanting",
    "match-internal-statement-and-tree-differ-on-a-case",
    "match-internal-statement-and-term-differ-at-a-clauses-body",
    "match-internal-first-stop-asked-for-with-none",
];
