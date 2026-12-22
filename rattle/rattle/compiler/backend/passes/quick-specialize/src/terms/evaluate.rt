// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Evaluates open terms.

ghost { from Rattle.limits.specs.TheConstants use MAX_EVALUATION_DEPTH };
ghost {
  from Rattle.specializer.specs.Internal.Terms.Evaluating use
    AreFound, Binds, Extends, IsFound, IsRemembered, NotesReduced
};
ghost { from Rattle.specializer.specs.Internal.Terms.Meaning use Evaluates, is_value, names_item };
ghost {
  from Rattle.specializer.specs.Internal.Terms.Steps use
    AreTermsFrom, Counts, Covers, Deepens, HasMore, HasTable, IfFound, IsBefore, IsDeep,
    IsTermIfFound, Leaves, Steps, StepsIn
};
ghost {
  from Rattle.specializer.specs.Internal.Terms.Table use
    HasBound, IsSpan, KeepsSort, graph_of, no_index, within
};
ghost {
  from Rattle.specializer.specs.Internal.Terms.Working use
    CanBegin, CanBuild, CanEnter, CanFind, CanPush, CanReduce, Closes, Continues, Finds,
    GotArgument, GotEntry, HasNext, IsLooking, IsWorkedOutFor, Passes, Pushing, ReducedFor,
    evaluation, first_of_span
};
ghost { from Rattle.specializer.types use terms-Kind as Kind };
ghost { from Rattle.stack.specs.Machine use Goes, lifted };
ghost { from RattleLemmas.Options use MatchOption };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };
ghost { from native.List use get_elem? as slice_get };

use crate::table::{NONE, Span, Table};
use crate::terms::effort::{Effort, Meter};
use crate::terms::{Environment, Kind, Node, TermId, Terms, intern, recipes};
use stack::{Machine, Step};

#[derive(Clone, Copy)]
struct Wanted {
    term: TermId,
    environment: Environment,
    depth: u32,
}

/// A term that is being evaluated.
#[derive(Clone, Copy)]
struct Begun {
    wanted: Wanted,
    outer: Meter,
    /// Where the values of its arguments begin in `pending`.
    start: u32,
}

/// The same, once it is a part, a method or an application of closed arguments.
#[derive(Clone, Copy)]
struct Reducing {
    begun: Begun,
    call: TermId,
    before: Meter,
}

/// What a term keeps while it waits for another's value.
#[derive(Clone, Copy)]
enum Frame {
    Argument(Begun, u32),
    Entry(Reducing, Kind),
}

type Next = Step<Wanted, Frame, TermId>;

impl Machine<Wanted> for Terms<'_> {
    type Frame = Frame;

    type Value = TermId;

    ghost contract = { lifted evaluation };

    #[inline(always)]
    #[never_panics]
    fn start(&mut self, task: Wanted) -> Next {
        begin_term(self, task)
    }

    #[inline(always)]
    #[never_panics]
    fn resume(&mut self, frame: Frame, value: TermId) -> Next {
        match frame {
            Frame::Argument(begun, index) => after_argument(self, begun, index, value),
            Frame::Entry(reducing, kind) => Step::Done(after_entry(self, reducing, kind, value)),
        }
    }
}

/// Its parameters are the term's arguments.
#[inline]
#[total]
pub(crate) fn environment(term: TermId) -> Environment
    ensures { result.stamp ≡ term }
{
    Environment { stamp: term }
}

/// Gives `NONE` if the term has no value.
#[inline(always)]
#[never_panics]
pub(crate) fn value(terms: &mut Terms<'_>, term: TermId, environment: Environment) -> TermId
    requires {
        (term < length terms.old.nodes)
        × (environment.stamp < length terms.old.nodes)
        × HasTable terms.old
    }
    ensures steps {
        StepsIn environment.stamp terms.old terms.new λ declarations. IfFound result (
          Evaluates declarations (graph_of terms.new) environment.stamp term result
          × KeepsSort (graph_of terms.new) term result)
    }
    ensures closed {
        (node : _)
        → slice_get terms.old.nodes term ≡ Some node
        → node.is_open ≡ false
        → result ≡ term
    }
    ensures given {
        Binds (HasBound (graph_of terms.old) environment.stamp) terms.old terms.new result
    }
    ensures leaves { Leaves terms.old terms.new }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures more { HasMore terms.old terms.new }
    ensures is_term { IsTermIfFound terms.new result }
{
    let most = terms.max_type_depth();
    let depth = terms.meter.begin(most);
    value_at(
        terms,
        Wanted {
            term,
            environment,
            depth,
        },
    )
}

/// Pushes nothing unless each of the terms has a value.
#[inline]
#[never_panics]
pub(crate) fn push_values(
    terms: &mut Terms<'_>,
    span: Span,
    environment: Environment,
    depth: u32,
) -> bool
    requires {
        IsSpan span terms.old.arguments
        × (environment.stamp < length terms.old.nodes)
        × IsDeep terms.old depth
    }
    ensures steps {
        StepsIn environment.stamp terms.old terms.new λ declarations.
          IsTrue result
          → AreFound declarations terms.old.pending terms.new environment.stamp depth span
    }
    ensures deepens { IsTrue result → Deepens terms.old.meter terms.new.meter }
    ensures counts { IsTrue result → Counts depth terms.old.meter terms.new.meter }
    ensures leaves { Leaves terms.old terms.new }
    ensures grows { IsBefore terms.old.pending terms.new.pending }
    ensures pending { result ≡ false → terms.new.pending ≡ terms.old.pending }
    ensures more { HasMore terms.old terms.new }
    ensures terms { AreTermsFrom terms.new (length terms.old.pending) }
{
    let start = terms.pending.len();
    for index in 0..span.len {
        let argument = Wanted {
            term: terms.arguments.item(span.at(index)),
            environment,
            depth,
        };
        let value = value_at(terms, argument);
        if !push_value(terms, value, start) {
            return false;
        }
    }
    true
}

#[inline(always)]
#[never_panics]
fn value_at(terms: &mut Terms<'_>, wanted: Wanted) -> TermId
    requires { CanFind terms.old wanted }
    ensures finds { Finds terms.old wanted terms.new result }
    ensures closed {
        (node : _)
        → slice_get terms.old.nodes wanted.term ≡ Some node
        → node.is_open ≡ false
        → result ≡ wanted.term
    }
{
    match known_value(terms, wanted) {
        Some(value) => value,
        None => evaluate(terms, wanted),
    }
}

#[never_panics]
fn evaluate(terms: &mut Terms<'_>, wanted: Wanted) -> TermId
    requires { CanBegin terms.old wanted }
    ensures { Finds terms.old wanted terms.new result }
{
    stack::run(terms, wanted)
}

/// The outcome, unless the term's arguments have to be evaluated.
#[inline(always)]
#[never_panics]
fn known_value(terms: &mut Terms<'_>, wanted: Wanted) -> Option<TermId>
    requires { CanFind terms.old wanted }
    ensures finds {
        MatchOption result
          ((terms.new ≡ terms.old) × CanBegin terms.old wanted)
          (Finds terms.old wanted terms.new)
    }
    ensures closed {
        (node : _)
        → slice_get terms.old.nodes wanted.term ≡ Some node
        → node.is_open ≡ false
        → result ≡ Some wanted.term
    }
{
    let node = terms.known(wanted.term);
    if !node.is_open {
        return Some(wanted.term);
    }
    if node.stamp == wanted.environment.stamp {
        if is_within(&mut terms.meter, node.value_effort, wanted.depth) {
            return Some(node.value);
        }
        return Some(NONE);
    }
    if let Kind::Parameter = node.kind {
        return Some(parameter(terms, wanted.term, wanted.environment));
    }
    None
}

#[inline(always)]
#[never_panics]
fn is_within(meter: &mut Meter, effort: Effort, depth: u32) -> bool
    ensures deepens { IsTrue result → Deepens meter.old meter.new }
    ensures counts { IsTrue result → Counts depth meter.old meter.new }
    ensures covers {
        (nesting : ℕ)
        → IsTrue result
        → effort.height < MAX_EVALUATION_DEPTH
        → Covers meter.new depth nesting
        → effort.height < nesting
    }
{
    if depth == 0 {
        return true;
    }
    meter.repeat(effort, depth)
}

#[never_panics]
fn parameter(terms: &Terms<'_>, term: TermId, environment: Environment) -> TermId
    requires node {
        (node : _) × (slice_get terms.now.nodes term ≡ Some node) × (node.kind ≡ Kind.Parameter)
    }
    requires stamp { environment.stamp < length terms.now.nodes }
    ensures steps {
        Steps terms.now terms.now λ declarations. (depth : ℕ)
          → IfFound result (IsFound declarations terms.now environment.stamp depth term result)
    }
    ensures given {
        Binds (HasBound (graph_of terms.now) environment.stamp) terms.now terms.now result
    }
    ensures is_term { IsTermIfFound terms.now result }
{
    let (index, values) = (
        terms.known(term).payload,
        terms.known(environment.stamp).arguments,
    );
    if index < values.len {
        terms.arguments.item(values.at(index))
    } else {
        NONE
    }
}

#[inline(always)]
#[never_panics]
fn begin_term(terms: &mut Terms<'_>, wanted: Wanted) -> Next
    requires { CanBegin terms.old wanted }
    ensures { Goes evaluation terms.old wanted terms.new result }
{
    let Some(outer) = terms.meter.step(wanted.depth) else {
        return Step::Done(NONE);
    };
    let start = terms.pending.len();
    push_arguments(
        terms,
        Begun {
            wanted,
            outer,
            start,
        },
        0,
    )
}

#[inline(always)]
#[never_panics]
fn push_arguments(terms: &mut Terms<'_>, begun: Begun, from: u32) -> Next
    requires { (old : _) × CanPush begun from terms.old old }
    ensures { Continues (CanPush begun from terms.old) begun terms.new result }
{
    let node = terms.known(begun.wanted.term);
    for index in from..node.arguments.len {
        let argument = Wanted {
            term: terms.arguments.item(node.arguments.at(index)),
            environment: begun.wanted.environment,
            depth: begun.wanted.depth + 1,
        };
        let Some(value) = known_value(terms, argument) else {
            return Step::Call(argument, Frame::Argument(begun, index));
        };
        if !push_value(terms, value, begun.start) {
            return Step::Done(NONE);
        }
    }
    build(terms, begun, node)
}

#[inline(always)]
#[never_panics]
fn after_argument(terms: &mut Terms<'_>, begun: Begun, index: u32, value: TermId) -> Next
    requires { (old : _) × GotArgument begun index terms.old value old }
    ensures { Continues (GotArgument begun index terms.old value) begun terms.new result }
{
    if !push_value(terms, value, begun.start) {
        return Step::Done(NONE);
    }
    push_arguments(terms, begun, index + 1)
}

/// If there is no value, it drops those that were pushed from `start` on.
#[inline(always)]
#[never_panics]
fn push_value(terms: &mut Terms<'_>, value: TermId, start: u32) -> bool
    requires { IsTermIfFound terms.old value }
    ensures pushes {
        (stamp depth : ℕ) (span : _) (index : ℕ) (old : _)
        → HasNext stamp depth span index old terms.old value
        → IsTrue result
        → Pushing stamp depth (first_of_span span (index + 1)) old terms.new
    }
    ensures drops {
        (stamp depth : ℕ) (span : _) (index : ℕ) (old : _)
        → HasNext stamp depth span index old terms.old value
        → start ≡ length old.pending
        → IsFalse result
        → Passes old terms.new
    }
{
    if !has_value(terms, value) {
        terms.pending.truncate(start);
        return false;
    }
    terms.pending.push(value);
    true
}

#[inline(always)]
#[never_panics]
pub(crate) fn has_value(terms: &Terms<'_>, term: TermId) -> bool
    requires { IsTermIfFound terms.now term }
    ensures {
        IsTrue result
        → ¬ (term ≡ no_index)
          × (node : _) × (slice_get terms.now.nodes term ≡ Some node)
          × (node.is_open ≡ false)
          × (is_value node.kind ≡ true)
    }
{
    if term == NONE {
        return false;
    }
    let node = terms.known(term);
    !node.is_open & node.kind.is_value()
}

#[inline(always)]
#[never_panics]
fn build(terms: &mut Terms<'_>, begun: Begun, node: Node) -> Next
    requires { (old : _) × CanBuild begun node terms.old old }
    ensures { Continues (CanBuild begun node terms.old) begun terms.new result }
{
    let built = intern::intern(terms, node.kind, node.payload, begun.start);
    if node.kind.is_reduced() {
        return reduce_once(terms, begun, built);
    }
    Step::Done(close_term(terms, begun, built))
}

/// The arguments are closed.
#[inline(always)]
#[never_panics]
fn reduce_once(terms: &mut Terms<'_>, begun: Begun, call: TermId) -> Next
    requires { (old : _) × CanReduce begun call terms.old old }
    ensures { Continues (CanReduce begun call terms.old) begun terms.new result }
{
    let node = terms.known(call);
    if !node.kind.is_reduced() {
        return Step::Done(NONE);
    }
    if node.memo == NONE {
        let before = terms.meter.start(begun.wanted.depth);
        return reduce(
            terms,
            Reducing {
                begun,
                call,
                before,
            },
        );
    }
    if !terms.meter.repeat(node.memo_effort, begun.wanted.depth) {
        return Step::Done(NONE);
    }
    Step::Done(close_term(terms, begun, node.memo))
}

/// Looks into the witness that is the call's first argument.
#[inline(always)]
#[never_panics]
fn reduce(terms: &mut Terms<'_>, reducing: Reducing) -> Next
    requires { (old : _) × IsLooking reducing terms.old old }
    ensures { Continues (IsLooking reducing terms.old) reducing.begun terms.new result }
{
    let node = terms.known(reducing.call);
    if node.arguments.len == 0 {
        return Step::Done(NONE);
    }
    let witness = terms.known_argument(reducing.call, 0);
    if terms.known(witness).kind != Kind::Impl {
        return Step::Done(NONE);
    }
    match node.kind {
        Kind::Part | Kind::Method => entry(terms, reducing, witness, node),
        Kind::Apply => {
            let value = extend(terms, witness, reducing.call);
            Step::Done(close_call(terms, reducing, value))
        }
        _ => Step::Done(NONE),
    }
}

/// Evaluates the witness's part or method.
#[inline(always)]
#[never_panics]
fn entry(terms: &mut Terms<'_>, reducing: Reducing, witness: TermId, node: Node) -> Next
    requires { (old : _) × CanEnter reducing witness node terms.old old }
    ensures { Continues (CanEnter reducing witness node terms.old) reducing.begun terms.new result }
{
    let term = recipes::entry(terms, witness, node.kind, node.payload);
    if term == NONE {
        return Step::Done(NONE);
    }
    let entry = Wanted {
        term,
        environment: environment(witness),
        depth: reducing.begun.wanted.depth + 1,
    };
    match known_value(terms, entry) {
        Some(value) => Step::Done(after_entry(terms, reducing, node.kind, value)),
        None => Step::Call(entry, Frame::Entry(reducing, node.kind)),
    }
}

#[never_panics]
fn after_entry(terms: &mut Terms<'_>, reducing: Reducing, kind: Kind, entry: TermId) -> TermId
    requires { (old : _) × GotEntry reducing kind terms.old entry old }
    ensures { Closes (GotEntry reducing kind terms.old entry) reducing.begun terms.new result }
{
    if let Kind::Part = kind {
        return close_call(terms, reducing, entry);
    }
    if entry == NONE {
        return NONE;
    }
    if terms.known(entry).kind != Kind::Function {
        return NONE;
    }
    let value = extend(terms, entry, reducing.call);
    close_call(terms, reducing, value)
}

#[never_panics]
fn close_call(terms: &mut Terms<'_>, reducing: Reducing, value: TermId) -> TermId
    requires { (old : _) × ReducedFor reducing terms.old value old }
    ensures { Closes (ReducedFor reducing terms.old value) reducing.begun terms.new result }
{
    if value == NONE {
        return NONE;
    }
    let effort = terms
        .meter
        .stop(reducing.before, reducing.begun.wanted.depth);
    note_reduced(terms, reducing.call, value, effort);
    close_term(terms, reducing.begun, value)
}

#[never_panics]
fn note_reduced(terms: &mut Terms<'_>, call: TermId, value: TermId, effort: Effort)
    requires { call < length terms.old.nodes }
    ensures steps { NotesReduced terms.old terms.new call value effort.height }
    ensures graph { graph_of terms.new ≡ graph_of terms.old }
    ensures leaves { Leaves terms.old terms.new }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures meter { terms.new.meter ≡ terms.old.meter }
    ensures more { HasMore terms.old terms.new }
{
    let node = terms.nodes.item(call);
    terms.nodes.put(
        call,
        Node {
            memo: value,
            memo_effort: effort,
            ..node
        },
    );
}

#[inline]
#[never_panics]
fn close_term(terms: &mut Terms<'_>, begun: Begun, value: TermId) -> TermId
    requires { (old : _) × IsWorkedOutFor begun terms.old value old }
    ensures { Closes (IsWorkedOutFor begun terms.old value) begun terms.new result }
{
    if value == NONE {
        return NONE;
    }
    let effort = terms.meter.stop(begun.outer, begun.wanted.depth);
    remember(
        terms,
        begun.wanted.term,
        value,
        effort,
        begun.wanted.environment,
    );
    value
}

#[inline]
#[never_panics]
fn remember(
    terms: &mut Terms<'_>,
    term: TermId,
    value: TermId,
    effort: Effort,
    environment: Environment,
)
    requires { term < length terms.old.nodes }
    ensures remembers {
        IsRemembered terms.old terms.new environment.stamp term value effort.height
    }
    ensures graph { graph_of terms.new ≡ graph_of terms.old }
    ensures leaves { Leaves terms.old terms.new }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures meter { terms.new.meter ≡ terms.old.meter }
    ensures more { HasMore terms.old terms.new }
{
    let node = terms.nodes.item(term);
    terms.nodes.put(
        term,
        Node {
            value,
            value_effort: effort,
            stamp: environment.stamp,
            ..node
        },
    );
}

/// Adds the call's arguments, but for the first.
#[never_panics]
fn extend(terms: &mut Terms<'_>, head: TermId, call: TermId) -> TermId
    requires head {
        (node : _) × (slice_get terms.old.nodes head ≡ Some node) × (names_item node.kind ≡ true)
    }
    requires call { call < length terms.old.nodes }
    ensures steps { Steps terms.old terms.new λ _. Extends terms.new head call result }
    ensures leaves { Leaves terms.old terms.new }
    ensures pending { terms.new.pending ≡ terms.old.pending }
    ensures meter { terms.new.meter ≡ terms.old.meter }
    ensures more { HasMore terms.old terms.new }
    ensures is_term { result < length terms.new.nodes }
{
    let (own, more) = (terms.known(head), terms.known(call).arguments);
    if more.len <= 1 {
        return head;
    }
    let start = terms.pending.len();
    push_span(&mut terms.pending, &terms.arguments, own.arguments, 0);
    push_span(&mut terms.pending, &terms.arguments, more, 1);
    intern::intern(terms, own.kind, own.payload, start)
}

#[never_panics]
fn push_span(pending: &mut Table<TermId>, arguments: &Table<TermId>, span: Span, skipped: u32)
    requires { IsSpan span arguments.now }
    ensures pushes {
        IsSpan span arguments.now
        → pending.new ≡ pending.old ++ drop skipped (within arguments.now span)
    }
    ensures grows { IsBefore pending.old pending.new }
{
    for index in skipped..span.len {
        pending.push(arguments.item(span.at(index)));
    }
}
