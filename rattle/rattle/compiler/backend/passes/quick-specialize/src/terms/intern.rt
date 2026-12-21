// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds a term that is stored already, or stores it.

ghost { from Rattle.specializer.specs.Internal.Core use mixed };
ghost {
  from Rattle.specializer.specs.Internal.Terms.Forms use
    AreCounted, AreFirst, AreHalves, AreValueKinds, IsSummary, IsWellFormed, LackValues,
    MeansNothing
};
ghost {
  from Rattle.specializer.specs.Internal.Terms.Ids use
    ArePlaced, CanHead, HasScalarsFirst, IsLoaded, free
};
ghost { from Rattle.specializer.specs.Internal.Terms.Meaning use names_item };
ghost {
  from Rattle.specializer.specs.Internal.Terms.Steps use
    AreTermsFrom, HasMore, IsNode, Leaves, Steps
};
ghost { from Rattle.specializer.specs.Internal.Terms.Table use IsSpan, IsTable, no_index, within };
ghost { from Rattle.specializer.types use terms-Kind as Kind };
ghost { from RattleLanguage.Types use Declarations };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_elem? as slice_get };

use crate::table::{EMPTY, NONE, Span, Table};
use crate::terms::effort::NO_EFFORT;
use crate::terms::slots::{FREE, Slots, tag_of};
use crate::terms::{Kind, Node, ROOM, SCALAR_COUNT, TermId, Terms};
use base::ItemId;

/// There are never more terms than this.
const MAX_SLOTS: u32 = NONE - 1;

#[derive(Clone, Copy)]
pub(crate) struct Summary {
    hash: u64,
    is_open: bool,
    depth: u16,
}

/// Moves the pending terms from `start` on.
#[inline]
#[never_panics]
pub(crate) fn keep(pending: &mut Table<TermId>, arguments: &mut Table<TermId>, start: u32) -> Span
    requires { start ≤ length pending.old }
    ensures pending { pending.new ≡ take start pending.old }
    ensures arguments { arguments.new ≡ arguments.old ++ drop start pending.old }
    ensures inside { IsSpan result arguments.new }
    ensures span { within arguments.new result ≡ drop start pending.old }
{
    let first = arguments.len();
    for index in start..pending.len() {
        arguments.push(pending.item(index));
    }
    pending.truncate(start);
    since(arguments, first)
}

#[inline(always)]
#[never_panics]
pub(crate) fn since<T: Copy>(table: &Table<T>, start: u32) -> Span
    requires { start ≤ length table.now }
    ensures start { result.start ≡ start }
    ensures end { result.start + result.len ≡ length table.now }
    ensures fits { result.start + result.len < 2 ^ 32 }
{
    Span {
        start,
        len: table.len() - start,
    }
}

/// Pops the pending arguments from `start` on.
#[never_panics]
pub(crate) fn intern(terms: &mut Terms<'_>, kind: Kind, payload: u32, start: u32) -> TermId
    requires pending { start ≤ length terms.old.pending }
    requires terms { AreTermsFrom terms.old start }
    requires head { CanHead kind payload terms.old.items }
    ensures steps {
        Steps terms.old terms.new
          λ _. IsNode terms.new result kind payload (drop start terms.old.pending)
    }
    ensures more { HasMore terms.old terms.new }
    ensures is_term { result < length terms.new.nodes }
    ensures leaves { Leaves terms.old terms.new }
    ensures pending { terms.new.pending ≡ take start terms.old.pending }
    ensures meter { terms.new.meter ≡ terms.old.meter }
    ensures aside { terms.new.aside ≡ terms.old.aside }
{
    let summary = summarize(terms, kind, payload, start);
    let (slot, found) = probe(terms, kind, payload, start, summary.hash);
    if found != NONE {
        terms.pending.truncate(start);
        return found;
    }

    let term = add(terms, kind, payload, start, summary);
    take_slot(&mut terms.slots, &terms.nodes, slot, term, summary.hash);
    term
}

/// The term of a function with no arguments, or `NONE`.
#[never_panics]
pub(crate) fn find_plain(terms: &Terms<'_>, id: ItemId) -> TermId {
    let Some(&item) = terms.item_numbers.get(&id) else {
        return NONE;
    };
    let hash = mix(Kind::Function as u64, id.to_bits());
    probe(terms, Kind::Function, item, terms.pending.len(), hash).1
}

/// The slot that has the pending term, or the free one that it would get, with what it has.
#[inline(always)]
#[never_panics]
fn probe(terms: &Terms<'_>, kind: Kind, payload: u32, start: u32, hash: u64) -> (u32, TermId)
    requires { start ≤ length terms.now.pending }
    ensures inside { result.0 < length terms.now.slots }
    ensures has { slice_get terms.now.slots result.0 ≡ Some result.1 }
    ensures found {
        (declarations : Declarations)
        → ¬ (result.1 ≡ no_index)
        → IsTable declarations terms.now
        → IsNode terms.now result.1 kind payload (drop start terms.now.pending)
    }
{
    let last = terms.slots.len() - 1;
    let first = first_slot(hash, last);
    let mut slot = first;
    for _probe in 0..terms.slots.len() {
        let tag = terms.slots.tag(slot);
        if tag == FREE {
            return (slot, NONE);
        }
        if tag == tag_of(hash) {
            let found = terms.slots.item(slot);
            if is_pending(terms, found, kind, payload, start) {
                return (slot, found);
            }
        }
        slot = next_slot(slot, last);
    }
    unreachable!()
}

/// The slots are at most half full, until there can be no more of them. One always stays free.
#[inline]
#[never_panics]
fn take_slot(slots: &mut Slots, nodes: &Table<Node>, slot: u32, term: TermId, hash: u64)
    requires inside { (slot < length slots.old) × (0 < term) × (length nodes.now ≡ term + 1) }
    requires few { length nodes.now < 2 ^ 32 - 1 }
    requires loaded { IsLoaded slots.old term }
    ensures { (0 < free slots.new) × IsLoaded slots.new (length nodes.now) }
{
    let len = slots.len();
    if term >= len / 2 && len < MAX_SLOTS {
        *slots = slots_for(nodes, term.saturating_mul(8).min(MAX_SLOTS));
    } else {
        slots.put(slot, term, hash);
    }
}

/// The number of slots is a power of two, but for the last.
#[inline(always)]
#[total]
fn first_slot(hash: u64, last: u32) -> u32
    ensures { result ≤ last }
{
    (hash >> 32) as u32 & last
}

#[inline(always)]
#[total]
fn next_slot(slot: u32, last: u32) -> u32
    ensures { ((slot < last) × (result ≡ slot + 1)) ⊎ ((last ≤ slot) × (result ≡ 0)) }
{
    if slot < last { slot + 1 } else { 0 }
}

#[inline]
#[never_panics]
fn summarize(terms: &Terms<'_>, kind: Kind, payload: u32, start: u32) -> Summary
    requires pending { start ≤ length terms.now.pending }
    requires terms { AreTermsFrom terms.now start }
    requires item { names_item kind ≡ true → payload < length terms.now.items }
    ensures summary {
        IsSummary terms.now kind payload (drop start terms.now.pending) result.is_open
    }
    ensures shallow { start ≡ length terms.now.pending → result.depth ≡ 0 }
{
    let word = if kind.names_item() {
        terms.items.item(payload).to_bits()
    } else {
        payload as u64
    };
    let (mut hash, mut depth) = (mix(kind as u64, word), 0u16);
    let mut is_open = kind.is_reduced() | (kind == Kind::Parameter);
    for index in start..terms.pending.len() {
        let argument = terms.known(terms.pending.item(index));
        hash = mix(hash, argument.hash);
        is_open |= argument.is_open;
        depth = depth.max(argument.depth.saturating_add(1));
    }
    Summary {
        hash,
        is_open,
        depth,
    }
}

#[inline]
#[never_panics]
fn is_pending(terms: &Terms<'_>, term: TermId, kind: Kind, payload: u32, start: u32) -> bool
    requires { (start ≤ length terms.now.pending) × (term < length terms.now.nodes) }
    ensures {
        (declarations : Declarations)
        → IsTrue result
        → IsTable declarations terms.now
        → IsNode terms.now term kind payload (drop start terms.now.pending)
    }
{
    let node = terms.known(term);
    if node.kind != kind || node.payload != payload {
        return false;
    }
    are_listed(&terms.arguments, node.arguments, &terms.pending, start)
}

#[inline]
#[never_panics]
fn are_listed(arguments: &Table<TermId>, span: Span, pending: &Table<TermId>, start: u32) -> bool
    requires { (start ≤ length pending.now) × IsSpan span arguments.now }
    ensures {
        IsTrue result
        → IsSpan span arguments.now
        → within arguments.now span ≡ drop start pending.now
    }
{
    if span.len != pending.len() - start {
        return false;
    }
    for index in 0..span.len {
        if arguments.item(span.at(index)) != pending.item(start + index) {
            return false;
        }
    }
    true
}

#[never_panics]
fn add(terms: &mut Terms<'_>, kind: Kind, payload: u32, start: u32, summary: Summary) -> TermId
    requires pending { start ≤ length terms.old.pending }
    requires terms { AreTermsFrom terms.old start }
    requires head { CanHead kind payload terms.old.items }
    requires summary {
        IsSummary terms.old kind payload (drop start terms.old.pending) summary.is_open
    }
    requires shallow { start ≡ length terms.old.pending → summary.depth ≡ 0 }
    ensures steps {
        Steps terms.old terms.new
          λ _. IsNode terms.new result kind payload (drop start terms.old.pending)
    }
    ensures leaves { Leaves terms.old terms.new }
    ensures pending { terms.new.pending ≡ take start terms.old.pending }
    ensures meter { terms.new.meter ≡ terms.old.meter }
    ensures aside { terms.new.aside ≡ terms.old.aside }
    ensures more { HasMore terms.old terms.new }
    ensures is_term { result < length terms.new.nodes }
    ensures is_last { (result ≡ length terms.old.nodes) × (length terms.new.nodes ≡ result + 1) }
    ensures slots { terms.new.slots ≡ terms.old.slots }
{
    let summary = with_form(terms, kind, payload, start, summary);
    let arguments = keep(&mut terms.pending, &mut terms.arguments, start);
    terms
        .nodes
        .push(new_node(kind, payload, arguments, summary))
}

/// A term that is ill formed has no value, and evaluating it finds none.
#[never_panics]
fn with_form(terms: &Terms<'_>, kind: Kind, payload: u32, start: u32, summary: Summary) -> Summary
    requires pending { start ≤ length terms.now.pending }
    requires terms { AreTermsFrom terms.now start }
    ensures closed {
        result.is_open ≡ false
        → (summary.is_open ≡ false)
          × IsWellFormed terms.now kind payload (drop start terms.now.pending)
    }
    ensures unbound {
        result.is_open ≡ true
        → (summary.is_open ≡ true)
          ⊎ MeansNothing terms.now kind payload (drop start terms.now.pending)
    }
    ensures depth { result.depth ≡ summary.depth }
{
    if summary.is_open {
        return summary;
    }
    Summary {
        is_open: !is_well_formed(terms, kind, payload, start),
        ..summary
    }
}

#[total]
fn new_node(kind: Kind, payload: u32, arguments: Span, summary: Summary) -> Node
    ensures fields {
        (result.kind ≡ kind) × (result.payload ≡ payload) × (result.arguments ≡ arguments)
    }
    ensures is_open { result.is_open ≡ summary.is_open }
    ensures depth { result.depth ≡ summary.depth }
    ensures is_new { (result.memo ≡ no_index) × (result.stamp ≡ no_index) }
{
    Node {
        hash: summary.hash,
        arguments,
        payload,
        memo: NONE,
        value: NONE,
        stamp: NONE,
        value_effort: NO_EFFORT,
        memo_effort: NO_EFFORT,
        kind,
        is_open: summary.is_open,
        depth: summary.depth,
    }
}

/// Whether it has a value, or names a callee, if its arguments are closed.
#[never_panics]
fn is_well_formed(terms: &Terms<'_>, kind: Kind, payload: u32, start: u32) -> bool
    requires pending { start ≤ length terms.now.pending }
    requires terms { AreTermsFrom terms.now start }
    ensures sound {
        IsTrue result → IsWellFormed terms.now kind payload (drop start terms.now.pending)
    }
    ensures complete {
        result ≡ false → MeansNothing terms.now kind payload (drop start terms.now.pending)
    }
{
    match kind {
        Kind::Scalar => (payload < SCALAR_COUNT) & are_values(terms, start),
        Kind::MaybeUninit => (start < terms.pending.len()) & are_values(terms, start),
        Kind::Array => are_counted(terms, start),
        Kind::Simd => are_counted(terms, start),
        Kind::Const => are_halves(terms, payload, start),
        Kind::Named | Kind::Impl | Kind::Function => are_values(terms, start),
        _ => true,
    }
}

#[never_panics]
fn are_halves(terms: &Terms<'_>, low: u32, start: u32) -> bool
    requires pending { start ≤ length terms.now.pending }
    requires terms { AreTermsFrom terms.now start }
    ensures sound { IsTrue result → AreHalves terms.now (drop start terms.now.pending) }
    ensures complete {
        result ≡ false → MeansNothing terms.now Kind.Const low (drop start terms.now.pending)
    }
{
    if start == terms.pending.len() {
        return true;
    }
    let high = terms.pending.item(start);
    if terms.known(high).kind != Kind::Const {
        return false;
    }
    (terms.number(high) < 0x1_0000_0000) & are_values(terms, start)
}

#[never_panics]
fn are_counted(terms: &Terms<'_>, start: u32) -> bool
    requires pending { start ≤ length terms.now.pending }
    requires terms { AreTermsFrom terms.now start }
    ensures sound { IsTrue result → AreCounted terms.now (drop start terms.now.pending) }
    ensures complete {
        result ≡ false
        → MeansNothing terms.now Kind.Array 0 (drop start terms.now.pending)
          × MeansNothing terms.now Kind.Simd 0 (drop start terms.now.pending)
    }
{
    if terms.pending.len() - start != 2 {
        return false;
    }
    if terms.known(terms.pending.item(start + 1)).kind != Kind::Const {
        return false;
    }
    are_values(terms, start)
}

#[never_panics]
fn are_values(terms: &Terms<'_>, start: u32) -> bool
    requires pending { start ≤ length terms.now.pending }
    requires terms { AreTermsFrom terms.now start }
    ensures sound { IsTrue result → AreValueKinds terms.now (drop start terms.now.pending) }
    ensures complete { result ≡ false → LackValues terms.now (drop start terms.now.pending) }
{
    for index in start..terms.pending.len() {
        if !terms.known(terms.pending.item(index)).kind.is_value() {
            return false;
        }
    }
    true
}

#[never_panics]
pub(crate) fn first_nodes() -> Table<Node>
    ensures first { AreFirst result }
    ensures placed { (length result ≡ 21) × ArePlaced [] [] result × HasScalarsFirst result }
{
    let mut nodes = Table::with_capacity(ROOM);
    for index in 0..SCALAR_COUNT {
        let summary = Summary {
            hash: mix(Kind::Scalar as u64, index as u64),
            is_open: false,
            depth: 0,
        };
        nodes.push(new_node(Kind::Scalar, index, EMPTY, summary));
    }
    let nothing = Summary {
        hash: mix(Kind::Array as u64, 0),
        is_open: true,
        depth: 0,
    };
    nodes.push(new_node(Kind::Array, 0, EMPTY, nothing));
    nodes
}

/// Nothing looks for the first term, a scalar, so it takes no slot.
#[cold]
#[never_panics]
pub(crate) fn slots_for(nodes: &Table<Node>, len: u32) -> Slots
    requires { (0 < length nodes.now) × (length nodes.now ≤ len) }
    ensures { (0 < free result) × IsLoaded result (length nodes.now) }
{
    let mut slots = Slots::free(len);
    for term in 1..nodes.len() {
        let hash = nodes.item(term).hash;
        let slot = free_slot(&slots, hash);
        slots.put(slot, term, hash);
    }
    slots
}

#[never_panics]
fn free_slot(slots: &Slots, hash: u64) -> u32
    requires { 0 < free slots.now }
    ensures { slice_get slots.now result ≡ Some no_index }
{
    let last = slots.len() - 1;
    let first = first_slot(hash, last);
    let mut slot = first;
    for _probe in 0..slots.len() {
        if slots.item(slot) == NONE {
            return slot;
        }
        slot = next_slot(slot, last);
    }
    unreachable!()
}

/// The fraction of the golden ratio, in 64 bits.
const MULTIPLIER: u64 = 0x9e37_79b9_7f4a_7c15;

#[inline(always)]
#[total]
pub fn mix(hash: u64, word: u64) -> u64
    ensures { result ≡ mixed hash word }
{
    let product = (hash.rotate_left(23) ^ word).wrapping_mul(MULTIPLIER);
    (product ^ (product >> 32)).wrapping_mul(MULTIPLIER)
}
