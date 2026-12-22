// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Chooses the MIR local that holds each value.

ghost { from Rattle.specializer.specs.Inside use IsSmall };
ghost {
  from Rattle.specializer.specs.Internal.Homes use
    AreAtHand, DecidesRow, HasFewLocals, HasRoomFor, HasRow, HasSmallLeaf, HaveRoom, IsFrameOf,
    IsLegible, IsLegibleAt, IsListed, IsRowAt, IsScannedTo, IsStoredAt, MayMove, NotesList,
    NotesUse, OffersHome, Raises, ScansRow, folds_of, usage_at, with_parameters
};
ghost { from Rattle.specializer.specs.Internal.Tables use has_flag, names_place, op_of };
ghost { from Rattle.specializer_passes.specs.Packing use is_level, no_home };
ghost { use RattleSpecializer.Code as Theory };
ghost { from RattleSpecializer.Meaning use Frame };
ghost { from native.List use get_elem? as get_elem__, set };
ghost { from std.Option use some };

use crate::code::{
    ACCESS, CONSTANT, Code, FOLDS, Instruction, Op, Other, READS_A, READS_B, READS_LIST, Store,
    Value,
};
use crate::pack::loops::Loops;
use crate::pack::spares::Spares;
use crate::table::{NONE, Span, Table};
use crate::terms::TermId;

#[derive(Clone, Copy)]
pub struct Usage {
    pub last: u32,
    /// How many places start from it. Any other use makes this `NONE`.
    places: u32,
    pub home: u32,
    /// The type of its own local, until a later value takes that over. Otherwise it is `NONE`.
    pub lends: TermId,
    /// An address that is spelled out in each place that starts from it.
    pub is_folded: bool,
}

const UNUSED: Usage = Usage {
    last: 0,
    places: 0,
    home: NONE,
    lends: NONE,
    is_folded: false,
};

#[derive(Drop)]
pub struct Homes {
    pub values: Table<Usage>,
    /// Each variable's next `Set`.
    next_sets: Table<u32>,
    loops: Loops,
    pub spares: Spares,
}

impl Homes {
    #[never_panics]
    pub fn new() -> Self {
        Homes {
            values: Table::new(),
            next_sets: Table::new(),
            loops: Loops::new(),
            spares: Spares::new(),
        }
    }

    #[inline(always)]
    #[never_panics]
    pub fn usage(&self, value: Value) -> Usage
        requires { value < length self.now.values }
        ensures { result ≡ usage_at self.now.values value }
    {
        self.values.item(value)
    }

    #[inline(always)]
    #[never_panics]
    pub fn give_home(&mut self, value: Value, home: u32)
        requires { value < length self.old.values }
        ensures gives {
            self.new.values ≡ set self.old.values value
              (record (usage_at self.old.values value) { home = home })
        }
        ensures folds { folds_of self.new.values ≡ folds_of self.old.values }
    {
        self.values.item_mut(value).home = home;
    }

    /// A later value of this type may take the local over.
    #[inline(always)]
    #[never_panics]
    pub fn give_own(&mut self, value: Value, home: u32, ty: TermId)
        requires { value < length self.old.values }
        ensures gives {
            self.new.values ≡ set self.old.values value
              (record (usage_at self.old.values value) { home = home; lends = ty })
        }
        ensures folds { folds_of self.new.values ≡ folds_of self.old.values }
    {
        let usage = self.values.item_mut(value);
        usage.home = home;
        usage.lends = ty;
    }

    /// Returns its local, which it lends only once.
    #[inline(always)]
    #[never_panics]
    pub fn take_from(&mut self, value: Value) -> u32
        requires { value < length self.old.values }
        ensures home { result ≡ (usage_at self.old.values value).home }
        ensures takes {
            self.new.values ≡ set self.old.values value
              (record (usage_at self.old.values value) { lends = no_home })
        }
        ensures folds { folds_of self.new.values ≡ folds_of self.old.values }
    {
        let usage = self.values.item_mut(value);
        usage.lends = NONE;
        usage.home
    }

    #[inline(always)]
    #[never_panics]
    fn note(&mut self, value: Value, position: u32, places: u32)
        requires { value < 2 ^ 31 → value < length self.old.values }
        ensures { NotesUse self.old self.new value position places }
    {
        if value < CONSTANT {
            self.raise(value, position, places);
        }
    }

    #[inline(always)]
    #[never_panics]
    fn raise(&mut self, value: Value, position: u32, places: u32)
        requires { value < length self.old.values }
        ensures { Raises self.old self.new value position places }
    {
        let last = if self.loops.start_after(value) {
            self.loops.end_after(value).max(position)
        } else {
            position
        };
        let usage = self.values.item_mut(value);
        usage.last = usage.last.max(last);
        usage.places = usage
            .places
            .saturating_add(places)
            .saturating_add((last != position) as u32);
    }
}

/// Goes backward. A value that comes from a variable, or goes straight into one, stays there if
/// that isn't set again before its last use.
#[never_panics]
pub(crate) fn find_homes(store: &Store<'_>, homes: &mut Homes, code: &Code)
    requires legible { IsLegible store.now code.now }
    requires few { HasFewLocals code.now }
    ensures count { length homes.new.values ≡ code.now.instructions.len }
    ensures found {
        (it : Frame)
        → IsFrameOf store.now code.now it
        → IsScannedTo store.now code.now it 0 homes.new
    }
{
    homes.values.fill(code.instructions.len, UNUSED);
    homes.next_sets.fill(code.variables.len, NONE);
    homes.loops.clear();

    for later in 0..code.instructions.len {
        let position = homes.values.from_end(later);
        let it = instruction_at(store, code, position);
        match it.op {
            Op::Get => share(homes, position, it.c, code),
            Op::Set => note_set(store, homes, it, position, code),
            Op::EndLoop => homes.loops.enter(it.c, position),
            Op::Loop => homes.loops.leave(),
            _ => note_operands(store, homes, it, position, code),
        }
    }
}

/// Each parameter stays in its own local.
#[never_panics]
pub(crate) fn house_parameters(homes: &mut Homes, count: u32)
    requires { count ≤ length homes.old.values }
    ensures houses { homes.new.values ≡ with_parameters homes.old.values count }
    ensures folds { folds_of homes.new.values ≡ folds_of homes.old.values }
{
    for index in 0..count {
        homes.give_home(index, index);
    }
}

#[inline(always)]
#[never_panics]
pub(crate) fn instruction_at(store: &Store<'_>, code: &Code, position: u32) -> Instruction
    requires { HasRow store.now code.now position }
    ensures { IsStoredAt store.now code.now position result }
{
    store.instructions.item(code.instructions.at(position))
}

/// Only proofs need this: a table shows that its length fits when it is read.
#[inline(always)]
#[never_panics]
pub(crate) fn show_sizes(store: &Store<'_>)
    ensures { IsSmall store.now }
{
    let _rows = (store.instructions.len(), store.lists.len());
    let _keys = (store.arms.len(), store.keys.len());
}

#[never_panics]
pub(crate) fn leaf_of<'s, 'a>(store: &'s Store<'a>, row: Instruction) -> &'s Other<'a>
    requires { HasSmallLeaf store.now row }
    ensures is_listed { get_elem__ store.now.others row.c ≡ some result.now }
    ensures terms { IsListed store.now (row.a + row.b) result.now.term_count }
{
    &store.others[row.c as usize]
}

#[inline]
#[never_panics]
fn share(homes: &mut Homes, value: Value, variable: u32, code: &Code)
    requires rows { (value < length homes.old.values) × (variable < length homes.old.next_sets) }
    requires local { code.now.parameter_count + variable < 2 ^ 32 }
    ensures { OffersHome homes.old homes.new value variable code.now }
{
    if homes.values.item(value).last < homes.next_sets.item(variable) {
        homes.values.item_mut(value).home = code.parameter_count + variable;
    }
}

#[inline]
#[never_panics]
fn note_set(store: &Store<'_>, homes: &mut Homes, it: Instruction, position: u32, code: &Code)
    requires row { IsLegibleAt store.now code.now position it × (op_of it.op ≡ Theory.set) }
    requires room { HasRoomFor homes.old code.now }
    requires few { HasFewLocals code.now }
    ensures room { HaveRoom homes.old homes.new }
    ensures scans {
        ScansRow store.now code.now homes.old homes.new it position λ op. op ≡ Theory.set
    }
{
    homes.note(it.a, position, NONE);
    if it.a < CONSTANT && it.a + 1 == position && may_share(store, it, code) {
        share(homes, it.a, it.c, code);
    }
    homes.next_sets.put(it.c, position);
}

#[inline(always)]
#[never_panics]
fn may_share(store: &Store<'_>, it: Instruction, code: &Code) -> bool
    requires source { HasRow store.now code.now it.a }
    requires variable {
        IsListed store.now code.now.variables.start code.now.variables.len
        × (it.c < code.now.variables.len)
    }
    ensures { result ≡ true → MayMove store.now code.now it }
{
    // A call states its result's type.
    let source = instruction_at(store, code, it.a);
    match source.op {
        Op::Parameter | Op::Get | Op::Storage => false,
        Op::Call | Op::Other => source.ty == store.lists.item(code.variables.at(it.c)),
        _ => true,
    }
}

#[inline(always)]
#[never_panics]
fn note_operands(store: &Store<'_>, homes: &mut Homes, it: Instruction, position: u32, code: &Code)
    requires { IsLegibleAt store.now code.now position it × HasRoomFor homes.old code.now }
    ensures room { HaveRoom homes.old homes.new }
    ensures scans {
        ScansRow store.now code.now homes.old homes.new it position
          λ op. (is_level op ≡ true) × ¬ (op ≡ Theory.set)
    }
{
    let (position, places) = decide(store, homes, it, position, code);
    if it.has(READS_A) {
        homes.note(it.a, position, places);
    }
    if it.has(READS_B) {
        homes.note(it.b, position, NONE);
    }
    if it.has(READS_LIST) {
        note_list(store, homes, it.list(), position);
    }
}

/// Gives the position up to which the operands are read, and how many places start from `a`.
#[inline(always)]
#[never_panics]
fn decide(
    store: &Store<'_>,
    homes: &mut Homes,
    it: Instruction,
    position: u32,
    code: &Code,
) -> (u32, u32)
    requires { IsLegibleAt store.now code.now position it × HasRoomFor homes.old code.now }
    ensures room { HaveRoom homes.old homes.new }
    ensures decides {
        (frame : Frame)
        → IsFrameOf store.now code.now frame
        → IsRowAt frame position it
        → DecidesRow homes.old homes.new frame position result.0 result.1
    }
{
    if !it.has(ACCESS) {
        return (position, NONE);
    }
    let usage = homes.values.item(position);
    let (mut until, mut places) = (position, 1);
    if folds(it, usage.places) {
        homes.values.item_mut(position).is_folded = true;
        until = usage.last;
        places = usage.places;
    }
    if needs_pointer(store, it, code) {
        places = NONE;
    }
    (until, places)
}

#[inline(always)]
#[never_panics]
fn folds(it: Instruction, places: u32) -> bool
    ensures must { names_place it ≡ true → has_flag it 128 ≡ true → result ≡ true }
    ensures may {
        result ≡ true → (names_place it ≡ true) × ((has_flag it 128 ≡ true) ⊎ ¬ (places ≡ no_home))
    }
{
    let is_free = matches!(it.op, Op::Field) && places != NONE;
    it.is_address() && (is_free || places == 1 || it.has(FOLDS))
}

#[inline(always)]
#[never_panics]
fn needs_pointer(store: &Store<'_>, it: Instruction, code: &Code) -> bool
    requires { it.a < 2 ^ 31 → HasRow store.now code.now it.a }
    ensures {
        result ≡ false
        → it.a < 2 ^ 31
        → (base : _) × IsStoredAt store.now code.now it.a base × (base.ty ≡ it.c)
    }
{
    // A chain of these could be longer than a place may be.
    matches!(it.op, Op::Further) || it.a < CONSTANT && instruction_at(store, code, it.a).ty != it.c
}

#[inline(always)]
#[never_panics]
fn note_list(store: &Store<'_>, homes: &mut Homes, list: Span, position: u32)
    requires { AreAtHand store.now (length homes.old.values) list.start list.len }
    ensures room { HaveRoom homes.old homes.new }
    ensures notes {
        list.start + list.len < 2 ^ 32
        → NotesList homes.old homes.new position (Theory.slice store.now.lists list.start list.len)
    }
{
    for index in list.start..list.end() {
        homes.note(store.lists.item(index), position, NONE);
    }
}
