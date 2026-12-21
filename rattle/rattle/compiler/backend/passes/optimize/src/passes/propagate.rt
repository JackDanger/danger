// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Propagates copies, constants and addresses, and drops the code that can't run.
//!
//! A fact lasts until the end of its body. After a block or a branch, what holds is what held before it,
//! less whatever mentions a local that it may have assigned, and the key of a branch's one open arm.
//! So there are no joins and no fixed points.

mod bodies;
mod elements;
mod facts;
mod guesses;
mod kept;
mod lanes;
mod lending;
mod places;
mod rebuilding;
mod rvalues;
mod turns;
mod unnamed;

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use operand_of, place_of, rvalue_of, ty_of };
ghost { from Rattle.mir.types use rvalue-Operand as Operand };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Propagating use
    FactIn, FactsIn, Holding, IfFactsIn, IsClosed, PropagatorIn
};
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use
    AreTyped, HasTypes, IsTyped, IsTypedDraft, RvalueIn, StatementIn, StaysTyped, WholeIn
};
ghost { from Rattle.mir_optimizer.specs.Propagating.Facts use HasNames };
ghost { from Rattle.mir_optimizer.specs.Propagating.Knowledge use IsSized, room, seen };
ghost {
  from Rattle.mir_optimizer.specs.Propagating.Propagation use
    AreAmong, AreCounters, Assumes, Foresees, Forgets, HasEffect, IsPlain, IsReady, KeepsScope,
    NotesOf, Propagates, Recalls, Records, Selects, StaysReady, Steps, arms_left, state, taken_by
};
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use
    IsScoped, Lists, NamesOnly, StaysScoped, WholeNames, below
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use IsTame, StaysTame };
ghost { from Rattle.mir_optimizer.specs.Terms use KeepsItems, Learns, count_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use IsLeaf, Wrote };
ghost { from RattleLanguage.Options use find, is_some };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLanguage.Syntax use skip, ◌⨾◌ };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleMirOptimizer.Propagate use can_branch_on };
ghost { from native.List use get_or };
ghost { from std.List use List as Items };

use super::common::extend;
use crate::draft::Draft;
use crate::mapping::map_leaf;
use crate::table::Table;
use crate::terms::Terms;
use crate::uses::target_of;
use crate::walk::{Branch, Visitor, visit};
use crate::writer::Writer;
use bodies::Propagation;
pub use facts::PlaceBuf;
use facts::{Fact, Facts};
use kept::Kept;
use lending::{Lending, Storages};
use mir::{Body, IntTy, List, Local, Operand, Place, Rvalue, Statement, Ty, VectorOp};
pub use places::type_after;
use rebuilding::only_stored;
use rvalues::{Knowledge, Scratch};
use stack::run;
use turns::Turn;

/// Says whether it has written out a loop's turns.
pub fn propagate(body: Body<'_>, draft: &mut Draft<'_>, out: &mut Writer) -> bool
    requires names { IsScoped (length draft.old.locals) (body_of body) }
    requires tame { IsTame 0 (body_of body) }
    requires typed { IsTypedDraft draft.old (body_of body) }
    ensures rest { draft.new ≡ record draft.old { terms = draft.new.terms } }
    ensures body {
        Wrote out.old out.new λ new.
          Learns draft.old.terms draft.new.terms
            λ c. Propagates c draft.old.locals draft.old.locals (body_of body) new
    }
    ensures items { KeepsItems draft.old.terms draft.new.terms }
    ensures scope { StaysScoped out.old out.new (length draft.new.locals) }
    ensures tame { StaysTame out.old out.new 0 }
    ensures grows { length draft.old.locals ≤ length draft.new.locals }
    ensures types { HasTypes draft.new }
    ensures typed { StaysTyped out.old out.new (count_of draft.new.terms) }
{
    let count = draft.locals.len();
    let mut lending = Lending::new(count);
    let only_stored = only_stored(body.clone(), count, &mut lending);
    let mut propagator = Propagator::new(&draft.locals, only_stored);
    propagator.storages = lending.into_found();
    propagator.body(body, &mut draft.terms, out);
    propagator.spare.statements < MAX_ADDED || propagator.spare.has_dropped
}

/// How many statements one run may add to a function, by writing out the turns of loops.
const MAX_ADDED: u64 = 8192;

/// What the turns of loops may still add, and where they are being written out.
#[derive(Clone, Copy)]
struct Spare {
    /// The local that last took a tag from memory.
    tag: Option<Local>,
    /// A switch on such a local has gone, which may leave the arm around it empty.
    has_dropped: bool,
    statements: u64,
    /// The level of the outermost turn that is open.
    turn: Option<u32>,
    /// The counters to follow through its early ends.
    counters: Option<(Local, Local)>,
    /// The level of the outermost loop that should have ended in the turn before.
    ending: Option<u32>,
}

impl Spare {
    /// For a turn that opens at this level.
    fn take(&mut self, turn: Turn, level: u32) -> Option<()>
        ensures {
            (count : ℕ)
            → AreCounters count turn.counters
            → AreCounters count self.old.counters
            → AreCounters count self.new.counters
        }
    {
        if turn.is_last && matches!(self.ending, Some(it) if it == level) {
            return None;
        }
        self.statements = self.statements.checked_sub(turn.size)?;
        if turn.is_last && self.ending.is_none() {
            self.ending = Some(level);
        }
        if self.turn.is_none() {
            (self.turn, self.counters) = (Some(level), turn.counters);
        }
        Some(())
    }

    fn counters_at(&self, level: u32) -> Option<(Local, Local)>
        ensures { (count : ℕ) → AreCounters count self.now.counters → AreCounters count result }
    {
        if matches!(self.turn, Some(it) if it == level) {
            self.counters
        } else {
            None
        }
    }

    /// For a statement that is no loop.
    #[inline]
    fn pass(&mut self, depth: u32)
        ensures { self.new.counters ≡ self.old.counters }
    {
        if matches!(self.ending, Some(level) if level >= depth) {
            self.ending = None;
        }
    }

    /// For a statement inside this many blocks and loops.
    #[inline]
    fn leave(&mut self, depth: u32)
        ensures { self.new.counters ≡ self.old.counters }
    {
        if matches!(self.turn, Some(level) if level >= depth) {
            self.turn = None;
        }
    }
}

#[derive(Drop)]
pub struct Propagator {
    knowledge: Knowledge,
    /// The target of each assignment so far.
    assigned: Table<Local>,
    /// For each block and loop around the statement.
    is_exited: Table<bool>,
    scratch: Scratch,
    spare: Spare,
    storages: Storages,
    /// Where control has just stopped: the block or loop that it left, if by its first exit.
    fresh: Option<u32>,
    kept: Kept,
}

/// The end of a branch.
#[derive(Drop)]
pub struct Join {
    is_reached: bool,
    /// What the arms that reach it assign.
    assigned: Table<Local>,
    /// What the tested local holds, if one arm alone reaches it.
    only: Option<Operand>,
}

impl Propagator {
    fn new(locals: &Table<Ty>, only_stored: Table<bool>) -> Self
        requires { length locals.now ≤ length only_stored }
        ensures knowledge { seen result.knowledge ≡ record { facts = []; types = locals.now } }
        ensures ready { IsReady result }
        ensures outermost { length result.is_exited ≡ 0 }
        ensures typed { (count : ℕ) → AreTyped count locals.now → PropagatorIn count result }
    {
        let mut types = Table::with_room(locals.len());
        extend(&mut types, locals, 0);
        Propagator {
            knowledge: Knowledge {
                facts: Facts::new(locals.len(), only_stored),
                types,
            },
            assigned: Table::new(),
            is_exited: Table::new(),
            scratch: Scratch {
                place: PlaceBuf::new(),
                last_computed: None,
                last_sized: (Ty::Int(IntTy::U8), 1),
            },
            spare: Spare {
                tag: None,
                has_dropped: false,
                statements: MAX_ADDED,
                turn: None,
                counters: None,
                ending: None,
            },
            storages: Storages::none(),
            fresh: None,
            kept: Kept::nothing(0),
        }
    }

    /// This and the functions below say whether control can go on to what follows.
    fn body(&mut self, body: Body<'_>, terms: &mut Terms<'_>, out: &mut Writer) -> bool
        requires ready { IsReady self.old }
        requires names { IsScoped (room self.old.knowledge) (body_of body) }
        requires tame { IsTame (length self.old.is_exited) (body_of body) }
        requires typed { Holding terms.old self.old λ count. IsTyped count (body_of body) }
        ensures learns {
            Wrote out.old out.new (
              Steps
                (state self.old terms.old)
                (state self.new terms.new)
                result
                (body_of body))
        }
        ensures items { KeepsItems terms.old terms.new }
        ensures scope { KeepsScope self.old self.new out.old out.new }
        ensures tame { StaysTame out.old out.new (length self.old.is_exited) }
        ensures notes { NotesOf self.old self.new (body_of body) }
        ensures typed { Holding terms.new self.new (StaysTyped out.old out.new) }
    {
        let mut walk = Propagation {
            propagator: self,
            terms,
            out,
        };
        run(&mut walk, body)
    }

    /// For a statement that holds no body.
    #[inline(always)]
    fn simple(&mut self, statement: Statement<'_>, terms: &mut Terms<'_>, out: &mut Writer) -> bool
        requires ready { IsReady self.old }
        requires names { WholeNames (below (room self.old.knowledge)) (statement_of statement) }
        requires tame { IsLeaf (length self.old.is_exited) (statement_of statement) }
        requires typed {
            Holding terms.old self.old λ count. WholeIn count (statement_of statement)
        }
        ensures learns {
            Wrote out.old out.new (
              Steps
                (state self.old terms.old)
                (state self.new terms.new)
                result
                (statement_of statement ⨾ skip))
        }
        ensures items { KeepsItems terms.old terms.new }
        ensures scope { KeepsScope self.old self.new out.old out.new }
        ensures tame { StaysTame out.old out.new (length self.old.is_exited) }
        ensures notes { NotesOf self.old self.new (statement_of statement ⨾ skip) }
        ensures typed { Holding terms.new self.new (StaysTyped out.old out.new) }
    {
        match statement {
            Statement::Assign(target, rvalue) => self.assign(target, rvalue, terms, out),
            Statement::Store(place, value) => self.store(&place, value, terms, out),
            Statement::Exit(depth) => self.exit(depth, out),
            Statement::Vector(target, VectorOp::FromArray(array)) => {
                self.from_array(target, array, out)
            }
            Statement::Vector(target, VectorOp::ShuffleBy(first, second, indices)) => {
                self.shuffle_by(target, first, second, indices, out)
            }
            Statement::Vector(target, operation) => self.lanewise(target, operation, terms, out),
            _ => self.leaf(statement, out),
        }
    }

    fn assign(
        &mut self,
        target: Local,
        rvalue: Rvalue<'_>,
        terms: &mut Terms<'_>,
        out: &mut Writer,
    ) -> bool
        requires ready { IsReady self.old }
        requires names {
            NamesOnly (below (room self.old.knowledge)) (Syntax.assign target (rvalue_of rvalue))
        }
        requires typed { Holding terms.old self.old λ count. RvalueIn count (rvalue_of rvalue) }
        ensures learns {
            Wrote out.old out.new (
              Steps
                (state self.old terms.old)
                (state self.new terms.new)
                result
                (Syntax.assign target (rvalue_of rvalue) ⨾ skip))
        }
        ensures items { KeepsItems terms.old terms.new }
        ensures scope { KeepsScope self.old self.new out.old out.new }
        ensures tame { StaysTame out.old out.new (length self.old.is_exited) }
        ensures notes {
            NotesOf self.old self.new (Syntax.assign target (rvalue_of rvalue) ⨾ skip)
        }
        ensures typed { Holding terms.new self.new (StaysTyped out.old out.new) }
    {
        let Some(value) = self
            .knowledge
            .known_value(&rvalue, &mut self.scratch, terms)
        else {
            let fact = self
                .knowledge
                .compute(target, rvalue, &mut self.scratch, terms, out);
            self.scratch.last_computed = Some(target);
            self.record(target, fact);
            return true;
        };
        if is_local(value, target) {
            return true;
        }
        out.copy(target, value);
        self.record(target, Fact::Value(value));
        true
    }

    fn store(
        &mut self,
        place: &Place<'_>,
        value: Operand,
        terms: &mut Terms<'_>,
        out: &mut Writer,
    ) -> bool
        requires ready { IsReady self.old }
        requires names {
            NamesOnly
              (below (room self.old.knowledge))
              (Syntax.store (place_of place.now) (operand_of value))
        }
        requires typed {
            Holding terms.old self.old
              λ count. StatementIn count (Syntax.store (place_of place.now) (operand_of value))
        }
        ensures learns {
            Wrote out.old out.new (
              Steps
                (state self.old terms.old)
                (state self.new terms.new)
                result
                (Syntax.store (place_of place.now) (operand_of value) ⨾ skip))
        }
        ensures items { KeepsItems terms.old terms.new }
        ensures scope { KeepsScope self.old self.new out.old out.new }
        ensures tame { StaysTame out.old out.new (length self.old.is_exited) }
        ensures notes { NotesOf self.old self.new skip }
        ensures typed { Holding terms.new self.new (StaysTyped out.old out.new) }
    {
        let (stored, last) = (self.knowledge.stored(value), self.scratch.last_computed);
        let wanted = self.knowledge.type_to_rebuild(place, stored, last, terms);
        self.knowledge.place(place, &mut self.scratch, terms);
        self.knowledge.rebuild(stored, wanted, out);
        out.push(&Statement::Store(self.scratch.place.as_place(), stored));
        self.scratch.last_computed = None;
        true
    }

    fn exit(&mut self, depth: u32, out: &mut Writer) -> bool
        requires ready { IsReady self.old }
        requires tame { depth < length self.old.is_exited }
        ensures learns {
            (terms : _)
            → Wrote out.old out.new (
                Steps
                  (state self.old terms)
                  (state self.new terms)
                  result
                  (Syntax.exit depth ⨾ skip))
        }
        ensures scope { KeepsScope self.old self.new out.old out.new }
        ensures tame { StaysTame out.old out.new (length self.old.is_exited) }
        ensures notes { NotesOf self.old self.new skip }
        ensures typed {
            (count : ℕ)
            → PropagatorIn count self.old
            → PropagatorIn count self.new × StaysTyped out.old out.new count
        }
    {
        let level = self.is_exited.from_end(depth);
        self.fresh = first_exit(&self.is_exited, level);
        let (was_exited, asked) = (self.is_exited.item(level), self.spare.counters_at(level));
        self.kept = self
            .kept
            .after_exit(&self.knowledge, level, was_exited, asked);
        self.is_exited.put(level, true);
        out.push(&Statement::Exit(depth));
        false
    }

    fn leaf(&mut self, leaf: Statement<'_>, out: &mut Writer) -> bool
        requires ready { IsReady self.old }
        requires names { NamesOnly (below (room self.old.knowledge)) (statement_of leaf) }
        requires tame { IsPlain (statement_of leaf) }
        ensures learns {
            (terms : _)
            → Wrote out.old out.new (
                Steps
                  (state self.old terms)
                  (state self.new terms)
                  result
                  (statement_of leaf ⨾ skip))
        }
        ensures scope { KeepsScope self.old self.new out.old out.new }
        ensures tame { StaysTame out.old out.new (length self.old.is_exited) }
        ensures notes { NotesOf self.old self.new (statement_of leaf ⨾ skip) }
        ensures typed {
            (count : ℕ)
            → PropagatorIn count self.old × StatementIn count (statement_of leaf)
            → PropagatorIn count self.new × StaysTyped out.old out.new count
        }
    {
        let effect = effect_of(&leaf);
        map_leaf(leaf, &mut self.knowledge, out);
        let Some(target) = effect.0 else {
            self.fresh = None;
            return effect.1;
        };
        self.record(target, Fact::Unknown);
        true
    }

    /// The local has just been assigned.
    #[inline]
    fn record(&mut self, local: Local, fact: Fact)
        requires ready { IsReady self.old }
        requires names {
            (local < room self.old.knowledge) × HasNames (room self.old.knowledge) fact
        }
        ensures learns {
            (terms : _) → Records local fact (state self.old terms) (state self.new terms)
        }
        ensures ready { StaysReady self.old self.new }
        ensures assigned { self.new.assigned ≡ self.old.assigned ++ [ local ] }
        ensures depth { self.new.is_exited ≡ self.old.is_exited }
        ensures typed {
            (count : ℕ)
            → PropagatorIn count self.old
            → FactIn count fact
            → PropagatorIn count self.new
        }
    {
        self.assigned.push(local);
        self.knowledge.facts.push(local, true, fact);
    }
}

impl Join {
    fn add(&mut self, is_reached: bool, value: Option<Operand>, assigned: &Table<Local>, start: u32)
        ensures {
            self.new ≡ cond is_reached
              (record {
                is_reached = true;
                assigned = self.old.assigned ++ drop start assigned.now;
                only = cond self.old.is_reached None value;
              })
              self.old
        }
    {
        if is_reached {
            self.only = if self.is_reached { None } else { value };
            self.is_reached = true;
            extend(&mut self.assigned, assigned, start);
        }
    }
}

/// Gives the value that it has assumed.
fn assume_key(
    knowledge: &mut Knowledge,
    test: (Local, bool),
    keys: List<'_, u128>,
) -> Option<Operand>
    requires { IsSized knowledge.old × (test.0 < room knowledge.old) }
    ensures learns { Assumes (seen knowledge.old) (seen knowledge.new) test keys result }
    ensures sized { IsSized knowledge.new × (room knowledge.new ≡ room knowledge.old) }
    ensures typed { IfFactsIn knowledge.old.facts λ count. FactsIn count knowledge.new.facts }
    ensures closed { IfSome result IsClosed }
    ensures locals { knowledge.new.types ≡ knowledge.old.types }
{
    let ty = knowledge.types.item(test.0);
    let Some(key) = only_key(keys, test.1) else {
        return None;
    };
    if !is_key(key, ty) {
        return None;
    }
    let value = Operand::constant(ty, key);
    knowledge.facts.push(test.0, false, Fact::Value(value));
    Some(value)
}

fn recall(facts: &mut Facts, tested: Local, value: Option<Operand>)
    requires { (tested < facts.old.count) × IfSome value IsClosed }
    ensures learns { Recalls facts.old.events facts.new.events tested value }
    ensures count { facts.new.count ≡ facts.old.count }
    ensures typed { IfFactsIn facts.old λ count. FactsIn count facts.new }
{
    if let Some(value) = value {
        facts.push(tested, false, Fact::Value(value));
    }
}

fn only_key(mut keys: List<'_, u128>, is_cond: bool) -> Option<u128>
    ensures { IfSome result λ key. (bits : ℕ) → Selects is_cond keys bits → key ≡ bits }
{
    let Some(key) = keys.next() else {
        return if is_cond { Some(0) } else { None };
    };
    match keys.next() {
        Some(_) => None,
        None => Some(key),
    }
}

fn is_key(key: u128, ty: Ty) -> bool
    ensures { IsTrue result → can_branch_on (ty_of ty) ≡ true }
{
    let width = match ty {
        Ty::Bool => 1,
        Ty::Usize | Ty::Isize => 64,
        Ty::Int(int) => int.width(),
        _ => return false,
    };
    width <= 64 && key >> width == 0
}

fn forget(facts: &mut Facts, mut locals: List<'_, Local>)
    requires { Lists (below facts.old.count) locals }
    ensures learns { Forgets facts.old.events facts.new.events locals }
    ensures count { facts.new.count ≡ facts.old.count }
    ensures typed { IfFactsIn facts.old λ count. FactsIn count facts.new }
{
    'locals: while let Some(local) = locals.next() {
        if !facts.is_unnamed(local) {
            facts.push(local, true, Fact::Unknown);
        }
    }
}

/// The local that a leaf assigns, and whether control goes on from it.
fn effect_of(leaf: &Statement<'_>) -> (Option<Local>, bool)
    requires { IsPlain (statement_of leaf.now) }
    ensures { HasEffect (statement_of leaf.now) result }
{
    match leaf {
        Statement::Call(target, _, _) => (Some(*target), true),
        Statement::Vector(target, _) => (Some(*target), true),
        Statement::Bulk(target, _, _) => (Some(*target), true),
        Statement::Label(_) => (None, true),
        Statement::Return(_) | Statement::Abort(_) | Statement::Unreachable => (None, false),
        _ => unreachable!(),
    }
}

/// The level, if no exit has gone there yet.
fn first_exit(is_exited: &Table<bool>, level: u32) -> Option<u32>
    requires { level < length is_exited.now }
    ensures {
        (it : ℕ) → result ≡ Some it → (it ≡ level) × (get_or is_exited.now level false ≡ false)
    }
{
    if is_exited.item(level) {
        None
    } else {
        Some(level)
    }
}

/// The arm that a branch takes on a constant.
fn taken<'b>(mut branch: Branch<'b>, bits: u128) -> Body<'b>
    ensures { body_of result ≡ taken_by (arms_left branch) bits }
{
    let Some(mut arm) = branch.next_arm() else {
        return Body::empty();
    };
    'arms: while let Some(next) = branch.next_arm() {
        if has_key(arm.keys.clone(), bits) {
            return arm.body.clone();
        }
        arm = next;
    }
    arm.body.clone()
}

pub fn has_key(mut keys: List<'_, u128>, bits: u128) -> bool
    ensures { result ≡ is_some (find (eqb bits) keys) }
{
    'keys: while let Some(key) = keys.next() {
        if key == bits {
            return true;
        }
    }
    false
}

fn bits_of(constant: Operand) -> u128
    requires { (local : ℕ) → ¬ (constant ≡ Operand.Copy local) }
    ensures { (ty : Syntax.Ty) × (operand_of constant ≡ Syntax.constant ty result) }
{
    match constant {
        Operand::Constant(_, bits) => bits as u128,
        Operand::WideConstant(_, bits) => bits,
        Operand::Copy(_) => unreachable!(),
    }
}

fn is_local(operand: Operand, local: Local) -> bool
    ensures { IsTrue result → operand_of operand ≡ Syntax.copy local }
{
    matches!(operand, Operand::Copy(own) if own == local)
}

#[derive(Drop)]
struct Targets {
    locals: Table<Local>,
    /// How many locals the function has.
    count: u32,
}

impl Visitor for Targets {
    ghost {
      from Rattle.mir_optimizer.specs.Propagating.Propagation use
        targets_carry, targets_need, targets_seen
    };

    ghost visits = { targets_seen };

    ghost needs = { targets_need };

    ghost carries = { targets_carry };

    fn statement(&mut self, statement: &Statement<'_>) {
        if let Some(target) = target_of(statement) {
            self.locals.push(target);
        }
    }
}

fn targets_in(body: Body<'_>, count: u32) -> Table<Local>
    requires { IsScoped count (body_of body) }
    ensures names { Lists (below count) result }
    ensures all { Foresees result (body_of body) }
    ensures only {
        (others : Items ℕ) → Foresees others (body_of body) → AreAmong others result
    }
{
    let mut targets = Targets {
        locals: Table::new(),
        count,
    };
    visit(body, &mut targets);
    std::mem::replace(&mut targets.locals, Table::new())
}
