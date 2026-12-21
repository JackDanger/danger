// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Picks the loops whose turns are written out. A trial run follows the numbers that are known, through
//! the loops inside too. It wants a loop that ends after a few turns, and that indexes storage or
//! switches by a number that differs between them. Any answer is correct.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Left use bodies_left, tagged_left };
ghost { from Rattle.mir.specs.Meaning use place_of, rvalue_of };
ghost { from Rattle.mir_optimizer.specs.Propagating.Facts use Has };
ghost { from Rattle.mir_optimizer.specs.Propagating.Knowledge use IsSized, room };
ghost { from Rattle.mir_optimizer.specs.Propagating.Propagation use AreCounters };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use
    IsScoped, PlaceNames, RvalueNames, WholeNames, below
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use IsBranch };
ghost { from RattleLanguage.Proofs.Options use All };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All as Each };

use super::guesses::{Value, at_top, binary, constant, is_counter};
use super::lending::Storages;
use super::rvalues::Knowledge;
use super::taken;
use crate::uses::target_of;
use crate::walk::Branch;
use mir::{
    Body, BodyList, IntTy, Intrinsic, Local, Operand, Place, Preorder, Projection, Rvalue,
    Statement, Ty,
};
use std::collections::{HashMap, HashSet};

const MAX_TURNS: u64 = 16;

/// How many statements a turn may have on average, counting at least `FEW_TURNS` turns.
const MAX_WRITTEN: u64 = 64;

const FEW_TURNS: u64 = 8;

/// Multiplies `FEW_TURNS` where all indices into storage stay below `SMALL_SIDE`, as in a product of
/// small matrices.
const FOR_SMALL: u64 = 6;

const SMALL_SIDE: u64 = 4;

/// Multiplies `FEW_TURNS` for a loop over a table of constants, since much of it then folds.
const FOR_TABLES: u64 = 4;

/// Likewise where a loop may fill a vector or a shuffle's indices, which takes a turn for each lane.
const FOR_LANES: u64 = 8;

/// How often a loop that may not run is taken to go round.
const INNER_TURNS: u64 = 4;

/// The turn to write out.
#[derive(Clone, Copy)]
pub struct Turn {
    pub size: u64,
    pub counters: Option<(Local, Local)>,
    /// The loop should end in it.
    pub is_last: bool,
}

/// How a turn ends.
#[derive(Clone, Copy)]
enum End {
    Again,
    Leaves,
    /// Propagation would not know enough for the next one, or the turns are too long.
    Lost,
}

/// What a body that waits its turn is.
#[derive(Clone, Copy)]
enum Mark {
    Rest,
    /// The end of this block.
    Block,
    /// The end of this loop, with the turns that it has taken and the sum at its start.
    Loop(u64, u64),
}

/// What lies around a statement that may not run.
#[derive(Clone, Copy)]
struct Around {
    targets: u32,
    weight: u64,
}

#[derive(Drop)]
struct Trial<'k> {
    knowledge: &'k Knowledge,
    storages: &'k Storages,
    /// The storage that doesn't count.
    lent: &'k Storages,
    /// What the limits are multiplied by.
    scale: u64,
    /// An entry of a static table is an index.
    is_steered: bool,
    /// No turn stores or may leave early. A backend does better with a long loop that maps or searches.
    only_sums: bool,
    /// The pointers that are loaded through at an index, and whether one of them is stored through later,
    /// inside another loop.
    read: HashSet<Local>,
    carries: bool,
    fills_lanes: bool,
    /// It works on numbers of 8 or 16 bits, which a backend takes better from a loop.
    is_narrow: bool,
    /// It works on floats or wider numbers.
    is_wide: bool,
    assigned: HashMap<Local, Value>,
    turn: u64,
    size: u64,
    /// An address has moved on from an earlier turn's.
    moves: bool,
    /// A sum over the numbers that this turn has indexed storage or switched by.
    used: u64,
    /// One more than the largest index into storage.
    reach: u64,
    is_lost: bool,
    /// The locals that this turn has assigned.
    written: Vec<Local>,
    /// Whether propagation will follow counters through the early ends of a turn.
    follows: bool,
    /// The counters that all the ends so far agree on, if this turn has an early one.
    kept: Option<Vec<(Local, u64)>>,
    /// A known number has chosen the arm of a `Cond`.
    has_chosen: bool,
    ghost sized: { IsSized knowledge.now },
    ghost targets: { Each (below (room knowledge.now)) written },
    ghost counters: { IfSome kept (Each λ it. it.0 < room knowledge.now) },
}

fn has_index(place: &Place<'_>) -> bool {
    for step in place.projections.clone() {
        if let Projection::Element(_) = step {
            return true;
        }
    }
    false
}

fn inside(statement: &Statement<'_>, around: Around) -> Around {
    match statement {
        Statement::Block(_) => Around {
            targets: around.targets.saturating_add(1),
            ..around
        },
        Statement::Loop(_) => Around {
            targets: around.targets.saturating_add(1),
            weight: around.weight.saturating_mul(INNER_TURNS),
        },
        _ => around,
    }
}

impl<'k> Trial<'k> {
    fn value(&self, operand: Operand) -> Value
        requires { Has (room self.now.knowledge.now) operand }
    {
        match operand {
            Operand::Copy(local) => match self.assigned.get(&local) {
                Some(value) => *value,
                None => at_top(self.knowledge, self.lent, local),
            },
            Operand::Constant(ty, bits) => constant(ty, bits),
            _ => Value::Unknown,
        }
    }

    /// Whether it is a pointer that moves on from turn to turn.
    fn is_carried(&self, pointer: Value) -> bool {
        matches!(pointer, Value::Moved(turn) if turn < self.turn)
    }

    /// Notes an index into storage that is known in this turn.
    fn place(&mut self, place: &Place<'_>)
        requires { PlaceNames (below (room self.old.knowledge.now)) (place_of place.now) }
        ensures same { self.new.knowledge.now ≡ self.old.knowledge.now }
    {
        let pointer = self.value(place.pointer);
        self.moves |= self.is_carried(pointer);
        for step in place.projections.clone() {
            if let Projection::Element(index) | Projection::Further(index) = step {
                if let Value::Entry = self.value(index) {
                    self.is_steered = true;
                    self.scale = self.scale.max(FOR_TABLES);
                }
            }
        }
        if matches!(
            pointer,
            Value::Unknown | Value::Number(_) | Value::Variant(_) | Value::Static | Value::Entry
        ) {
            return;
        }
        let before = self.used;
        for step in place.projections.clone() {
            if let Projection::Element(index) | Projection::Further(index) = step {
                let Value::Number(bits) = self.value(index) else {
                    self.used = before;
                    return;
                };
                self.note(bits);
                self.reach = self.reach.max(bits.saturating_add(1));
                if self.storages.is_table(place.pointer) {
                    self.scale = self.scale.max(FOR_TABLES);
                }
            }
        }
    }

    /// Whether the place is in a static, at indices that are known.
    fn is_entry(&self, place: &Place<'_>) -> bool
        requires { PlaceNames (below (room self.now.knowledge.now)) (place_of place.now) }
    {
        let mut is_known = matches!(self.value(place.pointer), Value::Static);
        for step in place.projections.clone() {
            if let Projection::Element(index) | Projection::Further(index) = step {
                is_known &= matches!(self.value(index), Value::Number(_));
            }
        }
        is_known
    }

    fn store(&mut self, place: &Place<'_>)
        requires { PlaceNames (below (room self.old.knowledge.now)) (place_of place.now) }
        ensures same { self.new.knowledge.now ≡ self.old.knowledge.now }
    {
        self.only_sums = false;
        if let Operand::Copy(pointer) = place.pointer {
            self.carries |= self.read.contains(&pointer) && self.storages.is_nested(pointer);
            if self.storages.holds_lanes(pointer) {
                (self.fills_lanes, self.scale) = (true, FOR_LANES);
            }
        }
        self.place(place);
    }

    fn most_written(&self) -> u64 {
        let is_small = 0 < self.reach && self.reach <= SMALL_SIDE;
        let scale = self.scale.max(if is_small { FOR_SMALL } else { 1 });
        let turns = FEW_TURNS.saturating_mul(scale);
        MAX_WRITTEN.saturating_mul(turns.max(self.turn.saturating_add(1)))
    }

    fn most_turns(&self) -> u64 {
        if self.only_sums || self.is_steered || self.fills_lanes || self.storages.may_hold_indices {
            MAX_TURNS.max(FEW_TURNS.saturating_mul(self.scale))
        } else if self.carries || (self.is_wide && !self.is_narrow) {
            MAX_TURNS
        } else {
            FEW_TURNS
        }
    }

    fn set(&mut self, target: Local, value: Value)
        requires { target < room self.old.knowledge.now }
        ensures same { self.new.knowledge.now ≡ self.old.knowledge.now }
    {
        self.assigned.insert(target, value);
        self.written.push(target);
    }

    /// Notes an end of the turn.
    fn keep(&mut self)
        ensures same { self.new.knowledge.now ≡ self.old.knowledge.now }
    {
        self.is_lost |= !self.follows;
        let mut kept = Vec::new();
        match &self.kept {
            Some(earlier) => {
                for (local, bits) in earlier {
                    if matches!(self.assigned.get(local), Some(Value::Number(it)) if it == bits) {
                        kept.push((*local, *bits));
                    }
                }
            }
            None => {
                for local in &self.written {
                    if let Some(Value::Number(bits)) = self.assigned.get(local)
                        && kept.len() < 2
                        && !kept.contains(&(*local, *bits))
                        && is_counter(self.knowledge, *local)
                    {
                        kept.push((*local, *bits));
                    }
                }
            }
        }
        self.kept = Some(kept);
    }

    fn counters(&self) -> Option<(Local, Local)>
        ensures { AreCounters (room self.now.knowledge.now) result }
    {
        let kept = self.kept.as_ref()?;
        Some((kept.first()?.0, kept.last()?.0))
    }

    /// After a turn that may end early, only the counters that all its ends agree on are known.
    fn join(&mut self, end: End) -> End
        ensures same { self.new.knowledge.now ≡ self.old.knowledge.now }
    {
        let Some(kept) = self.kept.take() else {
            return end;
        };
        for local in &self.written {
            self.assigned.insert(*local, Value::Unknown);
        }
        for (local, bits) in &kept {
            self.assigned.insert(*local, Value::Number(*bits));
        }
        match end {
            End::Again | End::Leaves if !self.is_lost => End::Again,
            _ => End::Lost,
        }
    }

    fn note(&mut self, bits: u64)
        ensures same { self.new.knowledge.now ≡ self.old.knowledge.now }
    {
        self.used = self.used.wrapping_mul(31).wrapping_add(bits);
    }

    fn rvalue(&mut self, rvalue: &Rvalue<'_>) -> Value
        requires { RvalueNames (below (room self.old.knowledge.now)) (rvalue_of rvalue.now) }
        ensures same { self.new.knowledge.now ≡ self.old.knowledge.now }
    {
        match rvalue {
            Rvalue::Operand(from) => self.value(*from),
            Rvalue::Binary(op, ty, a, b) => {
                self.is_narrow |=
                    matches!(ty, Ty::Int(IntTy::U8 | IntTy::I8 | IntTy::U16 | IntTy::I16));
                self.is_wide |= matches!(ty, Ty::Int(_) | Ty::Float(_) | Ty::MaybeNan(_));
                binary(*op, *ty, self.value(*a), self.value(*b))
            }
            Rvalue::Construct(_, variant, _) => Value::Variant(*variant),
            Rvalue::VariantOf(from) => match self.value(*from) {
                Value::Variant(variant) => Value::Number(variant as u64),
                _ => Value::Unknown,
            },
            Rvalue::StaticPointer(_) => Value::Static,
            Rvalue::Cast(_, _, from) if matches!(self.value(*from), Value::Entry) => Value::Entry,
            Rvalue::Load(place) => {
                if let Operand::Copy(pointer) = place.pointer
                    && has_index(place)
                {
                    self.read.insert(pointer);
                }
                self.place(place);
                if self.is_entry(place) {
                    Value::Entry
                } else {
                    Value::Unknown
                }
            }
            Rvalue::AddressOf(place) => {
                self.place(place);
                self.moved(Some(place.pointer))
            }
            Rvalue::Intrinsic(Intrinsic::WithAddr, operands) => {
                self.moved(operands.clone().next())
            }
            _ => Value::Unknown,
        }
    }

    fn moved(&mut self, pointer: Option<Operand>) -> Value
        requires { IfSome pointer (Has (room self.old.knowledge.now)) }
        ensures same { self.new.knowledge.now ≡ self.old.knowledge.now }
    {
        let Some(pointer) = pointer else {
            return Value::Unknown;
        };
        let from = self.value(pointer);
        self.moves |= self.is_carried(from);
        match from {
            Value::Storage | Value::IntoStorage | Value::Moved(_) => Value::Moved(self.turn),
            _ => Value::Unknown,
        }
    }

    /// Forgets what the bodies may assign. Gives how many of the blocks around them they may leave,
    /// among the first `open` and the loop.
    fn pass(&mut self, mut walk: Preorder<'_, Around>, open: u32) -> u32
        requires {
            All (λ it. WholeNames (below (room self.old.knowledge.now)) it.0) (tagged_left walk)
        }
        ensures same { self.new.knowledge.now ≡ self.old.knowledge.now }
    {
        let mut left = 0u32;
        while let Some(statement) = &walk.next_untagged() {
            let around = walk.tag();
            self.size = self.size.saturating_add(around.weight);
            match statement {
                Statement::Assign(_, Rvalue::Load(place) | Rvalue::AddressOf(place)) => {
                    self.place(place)
                }
                Statement::Store(place, _) => self.store(place),
                Statement::Exit(depth) if *depth >= around.targets => {
                    let out = depth.saturating_sub(around.targets);
                    self.only_sums = false;
                    if out == open {
                        self.keep();
                    } else if out < open {
                        left = left.max(out.saturating_add(1));
                    }
                }
                _ => {}
            }
            if let Some(target) = target_of(statement) {
                self.set(target, Value::Unknown);
            }
            walk.enter(statement, inside(statement, around));
        }
        left
    }

    /// Leaves this many blocks, and forgets what they assign, as propagation does. Gives how many
    /// stay open.
    fn leave<'b>(&mut self, later: &mut BodyList<'b, Mark>, mut count: u32, mut open: u32) -> u32
        requires later {
            All (λ it. IsScoped (room self.old.knowledge.now) it.0) (bodies_left later.old)
        }
        ensures same { self.new.knowledge.now ≡ self.old.knowledge.now }
        ensures later {
            All (λ it. IsScoped (room self.old.knowledge.now) it.0) (bodies_left later.new)
        }
    {
        while count > 0 {
            let Some((body, mark)) = later.pop() else {
                self.is_lost = true;
                return 0;
            };
            if let Mark::Rest = mark {
                continue;
            }
            count = count.saturating_sub(1);
            open = open.saturating_sub(1);
            let size = self.size;
            if let Mark::Loop(_, used) = mark {
                self.used = used;
            }
            count = count.max(self.pass(Preorder::new(body, IN_BLOCK), open));
            if let Mark::Block = mark {
                self.size = size;
            }
        }
        open
    }

    /// Starts the next turn of a loop inside, or gives it up. Gives how many blocks stay open.
    fn again<'b>(
        &mut self,
        body: Body<'b>,
        turns: u64,
        used: u64,
        later: &mut BodyList<'b, Mark>,
        open: u32,
    ) -> u32
        requires body { IsScoped (room self.old.knowledge.now) (body_of body) }
        requires later {
            All (λ it. IsScoped (room self.old.knowledge.now) it.0) (bodies_left later.old)
        }
        ensures same { self.new.knowledge.now ≡ self.old.knowledge.now }
        ensures later {
            All (λ it. IsScoped (room self.old.knowledge.now) it.0) (bodies_left later.new)
        }
    {
        later.push(body.clone(), Mark::Loop(turns.saturating_add(1), used));
        if turns > MAX_TURNS {
            return self.leave(later, 1, open);
        }
        later.push(body, Mark::Rest);
        open
    }

    fn turn(&mut self, turn: u64, body: Body<'_>) -> End
        requires { IsScoped (room self.old.knowledge.now) (body_of body) }
        ensures same { self.new.knowledge.now ≡ self.old.knowledge.now }
    {
        self.turn = turn;
        self.used = 0;
        self.written.clear();
        let (mut later, mut open) = (BodyList::new(), 0u32);
        later.push(body, Mark::Rest);
        while let Some((mut rest, mark)) = later.pop() {
            match mark {
                Mark::Rest => {}
                Mark::Block => {
                    open = open.saturating_sub(1);
                    continue;
                }
                Mark::Loop(turns, used) => {
                    open = self.again(rest, turns, used, &mut later, open);
                    continue;
                }
            }
            let Some(statement) = rest.next() else {
                continue;
            };
            self.size = self.size.saturating_add(1);
            if self.is_lost || self.size > self.most_written() {
                return End::Lost;
            }
            later.push(rest, Mark::Rest);
            match &statement {
                Statement::Exit(depth) if *depth > open => return End::Leaves,
                Statement::Exit(depth) => {
                    let (ends, mut left) = (*depth == open, false);
                    open = jump(&mut later, depth.saturating_add(1), open, &mut left);
                    // Propagation keeps only counters where a turn ends inside a loop that stays.
                    if ends && left && self.follows {
                        self.keep();
                    }
                }
                Statement::Return(_) | Statement::Abort(_) | Statement::Unreachable => {
                    return End::Leaves;
                }
                Statement::Block(inner) => {
                    later.push(inner.clone(), Mark::Block);
                    later.push(inner.clone(), Mark::Rest);
                    open = open.saturating_add(1);
                }
                Statement::Loop(inner) => {
                    later.push(inner.clone(), Mark::Loop(0, self.used));
                    open = open.saturating_add(1);
                }
                _ => open = self.statement(&statement, &mut later, open),
            }
        }
        if self.kept.is_some() {
            self.keep();
        }
        if self.is_lost { End::Lost } else { End::Again }
    }

    /// Gives how many blocks are open afterwards.
    fn statement<'b>(
        &mut self,
        statement: &Statement<'b>,
        later: &mut BodyList<'b, Mark>,
        open: u32,
    ) -> u32
        requires names {
            WholeNames (below (room self.old.knowledge.now)) (statement_of statement.now)
        }
        requires later {
            All (λ it. IsScoped (room self.old.knowledge.now) it.0) (bodies_left later.old)
        }
        ensures same { self.new.knowledge.now ≡ self.old.knowledge.now }
        ensures later {
            All (λ it. IsScoped (room self.old.knowledge.now) it.0) (bodies_left later.new)
        }
    {
        match statement {
            Statement::Assign(target, rvalue) => {
                let value = self.rvalue(rvalue);
                self.set(*target, value);
            }
            Statement::Store(place, _) => self.store(place),
            Statement::WithStorage(pointer, _, inner) => {
                let is_lent = self.lent.is_lent(*pointer);
                let value = if is_lent {
                    Value::Unknown
                } else {
                    Value::Storage
                };
                self.set(*pointer, value);
                later.push(inner.clone(), Mark::Rest);
            }
            Statement::Cond(test, ..) => return self.branch(*test, statement, later, open),
            Statement::Switch(test, ..) => {
                if let Value::Number(bits) = self.value(*test) {
                    self.note(bits);
                }
                return self.branch(*test, statement, later, open);
            }
            _ => return self.unsure(statement, later, open),
        }
        open
    }

    fn branch<'b>(
        &mut self,
        test: Operand,
        statement: &Statement<'b>,
        later: &mut BodyList<'b, Mark>,
        open: u32,
    ) -> u32
        requires branch { IsBranch (statement_of statement.now) }
        requires test { Has (room self.old.knowledge.now) test }
        requires names {
            WholeNames (below (room self.old.knowledge.now)) (statement_of statement.now)
        }
        requires later {
            All (λ it. IsScoped (room self.old.knowledge.now) it.0) (bodies_left later.old)
        }
        ensures same { self.new.knowledge.now ≡ self.old.knowledge.now }
        ensures later {
            All (λ it. IsScoped (room self.old.knowledge.now) it.0) (bodies_left later.new)
        }
    {
        let Value::Number(bits) = self.value(test) else {
            if !self.has_chosen {
                self.is_lost = true;
                return open;
            }
            return self.unsure(statement, later, open);
        };
        self.has_chosen |= matches!(statement, Statement::Cond(..));
        later.push(taken(Branch::of(statement), bits as u128), Mark::Rest);
        open
    }

    fn unsure<'b>(
        &mut self,
        statement: &Statement<'b>,
        later: &mut BodyList<'b, Mark>,
        open: u32,
    ) -> u32
        requires names {
            WholeNames (below (room self.old.knowledge.now)) (statement_of statement.now)
        }
        requires later {
            All (λ it. IsScoped (room self.old.knowledge.now) it.0) (bodies_left later.old)
        }
        ensures same { self.new.knowledge.now ≡ self.old.knowledge.now }
        ensures later {
            All (λ it. IsScoped (room self.old.knowledge.now) it.0) (bodies_left later.new)
        }
    {
        if let Some(target) = target_of(statement) {
            self.set(target, Value::Unknown);
        }
        let mut walk = Preorder::new(Body::empty(), ONCE);
        walk.enter(statement, inside(statement, ONCE));
        let left = self.pass(walk, open);
        self.leave(later, left, open)
    }
}

/// Drops what is left of this many blocks and loops, the last of which may go round again. Gives
/// how many stay open, and notes in `left` whether a loop was left.
fn jump(later: &mut BodyList<'_, Mark>, mut count: u32, mut open: u32, left: &mut bool) -> u32
    ensures {
        (locals : ℕ)
        → All (λ it. IsScoped locals it.0) (bodies_left later.old)
        → All (λ it. IsScoped locals it.0) (bodies_left later.new)
    }
{
    while count > 0 {
        let Some((body, mark)) = later.pop() else {
            return 0;
        };
        match mark {
            Mark::Rest => {}
            Mark::Loop(..) if count == 1 => {
                later.push(body, mark);
                return open;
            }
            _ => {
                *left |= matches!(mark, Mark::Loop(..));
                count = count.saturating_sub(1);
                open = open.saturating_sub(1);
            }
        }
    }
    open
}

const ONCE: Around = Around {
    targets: 0,
    weight: 1,
};

const IN_BLOCK: Around = Around {
    targets: 1,
    weight: 1,
};

/// The size of a turn, if the next one is to be written out.
pub fn next_turn(
    body: Body<'_>,
    knowledge: &Knowledge,
    storages: &Storages,
    follows: bool,
) -> Option<Turn>
    requires sized { IsSized knowledge.now }
    requires names { IsScoped (room knowledge.now) (body_of body) }
    ensures { IfSome result λ it. AreCounters (room knowledge.now) it.counters }
{
    let turn = try_turns(
        body.clone(),
        knowledge,
        storages,
        &Storages::none(),
        follows,
    )?;
    if turn.size > SHORT {
        return Some(turn);
    }
    try_turns(body, knowledge, storages, storages, follows)
}

/// A backend may turn a loop with turns this short into one copy, where its storage stays in memory.
const SHORT: u64 = 24;

fn try_turns(
    body: Body<'_>,
    knowledge: &Knowledge,
    storages: &Storages,
    lent: &Storages,
    follows: bool,
) -> Option<Turn>
    requires sized { IsSized knowledge.now }
    requires names { IsScoped (room knowledge.now) (body_of body) }
    ensures { IfSome result λ it. AreCounters (room knowledge.now) it.counters }
{
    let mut trial = Trial {
        knowledge,
        storages,
        lent,
        scale: if storages.may_hold_indices {
            FOR_LANES
        } else {
            1
        },
        is_steered: false,
        only_sums: true,
        read: HashSet::new(),
        carries: false,
        fills_lanes: false,
        is_narrow: false,
        is_wide: false,
        assigned: HashMap::new(),
        turn: 0,
        size: 0,
        moves: false,
        used: 0,
        reach: 0,
        is_lost: false,
        written: Vec::new(),
        follows,
        kept: None,
        has_chosen: false,
    };
    let mut first = Turn {
        size: 0,
        counters: None,
        is_last: false,
    };
    let (mut first_used, mut differs) = (0, false);
    for turn in 0..FEW_TURNS * FOR_LANES + 1 {
        let last = trial.turn(turn, body.clone());
        if turn == 0 {
            (first.size, first.counters) = (trial.size, trial.counters());
            first_used = trial.used;
        }
        let end = trial.join(last);
        match end {
            End::Again if turn >= trial.most_turns() => return None,
            End::Again => differs |= trial.used != first_used || trial.is_steered,
            End::Leaves if turn <= 1 || trial.moves || differs => {
                first.is_last = turn == 0;
                return Some(first);
            }
            _ => return None,
        }
    }
    None
}
