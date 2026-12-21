// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One pass backward, which drops dead operations, shortens jumps and finds how long each value
//! lives.

ghost { from Rattle.flat.specs.Internal.Existing use IsIndexed };
ghost {
  from Rattle.flat.specs.Internal.Sweeping use
    AreBelow, Begins, Fits, HasFirstRow, HasLives, HasRow, IsAt, IsLifeAt, IsMet, IsReady, Keeps,
    first_cursor, fixed_of, is_skipped, sizes_of, symbols_needed_by, tables, view_of
};
ghost { from Rattle.flat.specs.Swept use IsSwept, PartnersExist, may_cross, swept };
ghost { from Rattle.flat.specs.View use HasSymbols, IsCounted, names_symbol, program_of };
ghost { from Rattle.flat_ir.specs.Meaning use changed };
ghost { from Rattle.flat_ir.specs.Program use IsShaped, is_valid, nothing, op_at };
ghost { from Rattle.flat_ir.types use Kind as Kinds };
ghost { from Rattle.flat_stages.specs.Stages use Shortens };
ghost { from Rattle.flat.types use sweep-Cursor as Cursor };
ghost { from Rattle.flat_sweeping.specs.Markers use StaysMarked };
ghost { from Rattle.flat_sweeping.specs.Midway use IsMidway };
ghost { use Rattle.flat_sweeping.specs.Steps };
ghost { from Rattle.flat_sweeping.specs.Steps use Step, kept, noted, opening };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleLists.Greatest use greatest };

mod crossing;
mod lives;
mod rows;
mod sets;

use crate::builder::Builder;
use crate::table::Table;
use flat_ir::*;
use limits::MAX_FLAT_LIVE_WORDS;
use sets::Sets;

pub const NO_REGISTER: u8 = 255;

/// As a label, it means a place that no run gets to.
const NOWHERE: Label = NONE - 1;

/// A value's life, or after those a variable's.
#[derive(Clone, Copy)]
pub struct Life {
    pub end: u32,
    /// About how often it is used.
    pub weight: u32,
    /// The variable whose place a value shares, or zero.
    pub shared: u32,
    /// Where it is in the frame, if it is.
    pub slot: u32,
    /// A life whose register it would like.
    pub partner: u32,
    /// Until registers are given out, the one that it would like.
    pub register: u8,
}

pub const NO_LIFE: Life = Life {
    end: 0,
    weight: 0,
    shared: 0,
    slot: NONE,
    partner: 0,
    register: NO_REGISTER,
};

#[derive(Clone, Copy)]
pub struct Assigned {
    pub start: u32,
    pub next_set: u32,
    pub is_float: bool,
}

pub const NOT_ASSIGNED: Assigned = Assigned {
    start: NONE,
    next_set: NONE,
    is_float: false,
};

#[derive(Clone, Copy)]
struct Open {
    start: u32,
    end: u32,
}

#[derive(Clone, Copy)]
struct Cursor {
    /// Where a run goes from here if it only jumps.
    ahead: Label,
    /// Where it would go without the next jump.
    beyond: Label,
    /// The next operation that has any code, or is a label.
    next: u32,
    is_dead_end: bool,
}

#[derive(Drop)]
pub struct Sweeper {
    pub lives: Table<Life>,
    pub assigned: Table<Assigned>,
    /// The positions and weights of the calls, last first.
    pub calls: Table<(u32, u32)>,
    /// Likewise for what overwrites `rdx`.
    pub divisions: Table<u32>,
    pub stack_slots: u32,
    /// The variables that live across a call, 64 to a word.
    crossed: Table<u64>,

    live: Sets,
    /// Where a jump to each label may as well go.
    aliases: Table<Label>,
    loops: Table<Open>,
    weight: u32,
}

impl Sweeper {
    pub fn new() -> Sweeper {
        Sweeper {
            lives: Table::new(),
            assigned: Table::new(),
            calls: Table::new(),
            divisions: Table::new(),
            stack_slots: 0,
            crossed: Table::new(),
            live: Sets::new(),
            aliases: Table::new(),
            loops: Table::new(),
            weight: 1,
        }
    }

    /// Says whether the fuel was enough.
    pub fn run<level l>(&mut self, b: &mut Builder) -> bool
    where
        l >= 1,
        logic l
        requires { (IsShaped (program_of b.old) × IsCounted b.old) × IsIndexed b.old }
        ensures sweeps {
            IsTrue result
            → Shortens (program_of b.old) (swept b.new self.new) × IsSwept b.new self.new
        }
        ensures lives { IsTrue result → length b.new.ops ≤ length self.new.lives }
        ensures exist { IsTrue result → PartnersExist self.new × HasSymbols b.new }
    {
        self.restart(b);
        if b.latest_loop > 0 && b.read_count > 0 && !rows::settle(self, b) {
            return false;
        }
        rows::forget(self);
        self.sweep(b)
    }

    fn restart(&mut self, b: &Builder)
        requires { (IsShaped (program_of b.now) × IsCounted b.now) × IsIndexed b.now }
        ensures sizes { (length b.now.ops ≤ length self.new.lives) × HasFirstRow self.new }
        ensures ready {
            IsReady b.now self.new × (tables self.new ≡ opening (λ _. nothing) λ _ _. false)
        }
    {
        let (count, variables) = (b.ops.len(), b.read_count);
        self.lives.fill(count + variables, NO_LIFE);
        self.assigned.fill(variables, NOT_ASSIGNED);
        self.live.restart(variables, b.targets.len());
        self.aliases.fill(b.targets.len(), NONE);
        self.calls.clear();
        self.divisions.clear();
        self.loops.clear();
        self.crossed.clear();
        self.weight = 1;
        self.stack_slots = 0;
    }

    #[inline(always)]
    #[total]
    pub fn may_cross(&self, life: u32) -> bool
        ensures { result ≡ may_cross self.now life }
    {
        let count = self.lives.len().saturating_sub(self.assigned.len());
        life < count || crossing::has(&self.crossed, life - count)
    }

    #[inline(always)]
    fn weigh_loops(&mut self)
        ensures { self.new ≡ record self.old { weight = self.new.weight } }
    {
        self.weight = bit(self.loops.len().min(6) * 3);
    }

    /// Says whether the rows fit.
    fn sweep<level l>(&mut self, b: &mut Builder) -> bool
    where
        l >= 1,
        logic l
        requires sizes { (length b.old.ops ≤ length self.old.lives) × HasFirstRow self.old }
        requires ready { IsReady b.old self.old }
        requires starts {
            IsMidway
              (program_of b.old)
              (fixed_of b.old)
              (length b.old.ops)
              (view_of b.old self.old first_cursor)
        }
        requires marked {
            StaysMarked
              (op_at (program_of b.old))
              (length b.old.targets)
              (view_of b.old self.old first_cursor)
        }
        ensures keeps { Keeps b.old b.new self.old self.new }
        ensures sweeps {
            IsTrue result
            → Shortens (program_of b.old) (swept b.new self.new) × IsSwept b.new self.new
        }
    {
        let count = b.position();
        let mut at = Cursor {
            ahead: NONE,
            beyond: NONE,
            next: 0,
            is_dead_end: true,
        };
        for later in 1..count {
            if self.live.size() > MAX_FLAT_LIVE_WORDS {
                return false;
            }
            self.step(b, &mut at, count - later);
        }
        crossing::by_values(self, count);
        true
    }

    #[inline(always)]
    fn step(&mut self, b: &mut Builder, at: &mut Cursor, position: u32)
        requires here { IsAt b.old self.old position }
        requires met { IsMet b.old self.old (op_at (program_of b.old) position) }
        requires near { at.old.next < length b.old.ops }
        ensures keeps { Keeps b.old b.new self.old self.new }
        ensures steps {
            Step
              (fixed_of b.old)
              position
              (op_at (program_of b.old) position)
              (view_of b.old self.old at.old)
              (view_of b.new self.new at.new)
        }
        ensures near { at.new.next < length b.old.ops }
    {
        let (op, life) = (b.op(position), self.lives.item(position));
        if !is_skipped(op.kind, life.end) && self.begin(b, at, position, op, life) {
            self.keep(b, at, position, op, life);
        }
    }

    /// These say whether the operation has code that reads its operands.
    #[inline(always)]
    fn begin(&mut self, b: &mut Builder, at: &mut Cursor, position: u32, op: Op, life: Life) -> bool
        requires here { IsAt b.old self.old position }
        requires met { IsMet b.old self.old op }
        requires life { IsLifeAt self.old position life × (is_skipped op.kind life.end ≡ false) }
        requires near { at.old.next < length b.old.ops }
        ensures keeps { Keeps b.old b.new self.old self.new }
        ensures begins {
            Begins
              (fixed_of b.old)
              position op
              (view_of b.old self.old at.old)
              (view_of b.new self.new at.new)
              result
        }
        ensures near { at.new.next < length b.old.ops }
    {
        match op.kind {
            Kind::Get => self.get(b, at, position, op, life),
            Kind::Set => self.set(b, at, position, op),
            Kind::Unreachable => {
                rows::forget(self);
                end_run(at);
                false
            }
            Kind::Label => {
                self.bind(b, at, position, op);
                false
            }
            Kind::EndLoop => {
                self.enter(b, position, op);
                false
            }
            Kind::Jump | Kind::Branch => self.jump(b, at, position, op),
            _ => {
                self.note(b.position(), position, op);
                true
            }
        }
    }

    #[inline(always)]
    fn get(&mut self, b: &Builder, at: &mut Cursor, position: u32, op: Op, life: Life) -> bool
        requires here { IsAt b.now self.old position }
        requires met { IsMet b.now self.old op × (op.kind ≡ Kinds.Get) }
        requires life { IsLifeAt self.old position life × ¬ (life.end ≡ 0) }
        ensures sizes { sizes_of self.new ≡ sizes_of self.old }
        ensures begins {
            Begins
              (fixed_of b.now)
              position op
              (view_of b.now self.old at.old)
              (view_of b.now self.new at.new)
              result
        }
        ensures stays { IsTrue result → at.new ≡ at.old }
        ensures near { (at.new.next ≡ at.old.next) ⊎ (at.new.next ≡ position) }
    {
        let known = b.entry(op.c);
        rows::mark(self, known.number, true);
        let it = self.assigned.item(known.number);
        lives::assign(self, known.number, position, it.next_set, known.is_float);

        let index = b.position() + known.number;
        if it.next_set < life.end {
            lives::reach(self, index, position, self.weight);
            return true;
        }
        lives::reach(self, index, life.end, life.weight);
        let hint = self.lives.item(index).register;
        lives::prefer(self, index, hint.min(life.register));
        lives::share(self, position, index);
        halt(at, position);
        false
    }

    #[inline(always)]
    fn set(&mut self, b: &mut Builder, at: &mut Cursor, position: u32, op: Op) -> bool
        requires here { IsAt b.old self.old position }
        requires met { IsMet b.old self.old op × (op.kind ≡ Kinds.Set) }
        ensures keeps { Keeps b.old b.new self.old self.new }
        ensures begins {
            Begins
              (fixed_of b.old)
              position op
              (view_of b.old self.old at.old)
              (view_of b.new self.new at.new)
              result
        }
        ensures near { (at.new.next ≡ at.old.next) ⊎ (at.new.next ≡ position) }
    {
        let known = b.entry(op.c);
        if known.number == NONE || !rows::mark(self, known.number, false) {
            replace(
                b,
                position,
                Op {
                    kind: Kind::Nothing,
                    ..op
                },
            );
            return false;
        }
        let index = b.position() + known.number;
        let next_set = self.assigned.item(known.number).next_set;
        replace(
            b,
            position,
            Op {
                c: index,
                d: next_set,
                ..op
            },
        );
        lives::assign(self, known.number, position, position, known.is_float);

        lives::reach(self, index, 0, self.weight);
        lives::pair(self, index, op.a);
        lives::pair(self, op.a, index);
        if op.a == ANY {
            halt(at, position);
        }
        op.a != ANY
    }

    #[inline(always)]
    fn bind(&mut self, b: &Builder, at: &mut Cursor, position: u32, op: Op)
        requires here { IsAt b.now self.old position }
        requires label { HasRow (sizes_of self.old) op.c × (op.c < length self.old.aliases) }
        ensures sizes { sizes_of self.new ≡ sizes_of self.old }
        ensures binds {
            view_of b.now self.new at.new
            ≡ Steps.bound (fixed_of b.now) position op (view_of b.now self.old at.old)
        }
        ensures near { at.new.next ≡ position }
    {
        rows::save(self, op.c);
        if !at.is_dead_end && at.ahead == NONE {
            at.ahead = op.c;
        }
        self.alias(op.c, if at.is_dead_end { NOWHERE } else { at.ahead });
        lives::end_at(self, position, position);
        at.next = position;
    }

    #[inline(always)]
    fn alias(&mut self, label: Label, to: Label)
        requires { label < length self.old.aliases }
        ensures sizes { sizes_of self.new ≡ sizes_of self.old }
        ensures aliases {
            tables self.new
            ≡ record (tables self.old) { alias = changed (tables self.old).alias label to }
        }
    {
        self.aliases.put(label, to);
    }

    #[inline(always)]
    fn enter(&mut self, b: &Builder, position: u32, op: Op)
        requires { op.c < length b.now.targets }
        ensures sizes { sizes_of self.new ≡ sizes_of self.old }
        ensures enters {
            tables self.new ≡ Steps.entered (fixed_of b.now) position op (tables self.old)
        }
    {
        self.loops.push(Open {
            start: b.targets.item(op.c).first,
            end: position,
        });
        self.weigh_loops();
    }

    /// Where the jump may as well go.
    #[inline(always)]
    fn aim(&mut self, b: &Builder, position: u32, op: Op) -> Label
        requires rows { HasFirstRow self.old }
        requires met { IsMet b.now self.old op × (position < 2 ^ 31) }
        requires kind { (op.kind ≡ Kinds.Jump) ⊎ (op.kind ≡ Kinds.Branch) }
        ensures sizes { sizes_of self.new ≡ sizes_of self.old }
        ensures aims {
            (tables self.new ≡ Steps.aimed (fixed_of b.now) position op (tables self.old))
            × (result ≡ Steps.goal (fixed_of b.now) position op (tables self.old))
        }
    {
        rows::follow(self, op.c, op.kind == Kind::Branch);
        let target = self.aliases.item(op.c);
        if target != NONE {
            return target;
        }
        lives::stretch(self, b.position(), position);
        op.c
    }

    #[inline(always)]
    fn jump(&mut self, b: &mut Builder, at: &mut Cursor, position: u32, op: Op) -> bool
        requires here { IsAt b.old self.old position }
        requires met {
            IsMet b.old self.old op × ((op.kind ≡ Kinds.Jump) ⊎ (op.kind ≡ Kinds.Branch))
        }
        requires near { at.old.next < length b.old.ops }
        ensures keeps { Keeps b.old b.new self.old self.new }
        ensures begins {
            Begins
              (fixed_of b.old)
              position op
              (view_of b.old self.old at.old)
              (view_of b.new self.new at.new)
              result
        }
        ensures near { at.new.next < length b.old.ops }
    {
        let target = self.aim(b, position, op);
        if op.kind == Kind::Jump || at.is_dead_end {
            if target == NOWHERE {
                replace(b, position, marker(Kind::Unreachable, 0, 0));
                end_run(at);
            } else if target != at.ahead {
                replace(b, position, marker(Kind::Jump, target, 0));
                lives::end_at(self, position, position);
                *at = Cursor {
                    ahead: target,
                    beyond: at.ahead,
                    next: position,
                    is_dead_end: false,
                };
            } else {
                at.is_dead_end = false;
            }
            return false;
        }
        if target == NOWHERE || target == at.ahead {
            return false;
        }

        // A test that is turned around would spoil its table.
        if target == at.beyond && b.op(at.next).kind == Kind::Jump && op.d == 0 {
            replace(
                b,
                position,
                Op {
                    x: op.x ^ 1,
                    c: at.ahead,
                    ..op
                },
            );
            lives::end_at(self, at.next, 0);
        } else {
            replace(b, position, Op { c: target, ..op });
        }
        true
    }

    #[inline(always)]
    fn note(&mut self, count: u32, position: u32, op: Op)
        requires rows { HasFirstRow self.old }
        requires lives { HasLives (sizes_of self.old) count × (position < 2 ^ 31) }
        requires op { (op.a < count) × IsTrue (is_valid op) }
        ensures sizes { sizes_of self.new ≡ sizes_of self.old }
        ensures notes {
            (fixed : Steps.Fixed)
            → fixed.count ≡ count
            → tables self.new ≡ noted fixed position op (tables self.old)
        }
    {
        match op.kind {
            Kind::Outgoing if op.x == ON_STACK => self.stack_slots = self.stack_slots.max(op.d + 1),
            Kind::Outgoing => lives::prefer(self, op.a, op.x),
            Kind::Return => rows::forget(self),
            Kind::Call if op.x == FOR_GOOD => rows::forget(self),
            Kind::Call => {
                crossing::by_variables(self);
                self.calls.push((position, self.weight >> (op.d % 4)));
            }
            Kind::Divide | Kind::MultiplyHigh | Kind::DivideLong => {
                self.divisions.push(position);
            }
            Kind::Loop => {
                lives::stretch(self, count, position);
                self.loops.pop();
                self.weigh_loops();
            }
            _ => {}
        }
    }

    #[inline(always)]
    fn keep(&mut self, b: &Builder, at: &mut Cursor, position: u32, op: Op, life: Life)
        requires here { IsAt b.now self.old position }
        requires fits { Fits b.now (sizes_of self.old) }
        requires near { at.old.next < length b.now.ops }
        requires operands { AreBelow op (length b.now.ops) }
        requires partner { life.partner < length self.old.lives }
        ensures sizes { sizes_of self.new ≡ sizes_of self.old }
        ensures keeps {
            view_of b.now self.new at.new
            ≡ kept
                (fixed_of b.now) position op (view_of b.now self.old at.old) life.end life.partner
        }
        ensures near { at.new.next ≡ position }
    {
        if self.goes_straight(b, position, op, life) {
            lives::put_in_place(self, b.position(), position, life.partner, life);
        }

        lives::end_at(self, position, life.end.max(position));
        lives::read_if(self, op.a != ANY, op.a, position);
        lives::read_if(self, op.b != ANY, op.b, position);
        lives::read_if(self, has_third(op.kind), op.c, position);
        at.ahead = NONE;
        at.is_dead_end = false;
        at.next = position;
    }

    /// Whether the value may be computed in the place of the variable that it is put in.
    #[inline(always)]
    fn goes_straight(&self, b: &Builder, position: u32, op: Op, life: Life) -> bool
        requires { Fits b.now (sizes_of self.now) × (life.partner < length self.now.lives) }
        ensures {
            (at : Cursor)
            → result
              ≡ Steps.goes_straight
                  (fixed_of b.now) position op (view_of b.now self.now at) life.end life.partner
        }
    {
        let count = b.position();
        if life.partner < count {
            return false;
        }
        let number = life.partner - count;
        let it = self.assigned.item(number);
        it.start == it.next_set
            && it.next_set < count
            && !self.live.has(number)
            && sets_it(b.op(it.next_set), position, op, life)
    }
}

/// It has no code, or nothing needs what it gives.
#[inline(always)]
fn is_skipped(kind: Kind, end: u32) -> bool
    ensures { result ≡ is_skipped kind end }
{
    (kind as u8) < Kind::Store as u8 && end == 0 || (kind as u8) < Kind::Symbol as u8
}

#[inline(always)]
fn sets_it(user: Op, position: u32, op: Op, life: Life) -> bool
    ensures {
        result ≡ (
          Steps.is_set user.kind
          && eqb user.c life.partner
          && eqb user.a position
          && leb life.end user.d
          && not (Steps.is_arrival op.kind))
    }
{
    user.kind == Kind::Set
        && user.c == life.partner
        && user.a == position
        && user.d >= life.end
        && op.kind != Kind::Incoming
}

#[inline(always)]
fn replace(b: &mut Builder, position: u32, op: Op)
    requires { (position < length b.old.ops) × (names_symbol op ≡ false) }
    ensures symbols { greatest symbols_needed_by b.new.ops ≤ greatest symbols_needed_by b.old.ops }
    ensures rest { b.new ≡ record b.old { ops = b.new.ops } }
    ensures count { length b.new.ops ≡ length b.old.ops }
    ensures op { op_at (program_of b.new) ≡ changed (op_at (program_of b.old)) position op }
{
    b.ops.put(position, op);
}

/// No run slides past this position.
#[inline(always)]
fn halt(at: &mut Cursor, position: u32)
    ensures { at.new ≡ record at.old { ahead = 0xffffffff; beyond = 0xffffffff; next = position } }
{
    at.ahead = NONE;
    at.beyond = NONE;
    at.next = position;
}

#[inline(always)]
fn end_run(at: &mut Cursor)
    ensures {
        at.new ≡ record at.old { ahead = 0xffffffff; beyond = 0xffffffff; is_dead_end = true }
    }
{
    at.ahead = NONE;
    at.beyond = NONE;
    at.is_dead_end = true;
}
