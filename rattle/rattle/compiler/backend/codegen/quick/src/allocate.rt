// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Linear scan. A life has one register or none for all of its length.
//!
//! One that crosses a call gets a register that calls keep. Failing that, if it is used more often
//! than it crosses, it is loaded again after each call: from a slot that each write also fills, or
//! from where it is saved before the call. A call that no run comes back from isn't crossed.

ghost {
  from Rattle.flat.specs.Internal.Writing.Scan use
    AreHeld, AreLinked, Changes, Expires, Follows, Grows, Has, HasRoom, IsDue, IsVacant, IsWithin,
    Keeps, Leaves, MovesIn, NoneBetween, Passes, Plan, Scans, Suits, crossed, positions, registers,
    slots
};
ghost {
  from Rattle.flat.specs.Internal.Writing.Turns use AreLined, IsTurn, IsTurnOfVariables, Pops
};
ghost { from Rattle.flat.specs.Placed use IsPlaced };
ghost {
  from Rattle.flat.specs.Swept use
    IsSwept, PartnersExist, SharesExist, count as count_of, may_cross, no_life, swept
};
ghost { from Rattle.flat.specs.View use program_of };
ghost { from Rattle.flat_ir.specs.Program use IsShaped, op_at };
ghost { from Rattle.flat_ir.types use Kind as Kinds };
ghost { from Rattle.flat_machine.specs.Allocated use is_kept, may_hold };
ghost { use Rattle.flat_machine.specs.Live };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleTables.Table use IsIn };
ghost { from native.List use get_or };

mod advice;
mod objects;
mod saving;
mod slots;
mod survey;

use crate::allocate::advice::Advice;
use crate::builder::Builder;
use crate::sweep::{Life, NO_REGISTER, Sweeper};
use crate::table::Table;
use flat_ir::*;
use limits::MAX_OFFSET;
use slots::{NO_TENANT, Tenant};
use survey::Survey;

/// `rax`, `r11`, `xmm14` and `xmm15` are scratch.
const LOST_WORDS: u32 = 0b0111_1100_0110;

pub const KEPT_WORDS: u32 = 0b11_0000_0010_1000;

const FLOATS: u32 = 0x3FFF << 16;

/// The most bytes between a frame and the words that come on the stack: padding, the saved
/// registers and the return address.
const ABOVE_FRAME: u64 = 15 + 32 + 8;

#[derive(Clone, Copy)]
struct Holder {
    life: u32,
    start: u32,
    end: u32,
}

#[derive(Drop)]
pub struct Allocator {
    holders: [Holder; 32],
    busy: u32,
    pub used: u32,
    pub frame_size: u32,
    /// One for each word of the frame so far.
    tenants: Table<Tenant>,
    /// Where the search for a vacant slot goes on.
    next_tenant: u32,
    /// Where the objects' area starts.
    pub first: u32,
    /// Where each object starts.
    pub offsets: Table<u32>,
    /// The lives that are loaded after calls, each with its start.
    pub reloaded: Table<(u32, u32)>,
    /// Where each of them is loaded from.
    pub sources: Table<u32>,
    survey: Survey,
    /// The variables that have yet to start, as that position and their number. The first is last.
    waiting: Table<u64>,
    /// The sweeper's calls, but for the direct ones after which no run goes on.
    pub calls: Table<(u32, u32)>,
    calls_left: u32,
    divisions_left: u32,
    /// An object asked for more alignment than the frame has.
    pub needs_padding: bool,
    advice: Advice,
}

impl Allocator {
    pub fn new() -> Allocator {
        Allocator {
            holders: [Holder {
                life: 0,
                start: 0,
                end: 0,
            }; 32],
            busy: 0,
            used: 0,
            frame_size: 0,
            tenants: Table::new(),
            next_tenant: 0,
            first: 0,
            offsets: Table::new(),
            reloaded: Table::new(),
            sources: Table::new(),
            survey: Survey::new(),
            waiting: Table::new(),
            calls: Table::new(),
            calls_left: 0,
            divisions_left: 0,
            needs_padding: false,
            advice: Advice::new(),
        }
    }

    /// Says whether an offset reaches all of the frame, and the words above it.
    pub fn run(&mut self, b: &Builder, s: &mut Sweeper) -> bool
        requires { IsShaped (swept b.now s.old) × IsSwept b.now s.old × PartnersExist s.old }
        ensures same { swept b.now s.new ≡ swept b.now s.old }
        ensures placed { IsTrue result → IsPlaced b.now s.new self.new }
    {
        self.advice.give(b, s);
        let count = b.position();
        self.survey.run(b, s);
        let mut soonest = self.start(b, s);
        for position in 1..count {
            soonest = self.place_variables(s, count, position, soonest);
            if self.frame_size > MAX_OFFSET {
                return false;
            }
            self.place_value(s, position, b.op(position));
        }
        if self.frame_size > MAX_OFFSET {
            return false;
        }
        if !objects::place(self, b, !s.calls.is_empty()) {
            return false;
        }
        if !is_reached(self.frame_size, b.stack_parameters) {
            return false;
        }
        saving::choose(self, s);
        true
    }

    /// Returns the first variable to start.
    #[total]
    fn start(&mut self, b: &Builder, s: &Sweeper) -> u64
        requires { IsShaped (swept b.now s.now) × IsSwept b.now s.now }
        ensures within { IsWithin self.new s.now }
        ensures turn { IsTurn b.now s.now 1 1 result s.now self.new }
    {
        self.busy = 0;
        self.used = 0;
        self.frame_size = s.stack_slots * 8;
        self.tenants.fill(s.stack_slots, NO_TENANT);
        self.next_tenant = 0;
        self.list_calls(b, s);
        self.calls_left = self.calls.len();
        self.divisions_left = s.divisions.len();
        self.reloaded.clear();
        self.offsets.fill(b.objects.len(), NONE);
        self.line_up(s);
        self.next_waiting()
    }

    #[total]
    fn list_calls(&mut self, b: &Builder, s: &Sweeper)
        ensures { self.new ≡ record self.old { calls = crossed b.now s.now.calls } }
    {
        self.calls.clear();
        for index in 0..s.calls.len() {
            let call = s.calls.item(index);
            if !may_jump(b, call.0) {
                self.calls.push(call);
            }
        }
    }

    #[total]
    fn line_up(&mut self, s: &Sweeper)
        ensures rest { self.new ≡ record self.old { waiting = self.new.waiting } }
        ensures lines_up {
            (b : _)
            → IsSwept b s.now
            → AreLined b s.now [] 1 self.new.waiting
              × (length self.new.waiting ≡ length s.now.assigned + 1)
        }
    {
        self.waiting.clear();
        self.waiting.push(u64::MAX);
        for number in 0..s.assigned.len() {
            self.waiting.push((s.assigned.item(number).start as u64) << 32 | number as u64);
        }
        if s.assigned.len() > 1 {
            self.waiting.sort_descending();
        }
    }

    #[inline(always)]
    #[total]
    fn next_waiting(&mut self) -> u64
        requires { 0 < length self.old.waiting }
        ensures rest { self.new ≡ record self.old { waiting = self.new.waiting } }
        ensures pops { Pops self.old.waiting self.new.waiting result }
    {
        self.waiting.pop().unwrap()
    }

    /// Places the variables that start here, and returns the next one to start. It stops early if
    /// the frame is too large.
    #[inline(always)]
    #[total]
    fn place_variables(
        &mut self,
        s: &mut Sweeper,
        count: u32,
        position: u32,
        mut soonest: u64,
    ) -> u64
        requires inside { (position < count) × IsWithin self.old s.old × AreLinked s.old }
        requires turn { IsTurnOfVariables count position soonest s.old self.old }
        ensures within { IsWithin self.new s.new }
        ensures keeps { Keeps s.old s.new }
        ensures places {
            (b : _) (origin : _)
            → IsShaped (swept b origin) × IsSwept b origin
            → Keeps origin s.old × (count ≡ count_of b origin)
            → IsTurn b origin position position soonest s.old self.old
            → self.new.frame_size < 2 ^ 31
            → IsTurn b origin position (position + 1) result s.new self.new
        }
    {
        while soonest >> 32 == position as u64 {
            if self.frame_size > MAX_OFFSET {
                return soonest;
            }
            let is_float = s.assigned.item(low(soonest)).is_float;
            self.place(
                s,
                count + low(soonest),
                position,
                is_float,
                NO_REGISTER,
                ANY,
            );
            soonest = self.next_waiting();
        }
        soonest
    }

    #[inline(always)]
    #[total]
    fn place_value(&mut self, s: &mut Sweeper, position: u32, op: Op)
        requires inside {
            (position < length s.old.lives) × IsWithin self.old s.old × AreLinked s.old
        }
        requires names {
            position < (get_or s.old.lives position no_life).end
            → (op.a < length s.old.lives) × (op.kind ≡ Kinds.Frame → op.c < length self.old.offsets)
        }
        requires room { HasRoom self.old 32 }
        ensures within { IsWithin self.new s.new }
        ensures keeps { Keeps s.old s.new }
        ensures places {
            (b : _) (origin : _) (soonest : ℕ)
            → IsShaped (swept b origin) × IsSwept b origin
            → Keeps origin s.old
              × (op ≡ op_at (program_of b) position)
              × (position < count_of b origin)
            → IsTurn b origin position (position + 1) soonest s.old self.old
            → IsTurn b origin (position + 1) (position + 1) soonest s.new self.new
        }
    {
        let life = s.lives.item(position);
        if life.end <= position || life.shared != 0 {
            return;
        }
        match op.kind {
            Kind::Constant => {}
            Kind::Frame => self.offsets.put(op.c, 0),
            kind => {
                let wanted = if kind == Kind::Incoming {
                    op.x
                } else {
                    NO_REGISTER
                };
                // The instruction adds to its target.
                let operand = if kind == Kind::FloatMulAdd {
                    op.c.min(position)
                } else {
                    op.a
                };
                self.place(s, position, position, op.class == FLOAT, wanted, operand);
            }
        }
    }

    #[inline(always)]
    #[total]
    fn place(
        &mut self,
        s: &mut Sweeper,
        index: u32,
        position: u32,
        is_float: bool,
        wanted: u8,
        operand: Value,
    )
        requires {
            IsWithin self.old s.old
            × AreLinked s.old
            × (index < length s.old.lives)
            × (operand < length s.old.lives)
            × HasRoom self.old 32
        }
        ensures within { IsWithin self.new s.new }
        ensures keeps { Keeps s.old s.new }
        ensures leaves { Leaves self.old self.new 32 }
        ensures places {
            (plan : Plan) (placed : List ℕ) (now : ℕ)
            → Follows plan s.old × IsDue plan index position is_float
            → now ≤ position
            → Scans plan placed now s.old self.old
            → Scans plan (index ∷ placed) position s.new self.new
        }
    {
        let life = s.lives.item(index);
        let (call, division) = self.advance(s, position);
        let crosses = crosses(s, index, call, life.end);
        let kept = kept_registers(is_float);
        let offered = self.offered_registers(index, is_float);
        let lost = self.lost_registers(life, is_float, crosses, division < life.end, offered);
        let register = self.pick(s, life, position, lost, offered, wanted, operand);
        if register == NO_REGISTER {
            return self.spill(s, index, is_float, life.end, self.last_call());
        }
        let is_lost = crosses && !is_among(kept, register);
        self.reload_if(s, index, position, is_float, life.end, is_lost);
        self.hold(s, index, register, position, life.end);
    }

    /// Returns the positions of the next call and the next division.
    #[inline(always)]
    #[total]
    fn advance(&mut self, s: &Sweeper, position: u32) -> (u32, u32)
        requires { IsWithin self.old s.now }
        ensures within { IsWithin self.new s.now }
        ensures leaves { Leaves self.old self.new 0 }
        ensures advances {
            (plan : Plan) (placed : List ℕ) (now : ℕ)
            → Follows plan s.now × (now ≤ position)
            → Scans plan placed now s.now self.old
            → Scans plan placed position s.now self.new
              × NoneBetween plan.calls position result.0
              × NoneBetween plan.divisions position result.1
        }
    {
        self.expire(position);
        let call = self.next_call(position);
        (call, self.next_division(s, position))
    }

    /// Frees the registers of the lives that have ended.
    #[inline(always)]
    #[total]
    fn expire(&mut self, position: u32)
        ensures { Expires self.old self.new position }
    {
        let mut left = self.busy;
        while left != 0 {
            let register = left.trailing_zeros();
            left &= left - 1;
            self.busy ^= if self.holders[register as usize].end <= position {
                bit(register)
            } else {
                0
            };
        }
    }

    /// The position of the first call after this one, or `NONE`.
    #[inline(always)]
    #[total]
    fn next_call(&mut self, position: u32) -> u32
        requires { self.old.calls_left ≤ length self.old.calls }
        ensures fewer { self.new.calls_left ≤ self.old.calls_left }
        ensures rest { self.new ≡ record self.old { calls_left = self.new.calls_left } }
        ensures passes {
            Passes
              (positions self.old.calls)
              self.old.calls_left self.new.calls_left position result
        }
    {
        while self.calls_left > 0 {
            let call = self.calls.item(self.calls_left - 1).0;
            if call > position {
                return call;
            }
            self.calls_left -= 1;
        }
        NONE
    }

    #[inline(always)]
    #[total]
    fn next_division(&mut self, s: &Sweeper, position: u32) -> u32
        requires { self.old.divisions_left ≤ length s.now.divisions }
        ensures fewer { self.new.divisions_left ≤ self.old.divisions_left }
        ensures rest { self.new ≡ record self.old { divisions_left = self.new.divisions_left } }
        ensures passes {
            Passes s.now.divisions self.old.divisions_left self.new.divisions_left position result
        }
    {
        while self.divisions_left > 0 {
            let division = s.divisions.item(self.divisions_left - 1);
            if division > position {
                return division;
            }
            self.divisions_left -= 1;
        }
        NONE
    }

    /// The registers that calls keep and the life may have.
    #[inline(always)]
    #[total]
    fn offered_registers(&self, index: u32, is_float: bool) -> u32
        ensures { (it : ℕ) → Has result it → IsTrue (may_hold is_float it) × IsTrue (is_kept it) }
    {
        kept_registers(is_float) & self.advice.allowed(index, self.busy)
    }

    /// The registers that calls overwrite and the life may have.
    #[inline(always)]
    #[total]
    fn lost_registers(
        &self,
        life: Life,
        is_float: bool,
        crosses: bool,
        divides: bool,
        kept: u32,
    ) -> u32
        requires { self.now.calls_left ≤ length self.now.calls }
        ensures {
            (it : ℕ) → Has result it → IsTrue (may_hold is_float it) × (it ≡ 2 → divides ≡ false)
        }
    {
        let free = kept & !self.busy;
        if crosses
            && (free & self.used != 0 || !self.are_rare(life.end))
            && (free != 0 || !self.is_worth_reloading(life.end, life.weight))
        {
            return 0;
        }
        overwritten_registers(is_float, divides)
    }

    /// Whether the calls before this position are few, and none is made in most runs.
    #[total]
    fn are_rare(&self, end: u32) -> bool
        requires { self.now.calls_left ≤ length self.now.calls }
    {
        for earlier in 0..self.calls_left {
            let (position, often) = self.calls.item(self.calls_left - 1 - earlier);
            if position >= end {
                break;
            } else if self.survey.weight(position, often) > 0 || earlier == 4 {
                return false;
            }
        }
        true
    }

    /// Either answer is right, so the cost may wrap.
    #[total]
    fn is_worth_reloading(&self, end: u32, weight: u32) -> bool
        requires { self.now.calls_left ≤ length self.now.calls }
    {
        let mut cost: u32 = 2;
        for earlier in 0..self.calls_left {
            let (position, often) = self.calls.item(self.calls_left - 1 - earlier);
            if position >= end {
                break;
            }
            let often = self.survey.weight(position, often);
            cost = cost.wrapping_add(often.wrapping_add(1));
            if cost >= weight || earlier == 8 {
                return false;
            }
        }
        true
    }

    #[inline(always)]
    #[total]
    fn pick(
        &mut self,
        s: &mut Sweeper,
        life: Life,
        position: u32,
        lost: u32,
        kept: u32,
        wanted: u8,
        operand: Value,
    ) -> u8
        requires {
            AreHeld self.old s.old self.old.busy
            × SharesExist s.old
            × (life.partner < length s.old.lives)
            × (operand < length s.old.lives)
            × HasRoom self.old 16
        }
        ensures keeps { Keeps s.old s.new }
        ensures grows { Grows self.old self.new 16 }
        ensures allowed { (result ≡ 255) ⊎ Has lost result ⊎ Has kept result }
        ensures vacates {
            (plan : Plan) (placed : List ℕ) (now : ℕ)
            → Scans plan placed now s.old self.old
            → Scans plan placed now s.new self.new
              × ((result ≡ 255) ⊎ IsVacant plan placed now (registers s.new) result)
        }
    {
        let free = (lost | kept) & !self.busy;
        if free == 0 {
            return self.evict(s, lost | kept, life.weight, life.end.wrapping_sub(position));
        }
        let (partner, source) = (register_of(s, life.partner), source_of(s, wanted, operand));
        choose(free, lost, wanted, life.register, partner, source)
    }

    /// Takes the register of the life that uses it least for its length, unless that one is new.
    #[total]
    fn evict(&mut self, s: &mut Sweeper, allowed: u32, weight: u32, length: u32) -> u8
        requires { AreHeld self.old s.old allowed × HasRoom self.old 16 }
        ensures keeps { Keeps s.old s.new }
        ensures grows { Grows self.old self.new 16 }
        ensures allowed { (result ≡ 255) ⊎ Has allowed result }
        ensures vacates {
            (plan : Plan) (placed : List ℕ) (now : ℕ)
            → ((it : ℕ) → Has allowed it → Has self.old.busy it)
            → Scans plan placed now s.old self.old
            → Scans plan placed now s.new self.new
              × ((result ≡ 255) ⊎ IsVacant plan placed now (registers s.new) result)
        }
    {
        let chosen = self.least_used(s, allowed, density(weight, length));
        if chosen == NO_REGISTER {
            return NO_REGISTER;
        }
        let loser = self.holders[chosen as usize];
        self.spill(s, loser.life, chosen >= XMM0, loser.end, 0);
        chosen
    }

    #[inline(always)]
    #[total]
    fn least_used(&self, s: &Sweeper, allowed: u32, mut least: u64) -> u8
        requires { AreHeld self.now s.now allowed }
        ensures { (result ≡ 255) ⊎ Has allowed result }
    {
        let (mut left, mut chosen) = (allowed, NO_REGISTER);
        while left != 0 {
            let register = left.trailing_zeros();
            left &= left - 1;
            let holder = self.holders[register as usize];
            let own = density(
                s.lives.item(holder.life).weight,
                holder.end.wrapping_sub(holder.start),
            );
            if own < least {
                least = own;
                chosen = byte(register);
            }
        }
        chosen
    }

    /// Keeps the life in the frame alone.
    #[inline(always)]
    #[total]
    fn spill(&mut self, s: &mut Sweeper, index: u32, is_float: bool, end: u32, call: u32)
        requires { (index < length s.old.lives) × HasRoom self.old 16 }
        ensures keeps { Keeps s.old s.new }
        ensures grows { Grows self.old self.new 16 }
        ensures register { Changes (registers s.old) (registers s.new) index 255 }
        ensures spills {
            (plan : Plan) (placed : List ℕ) (now : ℕ)
            → MovesIn plan index is_float end call
            → Scans plan placed now s.old self.old
            → Scans plan placed now s.new self.new × ¬ (slots s.new index ≡ 0xffffffff)
        }
    {
        self.give_slot(s, index, is_float, end, call);
        s.lives.item_mut(index).register = NO_REGISTER;
    }

    /// Has the life loaded again after each call, if calls overwrite its register.
    #[inline(always)]
    #[total]
    fn reload_if(
        &mut self,
        s: &mut Sweeper,
        index: u32,
        position: u32,
        is_float: bool,
        end: u32,
        is_lost: bool,
    )
        requires { (index < length s.old.lives) × IsWithin self.old s.old × HasRoom self.old 16 }
        ensures within { IsWithin self.new s.new }
        ensures keeps { Keeps s.old s.new }
        ensures leaves { Leaves self.old self.new 16 }
        ensures registers { registers s.new ≡ registers s.old }
        ensures lists { IsTrue is_lost → IsIn {A = ℕ × ℕ} (index, position) self.new.reloaded }
        ensures reloads {
            (plan : Plan) (placed : List ℕ)
            → IsTrue (plan.needs_home index)
              × (plan.start index ≡ position)
              × (plan.is_float index ≡ is_float)
              × (plan.end index ≡ end)
            → Scans plan placed position s.old self.old
            → Scans plan placed position s.new self.new
        }
    {
        if is_lost {
            self.give_slot(s, index, is_float, end, self.last_call());
            self.reloaded.push((index, position));
        }
    }

    #[inline(always)]
    #[total]
    fn hold(&mut self, s: &mut Sweeper, index: u32, register: u8, position: u32, end: u32)
        requires { (index < length s.old.lives) × (register < 32) × IsWithin self.old s.old }
        ensures within { IsWithin self.new s.new }
        ensures keeps { Keeps s.old s.new }
        ensures leaves { Leaves self.old self.new 0 }
        ensures holds {
            (plan : Plan) (placed : List ℕ)
            → IsTrue (plan.needs_home index)
              × (plan.start index ≡ position)
              × (plan.end index ≡ end)
            → IsVacant plan placed position (registers s.old) register
            → Suits plan self.old.reloaded index register
            → Scans plan placed position s.old self.old
            → Scans plan (index ∷ placed) position s.new self.new
        }
    {
        s.lives.item_mut(index).register = register;
        self.holders[register as usize] = Holder {
            life: index,
            start: position,
            end,
        };
        self.busy |= bit(register as u32);
        self.used |= bit(register as u32);
    }
}

/// Whether a call is direct, and no run goes on after it.
#[total]
pub(crate) fn may_jump(b: &Builder, position: u32) -> bool
    ensures { result ≡ Live.may_jump (program_of b.now) position }
{
    is_last(b, position) && b.ops.item(position).x == 0
}

/// Whether no run goes on from the next operation.
#[total]
pub(crate) fn is_last(b: &Builder, position: u32) -> bool
    ensures { result ≡ Live.is_last (program_of b.now) position }
{
    position < b.ops.len().saturating_sub(1)
        && matches!(b.ops.item(position + 1).kind, Kind::Unreachable)
}

fn is_reached(frame_size: u32, stack_parameters: u32) -> bool
    ensures { IsTrue result → frame_size + 55 + 8 * stack_parameters < 2 ^ 31 }
{
    frame_size as u64 + ABOVE_FRAME + 8 * stack_parameters as u64 <= MAX_OFFSET as u64
}

#[inline(always)]
#[total]
fn crosses(s: &Sweeper, life: u32, call: u32, end: u32) -> bool
    ensures { result ≡ false → (end ≤ call) ⊎ (may_cross s.now life ≡ false) }
{
    call < end && s.may_cross(life)
}

#[inline(always)]
#[total]
fn kept_registers(is_float: bool) -> u32
    ensures { (it : ℕ) → Has result it → IsTrue (may_hold is_float it) × IsTrue (is_kept it) }
{
    if is_float { 0 } else { KEPT_WORDS }
}

#[inline(always)]
#[total]
fn overwritten_registers(is_float: bool, divides: bool) -> u32
    ensures {
        (it : ℕ) → Has result it → IsTrue (may_hold is_float it) × (it ≡ 2 → divides ≡ false)
    }
{
    let lost = if is_float { FLOATS } else { LOST_WORDS };
    if divides {
        lost & !bit(RDX as u32)
    } else {
        lost
    }
}

#[inline(always)]
#[total]
fn register_of(s: &Sweeper, index: u32) -> u8
    requires { (index < length s.now.lives) × SharesExist s.now }
{
    let life = s.lives.item(index);
    if life.shared == 0 {
        life.register
    } else {
        s.lives.item(life.shared).register
    }
}

/// What comes in `rax` moves out of the way of other results and of arguments.
#[inline(always)]
#[total]
fn source_of(s: &Sweeper, wanted: u8, operand: Value) -> u8
    requires { (operand < length s.now.lives) × SharesExist s.now }
{
    if wanted == RAX {
        R10
    } else {
        register_of(s, operand)
    }
}

/// The first hint that is free, or else a register that calls overwrite, since it needn't be saved.
#[inline(always)]
#[total]
fn choose(free: u32, lost: u32, wanted: u8, own: u8, partner: u8, source: u8) -> u8
    ensures { ¬ (free ≡ 0) → Has free result }
{
    if is_among(free, wanted) {
        wanted
    } else if is_among(free, own) {
        own
    } else if is_among(free, partner) {
        partner
    } else if is_among(free, source) {
        source
    } else {
        byte((if free & lost != 0 { free & lost } else { free }).trailing_zeros())
    }
}

#[inline(always)]
#[total]
fn is_among(registers: u32, register: u8) -> bool
    ensures { IsTrue result → Has registers register }
{
    register < 32 && has(registers, register as u32)
}

/// It only ranks lives, so any numbers are right.
#[total]
fn density(weight: u32, length: u32) -> u64 {
    ((weight as u64) << 16) / (length as u64 + 8)
}
