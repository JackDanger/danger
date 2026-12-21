// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Variables of one open type share an allocation, so a call pays once for each type.
//!
//! The first member's home holds the distance between buffers, and the second's holds the address of
//! the lowest. A use of a member computes its buffer's address from those.

ghost { from Rattle.limits.specs.TheConstants use MAX_OFFSET };
ghost { from Rattle.x64_backend.specs.Frames.Pools use AreSeated, Seating };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use crate::codegen::Codegen;
use crate::frame::{Frame, Repr, at};
use crate::generic::SIZE;
use crate::refusal::Refusal;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::RelativeOp::JumpIf;
use assembler::Source::{Imm, Mem, Reg};
use assembler::{Address, AluOp, Condition, Register};
use limits::MAX_OFFSET;
use mir::{Local, TermIndex};
use object::{Runtime, Symbol};
use std::marker::Model;

/// The variables of one type.
#[derive(Clone, Copy)]
pub struct Pool {
    pub(crate) size: u32,
    pub(crate) first: Local,
    pub(crate) second: Local,
}

/// A variable that may share: its type, and how many of that type come before it.
#[derive(Clone, Copy)]
pub struct Seat {
    pub(crate) term: TermIndex,
    pub(crate) rank: u32,
}

/// A variable that does share.
#[derive(Clone, Copy)]
pub struct Member {
    pub(crate) seat: Seat,
    pub(crate) pool: Pool,
    pub(crate) ghost fits: { (seat.rank < pool.size) × (2 < pool.size) × (pool.size ≤ MAX_OFFSET) },
}

#[derive(Drop)]
pub struct Pools {
    /// For each local. Those past the end have none.
    seats: Vec<Option<Seat>>,
    /// For each term. Those past the end are empty.
    pools: Vec<Pool>,
    ghost invariant: {
        AreSeated seats pools
    },
}

impl Model for Pools {
    ghost Value = { Seating };

    ghost Pools = {
        λ seats pools. record { seats = seats; pools = pools }
    };
}

impl Pools {
    ghost { from Rattle.layout.specs.Errors use to_maybe };
    ghost { from Rattle.x64_backend.specs.Emits use HasHomes };
    ghost {
      from Rattle.x64_backend.specs.Frames.Pools use Enters, HasPools, IsMember, Joins, pool_at
    };
    ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan, is_pooled, pool_of };

    pub fn none() -> Pools
        ensures { result ≡ record { seats = []; pools = [] } }
    {
        Pools {
            seats: Vec::new(),
            pools: Vec::new(),
        }
    }

    /// A scope's variables would change the pools, so a function with `room` for some has none.
    pub fn new(frame: &Frame<'_>, parameters: usize, room: u32) -> Result<Pools, Refusal>
        ensures {
            IfOk result λ it. (plan : Plan)
              → HasHomes plan frame.now
              → (parameters ≡ length plan.f.parameters) × (plan.room ≡ room)
              → HasPools plan it
        }
    {
        let mut pools = Pools::none();
        if room > 0 || !frame.has_open_locals() {
            return Ok(pools);
        }

        for local in 0..frame.own_count() {
            pools.add(local, Pools::shared_term(frame, parameters, local)?);
        }
        Ok(pools)
    }

    /// A parameter's home first holds its argument, and a vector has a room below its buffer.
    fn shared_term(
        frame: &Frame<'_>,
        parameters: usize,
        local: Local,
    ) -> Result<Option<TermIndex>, Refusal>
        requires { local < frame.now.own }
        ensures {
            IfOk result λ it. (plan : Plan)
              → HasHomes plan frame.now
              → (parameters ≡ length plan.f.parameters) × (plan.room ≡ 0)
              → to_maybe it ≡ pool_of plan local
        }
    {
        let Repr::Open(term) = frame.entry(local)?.repr else {
            return Ok(None);
        };
        if (local as usize) < parameters || frame.has_spare(local) {
            return Ok(None);
        }
        Ok(Some(term))
    }

    fn add(&mut self, local: Local, term: Option<TermIndex>)
        requires { (length self.old.seats ≡ local) × (local < MAX_OFFSET) }
        ensures { Joins self.old self.new local term }
    {
        let Some(term) = term else {
            return self.seats.push(None);
        };
        let rank = Pools::enter(&mut self.pools, term, local);
        self.seats.push(Some(Seat { term, rank }));
    }

    /// Gives the new member's rank.
    fn enter(pools: &mut Vec<Pool>, term: TermIndex, local: Local) -> u32
        requires { (pool_at pools.old term).size < MAX_OFFSET }
        ensures rank { result ≡ (pool_at pools.old term).size }
        ensures enters { Enters pools.old pools.new term local }
    {
        if term as usize >= pools.len() {
            pools.resize(term as usize + 1, EMPTY);
        }

        let pool = pools[term as usize];
        pools[term as usize] = pool.with(local);
        pool.size
    }

    /// Sharing pays from three buffers on.
    pub fn member(&self, local: Local) -> Option<Member>
        ensures shares {
            IfSome result λ it. (plan : Plan) → HasPools plan self.now → IsMember plan local it
        }
        ensures alone {
            result ≡ None → (plan : Plan) → HasPools plan self.now → is_pooled plan local ≡ false
        }
    {
        let seat = (*self.seats.get(local as usize)?)?;
        let pool = self.pools.as_slice()[seat.term as usize];
        if pool.size < 3 {
            return None;
        }
        Some(Member { seat, pool })
    }
}

const EMPTY: Pool = Pool {
    size: 0,
    first: 0,
    second: 0,
};

impl Pool {
    ghost { from Rattle.x64_backend.specs.Frames.Pools use Counts };

    fn with(self, local: Local) -> Pool
        requires { self.size < MAX_OFFSET }
        ensures { Counts self result local }
    {
        Pool {
            size: self.size + 1,
            first: if self.size == 0 { local } else { self.first },
            second: if self.size == 1 { local } else { self.second },
        }
    }
}

impl<'a> Codegen<'a> {
    ghost { from Rattle.assembler.specs.Assembler use Is, When };
    ghost { from Rattle.x64_backend.specs.Emits use Adds, Agrees, Emits };
    ghost { from Rattle.x64_backend.specs.Frames.Pools use IsMember };
    ghost { from Rattle.x64_refinement.specs.Instructions use Instruction };
    ghost { from Rattle.x64_refinement.specs.Internal.Codegen use AddStrides, LoadBuffer, small };
    ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan };
    ghost {
      from Rattle.x64_refinement.specs.Internal.Prologue use AllocatePool, MeasurePool, SetUpMember
    };

    /// Leaves the address of an open local's buffer in a register.
    pub fn load_buffer(&mut self, to: Register, local: Local) -> Result<(), Refusal>
        ensures emits { OnOk result (Emits self.old self.new (λ plan. LoadBuffer plan to local)) }
        ensures same { self.new ≡ record self.old { asm = self.new.asm } }
    {
        let Some(member) = self.pools.member(local) else {
            self.emit(Mov(to, Mem(self.local_home(local)?.address)));
            return Ok(());
        };
        let stride = self.local_home(member.pool.first)?.address;
        let lowest = self.local_home(member.pool.second)?.address;

        self.add_strides(to, stride, lowest, member.seat.rank);
        Ok(())
    }

    fn add_strides(&mut self, to: Register, stride: Address, lowest: Address, count: u32)
        requires { count ≤ MAX_OFFSET }
        ensures { Adds self.old self.new (AddStrides to stride lowest count) }
    {
        if count == 0 {
            return self.emit(Mov(to, Mem(lowest)));
        }

        self.emit(Mov(to, Mem(stride)));
        self.multiply(to, count);
        self.emit(Alu(AluOp::Add, to, Mem(lowest)));
    }

    fn multiply(&mut self, to: Register, count: u32)
        requires { count ≤ MAX_OFFSET }
        ensures {
            Adds self.old self.new (When (ltb 1 count) (Is (Instruction.Imul to (small count))))
        }
    {
        if count > 1 {
            self.emit(Imul(to, Imm(count as i32)));
        }
    }

    /// The first two members set up the pool.
    pub fn set_up_member(&mut self, local: Local, member: Member) -> Result<(), Refusal>
        requires { (plan : Plan) → Agrees plan self.old → IsMember plan local member }
        ensures { OnOk result (Emits self.old self.new (λ plan. SetUpMember plan local)) }
    {
        match member.seat.rank {
            0 => self.measure_pool(local, member.seat.term)?,
            1 => self.allocate_pool(local, member)?,
            _ => {}
        }
        Ok(())
    }

    /// A buffer takes as much as `allocate` would give it.
    fn measure_pool(&mut self, local: Local, term: TermIndex) -> Result<(), Refusal>
        ensures { OnOk result (Emits self.old self.new (λ plan. MeasurePool plan term local)) }
    {
        self.load_table(Rax, term)?;
        self.emit(Mov(Rax, Mem(at(Rax, SIZE))));
        self.emit(Alu(AluOp::Add, Rax, Imm(16)));
        self.emit(Alu(AluOp::And, Rax, Imm(-16)));
        self.store(self.local_home(local)?.address, Rax);
        Ok(())
    }

    fn allocate_pool(&mut self, local: Local, member: Member) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new
                (λ plan. AllocatePool plan member.pool.first member.pool.size local))
        }
    {
        let size = member.pool.size;
        self.emit(Mov(Rax, Mem(self.local_home(member.pool.first)?.address)));

        // No stack has room for more, and the product can't wrap.
        self.load_word(Rdx, (1 << 62) / size as u64);
        self.emit(Alu(AluOp::Cmp, Rax, Reg(Rdx)));
        self.asm.refer(JumpIf(Condition::Above), Symbol::Runtime(Runtime::Overflow));

        self.emit(Imul(Rax, Imm(size as i32)));
        self.emit(Mov(Rdx, Reg(Rsp)));
        self.emit(Alu(AluOp::Sub, Rdx, Reg(Rax)));
        self.lower_stack(Rdx);
        self.store(self.local_home(local)?.address, Rsp);
        Ok(())
    }
}
