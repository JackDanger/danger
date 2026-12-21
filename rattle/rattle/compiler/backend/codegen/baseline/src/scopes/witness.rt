// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `with_witness`, whose body is compiled like a generic function that shares this one's frame.
//!
//! The body has a table of its own, with the terms from outside too. Its variables' homes follow
//! the function's, in room that is kept for them.

ghost { from Rattle.assembler.specs.Assembler use Binds, ◌▹◌ };
ghost { from Rattle.assembler.specs.Labels use IsMade };
ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Meaning use operand_of, term_of, ty_of };
ghost { from Rattle.recipes.specs.Slots use is_plain };
ghost { from Rattle.x64_backend.specs.Emits use Adds, Emits, EmitsUsing };
ghost { from Rattle.x64_backend.specs.Statements.Inner use EndsScope, Enters, RunsStatement };
ghost { from Rattle.x64_backend.specs.Labels use CanJump };
ghost {
  from Rattle.x64_backend.specs.Statements.Witness use
    AddsDetour, AreSaved, AskForScope, IsInner, Resuming, SkipsDetours, WritesDetours
};
ghost { from Rattle.x64_refinement.specs.Internal.Frame use local_repr };
ghost { from Rattle.x64_refinement.specs.Internal.Prologue use AllocateIfOpen, ReserveRoom };
ghost { use Rattle.x64_refinement.specs.Internal.Witness as spec };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Results use IfOk, OnOk };
ghost { from std.List use map };

use crate::codegen::Codegen;
use crate::frame::{Frame, TABLES};
use crate::generic::OwnTable;
use crate::generic::pools::Pools;
use crate::refusal::Refusal;
use crate::scopes::Scopes;
use crate::scopes::table::{ScopeTables, require_locals};
use crate::scopes::terms::Terms;
use crate::statement::{After, Inner};
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::RelativeOp::LoadAddress;
use assembler::Source::Mem;
use assembler::{Address, Assembler, Label};
use base::ItemId;
use mir::{Body, List, Local, Operand, Term, Ty};
use object::{Runtime, Symbol};
use recipes::Slots;
use recipes::format::routine;
use std::mem::replace;

/// Where a scope has saved what it changes.
#[derive(Clone, Copy)]
pub struct Saved {
    pub rsp: Address,
    pub table: Address,
}

/// What a scope's body has set aside, and what its end needs.
#[derive(Drop)]
pub struct Outside<'a> {
    /// It has lent its assembler and its scopes' tables to the body's.
    pub(crate) pass: Codegen<'a>,
    pub(crate) scopes: Scopes,
    pub(crate) saved: Saved,
    pub(crate) depth: u32,
}

impl<'a> Codegen<'a> {
    pub fn with_witness<'b>(
        &mut self,
        scopes: &mut Scopes,
        table: Operand,
        _trait: ItemId,
        terms: List<'b, Term<'b>>,
        variables: List<'b, Ty>,
        body: Body<'b>,
    ) -> Result<Inner<'a, 'b>, Refusal>
        requires { CanJump scopes.old self.old }
        ensures {
            IfOk result (
              Enters scopes.old
                (RunsStatement
                  (Mir.with_witness
                    (operand_of table)
                    _trait
                    (map term_of terms)
                    (map ty_of variables)
                    (body_of body))
                  scopes.old self.old)
                scopes.new self.new)
        }
    {
        let depth = self.depth;
        let saved = self.save_for_scope()?;
        let inside = self.skip_detours(scopes, saved)?;
        let id = self.find_scope_table(table)?;
        self.store(TABLES, Rax);

        let pass = self.begin_scope(id, terms, variables)?;
        let outside = Outside {
            pass,
            scopes: replace(scopes, inside),
            saved,
            depth,
        };
        Ok(Inner {
            body,
            after: After::Witness(Box::new(outside)),
        })
    }

    pub fn end_witness(&mut self, scopes: &mut Scopes, outside: Outside<'a>)
        ensures ends { EndsScope outside self.old self.new }
        ensures scopes { scopes.new ≡ outside.scopes }
    {
        let Outside {
            pass,
            scopes: outer,
            saved,
            depth,
        } = outside;
        *scopes = outer;

        self.end_scope(pass);
        self.leave_scope(saved);
        self.free_temporaries(depth);
    }

    fn save_for_scope(&mut self) -> Result<Saved, Refusal>
        ensures emits {
            OnOk result
              (EmitsUsing self.old self.new (λ plan. spec.SaveForScope plan self.old.depth))
        }
        ensures saved {
            IfOk result
              λ it. (self.new.depth ≡ spec.saved_table self.old.depth) × AreSaved it self.old.depth
        }
    {
        let rsp = self.spill(Rsp)?;
        self.emit(Mov(Rax, Mem(TABLES)));
        let table = self.spill(Rax)?;
        Ok(Saved { rsp, table })
    }

    fn leave_scope(&mut self, saved: Saved)
        ensures { Adds self.old self.new (spec.LeaveFrom saved.rsp saved.table) }
    {
        self.emit(Mov(Rsp, Mem(saved.rsp)));
        self.emit(Mov(Rax, Mem(saved.table)));
        self.store(TABLES, Rax);
    }

    /// Gives the body's targets. Each leaves the scope, and goes on to the one outside.
    fn skip_detours(&mut self, scopes: &Scopes, saved: Saved) -> Result<Scopes, Refusal>
        requires { CanJump scopes.now self.old }
        ensures { IfOk result (SkipsDetours scopes.now saved self.old self.new) }
    {
        let past = self.fresh_label();
        let to_past = past.label();

        self.jump_to(to_past);
        let inside = self.detours(scopes, saved)?;
        self.bind_label(past);
        Ok(inside)
    }

    fn detours(&mut self, scopes: &Scopes, saved: Saved) -> Result<Scopes, Refusal>
        requires { CanJump scopes.now self.old }
        ensures { IfOk result (WritesDetours scopes.now saved self.old self.new 0) }
    {
        let mut inside = Scopes::new();
        let mut count = scopes.target_count();
        while count > 0 {
            count -= 1;
            let label = self.detour(scopes, saved, count)?;
            inside.push_target(label);
        }
        Ok(inside)
    }

    fn detour(&mut self, scopes: &Scopes, saved: Saved, count: u32) -> Result<Label, Refusal>
        requires { CanJump scopes.now self.old }
        ensures { IfOk result (AddsDetour scopes.now saved self.old self.new count) }
    {
        let label = self.label_here();
        self.leave_scope(saved);
        self.exit(scopes, count)?;
        Ok(label)
    }

    fn label_here(&mut self) -> Label
        ensures adds { Adds self.old self.new (Binds result) }
        ensures made { IsMade self.new.asm result }
    {
        self.asm.label_here()
    }

    /// Asks the cache for the scope's table, and leaves that in `rax`. Gives the id of its recipe.
    fn find_scope_table(&mut self, table: Operand) -> Result<ItemId, Refusal>
        ensures {
            IfOk result
              λ id. Emits self.old self.new (λ plan. AskForScope plan (operand_of table) id)
        }
    {
        let id = recipes::scope_id(self.id, self.table.scoped.count);
        self.load_scalar(Rdx, table)?;
        self.emit(Mov(Rsi, Mem(TABLES)));
        self.asm.refer(LoadAddress(Rdi), Symbol::Recipe(id));
        self.call_runtime(Runtime::Table(routine::ENTER_SCOPE));
        Ok(id)
    }

    /// A scope reads the table outside it, unless that is a plain function's.
    fn check_outer(&self) -> Result<(), Refusal>
        ensures {
            OnOk result (is_plain self.now.table.slots ≡ false → self.now.table.is_read ≡ true)
        }
    {
        if self.table.slots.is_plain() || self.table.is_read {
            return Ok(());
        }
        Err(Refusal::Unsupported)
    }

    /// Becomes the pass for the scope's body, and gives back the one outside.
    fn begin_scope<'b>(
        &mut self,
        id: ItemId,
        terms: List<'b, Term<'b>>,
        variables: List<'_, Ty>,
    ) -> Result<Codegen<'a>, Refusal>
        ensures inner {
            OnOk result
              (IsInner self.old id (map term_of terms) (map ty_of variables) self.new)
        }
        ensures outer {
            IfOk result λ it. it ≡ record self.old { asm = it.asm; table.scoped = it.table.scoped }
        }
    {
        let generics = self.generics.opened(terms.clone())?;
        let first = self.frame.own_count();
        let count = variables.len();
        let frame = self.frame.with_more(variables, &generics.get())?;
        if frame.size() > self.room || self.room == 0 {
            return Err(Refusal::Unsupported);
        }

        self.check_outer()?;
        let mut slots = Slots::new();
        slots.start_scope(&self.table.slots, id, terms)?;
        require_locals(&mut slots, &frame, self.returned)?;

        let outer = self.swap_pass(generics, frame, slots);
        self.allocate_from(first, count)?;
        Ok(outer)
    }

    fn swap_pass(&mut self, generics: Terms<'a>, frame: Frame<'a>, slots: Slots) -> Codegen<'a>
        ensures inner {
            self.new ≡ record self.old {
              frame = frame;
              pools = self.new.pools;
              generics = generics;
              resume_points = self.new.resume_points;
              table.is_read = true;
              table.slots = slots;
              table.scoped.count = self.new.table.scoped.count;
            }
        }
        ensures no_points { self.new.resume_points ≡ [] }
        ensures no_pools { self.new.pools ≡ record { seats = []; pools = [] } }
        ensures outer {
            result ≡ record self.old { asm = result.asm; table.scoped = result.table.scoped }
        }
    {
        let unused = Assembler::new();
        let mut scoped = replace(&mut self.table.scoped, ScopeTables::new());
        scoped.count = scoped.count.wrapping_add(1);

        let inner = Codegen {
            id: self.id,
            signatures: self.signatures,
            frame,
            pools: Pools::none(),
            result: self.result,
            returned: self.returned,
            proved_only: self.proved_only,
            generics,
            room: self.room,
            key: self.key,
            places: self.places,
            parameters: self.parameters,
            asm: replace(&mut self.asm, unused),
            resume_points: Vec::new(),
            depth: self.depth,
            greatest_depth: self.greatest_depth,
            table: OwnTable {
                is_read: true,
                slots,
                scoped,
            },
        };
        replace(self, inner)
    }

    fn allocate_from(&mut self, first: Local, count: usize) -> Result<(), Refusal>
        ensures {
            OnOk result (Emits self.old self.new (λ plan. spec.AllocateFrom plan first count))
        }
    {
        for index in 0..count {
            self.allocate_nth(first, index)?;
        }
        Ok(())
    }

    fn allocate_nth(&mut self, first: Local, index: usize) -> Result<(), Refusal>
        ensures {
            OnOk result (
              Emits self.old self.new (λ plan.
                AllocateIfOpen plan (local_repr plan (first + index)) (first + index)
                ▹ ReserveRoom plan (local_repr plan (first + index)) (first + index)))
        }
    {
        let local = nth_local(first, index)?;
        let home = self.local_home(local)?;
        self.allocate_if_open(home.repr, local)?;
        self.reserve_room(home.repr, local)?;
        Ok(())
    }

    fn end_scope(&mut self, outer: Codegen<'a>)
        ensures { Resuming outer self.old self.new }
    {
        let Codegen {
            asm,
            greatest_depth,
            table,
            ..
        } = replace(self, outer);
        let OwnTable {
            slots,
            mut scoped,
            ..
        } = table;
        scoped.finished.push(slots);

        self.asm = asm;
        self.greatest_depth = greatest_depth;
        self.table.scoped = scoped;
    }
}

fn nth_local(first: Local, index: usize) -> Result<Local, Refusal>
    ensures { IfOk result λ it. it ≡ first + index }
{
    if index > (u32::MAX - first) as usize {
        return Err(Refusal::LargeFrame);
    }
    Ok(first + index as u32)
}
