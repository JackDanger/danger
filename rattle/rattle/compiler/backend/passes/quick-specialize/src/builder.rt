// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes a function's instructions, and simplifies each as it comes.

pub(crate) mod control;
mod fold;
pub(crate) mod memory;
pub(crate) mod simplify;

ghost {
  from Rattle.specializer.specs.Internal.Building use
    AddsNoLeaf, AddsOwn, AddsRow, CanAppend, DoesIf, ExistsIn, Forgets, ForgetsEntry, HasBits,
    IsDated, IsFresh, IsLastingRow, IsNewStore, IsPlainRow, IsStocked, IsWhole, KeepsKnowledge,
    Knows, StaysWhole, Touches, listed_in, may_be_brought, nothing_stored
};
ghost { from Rattle.specializer.specs.Internal.Scoping use AppendsOwn, AppendsRow };
ghost { from Rattle.specializer.specs.Internal.Simplifying use Tries };
ghost { from Rattle.specializer.specs.Internal.Tables use instruction_of, op_of };
ghost { from Rattle.specializer.specs.Internal.Terms.Table use HasNoCallee, IsTable, graph_of };
ghost { from Rattle.specializer.types use code-Op as Kind };
ghost { from Rattle.specializer_rules.specs.Building use can_be_read };
ghost { from Rattle.specializer_rules.specs.Moves use Assigned, Computed, Gets, Sets };
ghost { from RattleLanguage.Target use x86_64 };
ghost { from RattleLanguage.Types use Declarations };
ghost { from RattleLemmas.Options use MatchOption };
ghost { from RattleTables.Table use IsIn };
ghost { from native.List use get_elem? as slice_get };

use crate::code::{
    CONSTANT, Constant, Instruction, Op, Store, UNIT_VALUE, Value, instruction, marker,
};
use crate::table::{NONE, Table};
use crate::terms::{TermId, Terms, UNIT};
use limits::CompilationConfig;

#[derive(Clone, Copy)]
pub struct Variable {
    pub ty: TermId,
    /// What it is known to hold here, and since which position.
    value: Value,
    since: u32,
}

#[derive(Drop)]
pub struct Builder<'a> {
    pub store: Store<'a>,
    pub terms: Terms<'a>,
    pub out: Table<Instruction>,
    pub variables: Table<Variable>,
    /// The variables whose values have become known, in order.
    trail: Table<u32>,
    /// Nothing that was known before this position counts.
    pub floor: u32,
    pub is_reachable: bool,
    /// Where the lists of `out` start in the store.
    pub first_list: u32,
    stored: Stored,
}

/// The last write to memory, if it filled a whole storage. Lowering keeps a generic `Option` there,
/// to drop it.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Stored {
    storage: Value,
    value: Value,
    /// `NONE` until a switch has shown it.
    variant: u32,
}

const UNKNOWN: Stored = Stored {
    storage: NONE,
    value: NONE,
    variant: NONE,
};

/// A switch that is being written.
#[derive(Clone, Copy)]
pub struct Arms {
    position: u32,
    count: u32,
    mark: u32,
    before: Stored,
    /// `None` while no arm reaches the end.
    after: Option<Stored>,
}

impl<'a> Builder<'a> {
    #[never_panics]
    pub fn new(limits: CompilationConfig) -> Self
        ensures table {
            (declarations : Declarations)
            → declarations.target ≡ x86_64
            → declarations.limits ≡ limits
            → IsTable declarations result.terms
        }
        ensures fresh { HasNoCallee result.terms }
        ensures store { IsNewStore result.store }
    {
        Builder {
            store: Store::new(),
            terms: Terms::new(limits),
            out: Table::new(),
            variables: Table::new(),
            trail: Table::new(),
            floor: 0,
            is_reachable: true,
            first_list: 0,
            stored: UNKNOWN,
        }
    }

    #[never_panics]
    pub fn start(&mut self)
        ensures fresh { IsFresh self.old self.new }
        ensures whole {
            (declarations : Declarations)
            → IsTable declarations self.old.terms
            → IsStocked declarations (graph_of self.old.terms) self.old.store
            → IsWhole self.new
        }
    {
        self.out.truncate(0);
        self.variables.truncate(0);
        self.trail.truncate(0);
        self.floor = 0;
        self.stored = UNKNOWN;
        self.is_reachable = true;
        self.first_list = self.store.lists.len();
    }

    #[inline]
    #[never_panics]
    pub fn variable(&mut self, ty: TermId) -> u32
        ensures number { result ≡ length self.old.variables }
        ensures fits { result + 1 < 2 ^ 32 }
        ensures added {
            self.new ≡ record self.old {
              variables =
                  self.old.variables ++ [ record { ty = ty; value = 4294967295; since = 0 } ];
            }
        }
    {
        self.variables.push(Variable {
            ty,
            value: NONE,
            since: 0,
        })
    }

    #[inline(always)]
    #[never_panics]
    pub fn get<level l>(&mut self, index: u32) -> Value
    where
        l >= 1,
        logic l
        requires { IsWhole self.old × (index < length self.old.variables) }
        ensures whole { StaysWhole self.old self.new [ result ] }
        ensures does {
            DoesIf
              (index < length self.old.variables)
              self.old self.new
              (2 ^ 32)
              λ scene old new. Gets scene old new index result
        }
        ensures adds { AddsOwn self.old self.new [] [ result ] }
        ensures appends { AppendsOwn self.old self.new [] [ result ] }
        ensures no_leaf { AddsNoLeaf self.old self.new }
        ensures touches { Touches self.old self.new λ _. 0 < self.old.floor }
        ensures dated { IsDated self.old → IsDated self.new }
        ensures is_reachable { self.new.is_reachable ≡ self.old.is_reachable }
    {
        let variable = self.variables.item(index);
        if variable.value != NONE && variable.since >= self.floor {
            return variable.value;
        }
        if variable.ty == UNIT {
            return UNIT_VALUE;
        }
        let value = self
            .out
            .push(instruction(Op::Get, variable.ty, 0, 0, index));
        self.know(index, value);
        value
    }

    #[inline(always)]
    #[never_panics]
    pub fn set<level l>(&mut self, index: u32, value: Value)
    where
        l >= 1,
        logic l
        requires {
            IsWhole self.old × (index < length self.old.variables) × ExistsIn self.old value
        }
        ensures whole { StaysWhole self.old self.new [] }
        ensures does {
            DoesIf
              (index < length self.old.variables)
              self.old self.new
              (2 ^ 32)
              λ scene old new. Sets scene old new index value
        }
        ensures dated { IsDated self.old → IsDated self.new }
        ensures adds { AddsOwn self.old self.new [ value ] [] }
        ensures appends { AppendsOwn self.old self.new [ value ] [] }
        ensures no_leaf { AddsNoLeaf self.old self.new }
        ensures touches { Touches self.old self.new λ other. other ≡ index }
        ensures is_reachable { self.new.is_reachable ≡ self.old.is_reachable }
    {
        let variable = self.variables.item(index);
        if variable.ty != UNIT {
            self.out.push(instruction(Op::Set, 0, value, 0, index));
            self.know(index, value);
        }
    }

    #[inline]
    #[never_panics]
    fn know(&mut self, index: u32, value: Value)
        requires { index < length self.old.variables }
        ensures { Knows self.old self.new index value }
    {
        let since = self.out.len();
        let variable = self.variables.item_mut(index);
        variable.value = value;
        variable.since = since;
        self.trail.push(index);
    }

    #[inline]
    #[never_panics]
    pub fn forget(&mut self, index: u32)
        requires { index < length self.old.variables }
        ensures { ForgetsEntry self.old self.new index }
    {
        self.variables.item_mut(index).value = NONE;
    }

    #[never_panics]
    fn forget_since(&mut self, mark: u32)
        requires { (number : ℕ) → IsIn number self.old.trail → number < length self.old.variables }
        ensures forgets { Forgets self.old self.new mark }
        ensures rest {
            self.new ≡ record self.old { variables = self.new.variables; trail = self.new.trail }
        }
    {
        for position in mark..self.trail.len() {
            let index = self.trail.item(position);
            self.forget(index);
        }
        self.trail.truncate(mark);
    }

    #[inline]
    #[never_panics]
    pub fn stop(&mut self, last: Instruction)
        ensures {
            self.new ≡ record self.old { out = self.old.out ++ [ last ]; is_reachable = false }
        }
    {
        self.out.push(last);
        self.is_reachable = false;
    }

    /// For a call, or anything else that may write to memory.
    #[inline]
    #[never_panics]
    pub fn perform(&mut self, new: Instruction) -> Value
        ensures position { result ≡ length self.old.out }
        ensures is {
            self.new ≡ record self.old { out = self.old.out ++ [ new ]; stored = nothing_stored }
        }
    {
        self.stored = UNKNOWN;
        self.out.push(new)
    }

    /// A constant's bits.
    #[inline]
    #[never_panics]
    pub fn bits(&self, value: Value) -> Option<u64>
        requires { ExistsIn self.now value }
        ensures { MatchOption result (value < length self.now.out) (HasBits self.now.store value) }
    {
        Some(self.constant_at(value)?.bits)
    }

    /// `None` for a row, also past the limit on rows, where the function is declined.
    #[inline]
    #[never_panics]
    pub(crate) fn constant_at(&self, value: Value) -> Option<Constant>
        requires { ExistsIn self.now value }
        ensures {
            MatchOption result (value < length self.now.out) λ it.
              (2 ^ 31 ≤ value) × (slice_get self.now.store.constants (value - 2 ^ 31) ≡ Some it)
        }
    {
        if value < CONSTANT || value < self.out.len() {
            return None;
        }
        Some(self.store.constants.item(value ^ CONSTANT))
    }

    /// The instruction that gives a value.
    #[inline]
    #[never_panics]
    pub fn source(&self, value: Value) -> Instruction
        requires { value < 2 ^ 31 → value < length self.now.out }
        ensures row { value < 2 ^ 31 → slice_get self.now.out value ≡ Some result }
        ensures constant { 2 ^ 31 ≤ value → result.op ≡ Kind.Nothing }
    {
        if value >= CONSTANT {
            marker(Op::Nothing, 0)
        } else {
            self.out.item(value)
        }
    }

    #[inline(always)]
    #[never_panics]
    fn at_hand<level l>(&mut self, new: Instruction) -> Option<Value>
    where
        l >= 1,
        logic l
        requires { IsWhole self.old × CanAppend self.old new }
        ensures tries { Tries self.old self.new new result }
        ensures whole { StaysWhole self.old self.new (listed_in result) }
    {
        match new.op {
            Op::Extract | Op::VariantOf => simplify::look_into(self, new),
            Op::Binary(_) if new.b >= CONSTANT => simplify::fold(self, new),
            Op::Unary(_) | Op::Cast | Op::TruncatingCast if new.a >= CONSTANT => simplify::fold(
                self, new,
            ),
            Op::WithAddr => simplify::further(self, new),
            _ => None,
        }
    }

    /// Writes the instruction, unless its value is at hand.
    #[inline(always)]
    #[never_panics]
    pub fn emit<level l>(&mut self, new: Instruction) -> Value
    where
        l >= 1,
        logic l
        requires { IsWhole self.old × CanAppend self.old new × (can_be_read (op_of new.op) ≡ true) }
        ensures whole { StaysWhole self.old self.new [ result ] }
        ensures does {
            DoesIf (IsPlainRow self.old new) self.old self.new (2 ^ 32) λ scene old now.
              Computed scene old now (instruction_of new) result
              × Assigned scene old now (instruction_of new) result
        }
        ensures adds { IsLastingRow new → AddsRow self.old self.new new result }
        ensures appends { AppendsRow self.old self.new new result }
        ensures no_leaf { may_be_brought (op_of new.op) ≡ false → AddsNoLeaf self.old self.new }
        ensures keeps { KeepsKnowledge self.old self.new }
        ensures stored { self.new.stored ≡ self.old.stored }
        ensures is_reachable { self.new.is_reachable ≡ self.old.is_reachable }
    {
        match self.at_hand(new) {
            Some(value) => value,
            None => self.out.push(new),
        }
    }
}
