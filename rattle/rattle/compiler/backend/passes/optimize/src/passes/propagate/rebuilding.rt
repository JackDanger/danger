// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds a large value again right before its store, where a backend can build it in place.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use operand_of, place_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Propagating use FactsIn };
ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use PlaceIn, StaysTyped };
ghost { from Rattle.mir_optimizer.specs.Propagating.Facts use Has };
ghost { from Rattle.mir_optimizer.specs.Propagating.Knowledge use IsSized, Rebuilds, room, seen };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use
    IsScoped, Lists, NamesOnly, StaysScoped, below
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use StaysTame };
ghost { from Rattle.mir_optimizer.specs.Terms use IsTypeBelow, KeepsItems, Learns, count_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use Wrote };
ghost { from RattleLemmas.Options use IfSome };

use super::lending::Lending;
use super::places::type_after;
use super::rvalues::Knowledge;
use crate::passes::common::{is_same_type, local_of};
use crate::reads::add_reads;
use crate::table::Table;
use crate::terms::Terms;
use crate::walk::{Visitor, visit};
use crate::writer::Writer;
use mir::{Body, Local, Operand, Place, Rvalue, Statement, Ty};
use std::mem::replace;

/// Smaller values are built in registers.
const LARGEST_LEFT: u64 = 16;

/// For each local, whether stores are all that read it. Another reader would keep its first value.
/// A copy counts as its own readers do. The same walk shows each statement to `lending`.
pub fn only_stored(body: Body<'_>, local_count: u32, lending: &mut Lending) -> Table<bool>
    requires names { IsScoped local_count (body_of body) }
    requires count { lending.old.local_count ≡ local_count }
    ensures { local_count ≤ length result }
{
    let mut readers = Readers {
        only_stored: Table::filled(local_count, true),
        copies: Table::new(),
        reads: Table::new(),
        lending,
    };
    visit(body, &mut readers);
    follow_copies(&mut readers.copies, &mut readers.only_stored);
    replace(&mut readers.only_stored, Table::new())
}

#[derive(Drop)]
struct Readers<'l> {
    only_stored: Table<bool>,
    /// The source and then the target of each.
    copies: Table<Local>,
    /// Room for the locals that one statement reads.
    reads: Table<Local>,
    lending: &'l mut Lending,
}

impl<'l> Visitor for Readers<'l> {
    ghost needs = {
        record {
          IsSound = λ it.
              Lists (below (length it.only_stored)) it.copies
              × (it.lending.old.local_count ≡ length it.only_stored);
          Allows = λ it. below (length it.only_stored);
        }
    };

    fn statement(&mut self, statement: &Statement<'_>) {
        if let Statement::Assign(target, Rvalue::Operand(Operand::Copy(source))) = statement {
            self.copies.push(*source);
            self.copies.push(*target);
            return self.lending.note(statement);
        }
        if reads_scalars(statement) {
            return self.lending.note(statement);
        }
        list_reads(statement, &mut self.reads);
        clear_all(&mut self.reads, &mut self.only_stored);
        self.lending.note(statement);
    }
}

/// Whether it reads no value that is put together from fields, but for one that it stores.
#[inline]
fn reads_scalars(statement: &Statement<'_>) -> bool {
    matches!(
        statement,
        Statement::Store(..)
            | Statement::Assign(
                _,
                Rvalue::Unary(..)
                    | Rvalue::Binary(..)
                    | Rvalue::Cast(..)
                    | Rvalue::TruncatingCast(..)
                    | Rvalue::Load(_)
                    | Rvalue::AddressOf(_)
                    | Rvalue::VariantAt(_),
            )
    )
}

fn list_reads(statement: &Statement<'_>, reads: &mut Table<Local>)
    ensures {
        (count : ℕ)
        → NamesOnly (below count) (statement_of statement.now)
        → Lists (below count) reads.new
    }
{
    reads.truncate(0);
    add_reads(statement, reads);
}

fn clear_all(reads: &mut Table<Local>, only_stored: &mut Table<bool>)
    requires { Lists (below (length only_stored.old)) reads.old }
    ensures { length only_stored.new ≡ length only_stored.old }
{
    while let Some(local) = reads.pop() {
        only_stored.put(local, false);
    }
}

/// Last first, so that a chain of copies in order takes one turn.
fn follow_copies(copies: &mut Table<Local>, only_stored: &mut Table<bool>)
    requires { Lists (below (length only_stored.old)) copies.old }
    ensures { length only_stored.new ≡ length only_stored.old }
{
    while let Some(target) = copies.pop()
        && let Some(source) = copies.pop()
    {
        if !only_stored.item(target) {
            only_stored.put(source, false);
        }
    }
}

impl Knowledge {
    /// The value's type, if this store of it is worth it. `last` is what the statement before
    /// computed.
    pub(super) fn type_to_rebuild(
        &self,
        place: &Place<'_>,
        value: Operand,
        last: Option<Local>,
        terms: &mut Terms<'_>,
    ) -> Option<Ty>
        requires sized { IsSized self.now × Has (room self.now) value }
        requires typed { PlaceIn (count_of terms.old) (place_of place.now) }
        ensures learns { Learns terms.old terms.new λ _. ⊤ }
        ensures items { KeepsItems terms.old terms.new }
        ensures has { IfSome result (IsTypeBelow (count_of terms.new)) }
    {
        let local = local_of(value)?;
        if last == Some(local) || !self.facts.is_only_stored(local) {
            return None;
        }
        self.facts.variant(value)?;
        let ty = type_after(place.ty, place.projections.clone(), terms)?;
        if terms.size(ty)?.bytes > LARGEST_LEFT {
            Some(ty)
        } else {
            None
        }
    }

    /// Writes nothing unless the operand has this type and its fields are still at hand.
    pub(super) fn rebuild(&self, value: Operand, wanted: Option<Ty>, out: &mut Writer)
        requires sized { IsSized self.now × Has (room self.now) value }
        ensures written { Wrote out.old out.new (Rebuilds (seen self.now) (operand_of value)) }
        ensures scope { StaysScoped out.old out.new (room self.now) }
        ensures tame { (depth : ℕ) → StaysTame out.old out.new depth }
        ensures typed {
            (count : ℕ)
            → FactsIn count self.now.facts × IfSome wanted (IsTypeBelow count)
            → StaysTyped out.old out.new count
        }
    {
        let (Some(ty), Operand::Copy(local)) = (wanted, value) else {
            return;
        };
        if !is_same_type(ty, self.types.item(local)) {
            return;
        }
        if let Some((variant, fields)) = self.facts.built(local) {
            out.assign(local, Rvalue::Construct(ty, variant, fields));
        }
    }
}
