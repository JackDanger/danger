// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies between locals that give the parameters a call's arguments.

ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost {
  from Rattle.recursion.specs.Moving use
    GathersInVariable, IsRead, Move, PassArguments, ReadsInstead
};
ghost { from Rattle.recursion.specs.Views use Describes, maybe_join };
ghost { from RattleDenotation.Expressions use holds_of };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from RattleLemmas.Quantifiers use All, HoldsAt };
ghost { from RattleLemmas.Tests use Decides, IsTrue };
ghost { from RattleRecursion.Moves use is_passed_as };
ghost { from RattleRecursion.Turning use is_gatherer };
ghost {
  from native.List use get_elem? as get_elem__, get_elem? as slice_get, get_or as slice_index_or
};
ghost { from std.List use map };

use crate::owed::Join;
use crate::plan::Header;
use mir::{Local, Operand, Ty};

pub type Move = (Local, Operand);

/// A move goes first if no other reads its parameter. A cycle is broken with a spare variable.
/// Fails if a cycle has none, or doesn't pass a parameter on at its own type.
pub fn schedule(header: &Header, join: Option<Join>, arguments: &[Operand]) -> Option<Vec<Move>>
    requires counted { length arguments.now ≡ header.now.parameter_count }
    requires gathers { GathersInVariable header.now join }
    ensures { IfSome result λ moves. PassArguments header.now join arguments.now moves }
{
    let mut pending = Vec::new();
    for parameter in 0..header.parameter_count {
        let argument = arguments[parameter as usize];
        if argument != Operand::Copy(parameter) {
            pending.push((parameter, argument));
        }
    }

    let mut moves = Vec::new();
    'pending: while !pending.is_empty() {
        if let Some(index) = first_unread(&pending) {
            moves.push(pending.remove(index));
        } else {
            let parameter = pending[0].0;
            let spare = spare(header, join, header.type_of(parameter), &pending)?;
            // Two types that are the same may differ as written.
            if !is_passed_as(header, Operand::Copy(parameter), spare, arguments) {
                return None;
            }
            moves.push((spare, Operand::Copy(parameter)));
            read_instead(&mut pending, parameter, spare);
        }
    }
    Some(moves)
}

fn first_unread(pending: &[Move]) -> Option<usize>
    ensures {
        let is_read = λ (it : Move). IsRead pending.now it.0 in
        MatchOption result
          (All is_read pending.now)
          λ index. (index < length pending.now) × HoldsAt (λ it. ¬ is_read it) pending.now index
    }
{
    for index in 0..pending.len() {
        if !is_read(pending, pending[index].0) {
            return Some(index);
        }
    }
    None
}

fn is_read(pending: &[Move], local: Local) -> bool
    ensures { Decides result (IsRead pending.now local) }
{
    for entry in pending {
        if entry.1 == Operand::Copy(local) {
            return true;
        }
    }
    false
}

fn read_instead(pending: &mut [Move], from: Local, to: Local)
    ensures {
        (index : ℕ) (default : Move)
        → ReadsInstead from to
            (slice_index_or pending.old index default)
            (slice_index_or pending.new index default)
    }
{
    for index in 0..pending.len() {
        if pending[index].1 == Operand::Copy(from) {
            pending[index] = (pending[index].0, Operand::Copy(to));
        }
    }
}

fn spare(header: &Header, join: Option<Join>, ty: Ty, pending: &[Move]) -> Option<Local>
    ensures variable { IfSome result λ local. header.now.parameter_count ≤ local }
    ensures declared { IfSome result λ local. local < length header.now.tys }
    ensures free { IfSome result λ local. is_gatherer (maybe_join join) local ≡ false }
    ensures unread { IfSome result λ local. ¬ IsRead pending.now local }
{
    for local in header.variables() {
        if header.type_of(local) == ty && !is_gatherer(join, local) && !is_read(pending, local) {
            return Some(local);
        }
    }
    None
}

fn is_gatherer(join: Option<Join>, local: Local) -> bool
    ensures { result ≡ is_gatherer (maybe_join join) local }
{
    match join {
        Some(it) => local == it.gatherer,
        None => false,
    }
}

fn is_passed_as(header: &Header, moved: Operand, target: Local, arguments: &[Operand]) -> bool
    requires counted { length arguments.now ≡ header.now.parameter_count }
    requires declared { target < length header.now.tys }
    ensures {
        IsTrue result
        → (f : Syntax.Function) → Describes header.now f
        → holds_of
            (get_elem__ (Syntax.local_types f) target)
            (λ ty. is_passed_as (operand_of moved) ty (map operand_of arguments.now) f.parameters)
          ≡ true
    }
{
    let ty = header.type_of(target);
    for parameter in 0..header.parameter_count {
        if is_same(arguments[parameter as usize], moved) && has_type(header, parameter, ty) {
            return true;
        }
    }
    false
}

fn is_same(left: Operand, right: Operand) -> bool
    ensures { IsTrue result → left ≡ right }
{
    left == right
}

fn has_type(header: &Header, local: Local, ty: Ty) -> bool
    requires { local < length header.now.tys }
    ensures { IsTrue result → slice_get header.now.tys local ≡ Some ty }
{
    header.type_of(local) == ty
}
