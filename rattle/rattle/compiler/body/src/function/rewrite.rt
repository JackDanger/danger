// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The same body over a rewritten table. No variable, place or statement changes its number.

ghost {
  from Rattle.body.specs.Internal.Retyping use
    IsRetyped, moved_declaration, moved_entry, outline, outlined
};
ghost { from Rattle.body.specs.Storage use stored };
ghost { from Rattle.types.specs.Internal.Moving use moved_by };
ghost { from std.List use map };

use super::{Coroutine, Declaration, Function, Node, Tables};
use crate::place::Entry;
use crate::{Await, Callee, Note, Operand, Ranged, Rvalue, Statement, Variable};
use types::{Rewritten, Ty};

impl Function {
    /// `new` was made from its table.
    pub fn rewritten(self, new: &Rewritten) -> Self
        ensures tables { IsRetyped (moved_by new.now) (stored self.tables) (stored result.tables) }
        ensures body { result.body ≡ self.body }
    {
        let Function {
            generics,
            parameter_count,
            result: result_ty,
            body,
            mut tables,
            ..
        } = self;
        tables.rewrite(new);

        let (table, generics) = (new.table().clone(), generics.rewritten(new));
        Function::new(
            table,
            generics,
            parameter_count,
            new.at(result_ty),
            body,
            tables,
        )
    }
}

impl Coroutine {
    /// `None` if the new function is out of range.
    pub fn rewritten(self, new: &Rewritten) -> Option<Self> {
        let Coroutine {
            function: old,
            frame,
            poll,
            shared,
            is_linear,
            ..
        } = self;
        let function = old.rewritten(new);
        if Ranged::in_range(&function).is_none() {
            return None;
        }

        let (frame, poll, shared) = (new.at(frame), new.at(poll), slots(shared, new));
        Some(Coroutine::planned(function, frame, poll, shared, is_linear))
    }
}

impl Tables {
    fn rewrite(&mut self, new: &Rewritten)
        ensures { IsRetyped (moved_by new.now) (stored self.old) (stored self.new) }
    {
        self.nodes = nodes(&self.nodes, new);
        self.declarations = declarations(&self.declarations, new);
        self.places.entries = entries(&self.places.entries, new);
        self.operands = operands(&self.operands, new);
        self.types = new.all_at(&self.types);
        self.callees = callees(&self.callees, new);
    }
}

fn nodes(old: &[Node], new: &Rewritten) -> Vec<Node>
    ensures { map outlined result ≡ map outlined old.now }
{
    let mut all = Vec::with_capacity(old.len());
    for &node in old {
        all.push(Node {
            statement: statement(node.statement, new),
            end: node.end,
        });
    }
    all
}

fn declarations(old: &[Declaration], new: &Rewritten) -> Vec<Declaration>
    ensures { result ≡ map (moved_declaration (moved_by new.now)) old.now }
{
    let mut all = Vec::with_capacity(old.len());
    for &it in old {
        let ty = new.at(it.ty);
        all.push(Declaration { ty, ..it });
    }
    all
}

fn entries(old: &[Entry], new: &Rewritten) -> Vec<Entry>
    ensures { result ≡ map (moved_entry (moved_by new.now)) old.now }
{
    let mut all = Vec::with_capacity(old.len());
    for &it in old {
        let ty = new.at(it.ty);
        all.push(Entry { ty, ..it });
    }
    all
}

fn operands(old: &[Operand], new: &Rewritten) -> Vec<Operand> {
    let mut all = Vec::with_capacity(old.len());
    for &it in old {
        all.push(operand(it, new));
    }
    all
}

fn callees(old: &[Callee], new: &Rewritten) -> Vec<Callee> {
    let mut all = Vec::with_capacity(old.len());
    for &it in old {
        all.push(callee(it, new));
    }
    all
}

fn slots(old: Vec<(Ty, Vec<Variable>)>, new: &Rewritten) -> Vec<(Ty, Vec<Variable>)> {
    let mut all = Vec::with_capacity(old.len());
    for (ty, sharing) in old {
        all.push((new.at(ty), sharing));
    }
    all
}

fn statement(old: Statement, new: &Rewritten) -> Statement
    ensures { outline result ≡ outline old }
{
    match old {
        Statement::Assign(to, value) => Statement::Assign(to, rvalue(value, new)),
        Statement::Write(place, value) => Statement::Write(place, operand(value, new)),
        Statement::Replace(place, value, witness) => Statement::Replace(
            place,
            operand(value, new),
            new.at(witness),
        ),
        Statement::Drop(place, witness) => Statement::Drop(place, new.at(witness)),
        Statement::Branch(test, yes, no) => Statement::Branch(operand(test, new), yes, no),
        Statement::Return(value) => Statement::Return(operand(value, new)),
        Statement::Await(it, on_cancel) => {
            let witness = new.at(it.witness);
            Statement::Await(Await { witness, ..it }, on_cancel)
        }
        Statement::Note(it) => Statement::Note(note(it, new)),
        Statement::Call(..)
        | Statement::Unpack(..)
        | Statement::Scope(..)
        | Statement::Switch(..)
        | Statement::Block(_)
        | Statement::Loop(_)
        | Statement::Exit(_)
        | Statement::Unreachable => old,
    }
}

fn rvalue(old: Rvalue, new: &Rewritten) -> Rvalue {
    match old {
        Rvalue::Operand(it) => Rvalue::Operand(operand(it, new)),
        Rvalue::ConstValue(ty) => Rvalue::ConstValue(new.at(ty)),
        Rvalue::Unary(op, it) => Rvalue::Unary(op, operand(it, new)),
        Rvalue::Binary(op, left, right) => Rvalue::Binary(
            op,
            operand(left, new),
            operand(right, new),
        ),
        Rvalue::Cast(it) => Rvalue::Cast(operand(it, new)),
        Rvalue::Repeat(it, length) => Rvalue::Repeat(operand(it, new), new.at(length)),
        Rvalue::ToSlice(it, length) => Rvalue::ToSlice(operand(it, new), new.at(length)),
        Rvalue::ToTable(witness, markers) => Rvalue::ToTable(new.at(witness), markers),
        Rvalue::Read(_)
        | Rvalue::Take(_)
        | Rvalue::Borrow(..)
        | Rvalue::Address(_)
        | Rvalue::VariantOf(_)
        | Rvalue::BorrowStatic(_)
        | Rvalue::ThreadLocal(_)
        | Rvalue::WideConstant(_)
        | Rvalue::Construct(..)
        | Rvalue::Reborrow(_)
        | Rvalue::ToPointer(_) => old,
    }
}

fn note(old: Note, new: &Rewritten) -> Note {
    match old {
        Note::Ascribe(place, variance, ty) => Note::Ascribe(place, variance, new.at(ty)),
        Note::Requires(place, witness) => Note::Requires(place, new.at(witness)),
        Note::Prove(_)
        | Note::Mention(_)
        | Note::Ends(_)
        | Note::Freeze(..)
        | Note::Reserve(..)
        | Note::Find(_) => old,
    }
}

fn operand(old: Operand, new: &Rewritten) -> Operand {
    match old {
        Operand::Constant(ty, bits) => Operand::Constant(new.at(ty), bits),
        Operand::Copy(_) | Operand::Move(_) => old,
    }
}

fn callee(old: Callee, new: &Rewritten) -> Callee {
    match old {
        Callee::Method {
            witness,
            trait_id,
            index,
            arguments,
        } => Callee::Method {
            witness: new.at(witness),
            trait_id,
            index,
            arguments,
        },
        Callee::Function(..) | Callee::DynMethod { .. } | Callee::Indirect(_) => old,
    }
}
