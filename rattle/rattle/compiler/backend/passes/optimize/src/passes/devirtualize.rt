// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Makes a call direct where inlining has shown its `dyn`'s table or its function pointer.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, generic_arg_of, operand_of, rvalue_of };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use
    ArgumentIn, CalleeIn, IsTyped, OperandIn, RvalueIn, StatementIn
};
ghost {
  from Rattle.mir_optimizer.specs.Devirtualizing use
    AreParts, AreUnknown, Describes, IsMadeDirect, IsNoted, IsPart, IsRedirected, MayHold,
    PointerIn, Redirects, Widens, WitnessesIn, keeping_count, noting, redirecting,
    redirecting_scope, redirecting_terms, surveying
};
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use
    CalleeNames, IsAllowed, IsScoped, NamesOnly, below
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use IsTame };
ghost { from Rattle.mir_optimizer.specs.Terms use KeepsItems, Learns, count_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use Everywhere };
ghost { from RattleDenotation.Context use Context };
ghost { use RattleLanguage.Proofs.Options };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleMirOptimizer.Devirtualize use DirectArgument, DirectCallee };
ghost { from RattleMirOptimizer.Promote.Reads use table_operands };

use crate::table::Table;
use crate::terms::{TermId, Terms, part_of_table};
use crate::walk::{Nesting, Rewriter, TOP, Visitor, rewrite, visit};
use crate::writer::Writer;
use base::ItemId;
use mir::{Body, BodyBuf, FunctionRef, GenericArg, List, Local, Operand, Rvalue, Statement, Ty};

/// How many parts of tables one function's calls may be given.
const MOST_PARTS: u32 = 64;

/// A method is only given its witness, and specializing then finds its function. `None` if nothing
/// changes, or if it refuses.
pub fn devirtualize(
    body: Body<'_>,
    parameter_count: u32,
    local_count: u32,
    terms: &mut Terms<'_>,
) -> Option<BodyBuf>
    requires parameters { parameter_count ≤ local_count }
    requires names { IsScoped local_count (body_of body) }
    requires tame { IsTame 0 (body_of body) }
    requires typed { IsTyped (count_of terms.old) (body_of body) }
    ensures learns {
        Learns terms.old terms.new
          λ c. IfSome result λ it. IsMadeDirect c parameter_count (body_of body) (body_of it)
    }
    ensures items { KeepsItems terms.old terms.new }
    ensures scoped { IfSome result λ it. IsScoped local_count (body_of it) }
    ensures tame { IfSome result λ it. IsTame 0 (body_of it) }
    ensures typed { IfSome result λ it. IsTyped (count_of terms.new) (body_of it) }
{
    let Survey { pointers, called } = survey(body.clone(), parameter_count, local_count);
    if !has_known(called.as_slice(), &pointers) {
        return None;
    }

    let parts = parts_called(called.as_slice(), &pointers, terms);
    let redirector = Redirector {
        pointers,
        parts,
        term_count: terms.count(),
        has_refused: false,
    };
    redirect(body, redirector, terms)
}

/// What every assignment to a local gives it.
#[derive(Clone, Copy)]
pub enum Pointer {
    Unassigned,
    Table(TermId),
    Function(ItemId),
    Unknown,
}

#[derive(Drop)]
pub struct Survey {
    pointers: Table<Pointer>,
    /// The locals that calls go through, each with the part of its table that has the method.
    called: Vec<(Local, Option<u32>)>,
}

impl Visitor for Survey {
    ghost visits = { surveying };

    ghost needs = { noting };

    ghost carries = { keeping_count };

    fn statement(&mut self, statement: &Statement<'_>) {
        note_call(statement, &self.pointers, &mut self.called);
        note_assignment(statement, &mut self.pointers);
    }
}

fn survey(body: Body<'_>, parameter_count: u32, count: u32) -> Survey
    requires parameters { parameter_count ≤ count }
    requires body { IsScoped count (body_of body) }
    ensures parameters { AreUnknown result.pointers parameter_count }
    ensures body { Everywhere (IsNoted result.pointers) (body_of body) }
    ensures called { All (λ it. below (length result.pointers) it.0) result.called }
    ensures count { length result.pointers ≡ count }
    ensures typed {
        (terms : ℕ) → IsTyped terms (body_of body) → All (PointerIn terms) result.pointers
    }
{
    let mut found = Survey {
        pointers: at_start(parameter_count, count),
        called: Vec::new(),
    };
    visit(body, &mut found);
    found
}

fn at_start(parameter_count: u32, count: u32) -> Table<Pointer>
    requires { parameter_count ≤ count }
    ensures unknown { AreUnknown result parameter_count }
    ensures count { length result ≡ count }
    ensures typed { (terms : ℕ) → All (PointerIn terms) result }
{
    let mut pointers = Table::filled(count, Pointer::Unassigned);
    for parameter in 0..parameter_count {
        note(parameter, Pointer::Unknown, &mut pointers);
    }
    pointers
}

fn note_call(
    statement: &Statement<'_>,
    _pointers: &Table<Pointer>,
    called: &mut Vec<(Local, Option<u32>)>,
)
    requires names { NamesOnly (below (length _pointers.now)) (statement_of statement.now) }
    requires called { All (λ it. below (length _pointers.now) it.0) called.old }
    ensures { All (λ it. below (length _pointers.now) it.0) called.new }
{
    let Statement::Call(_, callee, _) = statement else {
        return;
    };
    match callee {
        FunctionRef::Indirect(Operand::Copy(pointer)) => called.push((*pointer, None)),
        FunctionRef::Method(GenericArg::FromTable(Operand::Copy(table)), _, _, more)
            if more.len() == 0 => { called.push((*table, None)) }
        FunctionRef::Method(GenericArg::TablePart(Operand::Copy(table), position), _, _, more)
            if more.len() == 0 => { called.push((*table, Some(*position))) }
        _ => {}
    }
}

fn note_assignment(statement: &Statement<'_>, pointers: &mut Table<Pointer>)
    requires { NamesOnly (below (length pointers.old)) (statement_of statement.now) }
    ensures count { length pointers.new ≡ length pointers.old }
    ensures others { Widens pointers.old pointers.new }
    ensures own { IsNoted pointers.new (statement_of statement.now) }
    ensures typed {
        (terms : ℕ)
        → StatementIn terms (statement_of statement.now)
        → All (PointerIn terms) pointers.old
        → All (PointerIn terms) pointers.new
    }
{
    match statement {
        Statement::Assign(target, rvalue) => note(*target, given_by(rvalue), pointers),
        Statement::Call(target, _, _) => note(*target, Pointer::Unknown, pointers),
        Statement::Vector(target, _) => note(*target, Pointer::Unknown, pointers),
        Statement::Bulk(target, _, _) => note(*target, Pointer::Unknown, pointers),
        Statement::WithStorage(target, _, _) => note(*target, Pointer::Unknown, pointers),
        _ => {}
    }
}

fn given_by(rvalue: &Rvalue<'_>) -> Pointer
    ensures describes { Describes result (rvalue_of rvalue.now) }
    ensures typed { (terms : ℕ) → RvalueIn terms (rvalue_of rvalue.now) → PointerIn terms result }
{
    match rvalue {
        Rvalue::TablePointer(table) => Pointer::Table(*table),
        Rvalue::FunctionPointer(name) => pointer_to(name),
        _ => Pointer::Unknown,
    }
}

fn pointer_to(name: &FunctionRef<'_>) -> Pointer
    ensures describes { Describes result (Syntax.function_pointer (function_ref_of name.now)) }
    ensures typed { (terms : ℕ) → PointerIn terms result }
{
    match name {
        FunctionRef::Function(id, arguments) if arguments.len() == 0 => Pointer::Function(*id),
        _ => Pointer::Unknown,
    }
}

fn note(target: Local, given: Pointer, pointers: &mut Table<Pointer>)
    requires { target < length pointers.old }
    ensures count { length pointers.new ≡ length pointers.old }
    ensures others { Widens pointers.old pointers.new }
    ensures own {
        (rvalue : Syntax.Rvalue) → Describes given rvalue → MayHold pointers.new target rvalue
    }
    ensures typed {
        (terms : ℕ)
        → PointerIn terms given
        → All (PointerIn terms) pointers.old
        → All (PointerIn terms) pointers.new
    }
{
    let both = join(pointers.item(target), given);
    pointers.put(target, both);
}

fn join(before: Pointer, given: Pointer) -> Pointer
    ensures before { (rvalue : Syntax.Rvalue) → Describes before rvalue → Describes result rvalue }
    ensures given { (rvalue : Syntax.Rvalue) → Describes given rvalue → Describes result rvalue }
    ensures typed {
        (terms : ℕ) → PointerIn terms before → PointerIn terms given → PointerIn terms result
    }
{
    match (before, given) {
        (Pointer::Unassigned, _) => given,
        (Pointer::Table(old), Pointer::Table(new)) if old == new => given,
        (Pointer::Function(old), Pointer::Function(new)) if old.to_bits() == new.to_bits() => given,
        _ => Pointer::Unknown,
    }
}

fn has_known(called: &[(Local, Option<u32>)], pointers: &Table<Pointer>) -> bool
    requires { All (λ it. below (length pointers.now) it.0) called.now }
{
    for call in called {
        let pointer = pointers.item(call.0);
        if matches!(pointer, Pointer::Table(_) | Pointer::Function(_)) {
            return true;
        }
    }
    false
}

/// The witness that a table has at some position.
#[derive(Clone, Copy)]
pub struct Part {
    table: TermId,
    position: u32,
    witness: TermId,
}

fn parts_called(
    called: &[(Local, Option<u32>)],
    pointers: &Table<Pointer>,
    terms: &mut Terms<'_>,
) -> Table<Part>
    requires names { All (λ it. below (length pointers.now) it.0) called.now }
    requires typed { All (PointerIn (count_of terms.old)) pointers.now }
    ensures learns { Learns terms.old terms.new λ c. AreParts c result }
    ensures items { KeepsItems terms.old terms.new }
    ensures typed { WitnessesIn (count_of terms.new) result }
{
    let mut parts = Table::new();
    for call in called {
        add_part(pointers.item(call.0), call.1, terms, &mut parts);
    }
    parts
}

fn add_part(pointer: Pointer, part: Option<u32>, terms: &mut Terms<'_>, parts: &mut Table<Part>)
    requires pointer { PointerIn (count_of terms.old) pointer }
    requires parts { WitnessesIn (count_of terms.old) parts.old }
    ensures learns { Learns terms.old terms.new λ c. AreParts c parts.old → AreParts c parts.new }
    ensures items { KeepsItems terms.old terms.new }
    ensures typed { WitnessesIn (count_of terms.new) parts.new }
{
    let (Pointer::Table(table), Some(position)) = (pointer, part) else {
        return;
    };
    let is_new = parts.len() < MOST_PARTS && find_part(parts, table, position).is_none();
    if !is_new {
        return;
    }
    if let Some(witness) = part_of_table(terms, table, position) {
        parts.push(Part {
            table,
            position,
            witness,
        });
    }
}

fn find_part(parts: &Table<Part>, table: TermId, position: u32) -> Option<TermId>
    ensures part {
        IfSome result λ it. (c : Context) → AreParts c parts.now → IsPart c table position it
    }
    ensures typed { IfSome result λ it. (terms : ℕ) → WitnessesIn terms parts.now → it < terms }
{
    for index in 0..parts.len() {
        let part = parts.item(index);
        if part.table == table && part.position == position {
            return Some(part.witness);
        }
    }
    None
}

#[derive(Drop)]
pub struct Redirector {
    pointers: Table<Pointer>,
    parts: Table<Part>,
    term_count: u32,
    has_refused: bool,
    ghost tables: { All (PointerIn term_count) pointers },
    ghost witnesses: { WitnessesIn term_count parts },
}

impl Redirector {
    fn callee<'b>(&self, name: FunctionRef<'b>) -> FunctionRef<'b>
        requires { CalleeNames (below (length self.now.pointers)) (function_ref_of name) }
        ensures direct {
            Redirects self.now DirectCallee (function_ref_of name) (function_ref_of result)
        }
        ensures names { CalleeNames (below (length self.now.pointers)) (function_ref_of result) }
        ensures typed {
            (count : ℕ)
            → self.now.term_count ≤ count
            → CalleeIn count (function_ref_of name)
            → CalleeIn count (function_ref_of result)
        }
    {
        match name {
            FunctionRef::Indirect(pointer) => self.function(pointer),
            FunctionRef::Method(table, trait_id, index, more) => {
                if more.len() > 0 {
                    return FunctionRef::Method(table, trait_id, index, more);
                }
                FunctionRef::Method(self.witness(table), trait_id, index, more)
            }
            other => other,
        }
    }

    fn function<'b>(&self, pointer: Operand) -> FunctionRef<'b>
        requires { IsAllowed (below (length self.now.pointers)) (operand_of pointer) }
        ensures direct {
            Redirects self.now DirectCallee
              (Syntax.indirect (operand_of pointer))
              (function_ref_of result)
        }
        ensures names { CalleeNames (below (length self.now.pointers)) (function_ref_of result) }
        ensures typed {
            (count : ℕ)
            → OperandIn count (operand_of pointer)
            → CalleeIn count (function_ref_of result)
        }
    {
        let Operand::Copy(local) = pointer else {
            return FunctionRef::Indirect(pointer);
        };
        match self.pointers.item(local) {
            Pointer::Function(id) => FunctionRef::Function(id, List::empty()),
            _ => FunctionRef::Indirect(pointer),
        }
    }

    fn witness(&self, table: GenericArg) -> GenericArg
        requires {
            Options.All
              (IsAllowed (below (length self.now.pointers)))
              (table_operands (generic_arg_of table))
        }
        ensures direct {
            Redirects self.now DirectArgument (generic_arg_of table) (generic_arg_of result)
        }
        ensures names {
            Options.All
              (IsAllowed (below (length self.now.pointers)))
              (table_operands (generic_arg_of result))
        }
        ensures typed {
            (count : ℕ)
            → self.now.term_count ≤ count
            → ArgumentIn count (generic_arg_of table)
            → ArgumentIn count (generic_arg_of result)
        }
    {
        match table {
            GenericArg::FromTable(Operand::Copy(local)) => match self.table_of(local) {
                Some(index) => GenericArg::Known(index),
                None => table,
            },
            GenericArg::TablePart(Operand::Copy(local), position) => {
                match self.part_of(local, position) {
                    Some(index) => GenericArg::Known(index),
                    None => table,
                }
            }
            _ => table,
        }
    }

    fn table_of(&self, local: Local) -> Option<TermId>
        requires { local < length self.now.pointers }
        ensures direct {
            IfSome result λ it.
              Redirects self.now DirectArgument
                (Syntax.from_table (Syntax.copy local))
                (Syntax.known it)
        }
        ensures typed { IfSome result λ it. it < self.now.term_count }
    {
        match self.pointers.item(local) {
            Pointer::Table(index) => Some(index),
            _ => None,
        }
    }

    fn part_of(&self, local: Local, position: u32) -> Option<TermId>
        requires { local < length self.now.pointers }
        ensures direct {
            IfSome result λ it.
              Redirects self.now DirectArgument
                (Syntax.table_part (Syntax.copy local) position)
                (Syntax.known it)
        }
        ensures typed { IfSome result λ it. it < self.now.term_count }
    {
        let Pointer::Table(table) = self.pointers.item(local) else {
            return None;
        };
        find_part(&self.parts, table, position)
    }
}

impl Rewriter for Redirector {
    ghost rewriting = { redirecting };

    ghost scoping = { redirecting_scope };

    ghost typing = { redirecting_terms };

    fn leaf(&mut self, leaf: Statement<'_>, _nesting: Nesting, out: &mut Writer) {
        match leaf {
            Statement::Call(target, name, operands) => {
                out.push(&Statement::Call(target, self.callee(name), operands));
            }
            other => out.push(&other),
        }
    }

    fn test(&mut self, test: Operand) -> Operand {
        test
    }

    fn storage(&mut self, pointer: Local, ty: Ty, _out: &mut Writer) -> (Local, Ty) {
        (pointer, ty)
    }

    fn refuse(&mut self) {
        self.has_refused = true;
    }
}

fn redirect(body: Body<'_>, mut redirector: Redirector, terms: &mut Terms<'_>) -> Option<BodyBuf>
    requires names { IsScoped (length redirector.pointers) (body_of body) }
    requires tame { IsTame 0 (body_of body) }
    ensures learns { Learns terms.old terms.new λ _. ⊤ }
    ensures items { KeepsItems terms.old terms.new }
    ensures direct { IfSome result λ it. IsRedirected redirector (body_of body) (body_of it) }
    ensures scoped { IfSome result λ it. IsScoped (length redirector.pointers) (body_of it) }
    ensures tame { IfSome result λ it. IsTame 0 (body_of it) }
    ensures typed {
        IfSome result λ it. (count : ℕ)
          → redirector.term_count ≤ count
          → IsTyped count (body_of body)
          → IsTyped count (body_of it)
    }
{
    let mut out = Writer::new();
    let outer = out.open();
    rewrite(body, TOP, &mut redirector, &mut out);
    let written = out.close(outer);
    if redirector.has_refused {
        terms.refuse();
        return None;
    }
    Some(written)
}
