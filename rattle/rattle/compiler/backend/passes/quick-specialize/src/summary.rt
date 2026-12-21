// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a function names and uses, for code that is compiled without being packed.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Items use function_of };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, rvalue_of };
ghost { from Rattle.specializer.specs.Internal.Core use core_of };
ghost { from Rattle.specializer.specs.Internal.Decoding use HasStatement };
ghost {
  from Rattle.specializer.specs.Internal.Homes use
    HasRow, HasSmallLeaf, IsLegible, IsLegibleAt, IsListed
};
ghost { from Rattle.specializer.specs.Internal.Ready use HasMeaning, IsReady };
ghost {
  from Rattle.specializer.specs.Internal.Summary use
    AddsNames, CanNameRow, CanNameRows, CanNote, CanNoteAll, CanNoteRow, CanShow, Chooses, IsShown,
    NamesRows, Notes, ShowsCall, chosen_in, names_nothing, rows_of
};
ghost {
  from Rattle.specializer.specs.Internal.Tables use
    first_of as first_of_, instruction_of, op_of, tables_of
};
ghost { from Rattle.specializer.specs.Internal.Terms.Steps use HasTable, HasValue };
ghost {
  from Rattle.specializer.specs.Internal.View use Keeps, OwesNoOther, code_of, reading_of, store_of
};
ghost {
  from Rattle.specializer_passes.specs.Summing use
    Summarizes, is_found_late, leaf_terms, names_type, own_term, parameter_terms, terms_of_row,
    value_type
};
ghost { from Rattle.specializer_rules.specs.Building use can_be_read };
ghost { from RattleDenotation.Program use Program };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { use RattleSpecializer.Code as Theory };
ghost { from RattleSpecializer.Code use blank, slice };
ghost { from RattleSpecializer.Meaning use IsCodeOf, written_in };
ghost { from RattleTables.Table use gather };
ghost { from native.List use get_or };

use crate::Specializer;
use crate::code::{Code, Instruction, Op, Store};
use crate::pack::homes::{leaf_of, show_sizes};
use crate::terms::{TermId, Terms, output};
use base::ItemId;
use mir::{
    Body, BodyBuf, Entry, Function, FunctionRef, List, PackedFunction, Rvalue, Statement, Ty,
};

impl<'a> Specializer<'a> {
    /// It has the code's header and terms, a call of each function that the code names, and the
    /// address of each thread local.
    /// Code that needs tables has none.
    #[never_panics]
    pub(crate) fn summary<level l>(&mut self, code: &Code) -> Option<PackedFunction>
    where
        l >= 1,
        logic l
        requires {
            (program : Program) × IsReady self.old program
            × HasMeaning (core_of self.old) program.declarations code.now
        }
        ensures ready { (program : Program) → IsReady self.old program → IsReady self.new program }
        ensures keeps {
            (program : Program)
            → IsReady self.old program
            → Keeps self.old self.new × OwesNoOther self.old self.new
        }
        ensures shows {
            (program : Program) (f : Mir.Function)
            → IsReady self.old program
            → IsCodeOf
                (store_of self.old)
                (reading_of self.old)
                (code_of code.now)
                program.declarations f
            → IfSome result λ it.
              Summarizes
                (store_of self.old)
                (reading_of self.old)
                (written_in (store_of self.old) (code_of code.now))
                program f
                (function_of it)
        }
        ensures same_store { self.new.b.store ≡ self.old.b.store }
    {
        show_sizes(&self.b.store);
        let mut named = BodyBuf::new();
        if !self.name_rows(code, &mut named) {
            return None;
        }
        Some(shown(&self.b.store, &mut self.b.terms, code, &named))
    }

    #[never_panics]
    fn name_rows<level l>(&mut self, code: &Code, named: &mut BodyBuf) -> bool
    where
        l >= 1,
        logic l
        requires { CanNameRows self.old code.now }
        ensures {
            NamesRows self.old self.new
              (body_of named.old)
              (body_of named.new)
              result
              (rows_of self.old.b.store code.now)
        }
    {
        for position in 0..code.instructions.len {
            let row = row_at(&self.b.store, code, position);
            if !self.name_row(row, named) {
                return false;
            }
        }
        true
    }

    #[inline]
    #[never_panics]
    fn name_row<level l>(&mut self, row: Instruction, named: &mut BodyBuf) -> bool
    where
        l >= 1,
        logic l
        requires callee { CanNameRow self.old (instruction_of row) }
        requires leaf { op_of row.op ≡ Theory.other → HasSmallLeaf self.old.b.store row }
        ensures {
            NamesRows self.old self.new
              (body_of named.old)
              (body_of named.new)
              result
              [ instruction_of row ]
        }
    {
        match row.op {
            Op::ConstValue => false,
            Op::Call => {
                let (id, arguments) = self.name_callee(row.c);
                show_call(named, id);
                arguments.len == 0
            }
            Op::Other => name_leaf(leaf_of(&self.b.store, row).statement.clone(), named),
            _ => true,
        }
    }
}

#[inline]
#[never_panics]
fn row_at(store: &Store<'_>, code: &Code, position: u32) -> Instruction
    requires { HasRow store.now code.now position }
    ensures is {
        instruction_of result
        ≡ get_or (tables_of store.now).instructions (code.now.instructions.start + position) blank
    }
    ensures legible {
        IsLegible store.now code.now → IsLegibleAt store.now code.now position result
    }
{
    store.instructions.item(code.instructions.start + position)
}

#[never_panics]
fn name_leaf(mut body: Body<'_>, named: &mut BodyBuf) -> bool
    requires { HasStatement (body_of body) }
    ensures {
        AddsNames (body_of named.old) (body_of named.new) result (first_of_ (body_of body))
    }
{
    let Some(statement) = body.next() else {
        unreachable!()
    };
    name_statement(&statement, named)
}

#[never_panics]
fn name_statement(statement: &Statement<'_>, named: &mut BodyBuf) -> bool
    ensures {
        AddsNames (body_of named.old) (body_of named.new) result (statement_of statement.now)
    }
{
    match statement {
        Statement::Assign(_, rvalue) => name_rvalue(rvalue, named),
        Statement::Bulk(..) => true,
        Statement::Vector(..) => true,
        Statement::Call(_, callee, _) => is_found_late(callee),
        _ => false,
    }
}

/// A method of a `dyn` needs tables.
#[never_panics]
fn is_found_late(callee: &FunctionRef<'_>) -> bool
    ensures { IsTrue result → is_found_late (function_ref_of callee.now) ≡ true }
{
    matches!(callee, FunctionRef::Indirect(_))
}

#[never_panics]
fn name_rvalue(rvalue: &Rvalue<'_>, named: &mut BodyBuf) -> bool
    ensures {
        (target : ℕ)
        → AddsNames
            (body_of named.old)
            (body_of named.new)
            result
            (Mir.assign target (rvalue_of rvalue.now))
    }
{
    match rvalue {
        Rvalue::CFunctionPointer(id) => {
            show_call(named, *id);
            true
        }
        Rvalue::ThreadLocalPointer(id) => {
            named.push(&Statement::Assign(0, Rvalue::ThreadLocalPointer(*id)));
            true
        }
        _ => names_nothing(rvalue),
    }
}

#[never_panics]
fn show_call(named: &mut BodyBuf, id: ItemId)
    ensures { ShowsCall (body_of named.old) (body_of named.new) id }
{
    let callee = FunctionRef::Function(id, List::empty());
    named.push(&Statement::Call(0, callee, List::empty()));
}

#[never_panics]
fn names_nothing(rvalue: &Rvalue<'_>) -> bool
    ensures { result ≡ names_nothing (rvalue_of rvalue.now) }
{
    match rvalue {
        Rvalue::MulAdd(..) | Rvalue::ChooseBits(..) | Rvalue::Intrinsic(..) => true,
        Rvalue::SaturatingCast(..) | Rvalue::BitCast(..) | Rvalue::RoundingCast(..) => true,
        Rvalue::StaticPointer(_) | Rvalue::Load(_) => true,
        _ => false,
    }
}

#[never_panics]
fn shown(store: &Store<'_>, terms: &mut Terms<'_>, code: &Code, named: &BodyBuf) -> PackedFunction
    requires { CanShow store.now terms.old code.now }
    ensures { IsShown store.now terms.old terms.new code.now (body_of named.now) result }
{
    output::clear_output(terms);
    let mut header = Vec::with_capacity(8);
    let result = choose(terms, &mut header, code.result);
    let parameters = parameter_types(store, terms, &mut header, code);
    note_list(store, terms, code.variables.start, code.variables.len);
    note_rows(store, terms, code);

    let generics = output::generics(terms);
    PackedFunction::new(&Function {
        generics,
        parameters: List::new(parameters.as_slice()),
        result,
        variables: List::empty(),
        entry: Entry::Start,
        body: named.as_body(),
    })
}

#[inline]
#[never_panics]
fn note(terms: &mut Terms<'_>, term: TermId)
    requires { CanNote terms.old term }
    ensures { Notes terms.old terms.new [ term ] }
{
    output::write_type(terms, term);
}

/// Spells each term of the header one way.
#[never_panics]
fn choose(terms: &mut Terms<'_>, header: &mut Vec<(TermId, Ty)>, term: TermId) -> Ty
    requires { CanNote terms.old term }
    ensures { Chooses terms.old terms.new header.old header.new [ term ] [ result ] }
{
    if let Some(ty) = chosen(header.as_slice(), term) {
        return ty;
    }
    let ty = output::write_type(terms, term);
    header.push((term, ty));
    ty
}

#[never_panics]
fn chosen(header: &[(TermId, Ty)], term: TermId) -> Option<Ty>
    ensures { result ≡ chosen_in header.now term }
{
    let mut rest = header;
    while let Some((first, later)) = rest.split_first() {
        if first.0 == term {
            return Some(first.1);
        }
        rest = later;
    }
    None
}

#[never_panics]
fn parameter_types(
    store: &Store<'_>,
    terms: &mut Terms<'_>,
    header: &mut Vec<(TermId, Ty)>,
    code: &Code,
) -> Vec<Ty>
    requires { CanShow store.now terms.old code.now }
    ensures {
        Chooses terms.old terms.new header.old header.new
          (parameter_terms (written_in (tables_of store.now) (code_of code.now)))
          result
    }
{
    let mut types = Vec::with_capacity(code.parameter_count as usize);
    for position in 0..code.parameter_count {
        let term = type_at(store, code, position);
        types.push(choose(terms, header, term));
    }
    types
}

#[never_panics]
fn type_at(store: &Store<'_>, code: &Code, position: u32) -> TermId
    requires { HasRow store.now code.now position }
    ensures { result ≡ (get_or (rows_of store.now code.now) position blank).ty }
{
    row_at(store, code, position).ty
}

#[never_panics]
fn note_list(store: &Store<'_>, terms: &mut Terms<'_>, start: u32, count: u32)
    requires {
        IsListed store.now start count × CanNoteAll terms.old (slice store.now.lists start count)
    }
    ensures { Notes terms.old terms.new (slice store.now.lists start count) }
{
    for index in 0..count {
        note(terms, store.lists.item(start + index));
    }
}

#[never_panics]
fn note_rows(store: &Store<'_>, terms: &mut Terms<'_>, code: &Code)
    requires { CanShow store.now terms.old code.now }
    ensures {
        Notes terms.old terms.new
          (gather (terms_of_row (tables_of store.now)) (rows_of store.now code.now))
    }
{
    for position in 0..code.instructions.len {
        let row = row_at(store, code, position);
        note_row(store, terms, row);
    }
}

/// A constant's type is a scalar, which needs no term.
#[inline]
#[never_panics]
fn note_row(store: &Store<'_>, terms: &mut Terms<'_>, row: Instruction)
    requires { CanNoteRow store.now terms.old row }
    ensures { Notes terms.old terms.new (terms_of_row (tables_of store.now) (instruction_of row)) }
{
    note_value(terms, row);
    note_own(terms, row);
    note_leaf(store, terms, row);
}

#[inline]
#[never_panics]
fn note_value(terms: &mut Terms<'_>, row: Instruction)
    requires {
        HasTable terms.old × (can_be_read (op_of row.op) ≡ true → HasValue terms.old row.ty)
    }
    ensures { Notes terms.old terms.new (value_type (instruction_of row)) }
{
    if gives_value(row.op) {
        note(terms, row.ty);
    }
}

#[inline]
#[never_panics]
fn gives_value(op: Op) -> bool
    ensures { result ≡ can_be_read (op_of op) }
{
    match op {
        Op::Nothing | Op::Set | Op::Store => false,
        Op::EndStorage | Op::Block | Op::EndBlock | Op::Loop | Op::EndLoop => false,
        Op::Switch | Op::Case | Op::EndSwitch => false,
        Op::Exit | Op::Return | Op::Abort(_) | Op::Unreachable => false,
        _ => true,
    }
}

#[inline]
#[never_panics]
fn note_own(terms: &mut Terms<'_>, row: Instruction)
    requires { HasTable terms.old × (names_type (op_of row.op) ≡ true → HasValue terms.old row.c) }
    ensures { Notes terms.old terms.new (own_term (instruction_of row)) }
{
    if names_type(row.op) {
        note(terms, row.c);
    }
}

#[inline]
#[never_panics]
fn names_type(op: Op) -> bool
    ensures { result ≡ names_type (op_of op) }
{
    match op {
        Op::SizeOf | Op::AlignOf | Op::ConstValue | Op::Unary(_) | Op::Binary(_) => true,
        Op::Cast | Op::TruncatingCast | Op::Field | Op::Element | Op::Further => true,
        Op::Load | Op::VariantAt | Op::Store | Op::Storage => true,
        _ => false,
    }
}

#[inline]
#[never_panics]
fn note_leaf(store: &Store<'_>, terms: &mut Terms<'_>, row: Instruction)
    requires { CanNoteRow store.now terms.old row }
    ensures { Notes terms.old terms.new (leaf_terms (tables_of store.now) (instruction_of row)) }
{
    let Op::Other = row.op else {
        return;
    };
    let count = leaf_of(store, row).term_count;
    note_list(store, terms, row.a + row.b, count);
}
