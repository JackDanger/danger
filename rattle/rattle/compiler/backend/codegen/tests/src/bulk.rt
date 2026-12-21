// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Name};
use codegen::{Declarations, Header, Named, Neighbors, Unit, compile_piece};
use limits::CompilationConfig;
use mir::{
    BodyBuf, BulkOp, Entry, Function, Generics, IntTy, List, Operand, PackedFunction, Statement,
    Term, TermBuf, Ty,
};
use pool::Pool;

const BYTE: Ty = Ty::Int(IntTy::U8);

const ORDERING: Ty = Ty::Int(IntTy::I8);

#[derive(Drop)]
struct Alone(Declarations);

impl Neighbors for Alone {
    #[never_panics]
    fn declarations(&self) -> &Declarations {
        &self.0
    }

    #[never_panics]
    fn callees(&self, _unit: &Unit) -> &[ItemId] {
        &[]
    }

    #[never_panics]
    fn header(&self, _id: ItemId) -> Option<&Header> {
        None
    }
}

/// The types of the second operand and of the result.
fn types_of(op: BulkOp) -> (Ty, Ty) {
    match op {
        BulkOp::FillBytes => (BYTE, Ty::Unit),
        BulkOp::CompareBytes => (Ty::NonNull, ORDERING),
        _ => (Ty::NonNull, Ty::Unit),
    }
}

fn compiles(terms: &TermBuf, locals: &[Ty], op: BulkOp, operands: &[Operand]) -> bool {
    let mut body = BodyBuf::new();
    body.push(&Statement::Bulk(3, op, List::new(operands)));
    let packed = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[]),
        result: Ty::Unit,
        variables: List::new(locals),
        entry: Entry::Start,
        body: body.as_body(),
    });
    let function = Named::new(ItemId::root("f"), Name::new("f"), packed);

    let neighbors = Alone(Declarations::new(&[], CompilationConfig::default(), &Pool::new(1)));
    compile_piece(&Unit::new(vec![function], Vec::new()), &neighbors).is_ok()
}

/// With locals, with constants, and with locals whose types are terms.
fn compiles_each_way(op: BulkOp) -> bool {
    let (second, result) = types_of(op);
    let plain = [Ty::NonNull, second, Ty::Usize, result];
    let locals = [Operand::Copy(0), Operand::Copy(1), Operand::Copy(2)];
    let constants = [
        Operand::Constant(Ty::NonNull, 8),
        Operand::Constant(second, 8),
        Operand::Constant(Ty::Usize, 0),
    ];

    let mut terms = TermBuf::new();
    let named = [
        Ty::Term(terms.push(&Term::Type(Ty::NonNull))),
        Ty::Term(terms.push(&Term::Type(second))),
        Ty::Term(terms.push(&Term::Type(Ty::Usize))),
        Ty::Term(terms.push(&Term::Type(result))),
    ];
    compiles(&terms, &plain, op, &locals)
        && compiles(&terms, &plain, op, &constants)
        && compiles(&terms, &named, op, &locals)
}

#[test]
fn a_proved_build_has_every_bulk_operation() {
    assert!(compiles_each_way(BulkOp::CopyNonoverlapping));
    assert!(compiles_each_way(BulkOp::CopyBytes));
    assert!(compiles_each_way(BulkOp::FillBytes));
    assert!(compiles_each_way(BulkOp::CompareBytes));
}
