// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bodies that elaboration never makes, each beside the nearest good one.

use base::{ItemId, Span};
use body::{Declaration, Function, Home, Note, Operand, Rvalue, Site, Statement, Variable};
use expecting::ExpectInInterner;
use scribe::Scribe;
use types::{Access, Generics, Head, Interner, Lifetime, Scalar, Ty, Variance};

#[derive(Clone, Copy)]
pub enum Case {
    Borrows,
    Drops,
    LeavesScope,
    Assigns,
    Ascribes,
    Casts,
    Dereferences,
}

pub const CASES: [(&str, Case); 7] = [
    ("a borrow of a temporary in a local", Case::Borrows),
    ("a drop of a temporary in a local", Case::Drops),
    ("a variable out of its scope", Case::LeavesScope),
    ("a value with too few lifetimes", Case::Assigns),
    ("a written lifetime that the place lacks", Case::Ascribes),
    ("a cast to a pointer of another shape", Case::Casts),
    ("a step through what is no pointer", Case::Dereferences),
];

/// Its parameters are a `&'static bool`, a `bool` and a `fn(&bool)`, and it has one variable more.
pub fn body(case: Case, is_good: bool, drop_trait: ItemId) -> Function {
    let mut types = Interner::new(0);
    let unit = types.intern(Head::Scalar(Scalar::Unit), &[], &[]);
    let flag = types.intern(Head::Scalar(Scalar::Bool), &[], &[]);
    let forever = reference(&mut types, Lifetime::Static, flag);
    let lent = reference(&mut types, Lifetime::Inferred, flag);
    let bound = Lifetime::HigherRanked { depth: 0, index: 0 };
    let taken = reference(&mut types, bound, flag);
    let pointer = Head::Function {
        binds: 1,
        is_unsafe: false,
    };
    let takes_one = types.intern(pointer, &[], &[unit, taken]);
    let drops = types.intern(Head::BuiltIn(drop_trait), &[], &[forever]);

    let ty = match case {
        Case::Borrows => reference(&mut types, Lifetime::Inferred, lent),
        Case::Assigns if !is_good => types.intern(Head::Tuple, &[], &[lent, lent]),
        Case::Casts if !is_good => types.intern(pointer, &[], &[unit, taken, taken]),
        Case::Casts => takes_one,
        Case::Dereferences => flag,
        _ => lent,
    };
    let is_stored = is_good && matches!(case, Case::Borrows | Case::Drops);

    let mut builder = Scribe::new();
    let first = declare(&mut builder, forever, is_stored);
    let second = declare(&mut builder, flag, false);
    let third = declare(&mut builder, takes_one, false);
    let variable = declare(&mut builder, ty, false);
    let (of_first, of_second) = (builder.place_of(first), builder.place_of(second));
    let chosen = if is_good { of_first } else { of_second };

    let statement = match case {
        Case::Borrows => Statement::Assign(variable, Rvalue::Borrow(Access::Shared, of_first)),
        Case::Drops => Statement::Drop(of_first, drops),
        Case::LeavesScope | Case::Assigns => {
            Statement::Assign(variable, Rvalue::Operand(Operand::Copy(first)))
        }
        Case::Ascribes => Statement::Note(Note::Ascribe(chosen, Variance::Covariant, lent)),
        Case::Casts => Statement::Assign(variable, Rvalue::Cast(Operand::Copy(third))),
        Case::Dereferences => {
            let pointee = builder.step(chosen, body::Step::Deref, flag);
            Statement::Assign(variable, Rvalue::Read(pointee))
        }
    };
    let (site, declared) = (Site::at(Span::new(0, 0)), [variable]);
    let is_declared = is_good || !matches!(case, Case::LeavesScope);
    builder.begin_scope(site);
    builder.push(site, statement);
    builder.end_scope(if is_declared { &declared } else { &[] });
    builder.push(site, Statement::Return(Operand::Constant(unit, 0)));

    let generics = Generics::new(Vec::new(), Vec::new(), Vec::new(), Vec::new(), 0);
    builder.finish(types.finish(), generics, 3, unit)
}

fn reference(types: &mut Interner, lifetime: Lifetime, pointee: Ty) -> Ty {
    types.intern(Head::Reference(Access::Shared), &[lifetime], &[pointee])
}

fn declare(builder: &mut Scribe, ty: Ty, is_stored: bool) -> Variable {
    builder.declare(Declaration {
        site: Site::at(Span::new(0, 0)),
        ty,
        is_mutable: false,
        is_pinned: false,
        home: if is_stored {
            Home::OnStack
        } else {
            Home::InLocal
        },
    })
}
