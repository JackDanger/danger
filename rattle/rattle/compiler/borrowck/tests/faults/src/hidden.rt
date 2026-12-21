// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What elaboration makes of the program's `hide`, before the real type is put in.

use base::{ItemId, Span};
use body::{Declaration, Function, Home, Operand, Site, Statement};
use expecting::{ExpectInInterner, ExpectInItems, ExpectInTable};
use scribe::Scribe;
use types::{Access, Head, IntTy, Interner, Item, ItemKind, Items, Lifetime, Scalar, Ty};

#[derive(Drop)]
pub struct Hidden {
    pub function: ItemId,
    pub body: Function,
    /// The returned type, with the real one as its field.
    pub local: Vec<Item>,
    pub witness: (ItemId, Ty),
}

impl Hidden {
    /// The real type is a reference with this lifetime.
    pub fn new(items: &Items, lifetime: Lifetime) -> Self {
        let function = ItemId::root("program").child("hide");
        let returned = *items.returned_types(function).first().expect("it hides");
        let show = ItemId::root("program").child("Show");
        let impls = items.impls_of_returned(returned);
        let promised = impls
            .iter()
            .find(|it| items.implemented_by(**it) == Some(show));

        let mut types = Interner::new(0);
        let shown = Head::Impl(impl_for_reference(items, show));
        let witness = types.intern(shown, &[Lifetime::Inferred], &[]);
        let real = byte_reference(&mut types, lifetime);
        let (from, opaque) = (types.finish(), items.get(returned));
        let mut table = opaque.table().clone();
        let witness = table.try_push_copy(&from, witness).expect("it fits");
        let field = table.try_push_copy(&from, real).expect("it fits");

        Hidden {
            function,
            body: body(items.get(function), returned),
            local: vec![opaque.with_field(table, field).expect("it is a type")],
            witness: (*promised.expect("it shows"), witness),
        }
    }
}

/// It returns its parameter.
fn body(function: &Item, returned: ItemId) -> Function {
    let (mut types, own) = (Interner::new(0), Lifetime::Declared(0));
    let parameter = byte_reference(&mut types, own);
    let result = types.intern(Head::Named(returned), &[own], &[]);

    let (mut builder, site) = (Scribe::new(), Site::at(Span::new(0, 0)));
    let byte = builder.declare(Declaration {
        site,
        ty: parameter,
        is_mutable: false,
        is_pinned: false,
        home: Home::InLocal,
    });
    builder.push(site, Statement::Return(Operand::Copy(byte)));
    builder.finish(types.finish(), function.generics().clone(), 1, result)
}

fn byte_reference(types: &mut Interner, lifetime: Lifetime) -> Ty {
    let byte = types.intern(Head::Scalar(Scalar::Int(IntTy::U8)), &[], &[]);
    types.intern(Head::Reference(Access::Shared), &[lifetime], &[byte])
}

fn impl_for_reference(items: &Items, wanted: ItemId) -> ItemId {
    for item in items.all() {
        if let ItemKind::Impl(it) = item.kind()
            && items.implemented_by(item.id()) == Some(wanted)
            && item.table().head(it.self_ty()) == Head::Reference(Access::Shared)
        {
            return item.id();
        }
    }
    panic!("the program has the impl")
}
