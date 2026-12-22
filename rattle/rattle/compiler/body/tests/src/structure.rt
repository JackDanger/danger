// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::{ItemId, Span};
use body::{
    Callee, Declaration, Home, Operand, Place, Ranged, Rvalue, Site, Statement, Step, Variable,
    is_structured,
};
use expecting::ExpectInInterner;
use scribe::Scribe;
use types::{Generics, Head, IntTy, Interner, Items, Lifetime, Scalar, Ty, View};

#[derive(Drop)]
struct Sketch {
    builder: Scribe,
    types: Interner,
    word: Ty,
    variables: Vec<Variable>,
}

impl Sketch {
    fn new() -> Self {
        let mut types = Interner::new(0);
        let word = types.intern(Head::Scalar(Scalar::Int(IntTy::Usize)), &[], &[]);
        let mut builder = Scribe::new();
        builder.begin_scope(Site::at(Span::new(0, 0)));
        Sketch {
            builder,
            types,
            word,
            variables: Vec::new(),
        }
    }

    fn declare(&mut self, ty: Ty, home: Home) -> (Variable, Place) {
        let variable = self.builder.declare(Declaration {
            site: Site::at(Span::new(0, 0)),
            ty,
            is_mutable: true,
            is_pinned: false,
            home,
        });
        self.variables.push(variable);
        (variable, self.builder.place_of(variable))
    }

    fn push(&mut self, statement: Statement) {
        self.builder.push(Site::at(Span::new(0, 0)), statement);
    }

    fn passes(mut self, may_await: bool) -> bool {
        self.builder.end_scope(&self.variables);
        let generics = Generics::new(Vec::new(), Vec::new(), Vec::new(), Vec::new(), 0);
        let types = std::mem::replace(&mut self.types, Interner::new(0));
        let function = self.builder.finish(types.finish(), generics, 0, self.word);
        let (items, ranged) = (
            Items::new(),
            Ranged::new(&function).expect("it is in range"),
        );
        is_structured(View::new(&items, &[]), ranged, may_await)
    }
}

/// It uses a field of a field of a variable with this home.
fn with_inner_field(home: Home, writes: bool) -> bool {
    let mut it = Sketch::new();
    let word = it.word;
    let inner = it.types.intern(Head::Tuple, &[], &[word]);
    let outer = it.types.intern(Head::Tuple, &[], &[inner]);
    let ((x, _), (_, whole)) = (it.declare(word, Home::InLocal), it.declare(outer, home));
    let first = it.builder.step(whole, Step::Field(0), inner);
    if writes {
        it.push(Statement::Write(first, Operand::Copy(x)));
    } else {
        let second = it.builder.step(first, Step::Field(0), word);
        it.push(Statement::Assign(x, Rvalue::Read(second)));
    }
    it.passes(false)
}

#[test]
fn a_local_is_only_read_and_one_field_deep() {
    for writes in [false, true] {
        assert!(with_inner_field(Home::OnStack, writes));
        assert!(!with_inner_field(Home::InLocal, writes));
    }
}

#[test]
fn an_element_has_no_flag() {
    let mut it = Sketch::new();
    let word = it.word;
    let count = it.types.intern(Head::Number(2), &[], &[]);
    let array = it.types.intern(Head::Array, &[], &[word, count]);
    let (index, _) = it.declare(word, Home::InLocal);
    let (_, whole) = it.declare(array, Home::OnStack);
    let element = it.builder.step(whole, Step::Element(index), word);
    it.builder.flag(element);
    assert!(!it.passes(false));
}

#[test]
fn only_a_coroutine_has_a_frame() {
    for may_await in [false, true] {
        let mut it = Sketch::new();
        let word = it.word;
        it.declare(word, Home::InFrame);
        assert!(it.passes(may_await) == may_await);
    }
}

#[test]
fn a_type_of_inference_is_refused() {
    let mut it = Sketch::new();
    it.types.intern(Head::Unknown(0), &[], &[]);
    assert!(!it.passes(false));
}

/// It makes a bundle for a `dyn First + Second`, and calls `Second` through this part.
fn with_bundle(is_swapped: bool, part: u32) -> bool {
    let mut it = Sketch::new();
    let word = it.word;
    let (first, second) = (ItemId::root("First"), ItemId::root("Second"));
    let bounds = [
        it.types.intern(
            Head::Bound {
                trait_id: first,
                binds: 0,
                has_self: false,
            },
            &[],
            &[],
        ),
        it.types.intern(
            Head::Bound {
                trait_id: second,
                binds: 0,
                has_self: false,
            },
            &[],
            &[],
        ),
    ];
    let (one, other) = if is_swapped {
        (second, first)
    } else {
        (first, second)
    };
    let parts = [
        word,
        it.types.intern(Head::BuiltIn(one), &[], &[word]),
        it.types.intern(Head::BuiltIn(other), &[], &[word]),
    ];
    let object = it.types.intern(Head::Dyn, &[Lifetime::Inferred], &bounds);
    let bundle = it.types.intern(Head::DynTable, &[], &parts);
    let named = Head::Named(ItemId::root("Wide"));
    let table = it.types.intern(named, &[], &[word, object]);
    let pointer = it.types.intern(named, &[], &[object]);
    let ((x, _), (receiver, _)) = (
        it.declare(table, Home::InLocal),
        it.declare(pointer, Home::InLocal),
    );
    let markers = it.builder.types(&[]);
    it.push(Statement::Assign(x, Rvalue::ToTable(bundle, markers)));
    let arguments = it.builder.arguments(&[], &[]);
    let callee = it.builder.callee(Callee::DynMethod {
        in_part: Some(part),
        trait_id: second,
        index: 0,
        arguments,
    });
    let operands = it.builder.operands(&[Operand::Copy(receiver)]);
    it.push(Statement::Call(x, callee, operands));
    it.passes(false)
}

#[test]
fn a_bundle_has_the_order_of_the_bounds() {
    assert!(with_bundle(false, 2));
    assert!(!with_bundle(true, 2));
    assert!(!with_bundle(false, 1));
}

/// It makes a bundle for a `dyn Of<u8> + Of<u16>`.
fn with_one_trait_twice(is_swapped: bool) -> bool {
    let mut it = Sketch::new();
    let (word, trait_id) = (it.word, ItemId::root("Of"));
    let narrow = it
        .types
        .intern(Head::Scalar(Scalar::Int(IntTy::U8)), &[], &[]);
    let wide = it
        .types
        .intern(Head::Scalar(Scalar::Int(IntTy::U16)), &[], &[]);
    let bound = Head::Bound {
        trait_id,
        binds: 0,
        has_self: false,
    };
    let bounds = [
        it.types.intern(bound, &[], &[narrow]),
        it.types.intern(bound, &[], &[wide]),
    ];
    let (one, other) = if is_swapped {
        (wide, narrow)
    } else {
        (narrow, wide)
    };
    let parts = [
        word,
        it.types.intern(Head::BuiltIn(trait_id), &[], &[word, one]),
        it.types
            .intern(Head::BuiltIn(trait_id), &[], &[word, other]),
    ];
    let object = it.types.intern(Head::Dyn, &[Lifetime::Inferred], &bounds);
    let bundle = it.types.intern(Head::DynTable, &[], &parts);
    let named = Head::Named(ItemId::root("Table"));
    let table = it.types.intern(named, &[], &[word, object]);
    let (x, _) = it.declare(table, Home::InLocal);
    let markers = it.builder.types(&[]);
    it.push(Statement::Assign(x, Rvalue::ToTable(bundle, markers)));
    it.passes(false)
}

#[test]
fn a_table_is_for_its_whole_bound() {
    assert!(with_one_trait_twice(false));
    assert!(!with_one_trait_twice(true));
}
