// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A computed value has `usize` where its type is written with one.
//!
//! ```text
//! struct Holder<F: Family>(F::Of<usize>);
//! struct Marker<T>;
//! impl Family for Same { type Of<T> = T; }
//! impl Family for Signed { type Of<T> = isize; }
//! impl Family for Marked { type Of<T> = Marker<T>; }
//! impl<F: Family> Family for Twice<F> { type Of<T> = F::Of<F::Of<T>>; }
//! impl<F: Family> Family for Doubled<F> { type Of<T> = F::Of<Both<T, T>>; }
//! ```

use crate::build::*;
use crate::generics::declare_impl;
use interpreter::{Options, Program};
use mir::{Constant, Declaration, List, PackedDeclaration, Term, TermIndex, Ty};

/// Its `Of<T>` is the last of these terms, and `T` comes after the impl's own parameters.
fn declare_family(program: &mut Program, name: &str, own: &[TermIndex], terms: &[Term<'_>]) {
    let (of, count) = (format!("{name}Of"), u32::from(!own.is_empty()));
    let witness = [Term::Impl(id(&of), List::new(own))];
    declare_impl(program, name, over(count, &witness), &[]);
    declare_impl(program, &of, over(count.saturating_add(1), terms), &[]);
}

fn linked(f: Code) -> Program {
    let mut program = link(vec![f]);
    let held = [
        Term::Part(0, 0),
        Term::Type(Ty::Usize),
        Term::Apply(1, List::new(&[2])),
        Term::Part(3, 0),
    ];
    declare_type(&mut program, "Holder", over(1, &held), &[&[Ty::Term(4)]]);
    declare_type(&mut program, "Marker", over(1, &[]), &[&[]]);

    declare_family(&mut program, "Same", &[], &[]);
    declare_family(&mut program, "Signed", &[], &[Term::Type(Ty::Isize)]);
    let marked = [Term::Named(id("Marker"), List::new(&[0]))];
    declare_family(&mut program, "Marked", &[], &marked);

    let twice = [
        Term::Part(0, 0),
        Term::Apply(2, List::new(&[1])),
        Term::Part(3, 0),
        Term::Apply(2, List::new(&[4])),
        Term::Part(5, 0),
    ];
    declare_family(&mut program, "Twice", &[0], &twice);

    let doubled = [
        Term::Part(0, 0),
        Term::Named(id("Both"), List::new(&[1, 1])),
        Term::Apply(2, List::new(&[3])),
        Term::Part(4, 0),
    ];
    declare_family(&mut program, "Doubled", &[0], &doubled);
    program
}

/// A `Holder` of the family `inner`, inside this many of `outer`.
fn holder(inner: &str, outer: &str, levels: u32) -> PackedDeclaration {
    let whole = Ty::Term(levels.saturating_add(1));
    let mut f = Code::new("main", whole);
    let mut family = f.witness(inner, &[]);
    for _ in 0..levels {
        family = f.witness(outer, &[family]);
    }
    f.named("Holder", &[family]);

    let (of, word) = (f.term(Term::Part(family, 0)), f.term(Term::Type(Ty::Usize)));
    let applied = f.term(Term::Apply(of, List::new(&[word])));
    let held = f.ty(Term::Part(applied, 0));
    let field = if inner == "Marked" {
        f.construct(held, 0, &[])
    } else {
        constant(held, 3)
    };
    let value = f.construct(whole, 0, &[field]);
    f.returns(value);

    let computed = linked(f).compute(id("main"), id("VALUE"), false, &Options::new());
    computed.value.ok().expect("it has no value")
}

fn holds(computed: &PackedDeclaration, expected: Ty) -> bool {
    if let Declaration::Static(item) = computed.get()
        && let Constant::Aggregate(_, _, mut fields) = item.initial
    {
        return matches!(fields.next(), Some(Constant::Scalar(ty, 3)) if ty == expected);
    }
    false
}

#[test]
fn a_word_comes_from_an_impl_or_an_argument() {
    assert!(holds(&holder("Signed", "Twice", 0), Ty::Isize));
    assert!(holds(&holder("Same", "Twice", 3), Ty::Usize));
}

#[test]
fn a_type_of_exponentially_many_parts_is_not_followed_to_its_end() {
    holder("Marked", "Doubled", 40);
}
