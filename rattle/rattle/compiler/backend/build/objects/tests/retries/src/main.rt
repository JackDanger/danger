// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Prints what the tries at an object give up, in order. The executables go in the folder that the
//! argument names, and each returns the sum of the sizes that it asks for.

use backend::GivenUp;
use base::{ItemId, Name};
use codegen::{BuildError, link_program, runtime_config};
use limits::CompilationConfig;
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, BodyBuf, Declaration, Entry, Function, FunctionRef, GenericArg, Generics, IntTy,
    List, Mode, PackedDeclaration, PackedFunction, Repr, Rvalue, Statement, Term, TermBuf, Ty,
    TypeDefinition,
};
use mir_library::{Bodies, Declared, Defined, Hint, Source};
use objects::{Compiled, DEFAULT_FUEL, Policy};
use pool::Pool;

const BYTE: Ty = Ty::Int(IntTy::U8);

/// The specializer hashes a struct with this id as it does `u8`, so copies for the two get one id.
const TWIN: u64 = (5 << 23) ^ 6;

/// The terms of every function that isn't generic, with sizes of 1, 8 and 2 bytes.
const NARROW: u32 = 0;

const WIDE: u32 = 1;

const OTHER: u32 = 2;

#[derive(Clone, Copy)]
enum Step {
    /// Adds `size` at this term.
    Call(u32),
    /// The same through a pointer, which exposes it.
    Point(u32),
    /// Adds what the function `later` gives.
    Later,
    /// Calls a generic function that no crate has.
    Absent,
}

use Step::{Absent, Call, Later, Point};

/// A name, whether exposed copies are bought at first, and the bodies of `main` and `later`.
const CASES: [(&str, bool, &[Step], &[Step]); 7] = [
    ("no_clash", true, &[Call(WIDE), Point(OTHER)], &[]),
    ("calls", true, &[Call(NARROW), Call(WIDE)], &[]),
    ("pointers", true, &[Point(NARROW), Point(WIDE)], &[]),
    (
        "pointers_not_bought",
        false,
        &[Point(NARROW), Point(WIDE)],
        &[],
    ),
    (
        "pointer_first",
        true,
        &[Point(OTHER), Call(NARROW), Call(WIDE)],
        &[],
    ),
    (
        "pointer_later",
        true,
        &[Call(NARROW), Call(WIDE), Later],
        &[Point(OTHER)],
    ),
    ("absent", true, &[Point(OTHER), Absent], &[]),
];

fn id(name: &str) -> ItemId {
    ItemId::root("app").child(name)
}

fn defined(name: &str, generics: Generics<'_>, parameters: &[Ty], body: &BodyBuf) -> Defined {
    let mut function = Function {
        generics,
        parameters: List::new(parameters),
        result: BYTE,
        variables: List::new(&[BYTE, BYTE, Ty::NonNull, Ty::Usize]),
        entry: Entry::Start,
        body: body.as_body(),
    };
    let whole = PackedFunction::new(&function);
    function.generics.terms = List::empty();
    (function.variables, function.body) = (List::empty(), mir::Body::empty());
    Defined {
        id: id(name),
        name: Name::new(&format!("app::{name}")),
        header: Some(PackedFunction::new(&function)),
        source: Some(Source::new(whole, Hint::NEVER)),
    }
}

fn parameters(count: u32) -> Generics<'static> {
    Generics {
        parameter_count: count,
        terms: List::empty(),
    }
}

/// `fn size<T>() -> u8`
fn size() -> Defined {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(3, Rvalue::SizeOf(Ty::Term(0))));
    body.push(&Statement::Assign(0, Rvalue::TruncatingCast(Ty::Usize, BYTE, Copy(3))));
    body.push(&Statement::Return(Copy(0)));
    defined("size", parameters(1), &[], &body)
}

/// `fn apply(it: fn() -> u8) -> u8`
fn apply() -> Defined {
    let mut body = BodyBuf::new();
    body.push(&Statement::Call(1, FunctionRef::Indirect(Copy(0)), List::empty()));
    body.push(&Statement::Return(Copy(1)));
    defined("apply", parameters(0), &[Ty::NonNull], &body)
}

fn adding(name: &str, steps: &[Step]) -> Defined {
    let (mut terms, mut body) = (TermBuf::new(), BodyBuf::new());
    terms.push(&Term::Type(BYTE));
    terms.push(&Term::Named(ItemId::from_bits(TWIN), List::empty()));
    terms.push(&Term::Type(Ty::Int(IntTy::U16)));

    body.push(&Statement::Assign(0, Rvalue::Operand(Constant(BYTE, 0))));
    for &step in steps {
        let (callee, term) = match step {
            Call(term) | Point(term) => ("size", Some(term)),
            Later => ("later", None),
            Absent => ("absent", Some(OTHER)),
        };
        let arguments: Vec<GenericArg> = term.map(GenericArg::Known).into_iter().collect();
        let callee = FunctionRef::Function(id(callee), List::new(&arguments));
        if let Point(_) = step {
            body.push(&Statement::Assign(2, Rvalue::FunctionPointer(callee)));
            let apply = FunctionRef::Function(id("apply"), List::empty());
            body.push(&Statement::Call(1, apply, List::new(&[Copy(2)])));
        } else {
            body.push(&Statement::Call(1, callee, List::empty()));
        }
        let sum = Rvalue::Binary(BinaryOp::Add(Mode::Wrapping), BYTE, Copy(0), Copy(1));
        body.push(&Statement::Assign(0, sum));
    }
    body.push(&Statement::Return(Copy(0)));
    let generics = Generics {
        parameter_count: 0,
        terms: terms.as_list(),
    };
    defined(name, generics, &[], &body)
}

/// `struct Twin(u64)`
fn twin() -> Declared {
    let mut variants = mir::VariantBuf::new();
    variants.push(&List::new(&[Ty::Int(IntTy::U64)]));
    let definition = TypeDefinition {
        generics: parameters(0),
        variants: variants.as_list(),
        repr: Repr::default(),
        hides_niche: false,
    };
    Declared {
        id: ItemId::from_bits(TWIN),
        name: Name::new("app::Twin"),
        declaration: PackedDeclaration::new(&Declaration::Type(definition)),
    }
}

fn reason(error: &BuildError) -> &'static str {
    match error {
        BuildError::SameId(_) => "one id",
        BuildError::Missing(_) => "missing",
        _ => "another error",
    }
}

fn report(outcome: &Result<Compiled, BuildError>) -> String {
    let compiled = match outcome {
        Ok(compiled) => compiled,
        Err(error) => return format!("refused ({})", reason(error)),
    };
    let mut text = String::from("made");
    for retry in &compiled.retries {
        let without = match retry.without {
            GivenUp::ExposedCopies => "exposed copies",
            GivenUp::Specializing => "specializing",
            _ => "something else",
        };
        text.push_str(&format!(", without {without} ({})", reason(&retry.error)));
    }
    text
}

fn main() {
    let Some(folder) = std::env::args().nth(1) else {
        return;
    };
    let (alone, pools) = (Pool::new(1), [Pool::new(2), Pool::new(5)]);
    let limits = CompilationConfig::default();
    for (name, buys_exposed, first, later) in CASES {
        let functions = vec![adding("main", first), adding("later", later), apply(), size()];
        let own = [Bodies::new(functions, vec![twin()], Vec::new())];
        let policy = Policy {
            buys_exposed,
            ..Policy::new(DEFAULT_FUEL)
        };
        let compile = |pool: &Pool| objects::specialize_program(
            "app",
            &own,
            &[],
            policy,
            limits,
            pool,
        );

        let outcome = compile(&alone);
        let is_same = pools
            .iter()
            .all(|it| report(&compile(it)) == report(&outcome));
        println!("{name}: {}; the same on several threads {is_same}", report(&outcome));
        if let Ok(compiled) = outcome {
            let file = link_program(
                vec![compiled.object],
                "app",
                limits,
                runtime_config(),
                &alone,
            );
            let bytes = file.expect("it links").to_vec();
            std::fs::write(&format!("{folder}/{name}"), &bytes).expect("a folder to write to");
        }
    }
}
