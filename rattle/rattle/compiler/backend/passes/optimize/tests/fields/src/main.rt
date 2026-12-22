// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A struct has a layout even if an empty field names a vector with too many lanes to write down.
//! The optimizer leaves its storage in memory, and doesn't refuse the function.

use base::{ItemId, Name};
use interpreter::{Options, Program};
use limits::CompilationConfig;
use mir::Operand::Copy;
use mir::{
    Body, BodyBuf, Declaration, Entry, Function, Generics, IntTy, List, Local, PackedDeclaration,
    PackedFunction, Place, Projection, Repr, Rvalue, Statement, Term, TermBuf, Ty, TypeDefinition,
    VariantBuf,
};
use mir_library::{Bodies, Declared, Defined, Hint, Library, Source};
use mir_optimizer::Budget;
use pool::Pool;
use rewritten::{count_refused, optimize};

const BYTE: Ty = Ty::Int(IntTy::U8);

const MARKER: u64 = 1;

const WIDE: u64 = 2;

const MAIN: u64 = 3;

fn main() {
    let pool = Pool::new(1);
    let main = ItemId::from_bits(MAIN);
    for lanes in [16, 1 << 32] {
        let crates = vec![program(lanes)];
        let library = Library::new(&crates, CompilationConfig::default());
        let refused = count_refused(main, &crates[0], &library, Budget::large(), &pool);
        let optimized = optimize(main, &crates[0], &library, Budget::large(), &pool);
        println!("{lanes} lanes: {refused} refused");
        report("before", &crates[0]);
        report("after", &optimized);
    }
}

fn report(name: &str, bodies: &Bodies) {
    let mut program = Program::new(CompilationConfig::default());
    for it in bodies.declarations() {
        program.add_declaration(it.id, it.declaration.clone());
    }
    let own = &bodies.functions()[0];
    let function = &own.source.as_ref().expect("it has a body").function;
    program.add_function(own.id, own.name.as_str(), function.clone());

    let mut stores = 0;
    for statement in function.get().body {
        if let Statement::WithStorage(_, _, inner) = statement {
            stores += count_stores(inner);
        }
    }
    let run = program.run(own.id, &[7], &Options::new());
    println!("  {name}: {stores} stored in memory, {run}");
}

/// Storage that is promoted keeps its room, but nothing is stored there.
fn count_stores(body: Body<'_>) -> u32 {
    let mut stores = 0;
    for statement in body {
        if let Statement::Store(..) = statement {
            stores += 1;
        }
    }
    stores
}

/// `struct Marker<T>;` and `struct Wide<const N>(u8, Marker<Simd<u8, N>>);`
fn program(lanes: u64) -> Bodies {
    let mut terms = TermBuf::new();
    terms.push(&Term::Type(BYTE));
    terms.push(&Term::Simd(1, 0));
    terms.push(&Term::Named(ItemId::from_bits(MARKER), List::new(&[2])));
    let declarations = vec![
        declare(MARKER, &TermBuf::new(), &[]),
        declare(WIDE, &terms, &[BYTE, Ty::Term(3)]),
    ];
    Bodies::new(vec![through_storage(lanes)], declarations, Vec::new())
}

/// A struct with one generic parameter.
fn declare(id: u64, terms: &TermBuf, fields: &[Ty]) -> Declared {
    let mut variants = VariantBuf::new();
    variants.push(&List::new(fields));
    let declaration = PackedDeclaration::new(&Declaration::Type(TypeDefinition {
        generics: Generics {
            parameter_count: 1,
            terms: terms.as_list(),
        },
        variants: variants.as_list(),
        repr: Repr::default(),
        hides_niche: false,
    }));
    Declared {
        id: ItemId::from_bits(id),
        name: Name::new("type"),
        declaration,
    }
}

/// Stores its argument in the first field of a `Wide`, and returns what it loads from there.
fn through_storage(lanes: u64) -> Defined {
    let mut terms = TermBuf::new();
    terms.push(&Term::Const(lanes));
    terms.push(&Term::Named(ItemId::from_bits(WIDE), List::new(&[0])));

    let (argument, pointer, loaded) = (0, 1, 2);
    let steps = [Projection::Field(0, 0)];
    let mut inner = BodyBuf::new();
    inner.push(&Statement::Store(at(pointer, &steps), Copy(argument)));
    inner.push(&Statement::Assign(loaded, Rvalue::Load(at(pointer, &steps))));
    inner.push(&Statement::Return(Copy(loaded)));
    let mut body = BodyBuf::new();
    body.push(&Statement::WithStorage(pointer, Ty::Term(1), inner.as_body()));

    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[BYTE]),
        result: BYTE,
        variables: List::new(&[Ty::NonNull, BYTE]),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: ItemId::from_bits(MAIN),
        name: Name::new("main"),
        header: None,
        source: Some(Source::new(function, Hint::INLINE)),
    }
}

fn at(pointer: Local, steps: &[Projection]) -> Place<'_> {
    Place {
        pointer: Copy(pointer),
        ty: Ty::Term(1),
        projections: List::new(steps),
    }
}
