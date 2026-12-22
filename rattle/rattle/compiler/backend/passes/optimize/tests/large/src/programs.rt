// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `main` passes its argument on to `large`, which is never inlined.

use base::{ItemId, Name};
use mir::Operand::{Constant, Copy};
use mir::{
    AllStatements, BinaryOp, BodyBuf, Declaration, Entry, Function, FunctionRef, GenericArg,
    Generics, IntTy, Intrinsic, List, Local, Mode, Operand, PackedDeclaration, PackedFunction,
    Place, Repr, Rvalue, Statement, Term, TermBuf, Ty, TypeDefinition, VariantBuf,
};
use mir_library::{Bodies, Declared, Defined, Hint, Source};

pub const MAIN: u64 = 1;

pub const LARGE: u64 = 2;

const IDENTITY: u64 = 3;

const SINK: u64 = 4;

const OPTION_ID: u64 = 5;

const WORD: Ty = Ty::Int(IntTy::U32);

/// `[u32; 1024]`
const ARRAY: Ty = Ty::Term(1);

/// `enum Option { None, Some([u32; 1024]) }`
const OPTION: Ty = Ty::Term(2);

pub fn written_size(bodies: &Bodies) -> usize {
    AllStatements::new(written(bodies).get().body).count()
}

pub fn written_locals(bodies: &Bodies) -> usize {
    written(bodies).get().variables.len()
}

fn written(bodies: &Bodies) -> &PackedFunction {
    let large = bodies
        .functions()
        .iter()
        .find(|it| it.id == ItemId::from_bits(LARGE));
    let source = large
        .and_then(|it| it.source.as_ref())
        .expect("it has a body");
    &source.function
}

pub fn straight(calls: u32) -> Bodies {
    let mut body = BodyBuf::new();
    for local in 0..calls {
        add_one(local + 1, local, &mut body);
    }
    body.push(&Statement::Return(Copy(calls)));
    let large = large(WORD, &vec![WORD; calls as usize], Entry::Start, &body);
    program(passes_argument(), large, Vec::new())
}

/// One local holds each value in turn. It calls itself until its argument is zero.
pub fn recursive(values: u32) -> Bodies {
    let (value, is_zero) = (1, 2);
    let (mut body, mut done, mut again) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    body.push(&Statement::Assign(value, Rvalue::Operand(Copy(0))));
    for step in 0..values {
        let mix = if step % 2 == 0 {
            BinaryOp::BitXor
        } else {
            BinaryOp::Mul(Mode::Wrapping)
        };
        let next = Rvalue::Binary(mix, WORD, Copy(value), Constant(WORD, 3));
        body.push(&Statement::Assign(value, next));
    }
    done.push(&Statement::Return(Copy(value)));
    let less = BinaryOp::Sub(Mode::Wrapping);
    let next = Rvalue::Binary(less, WORD, Copy(0), Constant(WORD, 1));
    again.push(&Statement::Assign(0, next));
    call(0, LARGE, Copy(0), &mut again);
    add_one(value, value, &mut again);
    let sum = Rvalue::Binary(BinaryOp::BitXor, WORD, Copy(value), Copy(0));
    again.push(&Statement::Assign(value, sum));
    again.push(&Statement::Return(Copy(value)));
    let test = Rvalue::Binary(BinaryOp::Eq, WORD, Copy(0), Constant(WORD, 0));
    body.push(&Statement::Assign(is_zero, test));
    body.push(&Statement::Cond(
        Copy(is_zero),
        done.as_body(),
        again.as_body(),
    ));
    let large = large(WORD, &[WORD, Ty::Bool], Entry::Start, &body);
    program(passes_argument(), large, Vec::new())
}

/// The calls are inside this many blocks.
pub fn nested(calls: u32, blocks: u32) -> Bodies {
    let mut body = BodyBuf::new();
    for local in 0..calls {
        add_one(local + 1, local, &mut body);
    }
    body.push(&Statement::Exit(0));
    for _ in 0..blocks {
        let mut outer = BodyBuf::new();
        outer.push_block(&mut body);
        body = outer;
    }
    body.push(&Statement::Return(Copy(calls)));
    let large = large(WORD, &vec![WORD; calls as usize], Entry::Start, &body);
    program(passes_argument(), large, Vec::new())
}

/// Its argument points to the tag. It counts the labels that it passes, up to 1,000 in a loop.
pub fn coroutine(labels: u32, loops: u32) -> Bodies {
    let (tag, count, is_done) = (1, 2, 3);
    let mut inner = BodyBuf::new();
    for label in 1..labels {
        inner.push(&Statement::Store(at(0), Copy(count)));
        inner.push(&Statement::Label(label));
        inner.push(&Statement::Assign(is_done + label, Rvalue::Load(at(0))));
        add_one(count, is_done + label, &mut inner);
    }
    let mut done = BodyBuf::new();
    done.push(&Statement::Return(Copy(count)));
    let test = Rvalue::Binary(BinaryOp::Lt, WORD, Constant(WORD, 1000), Copy(count));
    inner.push(&Statement::Assign(is_done, test));
    inner.push(&Statement::Cond(
        Copy(is_done),
        done.as_body(),
        BodyBuf::new().as_body(),
    ));
    for _ in 0..loops {
        let mut outer = BodyBuf::new();
        outer.push(&Statement::Loop(inner.as_body()));
        inner = outer;
    }

    let mut body = BodyBuf::new();
    body.push(&Statement::Label(0));
    body.push(&Statement::Assign(count, Rvalue::Load(at(0))));
    body.push_block(&mut inner);
    body.push(&Statement::Return(Copy(count)));
    let entry = Entry::Resume(at(0), tag, labels);
    let mut variables = vec![WORD, WORD, Ty::Bool];
    variables.resize(variables.len() + labels as usize, WORD);
    let large = large(Ty::NonNull, &variables, entry, &body);
    program(passes_pointer(), large, Vec::new())
}

/// Splitting the value would need a whole copy of it for each call, and so too large a frame.
pub fn passes_whole(uses: u32) -> Bodies {
    let (is_zero, array, value, variant, nothing) = (1, 2, 3, 4, 5);
    let (mut none, mut some, mut body) = (BodyBuf::new(), BodyBuf::new(), BodyBuf::new());
    none.push(&Statement::Assign(
        value,
        Rvalue::Construct(OPTION, 0, List::empty()),
    ));
    let repeat = Rvalue::Intrinsic(Intrinsic::Repeat(ARRAY), List::new(&[Copy(0)]));
    some.push(&Statement::Assign(array, repeat));
    some.push(&Statement::Assign(
        value,
        Rvalue::Construct(OPTION, 1, List::new(&[Copy(array)])),
    ));
    let test = Rvalue::Binary(BinaryOp::Eq, WORD, Copy(0), Constant(WORD, 0));
    body.push(&Statement::Assign(is_zero, test));
    body.push(&Statement::Cond(
        Copy(is_zero),
        none.as_body(),
        some.as_body(),
    ));
    for _ in 0..uses {
        call(nothing, SINK, Copy(value), &mut body);
    }
    body.push(&Statement::Assign(variant, Rvalue::VariantOf(Copy(value))));
    add_one(variant, variant, &mut body);
    body.push(&Statement::Return(Copy(variant)));

    let mut sink = BodyBuf::new();
    sink.push(&Statement::Return(Constant(Ty::Unit, 0)));
    let sink = closed(OPTION, Ty::Unit, &[], Entry::Start, &sink);
    let variables = [Ty::Bool, ARRAY, OPTION, WORD, Ty::Unit];
    let large = large(WORD, &variables, Entry::Start, &body);
    program(
        passes_argument(),
        large,
        vec![defined(SINK, sink, Hint::NEVER)],
    )
}

fn add_one(local: Local, from: Local, body: &mut BodyBuf) {
    let arguments = [GenericArg::Known(0)];
    let identity = FunctionRef::Function(ItemId::from_bits(IDENTITY), List::new(&arguments));
    body.push(&Statement::Call(local, identity, List::new(&[Copy(from)])));
    let sum = BinaryOp::Add(Mode::Wrapping);
    let more = Rvalue::Binary(sum, WORD, Copy(local), Constant(WORD, 1));
    body.push(&Statement::Assign(local, more));
}

fn call(target: Local, id: u64, argument: Operand, body: &mut BodyBuf) {
    let callee = FunctionRef::Function(ItemId::from_bits(id), List::empty());
    body.push(&Statement::Call(target, callee, List::new(&[argument])));
}

fn at<'a>(pointer: Local) -> Place<'a> {
    Place {
        pointer: Copy(pointer),
        ty: WORD,
        projections: List::empty(),
    }
}

fn passes_argument() -> BodyBuf {
    let mut body = BodyBuf::new();
    call(0, LARGE, Copy(0), &mut body);
    body.push(&Statement::Return(Copy(0)));
    body
}

fn passes_pointer() -> BodyBuf {
    let (mut inner, mut body) = (BodyBuf::new(), BodyBuf::new());
    inner.push(&Statement::Store(at(1), Copy(0)));
    call(0, LARGE, Copy(1), &mut inner);
    inner.push(&Statement::Return(Copy(0)));
    body.push(&Statement::WithStorage(1, WORD, inner.as_body()));
    body
}

fn large(parameter: Ty, variables: &[Ty], entry: Entry<'_>, body: &BodyBuf) -> Defined {
    let function = closed(parameter, WORD, variables, entry, body);
    defined(LARGE, function, Hint::NEVER)
}

fn program(main: BodyBuf, large: Defined, mut more: Vec<Defined>) -> Bodies {
    let main = closed(WORD, WORD, &[Ty::NonNull], Entry::Start, &main);
    more.push(defined(MAIN, main, Hint::NEVER));
    more.push(large);
    more.push(identity());
    Bodies::new(more, vec![option()], Vec::new())
}

fn closed(
    parameter: Ty,
    returned: Ty,
    variables: &[Ty],
    entry: Entry<'_>,
    body: &BodyBuf,
) -> PackedFunction {
    let mut terms = TermBuf::new();
    terms.push(&Term::Type(WORD));
    terms.push(&Term::FixedArray(WORD, 1024));
    terms.push(&Term::Named(ItemId::from_bits(OPTION_ID), List::empty()));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[parameter]),
        result: returned,
        variables: List::new(variables),
        entry,
        body: body.as_body(),
    })
}

fn identity() -> Defined {
    let mut body = BodyBuf::new();
    body.push(&Statement::Return(Copy(0)));
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 1,
            terms: List::empty(),
        },
        parameters: List::new(&[Ty::Term(0)]),
        result: Ty::Term(0),
        variables: List::empty(),
        entry: Entry::Start,
        body: body.as_body(),
    });
    defined(IDENTITY, function, Hint::INLINE)
}

fn option() -> Declared {
    let (mut terms, mut variants) = (TermBuf::new(), VariantBuf::new());
    terms.push(&Term::FixedArray(WORD, 1024));
    variants.push(&List::empty());
    variants.push(&List::new(&[Ty::Term(0)]));
    let declaration = PackedDeclaration::new(&Declaration::Type(TypeDefinition {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        variants: variants.as_list(),
        repr: Repr::default(),
        hides_niche: false,
    }));
    Declared {
        id: ItemId::from_bits(OPTION_ID),
        name: Name::new("Option"),
        declaration,
    }
}

fn defined(id: u64, function: PackedFunction, hint: Hint) -> Defined {
    Defined {
        id: ItemId::from_bits(id),
        name: Name::new("function"),
        header: None,
        source: Some(Source::new(function, hint)),
    }
}
