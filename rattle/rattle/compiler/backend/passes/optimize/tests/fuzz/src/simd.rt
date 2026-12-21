// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tiny functions on vectors of bytes, each generic in the number of lanes.

use base::{ItemId, Name};
use mir::BinaryOp::*;
use mir::Mode::{Saturating, Strict, Wrapping};
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, BodyBuf, Declaration, Entry, Format, Function, FunctionRef, GenericArg, Generics,
    Impl, IntTy, List, Mask, Method, Operand, PackedDeclaration, PackedFunction, Place, Repr,
    Rvalue, Statement, Term, TermBuf, TermIndex, Ty, TypeDefinition, VariantBuf, VectorOp,
};
use mir_library::{Declared, Defined, Hint, Source};

/// `struct Mask<const N>(Simd<i8, N>)` and `struct Wrap<const N>(Simd<u8, N>)`.
pub const MASK: u64 = 50;

pub const WRAP: u64 = 51;

/// `trait Lane { fn add<const N>; fn splat<const N>; }`, and its impl for bytes.
const LANE: u64 = 60;

pub const BYTE_LANE: u64 = 61;

pub const LOAD: u64 = 200;

pub const STORE: u64 = 201;

pub const SPLAT: u64 = 202;

pub const TO_BITMASK: u64 = 203;

pub const SELECT: u64 = 204;

pub const SUM: u64 = 205;

pub const GET: u64 = 206;

pub const SET: u64 = 207;

pub const FROM_ARRAY: u64 = 208;

pub const TO_ARRAY: u64 = 209;

pub const WRAPPED_ADD: u64 = 210;

pub const PROBE: u64 = 211;

pub const WIDEN: u64 = 212;

pub const THROUGH_FLOATS: u64 = 213;

/// These two are generic in the lanes' type, its impl of `Lane`, and the count.
pub const ANY_ADD: u64 = 214;

pub const ANY_SPLAT: u64 = 215;

/// One function for each of `OPERATORS`, and one for each of `COMPARISONS`.
pub const FIRST_OPERATOR: u64 = 220;

pub const FIRST_COMPARISON: u64 = 240;

pub const OPERATORS: [BinaryOp; 12] = [
    Add(Wrapping),
    Sub(Wrapping),
    Mul(Wrapping),
    Add(Saturating),
    Sub(Saturating),
    Shl(Wrapping),
    Shr(Wrapping),
    Min(Strict),
    Max(Strict),
    BitAnd,
    BitOr,
    BitXor,
];

pub const COMPARISONS: [BinaryOp; 6] = [BinaryOp::Eq, Ne, Lt, Le, Gt, Ge];

const BYTE: Ty = Ty::Int(IntTy::U8);

const WORD: Ty = Ty::Int(IntTy::U64);

const COUNT: TermIndex = 0;

const VECTOR: Ty = Ty::Term(2);

const ARRAY: Ty = Ty::Term(3);

const SIGNS: Ty = Ty::Term(5);

const MASKED: Ty = Ty::Term(6);

const WRAPPED: Ty = Ty::Term(7);

const WORDS: Ty = Ty::Term(9);

const FLOAT: Ty = Ty::Float(Format::Binary32);

const FLOATS: Ty = Ty::Term(11);

fn terms() -> TermBuf {
    let mut terms = TermBuf::new();
    terms.push(&Term::Type(BYTE));
    terms.push(&Term::Simd(1, COUNT));
    terms.push(&Term::Array(1, COUNT));
    terms.push(&Term::Type(Ty::Int(IntTy::I8)));
    terms.push(&Term::Simd(4, COUNT));
    terms.push(&Term::Named(ItemId::from_bits(MASK), List::new(&[COUNT])));
    terms.push(&Term::Named(ItemId::from_bits(WRAP), List::new(&[COUNT])));
    terms.push(&Term::Type(WORD));
    terms.push(&Term::Simd(8, COUNT));
    terms.push(&Term::Type(FLOAT));
    terms.push(&Term::Simd(10, COUNT));
    terms
}

pub fn declarations() -> Vec<Declared> {
    vec![
        declare(MASK, Ty::Int(IntTy::I8)),
        declare(WRAP, BYTE),
        byte_lane(),
    ]
}

fn byte_lane() -> Declared {
    let (mut terms, mut methods) = (TermBuf::new(), Vec::new());
    terms.push(&Term::Type(BYTE));
    for id in [FIRST_OPERATOR, SPLAT] {
        methods.push(Method {
            function: ItemId::from_bits(id),
            arguments: List::empty(),
        });
    }

    let declaration = PackedDeclaration::new(&Declaration::Impl(Impl {
        trait_id: ItemId::from_bits(LANE),
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parts: List::new(&[0]),
        constants: List::new(&[]),
        methods: List::new(&methods),
    }));
    Declared {
        id: ItemId::from_bits(BYTE_LANE),
        name: Name::new("impl"),
        declaration,
    }
}

fn declare(id: u64, lane: Ty) -> Declared {
    let (mut terms, mut variants) = (TermBuf::new(), VariantBuf::new());
    terms.push(&Term::Type(lane));
    terms.push(&Term::Simd(1, COUNT));
    variants.push(&List::new(&[Ty::Term(2)]));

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

pub fn functions() -> Vec<Defined> {
    let mut all = vec![
        load(),
        store(),
        one(
            SPLAT,
            &[BYTE],
            VECTOR,
            VectorOp::EachLane(Rvalue::Operand(Copy(0)))
        ),
        to_bitmask(),
        select(),
        one(
            SUM,
            &[VECTOR],
            BYTE,
            VectorOp::Fold(Add(Wrapping), Constant(BYTE, 0), Copy(0)),
        ),
        one(
            GET,
            &[VECTOR, Ty::Usize],
            BYTE,
            VectorOp::GetLane(Copy(0), Copy(1))
        ),
        one(
            SET,
            &[VECTOR, Ty::Usize, BYTE],
            VECTOR,
            VectorOp::SetLane(Copy(0), Copy(1), Copy(2)),
        ),
        one(FROM_ARRAY, &[ARRAY], VECTOR, VectorOp::FromArray(Copy(0))),
        one(TO_ARRAY, &[VECTOR], ARRAY, VectorOp::ToArray(Copy(0))),
        wrapped_add(),
        probe(),
        one(
            WIDEN,
            &[VECTOR],
            WORDS,
            VectorOp::EachLane(Rvalue::Cast(BYTE, WORD, Copy(0))),
        ),
        through_floats(),
        by_method(ANY_ADD, 0, &[Ty::Term(3), Ty::Term(3)]),
        by_method(ANY_SPLAT, 1, &[Ty::Term(0)]),
    ];
    for index in 0..OPERATORS.len() {
        let lane = Rvalue::Binary(OPERATORS[index], BYTE, Copy(0), Copy(1));
        all.push(one(
            FIRST_OPERATOR + index as u64,
            &[VECTOR, VECTOR],
            VECTOR,
            VectorOp::EachLane(lane),
        ));
    }
    for index in 0..COMPARISONS.len() {
        all.push(compare(index));
    }
    all
}

fn one(id: u64, parameters: &[Ty], output: Ty, op: VectorOp<'_>) -> Defined {
    let (mut body, value) = (BodyBuf::new(), parameters.len() as u32);
    body.push(&Statement::Vector(value, op));
    body.push(&Statement::Return(Copy(value)));
    define(id, parameters, output, &[output], &body)
}

fn load() -> Defined {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(1, Rvalue::Load(array_at(0))));
    body.push(&Statement::Vector(2, VectorOp::FromArray(Copy(1))));
    body.push(&Statement::Return(Copy(2)));
    define(LOAD, &[Ty::NonNull], VECTOR, &[ARRAY, VECTOR], &body)
}

fn store() -> Defined {
    let mut body = BodyBuf::new();
    body.push(&Statement::Vector(2, VectorOp::ToArray(Copy(1))));
    body.push(&Statement::Store(array_at(0), Copy(2)));
    body.push(&Statement::Return(Constant(Ty::Unit, 0)));
    define(STORE, &[Ty::NonNull, VECTOR], Ty::Unit, &[ARRAY], &body)
}

fn compare(index: usize) -> Defined {
    let test = Rvalue::Binary(COMPARISONS[index], BYTE, Copy(0), Copy(1));
    let mut body = BodyBuf::new();
    body.push(&Statement::Vector(2, VectorOp::AllOnesIf(test)));
    body.push(&Statement::Assign(
        3,
        Rvalue::Construct(MASKED, 0, List::new(&[Copy(2)])),
    ));
    body.push(&Statement::Return(Copy(3)));
    let id = FIRST_COMPARISON + index as u64;
    define(id, &[VECTOR, VECTOR], MASKED, &[SIGNS, MASKED], &body)
}

fn to_bitmask() -> Defined {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(1, Rvalue::Extract(Copy(0), 0, 0)));
    body.push(&Statement::Vector(2, VectorOp::ToBitmask(Copy(1))));
    body.push(&Statement::Return(Copy(2)));
    define(TO_BITMASK, &[MASKED], WORD, &[SIGNS, WORD], &body)
}

fn select() -> Defined {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(3, Rvalue::Extract(Copy(0), 0, 0)));
    body.push(&Statement::Vector(
        4,
        VectorOp::Select(Mask::TopBits(Copy(3)), Copy(1), Copy(2)),
    ));
    body.push(&Statement::Return(Copy(4)));
    let parameters = [MASKED, VECTOR, VECTOR];
    define(SELECT, &parameters, VECTOR, &[SIGNS, VECTOR], &body)
}

fn wrapped_add() -> Defined {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(2, Rvalue::Extract(Copy(0), 0, 0)));
    body.push(&Statement::Assign(3, Rvalue::Extract(Copy(1), 0, 0)));
    call(&mut body, 4, FIRST_OPERATOR, COUNT, &[Copy(2), Copy(3)]);
    body.push(&Statement::Assign(
        5,
        Rvalue::Construct(WRAPPED, 0, List::new(&[Copy(4)])),
    ));
    body.push(&Statement::Return(Copy(5)));
    let variables = [VECTOR, VECTOR, VECTOR, WRAPPED];
    define(WRAPPED_ADD, &[WRAPPED, WRAPPED], WRAPPED, &variables, &body)
}

fn through_floats() -> Defined {
    let mut body = BodyBuf::new();
    body.push(&Statement::Vector(
        1,
        VectorOp::EachLane(Rvalue::RoundingCast(Strict, BYTE, FLOAT, Copy(0))),
    ));
    body.push(&Statement::Vector(
        2,
        VectorOp::EachLane(Rvalue::SaturatingCast(FLOAT, BYTE, Copy(1))),
    ));
    body.push(&Statement::Return(Copy(2)));
    define(THROUGH_FLOATS, &[VECTOR], VECTOR, &[FLOATS, VECTOR], &body)
}

fn by_method(id: u64, method: u32, parameters: &[Ty]) -> Defined {
    let (mut terms, mut body, mut arguments) = (TermBuf::new(), BodyBuf::new(), Vec::new());
    terms.push(&Term::Simd(0, 2));
    for index in 0..parameters.len() {
        arguments.push(Copy(index as u32));
    }
    let value = parameters.len() as u32;
    body.push(&Statement::Call(
        value,
        FunctionRef::Method(
            GenericArg::Known(1),
            ItemId::from_bits(LANE),
            method,
            List::new(&[GenericArg::Known(2)]),
        ),
        List::new(&arguments),
    ));
    body.push(&Statement::Return(Copy(value)));

    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 3,
            terms: terms.as_list(),
        },
        parameters: List::new(parameters),
        result: Ty::Term(3),
        variables: List::new(&[Ty::Term(3)]),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: ItemId::from_bits(id),
        name: Name::new("simd"),
        header: None,
        source: Some(Source::new(function, Hint::INLINE)),
    }
}

/// Which of the bytes at a pointer are equal to a byte.
fn probe() -> Defined {
    let mut body = BodyBuf::new();
    call(&mut body, 2, LOAD, COUNT, &[Copy(0)]);
    call(&mut body, 3, SPLAT, COUNT, &[Copy(1)]);
    call(&mut body, 4, FIRST_COMPARISON, COUNT, &[Copy(2), Copy(3)]);
    call(&mut body, 5, TO_BITMASK, COUNT, &[Copy(4)]);
    body.push(&Statement::Return(Copy(5)));
    let variables = [VECTOR, VECTOR, MASKED, WORD];
    define(PROBE, &[Ty::NonNull, BYTE], WORD, &variables, &body)
}

/// A function that isn't generic, and probes this many bytes.
pub fn probe_of(id: u64, lanes: u64) -> Defined {
    let (mut terms, mut body) = (TermBuf::new(), BodyBuf::new());
    terms.push(&Term::Const(lanes));
    call(&mut body, 2, PROBE, 0, &[Copy(0), Copy(1)]);
    body.push(&Statement::Return(Copy(2)));

    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::NonNull, BYTE]),
        result: WORD,
        variables: List::new(&[WORD]),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: ItemId::from_bits(id),
        name: Name::new("probe_of"),
        header: None,
        source: Some(Source::new(function, Hint::UNMARKED)),
    }
}

/// Keeps a mask in storage, drops a vector, and adds through the trait.
pub fn sample(id: u64, lanes: u64) -> Defined {
    let (mut terms, mut body, mut inner) = (TermBuf::new(), BodyBuf::new(), BodyBuf::new());
    terms.push(&Term::Const(lanes));
    terms.push(&Term::FixedSimd(BYTE, lanes as u32));
    terms.push(&Term::Named(ItemId::from_bits(MASK), List::new(&[0])));
    terms.push(&Term::Type(BYTE));
    terms.push(&Term::Impl(ItemId::from_bits(BYTE_LANE), List::empty()));
    let (vector, mask) = (Ty::Term(1), Ty::Term(2));
    let generic = [
        GenericArg::Known(3),
        GenericArg::Known(4),
        GenericArg::Known(0),
    ];

    call(&mut inner, 3, LOAD, 0, &[Copy(0)]);
    call(&mut inner, 4, SPLAT, 0, &[Copy(1)]);
    inner.push(&Statement::Call(
        5,
        FunctionRef::Function(ItemId::from_bits(ANY_ADD), List::new(&generic)),
        List::new(&[Copy(3), Copy(4)]),
    ));
    call(&mut inner, 6, FIRST_COMPARISON, 0, &[Copy(5), Copy(4)]);
    inner.push(&Statement::Store(whole(2, mask), Copy(6)));
    call(&mut inner, 7, SPLAT, 0, &[Copy(1)]);
    inner.push(&Statement::Assign(8, Rvalue::Load(whole(2, mask))));
    call(&mut inner, 9, TO_BITMASK, 0, &[Copy(8)]);
    inner.push(&Statement::Return(Copy(9)));
    body.push(&Statement::WithStorage(2, mask, inner.as_body()));

    let variables = [
        Ty::NonNull,
        vector,
        vector,
        vector,
        mask,
        vector,
        mask,
        WORD,
    ];
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[Ty::NonNull, BYTE]),
        result: WORD,
        variables: List::new(&variables),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: ItemId::from_bits(id),
        name: Name::new("sample"),
        header: None,
        source: Some(Source::new(function, Hint::UNMARKED)),
    }
}

fn call(body: &mut BodyBuf, target: u32, id: u64, count: TermIndex, arguments: &[Operand]) {
    body.push(&Statement::Call(
        target,
        FunctionRef::Function(
            ItemId::from_bits(id),
            List::new(&[GenericArg::Known(count)]),
        ),
        List::new(arguments),
    ));
}

fn array_at<'a>(pointer: u32) -> Place<'a> {
    whole(pointer, ARRAY)
}

fn whole<'a>(pointer: u32, ty: Ty) -> Place<'a> {
    Place {
        pointer: Copy(pointer),
        ty,
        projections: List::empty(),
    }
}

fn define(id: u64, parameters: &[Ty], output: Ty, variables: &[Ty], body: &BodyBuf) -> Defined {
    let terms = terms();
    let function = PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 1,
            terms: terms.as_list(),
        },
        parameters: List::new(parameters),
        result: output,
        variables: List::new(variables),
        entry: Entry::Start,
        body: body.as_body(),
    });
    Defined {
        id: ItemId::from_bits(id),
        name: Name::new("simd"),
        header: None,
        source: Some(Source::new(function, Hint::INLINE)),
    }
}
