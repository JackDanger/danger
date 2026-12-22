// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A hash table's probe, from small functions that are generic in the number of lanes.

use base::{ItemId, Name};
use codegen::{Named, Unit};
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, BodyBuf, Declaration, Entry, Function, FunctionRef, GenericArg, Generics, Impl,
    IntTy, List, Method, MethodBuf, Mode, Operand, PackedDeclaration, PackedFunction, Place, Repr,
    Rvalue, Statement, Term, TermBuf, Ty, TypeDefinition, VariantBuf, VectorOp,
};

const BYTE: Ty = Ty::Int(IntTy::U8);

const WORD: Ty = Ty::Int(IntTy::U64);

// The terms of a function over a number of lanes, which is term 0.
const LANES: Ty = Ty::Term(2);

const ARRAY: Ty = Ty::Term(3);

const MASK: Ty = Ty::Term(4);

pub const SMALL: [&str; 6] = [
    "from_array",
    "splat",
    "equal",
    "to_bitmask",
    "byte_matches",
    "matches",
];

pub fn id(name: &str) -> ItemId {
    ItemId::root(name)
}

/// `main` returns 0.
pub fn program() -> Unit {
    let functions = vec![
        one_step("from_array", ARRAY, VectorOp::FromArray(Copy(0))),
        one_step("splat", BYTE, VectorOp::EachLane(Rvalue::Operand(Copy(0)))),
        equal(),
        to_bitmask(),
        byte_matches(),
        matches(),
        probe("probe", false),
        probe("probe_by_trait", true),
        main(),
    ];
    Unit::new(functions, vec![mask(), byte_lane()])
}

#[derive(Drop)]
struct Writer {
    parameter_count: u32,
    terms: TermBuf,
    body: BodyBuf,
}

impl Writer {
    fn new(parameter_count: u32) -> Writer {
        Writer {
            parameter_count,
            terms: TermBuf::new(),
            body: BodyBuf::new(),
        }
    }

    fn over_lanes() -> Writer {
        let mut it = Writer::new(1);
        it.add_lane_terms();
        it
    }

    fn for_sixteen() -> Writer {
        let mut it = Writer::new(0);
        it.terms.push(&Term::Const(16));
        it.add_lane_terms();
        it
    }

    fn add_lane_terms(&mut self) {
        self.terms.push(&Term::Type(BYTE));
        self.terms.push(&Term::Simd(1, 0));
        self.terms.push(&Term::Array(1, 0));
        self.terms.push(&Term::Named(id("Mask"), List::new(&[0])));
    }

    fn call(&mut self, target: u32, callee: &str, terms: &[u32], operands: &[Operand]) {
        let arguments: Vec<GenericArg> = terms.iter().map(|it| GenericArg::Known(*it)).collect();
        let callee = FunctionRef::Function(id(callee), List::new(&arguments));
        self.body
            .push(&Statement::Call(target, callee, List::new(operands)));
    }

    /// Returns the last variable.
    fn finish(mut self, name: &str, parameters: &[Ty], variables: &[Ty]) -> Named<PackedFunction> {
        let last = parameters.len() + variables.len() - 1;
        self.body.push(&Statement::Return(Copy(last as u32)));
        let packed = PackedFunction::new(&Function {
            generics: Generics {
                parameter_count: self.parameter_count,
                terms: self.terms.as_list(),
            },
            parameters: List::new(parameters),
            result: variables[variables.len() - 1],
            variables: List::new(variables),
            entry: Entry::Start,
            body: self.body.as_body(),
        });
        Named::new(id(name), Name::new(name), packed)
    }
}

fn one_step(name: &str, parameter: Ty, op: VectorOp<'_>) -> Named<PackedFunction> {
    let mut it = Writer::over_lanes();
    it.body.push(&Statement::Vector(1, op));
    it.finish(name, &[parameter], &[LANES])
}

fn equal() -> Named<PackedFunction> {
    let mut it = Writer::over_lanes();
    let test = Rvalue::Binary(BinaryOp::Eq, BYTE, Copy(0), Copy(1));
    it.body
        .push(&Statement::Vector(2, VectorOp::AllOnesIf(test)));
    let wrapped = Rvalue::Construct(MASK, 0, List::new(&[Copy(2)]));
    it.body.push(&Statement::Assign(3, wrapped));
    it.finish("equal", &[LANES, LANES], &[LANES, MASK])
}

fn to_bitmask() -> Named<PackedFunction> {
    let mut it = Writer::over_lanes();
    it.body
        .push(&Statement::Assign(1, Rvalue::Extract(Copy(0), 0, 0)));
    it.body
        .push(&Statement::Vector(2, VectorOp::ToBitmask(Copy(1))));
    it.finish("to_bitmask", &[MASK], &[LANES, WORD])
}

/// The method of `Lane` for bytes.
fn byte_matches() -> Named<PackedFunction> {
    let mut it = Writer::over_lanes();
    it.call(2, "splat", &[0], &[Copy(1)]);
    it.call(3, "equal", &[0], &[Copy(0), Copy(2)]);
    it.call(4, "to_bitmask", &[0], &[Copy(3)]);
    it.finish("byte_matches", &[LANES, BYTE], &[LANES, MASK, WORD])
}

/// Generic in the lane's type, its witness for `Lane` and the number of lanes.
fn matches() -> Named<PackedFunction> {
    let mut it = Writer::new(3);
    it.terms.push(&Term::Simd(0, 2));
    let count = [GenericArg::Known(2)];
    let method = FunctionRef::Method(GenericArg::Known(1), id("Lane"), 0, List::new(&count));
    it.body
        .push(&Statement::Call(2, method, List::new(&[Copy(0), Copy(1)])));
    it.finish("matches", &[Ty::Term(3), Ty::Term(0)], &[WORD])
}

/// Takes a pointer to sixteen bytes, and the byte to look for.
fn probe(name: &str, is_by_trait: bool) -> Named<PackedFunction> {
    let mut it = Writer::for_sixteen();
    let witness = it.terms.push(&Term::Impl(id("ByteLane"), List::empty()));
    it.body
        .push(&Statement::Assign(2, Rvalue::Load(bytes_at(0))));
    it.call(3, "from_array", &[0], &[Copy(2)]);
    if is_by_trait {
        it.call(4, "matches", &[1, witness, 0], &[Copy(3), Copy(1)]);
    } else {
        it.call(4, "byte_matches", &[0], &[Copy(3), Copy(1)]);
    }
    it.finish(name, &[Ty::RawPointer, BYTE], &[ARRAY, LANES, WORD])
}

/// The bytes are 0 to 15, so a probe finds the lane with its byte's number.
fn main() -> Named<PackedFunction> {
    let (mut it, mut inside) = (Writer::for_sixteen(), BodyBuf::new());
    inside.push(&Statement::Vector(1, VectorOp::LaneIndices));
    inside.push(&Statement::Vector(2, VectorOp::ToArray(Copy(1))));
    inside.push(&Statement::Store(bytes_at(0), Copy(2)));
    for (target, callee, byte) in [(3, "probe", 5), (4, "probe_by_trait", 11)] {
        let callee = FunctionRef::Function(id(callee), List::empty());
        let operands = [Copy(0), Constant(BYTE, byte)];
        inside.push(&Statement::Call(target, callee, List::new(&operands)));
    }
    it.body
        .push(&Statement::WithStorage(0, ARRAY, inside.as_body()));

    let both = Rvalue::Binary(BinaryOp::Add(Mode::Wrapping), WORD, Copy(3), Copy(4));
    it.body.push(&Statement::Assign(3, both));
    let expected = Constant(WORD, (1 << 5) + (1 << 11));
    let differs = Rvalue::Binary(BinaryOp::Ne, WORD, Copy(3), expected);
    it.body.push(&Statement::Assign(5, differs));
    let status = Rvalue::Cast(Ty::Bool, BYTE, Copy(5));
    it.body.push(&Statement::Assign(6, status));
    let variables = [Ty::RawPointer, LANES, ARRAY, WORD, WORD, Ty::Bool, BYTE];
    it.finish("main", &[], &variables)
}

fn bytes_at(pointer: u32) -> Place<'static> {
    Place {
        pointer: Copy(pointer),
        ty: ARRAY,
        projections: List::empty(),
    }
}

fn mask() -> Named<PackedDeclaration> {
    let (mut terms, mut variants) = (TermBuf::new(), VariantBuf::new());
    terms.push(&Term::Type(BYTE));
    terms.push(&Term::Simd(1, 0));
    variants.push(&List::new(&[LANES]));
    let declaration = Declaration::Type(TypeDefinition {
        generics: Generics {
            parameter_count: 1,
            terms: terms.as_list(),
        },
        variants: variants.as_list(),
        repr: Repr::default(),
        hides_niche: false,
    });
    declared("Mask", &declaration)
}

fn byte_lane() -> Named<PackedDeclaration> {
    let (terms, mut methods) = (TermBuf::new(), MethodBuf::new());
    methods.push(&Method {
        function: id("byte_matches"),
        arguments: List::empty(),
    });
    let declaration = Declaration::Impl(Impl {
        trait_id: id("Lane"),
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parts: List::empty(),
        constants: List::empty(),
        methods: methods.as_list(),
    });
    declared("ByteLane", &declaration)
}

fn declared(name: &str, declaration: &Declaration<'_>) -> Named<PackedDeclaration> {
    Named::new(
        id(name),
        Name::new(name),
        PackedDeclaration::new(declaration),
    )
}
