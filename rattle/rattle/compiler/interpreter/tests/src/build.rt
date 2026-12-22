// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shorthand for writing and running programs.

use base::ItemId;
use interpreter::{Fault, Options, Outcome, Program};
use limits::CompilationConfig;
use mir::{
    Arm, ArmBuf, BinaryOp, Body, BodyBuf, Declaration, Entry, Function, FunctionRef, GenericArg,
    Generics, IntTy, Intrinsic, List, Local, Mode, Operand, Ordering, PackedDeclaration,
    PackedFunction, Place, Projection, Repr, Rvalue, Statement, SystemCall, Term, TermBuf,
    TermIndex, Ty, TypeDefinition, VariantBuf,
};
use std::mem;

pub const U8: Ty = Ty::Int(IntTy::U8);

pub const U16: Ty = Ty::Int(IntTy::U16);

pub const U32: Ty = Ty::Int(IntTy::U32);

pub const U64: Ty = Ty::Int(IntTy::U64);

pub const ADD: BinaryOp = BinaryOp::Add(Mode::Strict);

pub const SUB: BinaryOp = BinaryOp::Sub(Mode::Strict);

pub const MUL: BinaryOp = BinaryOp::Mul(Mode::Strict);

pub const DIV: BinaryOp = BinaryOp::Div(Mode::Strict);

pub const REM: BinaryOp = BinaryOp::Rem(Mode::Strict);

pub const UNIT: Operand = Operand::Constant(Ty::Unit, 0);

const SEEDS: u64 = 1000;

pub fn id(name: &str) -> ItemId {
    ItemId::root(name)
}

pub fn constant(ty: Ty, bits: u64) -> Operand {
    Operand::Constant(ty, bits)
}

pub fn long(number: u64) -> Operand {
    constant(U64, number)
}

pub fn at(pointer: Operand, ty: Ty) -> Place<'static> {
    Place {
        pointer,
        ty,
        projections: List::new(&[]),
    }
}

pub fn local(operand: Operand) -> Local {
    let Operand::Copy(local) = operand else {
        panic!("a constant isn't a local")
    };
    local
}

/// A statement whose body is still being written.
#[derive(Clone, Copy)]
pub enum Scope {
    Block,
    Loop,
    Storage(Local, Ty),
    If(Operand),
    /// Opens a table of this trait. The scope has one more term, the `Self` of the witness with
    /// this index, and one more variable, of that type.
    Witness(Operand, ItemId, TermIndex),
    /// A switch with one key.
    IfEqual(Operand, u64),
}

/// A function that is being written.
#[derive(Drop)]
pub struct Code {
    name: String,
    generic_count: u32,
    terms: TermBuf,
    parameters: Vec<Ty>,
    result: Ty,
    variables: Vec<Ty>,
    /// A coroutine's pointer to its tag, its tag's local and its number of labels.
    resume: Option<(Operand, Local, u32)>,
    body: BodyBuf,
    enclosing: Vec<(Scope, BodyBuf)>,
}

impl Code {
    pub fn new(name: &str, result_type: Ty) -> Code {
        Code::generic(name, 0, result_type)
    }

    pub fn generic(name: &str, generic_count: u32, result_type: Ty) -> Code {
        Code {
            name: String::from(name),
            generic_count,
            terms: TermBuf::new(),
            parameters: Vec::new(),
            result: result_type,
            variables: Vec::new(),
            resume: None,
            body: BodyBuf::new(),
            enclosing: Vec::new(),
        }
    }

    pub fn resume_from(&mut self, tag: Operand, label_count: u32) {
        self.resume = Some((tag, local(self.variable(U32)), label_count));
    }

    pub fn term(&mut self, term: Term<'_>) -> TermIndex {
        self.terms.push(&term).saturating_add(self.generic_count)
    }

    pub fn ty(&mut self, term: Term<'_>) -> Ty {
        Ty::Term(self.term(term))
    }

    pub fn named(&mut self, name: &str, arguments: &[TermIndex]) -> TermIndex {
        self.term(Term::Named(id(name), List::new(arguments)))
    }

    pub fn witness(&mut self, name: &str, arguments: &[TermIndex]) -> TermIndex {
        self.term(Term::Impl(id(name), List::new(arguments)))
    }

    fn next_local(&self) -> Operand {
        let count = self.parameters.len().saturating_add(self.variables.len());
        Operand::Copy(u32::try_from(count).expect("too many locals"))
    }

    pub fn parameter(&mut self, ty: Ty) -> Operand {
        assert!(self.variables.is_empty(), "parameters come first");
        let parameter = self.next_local();
        self.parameters.push(ty);
        parameter
    }

    pub fn variable(&mut self, ty: Ty) -> Operand {
        let variable = self.next_local();
        self.variables.push(ty);
        variable
    }

    pub fn push(&mut self, statement: Statement<'_>) {
        self.body.push(&statement);
    }

    pub fn set(&mut self, target: Operand, rvalue: Rvalue<'_>) {
        self.push(Statement::Assign(local(target), rvalue));
    }

    /// Assigns to a new variable.
    pub fn bind(&mut self, ty: Ty, rvalue: Rvalue<'_>) -> Operand {
        let variable = self.variable(ty);
        self.set(variable, rvalue);
        variable
    }

    /// An operator on two `u64`s that gives a third.
    pub fn binary(&mut self, op: BinaryOp, left: Operand, right: Operand) -> Operand {
        self.bind(U64, Rvalue::Binary(op, U64, left, right))
    }

    pub fn construct(&mut self, ty: Ty, variant: u32, fields: &[Operand]) -> Operand {
        self.bind(ty, Rvalue::Construct(ty, variant, List::new(fields)))
    }

    pub fn load(&mut self, pointer: Operand, ty: Ty) -> Operand {
        self.bind(ty, Rvalue::Load(at(pointer, ty)))
    }

    pub fn store(&mut self, pointer: Operand, ty: Ty, source: Operand) {
        self.push(Statement::Store(at(pointer, ty), source));
    }

    fn project(&mut self, pointer: Operand, ty: Ty, projection: Projection) -> Operand {
        let projections = [projection];
        let place = Place {
            pointer,
            ty,
            projections: List::new(&projections),
        };
        self.bind(Ty::NonNull, Rvalue::AddressOf(place))
    }

    pub fn field(&mut self, pointer: Operand, ty: Ty, variant: u32, index: u32) -> Operand {
        self.project(pointer, ty, Projection::Field(variant, index))
    }

    pub fn element(&mut self, pointer: Operand, ty: Ty, index: u64) -> Operand {
        self.project(pointer, ty, Projection::Element(long(index)))
    }

    pub fn intrinsic(&mut self, ty: Ty, name: Intrinsic<'_>, operands: &[Operand]) -> Operand {
        self.bind(ty, Rvalue::Intrinsic(name, List::new(operands)))
    }

    pub fn map_pages(&mut self, size: u64) -> Operand {
        self.intrinsic(Ty::RawPointer, Intrinsic::MapPages, &[long(size)])
    }

    /// The same pointer, with this operator applied to its address.
    pub fn map_address(&mut self, pointer: Operand, op: BinaryOp, right: u64) -> Operand {
        let old = self.intrinsic(U64, Intrinsic::Addr, &[pointer]);
        let new = self.binary(op, old, long(right));
        self.intrinsic(Ty::RawPointer, Intrinsic::WithAddr, &[pointer, new])
    }

    pub fn system_call(&mut self, name: &str, operands: &[Operand]) -> Operand {
        self.intrinsic(
            Ty::Isize,
            Intrinsic::SystemCall(SystemCall::new(name.as_bytes())),
            operands,
        )
    }

    pub fn function_pointer(&mut self, name: &str) -> Operand {
        self.bind(Ty::NonNull, Rvalue::FunctionPointer(function(name, &[])))
    }

    pub fn spawn(&mut self, name: &str, argument: Operand) -> Operand {
        let entry = self.function_pointer(name);
        self.intrinsic(Ty::Bool, Intrinsic::Spawn, &[entry, argument, long(0)])
    }

    pub fn call(&mut self, ty: Ty, callee: FunctionRef<'_>, arguments: &[Operand]) -> Operand {
        let variable = self.variable(ty);
        self.push(Statement::Call(local(variable), callee, List::new(arguments)));
        variable
    }

    pub fn returns(&mut self, source: Operand) {
        self.push(Statement::Return(source));
    }

    pub fn begin(&mut self, scope: Scope) {
        let outer = mem::replace(&mut self.body, BodyBuf::new());
        self.enclosing.push((scope, outer));
    }

    /// Stack memory that lasts until the matching `end`, or the function's.
    pub fn storage(&mut self, ty: Ty) -> Operand {
        let pointer = self.variable(Ty::NonNull);
        self.begin(Scope::Storage(local(pointer), ty));
        pointer
    }

    pub fn end(&mut self) {
        let (scope, outer) = self.enclosing.pop().expect("no scope has begun");
        let inner = mem::replace(&mut self.body, outer);

        let body = inner.as_body();
        match scope {
            Scope::Block => self.push(Statement::Block(body)),
            Scope::Loop => self.push(Statement::Loop(body)),
            Scope::Storage(pointer, ty) => self.push(Statement::WithStorage(pointer, ty, body)),
            Scope::If(condition) => self.push(Statement::Cond(condition, body, Body::empty())),
            Scope::Witness(table, trait_id, witness) => {
                let mut terms = TermBuf::new();
                terms.push(&Term::Part(witness, 0));
                let variables = [Ty::Term(witness.saturating_add(1))];
                self.push(Statement::WithWitness(
                    table,
                    trait_id,
                    terms.as_list(),
                    List::new(&variables),
                    body,
                ));
            }
            Scope::IfEqual(source, key) => {
                let mut arms = ArmBuf::new();
                arms.push(&Arm {
                    keys: List::new(&[key as u128]),
                    body,
                });
                self.push(Statement::Switch(source, arms.as_list(), Body::empty()));
            }
        }
    }

    pub fn end_all(&mut self) {
        for _ in 0..self.enclosing.len() {
            self.end();
        }
    }

    /// Sleeps until a `u32` is 1.
    pub fn await_flag(&mut self, flag: Operand) {
        self.begin(Scope::Block);
        self.begin(Scope::Loop);
        let number = self.intrinsic(
            U32,
            Intrinsic::AtomicLoad(Ordering::AcquireRelease, U32),
            &[flag],
        );
        self.begin(Scope::IfEqual(number, 1));
        self.push(Statement::Exit(1));
        self.end();
        self.intrinsic(Ty::Unit, Intrinsic::Wait, &[flag, number]);
        self.end();
        self.end();
    }

    fn pack(&mut self) -> PackedFunction {
        self.end_all();
        PackedFunction::new(&Function {
            generics: Generics {
                parameter_count: self.generic_count,
                terms: self.terms.as_list(),
            },
            parameters: List::new(&self.parameters),
            result: self.result,
            variables: List::new(&self.variables),
            entry: match self.resume {
                Some((tag, tag_local, label_count)) => Entry::Resume(
                    at(tag, U32),
                    tag_local,
                    label_count,
                ),
                None => Entry::Start,
            },
            body: self.body.as_body(),
        })
    }
}

pub fn function<'a>(name: &str, generic_args: &'a [GenericArg]) -> FunctionRef<'a> {
    FunctionRef::Function(id(name), List::new(generic_args))
}

pub fn over<'a>(parameter_count: u32, terms: &'a [Term<'a>]) -> Generics<'a> {
    Generics {
        parameter_count,
        terms: List::new(terms),
    }
}

pub fn link(functions: Vec<Code>) -> Program {
    let mut program = Program::new(CompilationConfig::default());
    for mut code in functions {
        let function = code.pack();
        program.add_function(id(&code.name), &code.name, function);
    }
    program
}

pub fn declare(program: &mut Program, name: &str, declaration: Declaration<'_>) {
    program.add_declaration(id(name), PackedDeclaration::new(&declaration));
}

pub fn declare_type(program: &mut Program, name: &str, generics: Generics<'_>, variants: &[&[Ty]]) {
    declare_with_repr(program, name, generics, variants, Repr::default());
}

pub fn declare_with_repr(
    program: &mut Program,
    name: &str,
    generics: Generics<'_>,
    variants: &[&[Ty]],
    repr: Repr<'_>,
) {
    let mut lists = VariantBuf::new();
    for fields in variants {
        lists.push(&List::new(*fields));
    }
    let definition = TypeDefinition {
        generics,
        variants: lists.as_list(),
        repr,
        hides_niche: false,
    };
    declare(program, name, Declaration::Type(definition));
}

/// The distinct ways in which `main` ends, over many seeds.
#[unconfined]
pub fn outcomes(program: &Program, mut options: Options, seeds: u64) -> Vec<Outcome> {
    let mut outcomes = Vec::new();
    for seed in 0..seeds {
        options.seed = seed;
        let run = program.run(id("main"), &[], &options);
        if !outcomes.contains(&run.outcome()) {
            eprintln!("seed {seed}: {run}");
            outcomes.push(run.outcome());
        }
    }
    outcomes
}

/// The program ends in each of these ways, and in no other.
#[unconfined]
pub fn ends(program: &Program, expected: &[Outcome]) {
    let found = outcomes(program, Options::new(), SEEDS);
    let is_same = found.len() == expected.len()
        && expected.iter().all(|outcome| found.contains(outcome));
    assert!(is_same, "expected {expected:?}, but found {found:?}");
}

#[unconfined]
pub fn gives(program: &Program, bits: u128) {
    ends(program, &[Outcome::Returned(bits)]);
}

#[unconfined]
pub fn faults(program: &Program, fault: Fault) {
    ends(program, &[Outcome::Faulted(fault)]);
}
