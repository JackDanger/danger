// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Random functions that are full of what the passes look for: copies, enums, pointers into storage, and
//! jumps. Each mixes some of its values into a hash, which its first parameter points to.
//!
//! Nothing keeps a pointer from outliving its variant, so some programs reinterpret bytes and some fault.

mod vectors;

use crate::simd;
use base::{ItemId, Name};
use mir::BinaryOp::*;
use mir::Mode::Wrapping;
use mir::Operand::{Constant, Copy};
use mir::{
    Arm, ArmBuf, BinaryOp, BodyBuf, Declaration, Entry, Function, FunctionRef, Generics, IntTy,
    List, Local, Operand, PackedDeclaration, PackedFunction, Place, Projection, Repr, Rvalue,
    Statement, Term, TermBuf, TermIndex, Ty, TypeDefinition, VariantBuf,
};
use mir_library::{Bodies, Declared, Defined, Hint, Source};

/// The scalars come first, and then the structs and enums. Adding `POINTER` gives a pointer to one.
type Type = u32;

const BYTE: Type = 0;

const SIGNED: Type = 1;

const BOOL: Type = 2;

const UNIT: Type = 3;

const FIRST_NAMED: Type = 4;

/// A vector of bytes, one of signed bytes, an array of bytes, and a struct around each vector.
const VECTOR: Type = 12;

const SIGNS: Type = 13;

const ARRAY: Type = 14;

const MASK: Type = 15;

const WRAP: Type = 16;

/// The types from here on hold a pointer, like a closure.
const FIRST_BORROWING: Type = 19;

const POINTER: Type = 21;

/// The number of lanes is the first term, and the named types follow these.
const COUNT: TermIndex = 0;

const WORDS: Ty = Ty::Term(3);

const BYTE_LANE: TermIndex = 4;

const FIRST_TERM: TermIndex = 5;

const WORD: Ty = Ty::Int(IntTy::U64);

const TAG: Ty = Ty::Int(IntTy::U32);

const OPERATORS: [BinaryOp; 8] = [
    Add(Wrapping),
    Sub(Wrapping),
    Mul(Wrapping),
    Shl(Wrapping),
    Shr(Wrapping),
    BitAnd,
    BitOr,
    BitXor,
];

const COMPARISONS: [BinaryOp; 6] = [BinaryOp::Eq, Ne, Lt, Le, Gt, Ge];

/// Each variant's fields.
fn variants(ty: Type) -> Vec<Vec<Type>> {
    match ty {
        4 => vec![vec![BYTE, SIGNED]],
        5 => vec![Vec::new(), vec![BYTE]],
        6 => vec![vec![BYTE], vec![SIGNED]],
        7 => vec![Vec::new(), vec![BOOL]],
        8 => vec![vec![5, 6]],
        9 => vec![vec![6], vec![4], vec![BYTE, BYTE]],
        10 => vec![vec![7], vec![8]],
        11 => vec![vec![UNIT, 9]],
        MASK => vec![vec![SIGNS]],
        WRAP => vec![vec![VECTOR]],
        17 => vec![vec![BYTE, VECTOR]],
        18 => vec![Vec::new(), vec![WRAP, MASK]],
        19 => vec![vec![POINTER + 6, BYTE]],
        20 => vec![Vec::new(), vec![POINTER + BYTE]],
        _ => Vec::new(),
    }
}

fn to_mir(ty: Type) -> Ty {
    match ty {
        BYTE => Ty::Int(IntTy::U8),
        SIGNED => Ty::Int(IntTy::I8),
        BOOL => Ty::Bool,
        UNIT => Ty::Unit,
        _ if ty < POINTER => Ty::Term(FIRST_TERM + ty - FIRST_NAMED),
        _ => Ty::NonNull,
    }
}

/// Every item has the same terms.
fn terms(lanes: u32) -> TermBuf {
    let mut terms = TermBuf::new();
    terms.push(&Term::Const(lanes as u64));
    terms.push(&Term::Type(to_mir(BYTE)));
    terms.push(&Term::Type(to_mir(SIGNED)));
    terms.push(&Term::FixedSimd(WORD, lanes));
    terms.push(&Term::Impl(
        ItemId::from_bits(simd::BYTE_LANE),
        List::empty(),
    ));
    for ty in FIRST_NAMED..POINTER {
        terms.push(&match ty {
            VECTOR => Term::FixedSimd(to_mir(BYTE), lanes),
            SIGNS => Term::Simd(2, COUNT),
            ARRAY if lanes > 8 => Term::FixedArray(to_mir(BYTE), lanes as u64),
            ARRAY => Term::Array(1, COUNT),
            MASK => Term::Named(ItemId::from_bits(simd::MASK), List::new(&[COUNT])),
            WRAP => Term::Named(ItemId::from_bits(simd::WRAP), List::new(&[COUNT])),
            _ => Term::Named(ItemId::from_bits(ty as u64), List::empty()),
        });
    }
    terms
}

fn declare(ty: Type, lanes: u32) -> Declared {
    let (terms, mut lists) = (terms(lanes), VariantBuf::new());
    for fields in variants(ty) {
        let mut types = Vec::new();
        for field in fields {
            types.push(to_mir(field));
        }
        lists.push(&List::new(&types));
    }

    let declaration = PackedDeclaration::new(&Declaration::Type(TypeDefinition {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        variants: lists.as_list(),
        repr: Repr::default(),
        hides_niche: false,
    }));
    Declared {
        id: ItemId::from_bits(ty as u64),
        name: Name::new("type"),
        declaration,
    }
}

/// Also gives the last function, which takes a byte and returns the hash.
pub fn generate(seed: u64) -> (Bodies, ItemId) {
    let (mut functions, mut declarations) = (simd::functions(), simd::declarations());
    let lanes = [2, 4, 8, 16, 16, 32][(seed % 6) as usize];
    for ty in FIRST_NAMED..POINTER {
        if ty < VECTOR || ty > WRAP {
            declarations.push(declare(ty, lanes));
        }
    }

    let mut generator = Generator {
        state: seed,
        lanes,
        callees: Vec::new(),
        result: None,
        locals: Vec::new(),
        variables: Vec::new(),
        bodies: Vec::new(),
        targets: 0,
        hash: 0,
    };
    for _ in 0..generator.below(4) {
        functions.push(generator.function());
    }

    let main = generator.main();
    let id = main.id;
    functions.push(main);
    (Bodies::new(functions, declarations, Vec::new()), id)
}

#[derive(Drop)]
struct Generator {
    state: u64,
    lanes: u32,
    /// Each function so far, with its second and third parameters and its result.
    callees: Vec<(ItemId, Type, Type, Type)>,
    result: Option<Type>,
    locals: Vec<Ty>,
    /// The locals that have values here.
    variables: Vec<(Local, Type)>,
    /// Each open body, and how many variables there were before it.
    bodies: Vec<(BodyBuf, usize)>,
    targets: u32,
    hash: Local,
}

impl Generator {
    fn function(&mut self) -> Defined {
        let (first, second) = (POINTER + self.below(FIRST_BORROWING), self.below(POINTER));
        let result = self.below(FIRST_BORROWING);
        self.open();
        self.hash = self.local(Ty::NonNull);
        for ty in [first, second] {
            let parameter = self.local(to_mir(ty));
            self.variables.push((parameter, ty));
        }

        self.result = Some(result);
        self.with_storage(&[BYTE, 6], 2);
        let value = self.value(result);
        self.push(Statement::Return(value));

        let function = self.finish(3, to_mir(result));
        self.callees.push((function.id, first, second, result));
        function
    }

    fn main(&mut self) -> Defined {
        self.open();
        let input = self.local(to_mir(BYTE));
        self.variables.push((input, BYTE));
        self.hash = self.local(Ty::NonNull);
        self.result = None;

        self.open();
        self.push(Statement::Store(
            at(self.hash, WORD, &[]),
            Constant(WORD, 1),
        ));
        let other = self.below(FIRST_BORROWING);
        self.with_storage(&[BYTE, 6, other], 4);
        let hash = self.compute(WORD, Rvalue::Load(at(self.hash, WORD, &[])));
        self.push(Statement::Return(Copy(hash)));

        let body = self.close();
        self.push(Statement::WithStorage(self.hash, WORD, body.as_body()));
        self.finish(1, WORD)
    }

    fn finish(&mut self, parameter_count: usize, returned: Ty) -> Defined {
        let (body, terms) = (self.close(), terms(self.lanes));
        let function = PackedFunction::new(&Function {
            generics: Generics {
                parameter_count: 0,
                terms: terms.as_list(),
            },
            parameters: List::new(&self.locals[..parameter_count]),
            result: returned,
            variables: List::new(&self.locals[parameter_count..]),
            entry: Entry::Start,
            body: body.as_body(),
        });
        self.locals.clear();

        let id = ItemId::from_bits(100 + self.callees.len() as u64);
        Defined {
            id,
            name: Name::new("function"),
            header: None,
            source: Some(Source::new(function, Hint::INLINE)),
        }
    }

    fn with_storage(&mut self, types: &[Type], depth: u32) {
        let Some((ty, rest)) = types.split_first() else {
            self.statements(depth);
            return;
        };

        let (pointer, value) = (self.local(Ty::NonNull), self.value(*ty));
        self.open();
        self.push(Statement::Store(at(pointer, to_mir(*ty), &[]), value));
        self.declare(POINTER + *ty, Rvalue::Operand(Copy(pointer)));
        self.with_storage(rest, depth);

        let last = self.compute(to_mir(*ty), Rvalue::Load(at(pointer, to_mir(*ty), &[])));
        self.observe(Copy(last), *ty);
        let body = self.close();
        self.push(Statement::WithStorage(pointer, to_mir(*ty), body.as_body()));
    }

    fn statements(&mut self, depth: u32) {
        for _ in 0..self.below(3 + depth) {
            if self.below(4) == 0 {
                self.use_vectors();
                continue;
            }
            match self.below(if depth == 0 { 7 } else { 16 }) {
                0 => {
                    let (local, ty) = self.variable();
                    self.observe(Copy(local), ty);
                }
                1 => {
                    let (local, ty) = self.variable();
                    self.set(local, ty);
                }
                2 | 3 => {
                    let (pointer, root, steps, ty) = self.place();
                    let value = self.value(ty);
                    self.push(Statement::Store(at(pointer, root, &steps), value));
                }
                4 => self.load(),
                5 => {
                    let (pointer, root, steps, ty) = self.place();
                    self.declare(POINTER + ty, Rvalue::AddressOf(at(pointer, root, &steps)));
                }
                6 => self.call(depth),
                7 | 8 | 9 => self.choose_and_match(depth - 1),
                10 | 11 => self.match_in_memory(depth - 1),
                12 | 13 => self.block(depth - 1),
                14 => {
                    self.open_loop();
                    self.statements(depth - 1);
                    self.close_loop();
                }
                _ => {
                    let ty = self.below(POINTER);
                    self.with_storage(&[ty], depth - 1);
                }
            }
        }
    }

    fn maybe_leave(&mut self) {
        let choice = self.below(12);
        if choice < 3 && self.targets > 0 {
            let depth = self.below(self.targets);
            self.push(Statement::Exit(depth));
        } else if choice == 3
            && let Some(result) = self.result
        {
            let value = self.value(result);
            self.push(Statement::Return(value));
        }
    }

    fn block(&mut self, depth: u32) {
        self.open();
        self.targets += 1;
        self.statements(depth);
        self.maybe_leave();
        self.targets -= 1;
        let body = self.close();
        self.push(Statement::Block(body.as_body()));
    }

    fn load(&mut self) {
        let (pointer, root, steps, ty) = self.place();
        let value = self.declare(ty, Rvalue::Load(at(pointer, root, &steps)));
        self.observe(value, ty);
    }

    /// Its body runs twice.
    fn open_loop(&mut self) {
        let left = self.compute(TAG, Rvalue::Operand(Constant(TAG, 3)));
        self.open();
        self.open();
        self.push(Statement::Assign(
            left,
            Rvalue::Binary(Sub(Wrapping), TAG, Copy(left), Constant(TAG, 1)),
        ));
        self.open();
        self.push(Statement::Exit(1));
        let arms = vec![self.close(), BodyBuf::new()];
        self.switch(Copy(left), arms);

        self.targets += 2;
    }

    fn close_loop(&mut self) {
        self.targets -= 2;
        let body = self.close();
        self.push(Statement::Loop(body.as_body()));
        let body = self.close();
        self.push(Statement::Block(body.as_body()));
    }

    /// Gives a local one of two values, and matches on it.
    fn choose_and_match(&mut self, depth: u32) {
        let ty = if self.below(3) == 0 {
            BOOL
        } else {
            self.below(POINTER)
        };
        let (test, local) = (self.value(BOOL), self.local(to_mir(ty)));

        let mut arms = Vec::new();
        for _ in 0..2 {
            self.open();
            self.statements(depth / 2);
            self.set(local, ty);
            self.maybe_leave();
            arms.push(self.close());
        }
        self.push(Statement::Cond(test, arms[0].as_body(), arms[1].as_body()));
        self.variables.push((local, ty));
        self.match_on(Copy(local), ty, depth);
    }

    fn match_on(&mut self, value: Operand, ty: Type, depth: u32) {
        let (mut arms, mut all) = (Vec::new(), variants(ty));
        if ty < UNIT {
            all = vec![Vec::new(), Vec::new()];
        }

        for fields in all {
            self.open();
            for index in 0..fields.len() {
                self.declare(
                    fields[index],
                    Rvalue::Extract(value, arms.len() as u32, index as u32),
                );
            }
            self.statements(depth);
            self.maybe_leave();
            arms.push(self.close());
        }

        if ty == BOOL {
            self.push(Statement::Cond(value, arms[0].as_body(), arms[1].as_body()));
        } else if ty < UNIT {
            self.switch(value, arms);
        } else if !arms.is_empty() {
            let tag = self.compute(TAG, Rvalue::VariantOf(value));
            self.switch(Copy(tag), arms);
        }
    }

    fn match_in_memory(&mut self, depth: u32) {
        let (pointer, root, mut steps, ty) = self.place();
        let mut arms = Vec::new();
        for fields in variants(ty) {
            self.open();
            for index in 0..fields.len() {
                steps.push(Projection::Field(arms.len() as u32, index as u32));
                self.declare(
                    POINTER + fields[index],
                    Rvalue::AddressOf(at(pointer, root, &steps)),
                );
                steps.pop();
            }
            if self.below(4) == 0 {
                self.open_loop();
                self.load();
                let value = self.value(ty);
                self.push(Statement::Store(at(pointer, root, &steps), value));
                self.close_loop();
            } else {
                self.statements(depth);
            }
            self.maybe_leave();
            arms.push(self.close());
        }

        if !arms.is_empty() {
            let tag = self.compute(TAG, Rvalue::VariantAt(at(pointer, root, &steps)));
            self.switch(Copy(tag), arms);
        }
    }

    fn call(&mut self, depth: u32) {
        if self.callees.is_empty() {
            return;
        }
        let index = self.below(self.callees.len() as u32);
        let (id, first, second, result) = self.callees[index as usize];
        let arguments = [Copy(self.hash), self.value(first), self.value(second)];

        let local = self.local(to_mir(result));
        self.push(Statement::Call(
            local,
            FunctionRef::Function(id, List::empty()),
            List::new(&arguments),
        ));
        self.variables.push((local, result));
        if depth > 0 {
            self.match_on(Copy(local), result, depth - 1);
        }
    }

    fn observe(&mut self, value: Operand, ty: Type) {
        if ty < UNIT {
            let number = self.compute(
                Ty::Int(IntTy::I64),
                Rvalue::Cast(to_mir(ty), Ty::Int(IntTy::I64), value),
            );
            let word = self.compute(
                WORD,
                Rvalue::TruncatingCast(Ty::Int(IntTy::I64), WORD, Copy(number)),
            );
            self.mix(Copy(word));
            return;
        } else if (VECTOR..MASK).contains(&ty) {
            return self.observe_vector(value, ty);
        }

        let mut arms = Vec::new();
        for fields in variants(ty) {
            self.open();
            self.mix(Constant(WORD, arms.len() as u64));
            for index in 0..fields.len() {
                let field = self.compute(
                    to_mir(fields[index]),
                    Rvalue::Extract(value, arms.len() as u32, index as u32),
                );
                self.observe(Copy(field), fields[index]);
            }
            arms.push(self.close());
        }
        if !arms.is_empty() {
            let tag = self.compute(TAG, Rvalue::VariantOf(value));
            self.switch(Copy(tag), arms);
        }
    }

    fn mix(&mut self, word: Operand) {
        let old = self.compute(WORD, Rvalue::Load(at(self.hash, WORD, &[])));
        let scaled = self.compute(
            WORD,
            Rvalue::Binary(Mul(Wrapping), WORD, Copy(old), Constant(WORD, 1_000_003)),
        );
        let new = self.compute(
            WORD,
            Rvalue::Binary(Add(Wrapping), WORD, Copy(scaled), word),
        );
        self.push(Statement::Store(at(self.hash, WORD, &[]), Copy(new)));
    }

    fn value(&mut self, ty: Type) -> Operand {
        if ty >= POINTER {
            return self.pointer_to(ty - POINTER);
        }
        for _ in 0..4 {
            let (local, own) = self.variable();
            if own == ty {
                return Copy(local);
            }
        }

        let is_constant = self.below(5) < 3;
        match ty {
            UNIT => Constant(Ty::Unit, 0),
            BOOL if self.below(3) == 0 => Constant(Ty::Bool, self.below(2) as u64),
            BYTE | SIGNED if is_constant => Constant(
                to_mir(ty),
                [0, 1, 2, 7, 9, 127, 128, 255][self.below(8) as usize],
            ),
            BOOL => {
                let (op, compared) = (COMPARISONS[self.below(6) as usize], self.below(2));
                self.binary(op, compared, BOOL)
            }
            BYTE | SIGNED => {
                let op = OPERATORS[self.below(8) as usize];
                self.binary(op, ty, ty)
            }
            VECTOR | SIGNS | ARRAY => self.new_vector(ty),
            MASK if is_constant => self.new_mask(),
            _ => {
                let (all, mut fields) = (variants(ty), Vec::new());
                let variant = self.below(all.len() as u32);
                for field in &all[variant as usize] {
                    fields.push(self.value(*field));
                }
                self.declare(
                    ty,
                    Rvalue::Construct(to_mir(ty), variant, List::new(&fields)),
                )
            }
        }
    }

    fn binary(&mut self, op: BinaryOp, ty: Type, output: Type) -> Operand {
        let (left, right) = (self.value(ty), self.value(ty));
        self.declare(output, Rvalue::Binary(op, to_mir(ty), left, right))
    }

    /// If no storage has the type, this maps a page.
    fn pointer_to(&mut self, ty: Type) -> Operand {
        for _ in 0..20 {
            let (pointer, root, steps, own) = self.place();
            if own == ty {
                return Copy(
                    self.compute(Ty::NonNull, Rvalue::AddressOf(at(pointer, root, &steps))),
                );
            }
        }

        let size = [Constant(Ty::Usize, 4096)];
        let page = self.compute(
            Ty::RawPointer,
            Rvalue::Intrinsic(mir::Intrinsic::MapPages, List::new(&size)),
        );
        let value = self.value(ty);
        self.push(Statement::Store(at(page, to_mir(ty), &[]), value));
        Copy(page)
    }

    /// A pointer, its pointee, some fields of structs, and the type that those reach.
    fn place(&mut self) -> (Local, Ty, Vec<Projection>, Type) {
        loop {
            let (pointer, own) = self.variable();
            if own < POINTER {
                continue;
            }

            let (mut steps, mut ty) = (Vec::new(), own - POINTER);
            while variants(ty).len() == 1 && self.below(3) > 0 {
                let index = self.below(variants(ty)[0].len() as u32);
                steps.push(Projection::Field(0, index));
                ty = variants(ty)[0][index as usize];
            }
            return (pointer, to_mir(own - POINTER), steps, ty);
        }
    }

    /// Newer ones are likelier.
    fn variable(&mut self) -> (Local, Type) {
        let count = self.variables.len() as u32;
        let index = self.below(count).max(self.below(count));
        self.variables[index as usize]
    }

    fn set(&mut self, local: Local, ty: Type) {
        let value = self.value(ty);
        self.push(Statement::Assign(local, Rvalue::Operand(value)));
    }

    /// The arms have the keys 0, 1 and so on, and the last takes all the others.
    fn switch(&mut self, test: Operand, mut bodies: Vec<BodyBuf>) {
        let (otherwise, mut arms) = (bodies.pop().expect("there is an arm"), ArmBuf::new());
        for index in 0..bodies.len() {
            arms.push(&Arm {
                keys: List::new(&[index as u128]),
                body: bodies[index].as_body(),
            });
        }
        self.push(Statement::Switch(test, arms.as_list(), otherwise.as_body()));
    }

    fn declare(&mut self, ty: Type, rvalue: Rvalue<'_>) -> Operand {
        let local = self.compute(to_mir(ty), rvalue);
        self.variables.push((local, ty));
        Copy(local)
    }

    fn compute(&mut self, ty: Ty, rvalue: Rvalue<'_>) -> Local {
        let local = self.local(ty);
        self.push(Statement::Assign(local, rvalue));
        local
    }

    fn local(&mut self, ty: Ty) -> Local {
        self.locals.push(ty);
        self.locals.len() as u32 - 1
    }

    fn push(&mut self, statement: Statement<'_>) {
        self.bodies
            .last_mut()
            .expect("a body is open")
            .0
            .push(&statement);
    }

    fn open(&mut self) {
        let count = self.variables.len();
        self.bodies.push((BodyBuf::new(), count));
    }

    fn close(&mut self) -> BodyBuf {
        let (body, count) = self.bodies.pop().expect("a body is open");
        self.variables.truncate(count);
        body
    }

    fn below(&mut self, bound: u32) -> u32 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mixed = (self.state ^ (self.state >> 29)).wrapping_mul(self.state | 1);
        ((mixed >> 32) % bound as u64) as u32
    }
}

fn at<'a>(pointer: Local, ty: Ty, steps: &'a [Projection]) -> Place<'a> {
    Place {
        pointer: Copy(pointer),
        ty,
        projections: List::new(steps),
    }
}
