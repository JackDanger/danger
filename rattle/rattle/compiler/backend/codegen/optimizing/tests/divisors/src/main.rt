// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles programs by O3 that divide two words by known numbers, into the folder that the
//! argument names. It aborts at a wrong result.

use base::ItemId;
use layout::Layouts;
use mid::{Inst, ThreeOp};
use mir::Operand::{Constant, Copy, WideConstant};
use mir::{
    AbortKind, BinaryOp, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List, Mode,
    Operand, PackedFunction, Rvalue, Statement, Ty,
};
use o3::{Options, Tables};
use test_programs::{Backend, Fixed, Program, executable, save};
use x64_backend::{Compiled, Signatures};

const STATUS: Ty = Ty::Int(IntTy::U8);

const WORD: u128 = 1 << 64;

const TOP: u128 = 1 << 127;

const UNSIGNED: [u128; 7] = [WORD, WORD + 1, 3 * WORD, TOP - 1, TOP, TOP + 1, u128::MAX];

/// The last two are negative.
const SIGNED: [u128; 5] = [WORD, WORD + 1, TOP - 1, TOP, u128::MAX - WORD];

/// Each leaves a small rest of `WORD`.
const NARROW: [u128; 7] = [1, 7, 10, 1 << 32, (1 << 61) - 1, WORD - 59, WORD - 1];

#[derive(Drop)]
struct O3 {
    tables: &'static mut Tables,
    declined: u64,
    divisions: u64,
    /// The most lines of a function that has a parameter.
    longest: usize,
}

impl Backend for O3 {
    fn compile<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        if let Ok(lowered) = to_mid::lower(id, function, layouts, signatures) {
            if function.parameters.len() > 0 {
                self.longest = self.longest.max(lowered.graph.instructions.len());
            }
            for line in &lowered.graph.instructions {
                if let Inst::Three {
                    op: ThreeOp::Divide { .. },
                    ..
                } = line
                {
                    self.divisions += 1;
                }
            }
        }
        let options = Options::usual();
        let compiled = o3::compile(id, function, layouts, signatures, options, self.tables).ok();
        self.declined += compiled.is_none() as u64;
        compiled
    }
}

fn function(parameters: &[Ty], result: Ty, variables: &[Ty], body: &BodyBuf) -> PackedFunction {
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(parameters),
        result,
        variables: List::new(variables),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn divides(op: BinaryOp, ty: Ty, divisor: u128) -> PackedFunction {
    let mut body = BodyBuf::new();
    let result = Rvalue::Binary(op, ty, Copy(0), WideConstant(ty, divisor));
    body.push(&Statement::Assign(1, result));
    body.push(&Statement::Return(Copy(1)));
    function(&[ty], ty, &[ty], &body)
}

fn number(ty: Ty, bits: u128) -> Operand {
    if bits < WORD {
        Constant(ty, bits as u64)
    } else {
        WideConstant(ty, bits)
    }
}

fn expect(body: &mut BodyBuf, local: u32, ty: Ty, bits: u128) {
    let mut aborts = BodyBuf::new();
    let is_right = Rvalue::Binary(BinaryOp::Eq, ty, Copy(local), number(ty, bits));
    body.push(&Statement::Assign(0, is_right));
    aborts.push(&Statement::Abort(AbortKind::UserAbort));
    body.push_cond(Copy(0), &mut BodyBuf::new(), &mut aborts);
}

fn results(signed: bool, dividend: u128, divisor: u128) -> [u128; 2] {
    if !signed {
        return [dividend / divisor, dividend % divisor];
    }
    let (dividend, divisor) = (dividend as i128, divisor as i128);
    [(dividend / divisor) as u128, (dividend % divisor) as u128]
}

/// It leaves out the quotients by one word.
fn program(signed: bool, divisors: &[u128]) -> Program {
    let ty = Ty::Int(if signed { IntTy::I128 } else { IntTy::U128 });
    let operators = [BinaryOp::Div(Mode::Strict), BinaryOp::Rem(Mode::Strict)];
    let (mut body, mut functions) = (BodyBuf::new(), Vec::new());
    for &divisor in divisors {
        let twice = divisor.wrapping_mul(2);
        let near = [divisor - 1, divisor, twice.wrapping_sub(1), twice];
        for (index, op) in operators
            .into_iter()
            .enumerate()
            .skip((divisor < WORD) as usize)
        {
            let id = ItemId::root(&format!("divides{}", functions.len()));
            functions.push((id, divides(op, ty, divisor)));
            for dividend in [0, TOP - 1, TOP, u128::MAX].into_iter().chain(near) {
                let (left, result) = (number(ty, dividend), results(signed, dividend, divisor));
                let callee = FunctionRef::Function(id, List::empty());
                body.push(&Statement::Call(1, callee, List::new(&[left])));
                expect(&mut body, 1, ty, result[index]);
                let folded = Rvalue::Binary(op, ty, left, WideConstant(ty, divisor));
                body.push(&Statement::Assign(1, folded));
                expect(&mut body, 1, ty, result[index]);
            }
        }
    }
    body.push(&Statement::Return(Constant(STATUS, 0)));
    functions.push((
        Fixed::Main.id(),
        function(&[], STATUS, &[Ty::Bool, ty], &body),
    ));
    Program {
        functions,
        declarations: Vec::new(),
    }
}

fn main() {
    let tables = o3_worker::zeroed::tables().expect("room for the tables");
    let mut backend = O3 {
        tables: Box::leak(Box::new(tables)),
        declined: 0,
        divisions: 0,
        longest: 0,
    };
    let is_built = executable(&program(false, &NARROW), true, &mut backend).is_ok();
    let is_short = is_built && backend.longest < 32;
    println!("remainders by one word are short: {}", is_short);
    let unsigned: Vec<u128> = UNSIGNED.into_iter().chain(NARROW).collect();
    save(
        "unsigned",
        executable(&program(false, &unsigned), true, &mut backend),
    );
    save(
        "positive",
        executable(&program(true, &SIGNED[..3]), true, &mut backend),
    );
    println!("divisions by known numbers: {}", backend.divisions);
    save(
        "negative",
        executable(&program(true, &SIGNED[3..]), true, &mut backend),
    );
    println!("declined: {}", backend.declined);
}
