// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles a chain of tests that many arms enter, chains in a row, and more joins than a pass goes
//! back past, into the folder that the argument names. Each aborts unless it gives what this works out.

use base::{ItemId, Name};
use layout::Layouts;
use limits::CompilationConfig;
use mir::BinaryOp::{Add, BitOr, BitXor, Eq, Lt, Rem};
use mir::Mode::{Strict, Wrapping};
use mir::Operand::{Constant, Copy};
use mir::{
    AbortKind, ArmBuf, BinaryOp, BodyBuf, Entry, Function, FunctionRef, Generics, IntTy, List,
    Operand, PackedFunction, Rvalue, Statement, Ty,
};
use object::Code;
use specializer::{DEFAULT_FUEL, Defined, Hint, Library, Policy, Session, Shelf};
use tables::Slots;
use test_programs::{Backend, Fixed, Program, executable, save};
use x64_backend::{Compiled, Signatures};

const WORD: Ty = Ty::Int(IntTy::U64);

const ARMS: u64 = 50;

const ROUNDS: u64 = 700;

/// The locals after the two parameters.
const RESULT: u32 = 2;

const TAG: u32 = 3;

const TEST: u32 = 4;

fn number(value: u64) -> Operand {
    Constant(WORD, value)
}

fn binary(body: &mut BodyBuf, local: u32, op: BinaryOp, left: u32, right: Operand) {
    body.push(&Statement::Assign(local, Rvalue::Binary(op, WORD, Copy(left), right)));
}

fn setting(local: u32, value: u64) -> BodyBuf {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(local, Rvalue::Operand(number(value))));
    body
}

fn leave_if(body: &mut BodyBuf, local: u32, value: Operand, out: Statement<'_>) {
    let mut leaves = BodyBuf::new();
    leaves.push(&out);
    binary(body, TEST, Eq, local, value);
    body.push_cond(Copy(TEST), &mut leaves, &mut BodyBuf::new());
}

/// An arm has two keys. It returns for the first, and the second is a later arm's first.
fn falling() -> BodyBuf {
    let mut body = setting(RESULT, 1000);
    for arm in 0..ARMS {
        let (mut own, mut both) = (BodyBuf::new(), ArmBuf::new());
        binary(&mut own, RESULT, Add(Wrapping), RESULT, number(arm + 2));
        leave_if(
            &mut own,
            0,
            number(arm * 9),
            Statement::Return(Copy(RESULT)),
        );
        both.push_arm(
            List::new(&[arm as u128 * 9, arm as u128 * 18 + 9]),
            &mut own,
        );
        body.push_switch(Copy(0), &mut both, &mut BodyBuf::new());
    }
    body
}

fn fallen(x: u64, _y: u64) -> u64 {
    let mut result = 1000;
    for arm in 0..ARMS {
        if x == arm * 9 || x == arm * 18 + 9 {
            result += arm + 2;
        }
        if x == arm * 9 {
            break;
        }
    }
    result
}

/// Long matches in a row. A number may be a key of several.
fn following() -> BodyBuf {
    let mut body = setting(RESULT, 1);
    for first in 0..ARMS {
        let mut arms = ArmBuf::new();
        for arm in 0..9 {
            let mut own = BodyBuf::new();
            binary(
                &mut own,
                RESULT,
                Add(Wrapping),
                RESULT,
                number(first * 16 + arm),
            );
            binary(&mut own, 1, BitOr, RESULT, number(64));
            binary(&mut own, RESULT, Rem(Strict), 1, number(1009));
            arms.push_arm(List::new(&[(first + arm * 5) as u128 * 3]), &mut own);
        }
        body.push_switch(Copy(0), &mut arms, &mut BodyBuf::new());
    }
    body
}

fn followed(x: u64, _y: u64) -> u64 {
    let mut result = 1;
    for first in 0..ARMS {
        if let Some(arm) = (0..9).find(|arm| (first + arm * 5) * 3 == x) {
            result = ((result + first * 16 + arm) | 64) % 1009;
        }
    }
    result
}

/// Each round has a way around a test, and may leave for the end.
fn joining() -> BodyBuf {
    let (mut inner, mut body) = (BodyBuf::new(), BodyBuf::new());
    for round in 0..ROUNDS {
        let (mut known, mut unknown) = (setting(TAG, 3), setting(TAG, 4));
        known.append(&mut setting(RESULT, round + 5));
        binary(&mut unknown, RESULT, Rem(Strict), 0, Copy(1));
        binary(&mut inner, 1, BitOr, 1, number(64));
        binary(&mut inner, TEST, Lt, 0, Copy(1));
        inner.push_cond(Copy(TEST), &mut known, &mut unknown);

        let (mut masked, mut cut) = (BodyBuf::new(), BodyBuf::new());
        binary(&mut masked, RESULT, BitXor, RESULT, number(90));
        binary(&mut cut, RESULT, Rem(Strict), RESULT, number(61));
        binary(&mut inner, TEST, Eq, TAG, number(3));
        inner.push_cond(Copy(TEST), &mut masked, &mut cut);

        binary(&mut inner, 1, BitXor, 0, number(29));
        binary(&mut inner, 0, Add(Wrapping), RESULT, number(113));
        leave_if(&mut inner, 0, number(LAST), Statement::Exit(0));
    }
    body.push_block(&mut inner);
    body
}

/// Some runs come to it in the first rounds, and the others after hundreds.
const LAST: u64 = 120;

fn joined(mut x: u64, mut y: u64) -> u64 {
    let mut result = 0;
    for round in 0..ROUNDS {
        y |= 64;
        result = if x < y { (round + 5) ^ 90 } else { x % y % 61 };
        (x, y) = (result + 113, x ^ 29);
        if x == LAST {
            break;
        }
    }
    result
}

fn function(parameters: &[Ty], gives: Ty, body: &BodyBuf) -> PackedFunction {
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(parameters),
        result: gives,
        variables: List::new(&[WORD, WORD, Ty::Bool]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn subject() -> ItemId {
    ItemId::root("subject")
}

fn program(mut body: BodyBuf, expected: fn(u64, u64) -> u64, step: u64) -> Program {
    let (mut main, byte) = (BodyBuf::new(), Ty::Int(IntTy::U8));
    for x in (0..2 * ARMS + 2).map(|it| it * step) {
        let callee = FunctionRef::Function(subject(), List::empty());
        main.push(&Statement::Call(0, callee, List::new(&[number(x), number(300)])));
        binary(&mut main, 2, Eq, 0, number(expected(x, 300)));
        let mut aborts = BodyBuf::new();
        aborts.push(&Statement::Abort(AbortKind::UserAbort));
        main.push_cond(Copy(2), &mut BodyBuf::new(), &mut aborts);
    }
    main.push(&Statement::Return(Constant(byte, 0)));
    body.push(&Statement::Return(Copy(RESULT)));
    let functions = vec![
        (Fixed::Main.id(), function(&[], byte, &main)),
        (subject(), function(&[WORD, WORD], WORD, &body)),
    ];
    Program {
        functions,
        declarations: Vec::new(),
    }
}

fn from_code(body: &PackedFunction) -> Code {
    let (name, mut shelf) = (Name::new("subject"), Shelf::new());
    let defined = Defined {
        name: &name,
        header: None,
        body: Some(body),
        hint: Hint::Never,
        is_generic: false,
    };
    shelf.define(subject(), defined);
    let library = Library::new(&shelf, Vec::new(), CompilationConfig::default());
    let mut session = Session::new(subject(), &library, Policy::new(DEFAULT_FUEL));
    let mut written = session.function(subject()).ok().expect("it is specialized");
    flat::Backend::new()
        .compile_code(&mut written)
        .expect("it is compiled")
}

/// It has the subject's code, if that is compiled from the specializer's.
#[derive(Drop)]
struct Flat(Option<Code>);

impl Backend for Flat {
    fn compile<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        if id != subject() {
            return None;
        }
        let Some(code) = self.0.take() else {
            let compiled = flat::Backend::new().compile(id, function, layouts, signatures);
            return Some(compiled.expect("it is compiled"));
        };
        let slots = Slots::new();
        Some(Compiled { code, slots })
    }
}

fn main() {
    for (name, program) in [
        ("falling", program(falling(), fallen, 9)),
        ("following", program(following(), followed, 3)),
        ("joining", program(joining(), joined, 7)),
    ] {
        let code = from_code(&program.functions[1].1);
        save(
            &format!("mir-{name}"),
            executable(&program, true, &mut Flat(None)),
        );
        save(
            &format!("code-{name}"),
            executable(&program, true, &mut Flat(Some(code))),
        );
    }
}
