// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that O3 takes some less common forms.

use base::ItemId;
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::{
    ArmBuf, BinaryOp, BodyBuf, Entry, Format, Function, Generics, IntTy, List, Mode, Operand,
    PackedFunction, Rvalue, Statement, TermBuf, Ty, UnaryOp,
};
use o3_worker::Worker;
use x64_backend::Signatures;

fn main() {
    let Some(mut worker) = Worker::fresh() else {
        return;
    };
    for words in [5, 6, 9] {
        let takes = compiles(&shared_with_words(words).get(), &mut worker);
        println!("a shared result after {} words: {}", words, takes);
    }
    let takes = compiles(&long_match().get(), &mut worker);
    println!("a match on 128 bits: {}", takes);

    let (long, float) = (Ty::Int(IntTy::I128), Ty::Float(Format::Binary64));
    let (x, y) = (Operand::Copy(0), Operand::Copy(1));
    let forms = [
        (
            "to a float",
            long,
            float,
            Rvalue::RoundingCast(Mode::Strict, long, float, x),
        ),
        (
            "from a float",
            float,
            long,
            Rvalue::SaturatingCast(float, long, x),
        ),
        (
            "zeros",
            long,
            long,
            Rvalue::Unary(UnaryOp::TrailingZeros, long, x),
        ),
        (
            "swap",
            long,
            long,
            Rvalue::Unary(UnaryOp::SwapBytes, long, x),
        ),
        (
            "abs",
            long,
            long,
            Rvalue::Unary(UnaryOp::Abs(Mode::Wrapping), long, x),
        ),
        (
            "max",
            long,
            long,
            Rvalue::Binary(BinaryOp::Max(Mode::Strict), long, x, y),
        ),
        (
            "saturating",
            long,
            long,
            Rvalue::Binary(BinaryOp::Mul(Mode::Saturating), long, x, y),
        ),
    ];
    for (name, from, to, rvalue) in forms {
        let takes = compiles(&computing(from, to, rvalue).get(), &mut worker);
        println!("128 bits, {}: {}", name, takes);
    }
}

/// Returns the value, of two arguments.
fn computing(from: Ty, to: Ty, rvalue: Rvalue<'_>) -> PackedFunction {
    let mut body = BodyBuf::new();
    body.push(&Statement::Assign(2, rvalue));
    body.push(&Statement::Return(Operand::Copy(2)));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[from, from]),
        result: to,
        variables: List::new(&[to]),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn compiles(function: &Function<'_>, worker: &mut Worker) -> bool {
    let items = ItemMap::new(CompilationConfig::default());
    let Ok(layouts) = Layouts::new(&function.generics, &mut &items) else {
        return false;
    };
    let (id, signatures) = (ItemId::root("tested"), Signatures::new());
    worker.compile(id, function, &layouts, &signatures).is_ok()
}

/// Returns its first argument, whose type is open.
fn shared_with_words(words: usize) -> PackedFunction {
    let mut parameters = vec![Ty::Term(0)];
    parameters.resize(words, Ty::Int(IntTy::U64));
    let mut body = BodyBuf::new();
    body.push(&Statement::Return(Operand::Copy(0)));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 1,
            terms: TermBuf::new().as_list(),
        },
        parameters: List::new(&parameters),
        result: Ty::Term(0),
        variables: List::empty(),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn returns(number: u64) -> BodyBuf {
    let mut body = BodyBuf::new();
    body.push(&Statement::Return(Operand::Constant(Ty::Usize, number)));
    body
}

fn long_match() -> PackedFunction {
    let mut arms = ArmBuf::new();
    arms.push_arm(List::new(&[0, 1 << 64]), &mut returns(1));
    arms.push_arm(List::new(&[u128::MAX]), &mut returns(2));
    let (mut body, otherwise) = (BodyBuf::new(), returns(3));
    let key = Operand::Copy(0);
    body.push(&Statement::Switch(key, arms.as_list(), otherwise.as_body()));

    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(&[Ty::Int(IntTy::U128)]),
        result: Ty::Usize,
        variables: List::empty(),
        entry: Entry::Start,
        body: body.as_body(),
    })
}
