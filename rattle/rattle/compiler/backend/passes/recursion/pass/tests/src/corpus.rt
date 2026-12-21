// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The functions, as lowering writes them.

use crate::build::{Code, LONG, function, itself};
use mir::Operand::{Constant, Copy};
use mir::{
    Arm, ArmBuf, BinaryOp, FunctionRef, GenericArg, List, Mode, PackedFunction, Place, Rvalue,
    Statement, Ty,
};

/// `if b == 0 { a } else { gcd(b, a % b) }`
pub fn gcd() -> PackedFunction {
    let again = Code::new()
        .binary(3, BinaryOp::Rem(Mode::Strict), Copy(0), Copy(1))
        .recur(4, &[], &[Copy(1), Copy(3)])
        .set(5, Copy(4));
    let body = Code::new()
        .is_zero(2, 1)
        .branch(2, Code::new().set(5, Copy(0)), again)
        .give(Copy(5));
    function(0, &[LONG, LONG], LONG, &[Ty::Bool, LONG, LONG, LONG], &body)
}

/// `rotate(n - 1, b, c, a)`
pub fn rotate() -> PackedFunction {
    let body = Code::new()
        .base_case(4, Copy(1))
        .less_one(5, 0)
        .recur(6, &[], &[Copy(5), Copy(2), Copy(3), Copy(1)])
        .give(Copy(6));
    function(
        0,
        &[LONG, LONG, LONG, LONG],
        LONG,
        &[Ty::Bool, LONG, LONG],
        &body,
    )
}

fn joining(operator: BinaryOp) -> PackedFunction {
    let body = Code::new()
        .base_case(1, Constant(LONG, 1))
        .less_one(2, 0)
        .recur(3, &[], &[Copy(2)])
        .binary(4, operator, Copy(0), Copy(3))
        .give(Copy(4));
    function(0, &[LONG], LONG, &[Ty::Bool, LONG, LONG, LONG], &body)
}

/// `n * factorial(n - 1)`
pub fn factorial() -> PackedFunction {
    joining(BinaryOp::Mul(Mode::Strict))
}

/// `n - f(n - 1)`
pub fn subtracting() -> PackedFunction {
    joining(BinaryOp::Sub(Mode::Strict))
}

pub fn fibonacci() -> PackedFunction {
    let body = Code::new()
        .binary(1, BinaryOp::Lt, Copy(0), Constant(LONG, 2))
        .branch(1, Code::new().give(Copy(0)), Code::new())
        .less_one(2, 0)
        .recur(3, &[], &[Copy(2)])
        .less_one(2, 2)
        .recur(4, &[], &[Copy(2)])
        .binary(5, BinaryOp::Add(Mode::Strict), Copy(3), Copy(4))
        .give(Copy(5));
    function(0, &[LONG], LONG, &[Ty::Bool, LONG, LONG, LONG, LONG], &body)
}

/// It returns `()`, and not what the call gave.
#[unconfined]
pub fn count_down() -> PackedFunction {
    let body = Code::new()
        .base_case(1, Constant(Ty::Unit, 0))
        .less_one(2, 0)
        .recur(3, &[], &[Copy(2)])
        .give(Constant(Ty::Unit, 0));
    function(0, &[LONG], Ty::Unit, &[Ty::Bool, LONG, Ty::Unit], &body)
}

/// `n == 0 || either(n - 1)`
#[unconfined]
pub fn either() -> PackedFunction {
    let left = Code::new()
        .is_zero(1, 0)
        .branch(1, Code::new(), Code::new().exit(0))
        .exit(1);
    let both = Code::new()
        .block(left)
        .less_one(2, 0)
        .recur(3, &[], &[Copy(2)])
        .branch(3, Code::new(), Code::new().exit(1));
    let holds = Code::new()
        .block(both)
        .set(4, Constant(Ty::Bool, 1))
        .exit(1);
    let value = Code::new().block(holds).set(4, Constant(Ty::Bool, 0));
    let body = Code::new().block(value).give(Copy(4));
    function(
        0,
        &[LONG],
        Ty::Bool,
        &[Ty::Bool, LONG, Ty::Bool, Ty::Bool],
        &body,
    )
}

fn store_through(pointer: u32, ty: Ty, value: u32) -> Code {
    let place = Place {
        pointer: Copy(pointer),
        ty,
        projections: List::empty(),
    };
    Code::new().then(&Statement::Store(place, Copy(value)))
}

/// The call is in a loop of the function's own, after a storage has ended.
pub fn from_a_loop() -> PackedFunction {
    let stores = store_through(2, LONG, 0);
    let round = Code::new()
        .base_case(1, Constant(LONG, 9))
        .then(&Statement::WithStorage(2, LONG, stores.out.as_body()))
        .less_one(3, 0)
        .recur(4, &[], &[Copy(3)])
        .give(Copy(4));
    let body = Code::new().then(&Statement::Loop(round.out.as_body()));
    function(
        0,
        &[LONG],
        LONG,
        &[Ty::Bool, Ty::NonNull, LONG, LONG],
        &body,
    )
}

/// `fn fill<T>(n, at: &mut T) { *at = load(at); fill::<T>(n - 1, at) }`, as shared code
pub fn shared() -> PackedFunction {
    let place = Place {
        pointer: Copy(1),
        ty: Ty::Term(0),
        projections: List::empty(),
    };
    let body = store_through(1, Ty::Term(0), 4)
        .less_one(3, 0)
        .recur(5, &[GenericArg::Known(0)], &[Copy(3), Copy(1)])
        .give(Copy(5));
    let whole = Code::new()
        .base_case(2, Constant(Ty::Unit, 0))
        .then(&Statement::Assign(4, Rvalue::Load(place)))
        .block(body);
    let variables = [Ty::Bool, LONG, Ty::Term(0), Ty::Unit];
    function(1, &[LONG, Ty::NonNull], Ty::Unit, &variables, &whole)
}

/// `object.area() + dynamic(n - 1, object)`, through a table
pub fn dynamic() -> PackedFunction {
    let method = FunctionRef::Method(GenericArg::FromTable(Copy(2)), itself(), 0, List::empty());
    let body = Code::new()
        .base_case(3, Constant(LONG, 0))
        .then(&Statement::Call(4, method, List::new(&[Copy(1)])))
        .less_one(5, 0)
        .recur(6, &[], &[Copy(5), Copy(1), Copy(2)])
        .binary(7, BinaryOp::Add(Mode::Wrapping), Copy(4), Copy(6))
        .give(Copy(7));
    let variables = [Ty::Bool, LONG, LONG, LONG, LONG];
    function(
        0,
        &[LONG, Ty::NonNull, Ty::NonNull],
        LONG,
        &variables,
        &body,
    )
}

/// `match n { 0 => 5, 1 => f(0), _ => f(n - 1) ^ 1000 }`
pub fn in_arms() -> PackedFunction {
    let zero = Code::new().set(3, Constant(LONG, 5));
    let one = Code::new().recur(3, &[], &[Constant(LONG, 0)]);
    let more = Code::new()
        .less_one(1, 0)
        .recur(2, &[], &[Copy(1)])
        .binary(3, BinaryOp::BitXor, Copy(2), Constant(LONG, 1000));
    let mut arms = ArmBuf::new();
    arms.push(&Arm {
        keys: List::new(&[0]),
        body: zero.out.as_body(),
    });
    arms.push(&Arm {
        keys: List::new(&[1]),
        body: one.out.as_body(),
    });
    let choice = Statement::Switch(Copy(0), arms.as_list(), more.out.as_body());
    let body = Code::new().then(&choice).give(Copy(3));
    function(0, &[LONG], LONG, &[LONG, LONG, LONG], &body)
}

/// `1 + length(n - 1)`, as a `usize`
pub fn length() -> PackedFunction {
    let one = Constant(Ty::Usize, 1);
    let sum = Rvalue::Binary(BinaryOp::Add(Mode::Strict), Ty::Usize, one, Copy(3));
    let body = Code::new()
        .base_case(1, Constant(Ty::Usize, 0))
        .less_one(2, 0)
        .recur(3, &[], &[Copy(2)])
        .then(&Statement::Assign(4, sum))
        .give(Copy(4));
    let variables = [Ty::Bool, LONG, Ty::Usize, Ty::Usize];
    function(0, &[LONG], Ty::Usize, &variables, &body)
}

/// The callee is lent the caller's storage.
pub fn lending() -> PackedFunction {
    let inner = Code::new().recur(2, &[], &[Copy(1)]).give(Copy(2));
    let body = Code::new().then(&Statement::WithStorage(1, LONG, inner.out.as_body()));
    function(0, &[Ty::NonNull], LONG, &[Ty::NonNull, LONG], &body)
}
