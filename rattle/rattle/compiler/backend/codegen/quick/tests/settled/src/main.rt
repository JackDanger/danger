// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles comparisons by the flat backend, into the folder that the argument names. A program aborts
//! unless each gives what this program works out. It also prints which are folded: `1` or `0` if the
//! code is that of a function with this answer, and `?` if it still compares.

use base::ItemId;
use layout::Layouts;
use mir::BinaryOp::{Add, Eq, Ge, Gt, Le, Lt, Ne, Sub};
use mir::Mode::Wrapping;
use mir::Operand::{Constant, Copy};
use mir::{
    AbortKind, BinaryOp, BodyBuf, Entry, Format, Function, FunctionRef, Generics, IntTy, List,
    Operand, PackedFunction, Place, Rvalue, Statement, Ty,
};
use std::cmp::Ordering;
use test_programs::{Backend, Fixed, Program, executable, save};
use x64_backend::{Compiled, Signatures};

const U8: Ty = Ty::Int(IntTy::U8);

const I8: Ty = Ty::Int(IntTy::I8);

const U16: Ty = Ty::Int(IntTy::U16);

const U32: Ty = Ty::Int(IntTy::U32);

const I32: Ty = Ty::Int(IntTy::I32);

const U64: Ty = Ty::Int(IntTy::U64);

const I64: Ty = Ty::Int(IntTy::I64);

const DOUBLE: Ty = Ty::MaybeNan(Format::Binary64);

const CONDITIONS: [BinaryOp; 6] = [Eq, Ne, Lt, Le, Gt, Ge];

/// As a double, the last is a NaN.
const ARGUMENTS: [u64; 8] = [0, 1, 0x7F, 0xFF, 0xFFFF, 0xFFFF_FFFF, 1 << 63, u64::MAX];

const NEAR: u64 = 11;

const FAR: u64 = 37;

const LENGTH: u64 = FAR - NEAR;

/// The locals after the two parameters.
const LEFT: u32 = 2;

const RIGHT: u32 = 3;

const ANSWER: u32 = 4;

const SLOT: u32 = 5;

const SIGN: u32 = 6;

/// How the sides are made of the parameters `x` and `y`.
#[derive(Clone, Copy)]
enum Sides {
    /// `x`, cast to the compared type, and a constant.
    Cast(u64),
    /// `(x + end) - (x + start)`, and a constant.
    Distance(u64, u64, u64),
    /// The same from `y` to `x`.
    Apart(u64),
    Same,
    /// `(y + x) - y` and `x`, in either order.
    Added(bool),
    /// `(y + x) - y` and `y`.
    AddedTo,
    /// `x` and what is read back from where it was stored, in a branch.
    Stored,
    /// Two tests that differ if `x - x` overflows, where the second `x` is read back likewise.
    Overflow,
}

/// A name, the parameters' type, the compared type, and the sides.
type Group = (&'static str, Ty, Ty, Vec<Sides>);

fn groups() -> Vec<Group> {
    let casts = |most: u64| [0, 1, most - 1, most, most.wrapping_add(1)]
        .map(Sides::Cast)
        .to_vec();
    let around = |end: u64, start: u64| {
        let length = end.wrapping_sub(start);
        let numbers = [length - 1, length, length + 1, 0, 1 << 63];
        numbers.map(|it| Sides::Distance(end, start, it)).to_vec()
    };
    let alike = vec![
        Sides::Same,
        Sides::Added(true),
        Sides::Added(false),
        Sides::Stored,
        Sides::AddedTo,
    ];
    let narrow = vec![Sides::Same, Sides::Distance(FAR, NEAR, LENGTH)];
    vec![
        ("byte", U8, U8, casts(0xFF)[..4].to_vec()),
        ("word", U64, U64, casts(u64::MAX)[..4].to_vec()),
        ("byte_in_half", U8, U32, casts(0xFF)),
        ("byte_in_word", U8, U64, casts(0xFF)),
        ("two_bytes_in_word", U16, U64, casts(0xFFFF)),
        ("half_in_word", U32, U64, casts(0xFFFF_FFFF)),
        ("byte_in_signed_half", U8, I32, casts(0xFF)),
        ("half_in_signed_word", U32, I64, casts(0xFFFF_FFFF)),
        ("signed_byte_in_word", I8, I64, casts(0xFF)),
        ("forward", U64, U64, around(FAR, NEAR)),
        ("backward", U64, U64, around(NEAR, FAR)),
        ("signed_forward", I64, I64, around(FAR, NEAR)),
        ("signed_backward", I64, I64, around(NEAR, FAR)),
        ("apart", U64, U64, vec![Sides::Apart(LENGTH)]),
        ("alike", U64, U64, alike.clone()),
        ("signed_alike", I64, I64, alike),
        ("alike_halves", U32, U32, narrow.clone()),
        ("signed_alike_halves", I32, I32, narrow),
        ("doubles", DOUBLE, DOUBLE, vec![Sides::Same, Sides::Stored]),
        ("overflow", I64, I64, vec![Sides::Overflow]),
    ]
}

/// How many bits a word has above the type's.
fn spare_bits(ty: Ty) -> u32 {
    match ty {
        U8 | I8 => 56,
        U16 => 48,
        U32 | I32 => 32,
        _ => 0,
    }
}

fn cut(ty: Ty, bits: u64) -> u64 {
    bits << spare_bits(ty) >> spare_bits(ty)
}

fn number(ty: Ty, bits: u64) -> i128 {
    match ty {
        I8 | I32 | I64 => ((bits << spare_bits(ty)) as i64 >> spare_bits(ty)) as i128,
        _ => cut(ty, bits) as i128,
    }
}

/// `None` if a side is a NaN.
fn order(from: Ty, ty: Ty, sides: Sides, x: u64, y: u64) -> Option<Ordering> {
    let (left, right) = match sides {
        Sides::Cast(constant) => (number(from, x) as u64, constant),
        Sides::Distance(end, start, constant) => (end.wrapping_sub(start), constant),
        Sides::Apart(constant) => (x.wrapping_sub(y).wrapping_add(LENGTH), constant),
        Sides::Same | Sides::Stored if ty == DOUBLE && x == u64::MAX => return None,
        Sides::Same | Sides::Stored | Sides::Added(_) | Sides::Overflow => (x, x),
        Sides::AddedTo => (x, y),
    };
    Some(number(ty, left).cmp(&number(ty, right)))
}

fn holds(condition: BinaryOp, order: Option<Ordering>) -> bool {
    let Some(order) = order else {
        return condition == Ne;
    };
    match condition {
        Eq => order.is_eq(),
        Ne => order.is_ne(),
        Lt => order.is_lt(),
        Le => order.is_le(),
        Gt => order.is_gt(),
        _ => order.is_ge(),
    }
}

fn binary(body: &mut BodyBuf, local: u32, op: BinaryOp, ty: Ty, left: Operand, right: Operand) {
    body.push(&Statement::Assign(local, Rvalue::Binary(op, ty, left, right)));
}

fn distance(body: &mut BodyBuf, ty: Ty, end: u64, from: u32, start: u64) {
    binary(body, LEFT, Add(Wrapping), ty, Copy(0), Constant(ty, end));
    binary(
        body,
        RIGHT,
        Add(Wrapping),
        ty,
        Copy(from),
        Constant(ty, start),
    );
    binary(body, LEFT, Sub(Wrapping), ty, Copy(LEFT), Copy(RIGHT));
}

fn added(body: &mut BodyBuf, ty: Ty) {
    binary(body, LEFT, Add(Wrapping), ty, Copy(1), Copy(0));
    binary(body, LEFT, Sub(Wrapping), ty, Copy(LEFT), Copy(1));
}

fn gives(truth: bool) -> BodyBuf {
    let mut body = BodyBuf::new();
    body.push(&Statement::Return(Constant(Ty::Bool, truth as u64)));
    body
}

/// Puts `x` in `RIGHT` by way of an object, so that they are only alike once that is a variable.
fn stored(ty: Ty, mut rest: BodyBuf) -> BodyBuf {
    let (mut body, mut inner) = (BodyBuf::new(), BodyBuf::new());
    let slot = || Place {
        pointer: Copy(SLOT),
        ty,
        projections: List::empty(),
    };
    inner.push(&Statement::Store(slot(), Copy(0)));
    inner.push(&Statement::Assign(RIGHT, Rvalue::Load(slot())));
    inner.append(&mut rest);
    inner.push_cond(Copy(ANSWER), &mut gives(true), &mut gives(false));
    body.push_storage(SLOT, ty, &mut inner);
    body.push(&Statement::Unreachable);
    body
}

fn comparing(from: Ty, ty: Ty, sides: Sides, condition: BinaryOp) -> BodyBuf {
    let mut body = BodyBuf::new();
    let (left, right) = match sides {
        Sides::Cast(constant) => {
            body.push(&Statement::Assign(LEFT, Rvalue::Cast(from, ty, Copy(0))));
            (Copy(LEFT), Constant(ty, cut(ty, constant)))
        }
        Sides::Distance(end, start, constant) => {
            distance(&mut body, ty, end, 0, start);
            (Copy(LEFT), Constant(ty, constant))
        }
        Sides::Apart(constant) => {
            distance(&mut body, ty, FAR, 1, NEAR);
            (Copy(LEFT), Constant(ty, constant))
        }
        Sides::Same => (Copy(0), Copy(0)),
        Sides::Added(_) | Sides::AddedTo => {
            added(&mut body, ty);
            match sides {
                Sides::Added(true) => (Copy(LEFT), Copy(0)),
                Sides::Added(false) => (Copy(0), Copy(LEFT)),
                _ => (Copy(LEFT), Copy(1)),
            }
        }
        Sides::Stored => {
            binary(&mut body, ANSWER, condition, ty, Copy(0), Copy(RIGHT));
            return stored(ty, body);
        }
        Sides::Overflow => {
            binary(&mut body, LEFT, Sub(Wrapping), ty, Copy(0), Copy(RIGHT));
            binary(&mut body, ANSWER, Lt, ty, Copy(0), Copy(LEFT));
            binary(&mut body, SIGN, Lt, ty, Copy(RIGHT), Constant(ty, 0));
            binary(
                &mut body,
                ANSWER,
                condition,
                Ty::Bool,
                Copy(ANSWER),
                Copy(SIGN),
            );
            return stored(ty, body);
        }
    };
    binary(&mut body, ANSWER, condition, ty, left, right);
    body.push(&Statement::Return(Copy(ANSWER)));
    body
}

fn function(parameters: &[Ty], variables: &[Ty], gives: Ty, body: &BodyBuf) -> PackedFunction {
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: List::empty(),
        },
        parameters: List::new(parameters),
        result: gives,
        variables: List::new(variables),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

/// Aborts unless the call gives this.
fn check(main: &mut BodyBuf, id: ItemId, given: [Operand; 2], wanted: bool) {
    let callee = FunctionRef::Function(id, List::empty());
    main.push(&Statement::Call(0, callee, List::new(&given)));
    let (mut aborts, mut goes_on) = (BodyBuf::new(), BodyBuf::new());
    aborts.push(&Statement::Abort(AbortKind::UserAbort));
    if wanted {
        main.push_cond(Copy(0), &mut goes_on, &mut aborts);
    } else {
        main.push_cond(Copy(0), &mut aborts, &mut goes_on);
    }
}

/// The two functions that just answer come first, and `main` last.
fn program((_, from, ty, all): &Group) -> Program {
    let (from, ty) = (*from, *ty);
    let mut bodies = vec![gives(false), gives(true)];
    let mut main = BodyBuf::new();
    let id = |index: usize| ItemId::root("subject").child(&format!("{index}"));
    for sides in all {
        for condition in CONDITIONS {
            for (x, y) in ARGUMENTS.into_iter().zip(ARGUMENTS.into_iter().rev()) {
                let given = [Constant(from, cut(from, x)), Constant(from, cut(from, y))];
                let wanted = holds(condition, order(from, ty, *sides, x, y));
                check(&mut main, id(bodies.len()), given, wanted);
            }
            bodies.push(comparing(from, ty, *sides, condition));
        }
    }
    main.push(&Statement::Return(Constant(U8, 0)));

    let (mut functions, variables) = (Vec::new(), [ty, ty, Ty::Bool, Ty::RawPointer, Ty::Bool]);
    for (index, body) in bodies.iter().enumerate() {
        functions.push((
            id(index),
            function(&[from, from], &variables, Ty::Bool, body),
        ));
    }
    functions.push((Fixed::Main.id(), function(&[], &[Ty::Bool], U8, &main)));
    Program {
        functions,
        declarations: Vec::new(),
    }
}

#[derive(Drop)]
struct Flat {
    backend: flat::Backend,
    /// That of a declined function is empty.
    codes: Vec<Vec<u8>>,
}

impl Backend for Flat {
    fn compile<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        let compiled = self.backend.compile(id, function, layouts, signatures);
        let code = compiled.as_ref().map(|it| it.code.bytes().to_vec());
        self.codes.push(code.unwrap_or_default());
        compiled
    }
}

fn main() {
    println!("conditions: == != < <= > >=");
    let mut declined = 0;
    for group in groups() {
        let mut flat = Flat {
            backend: flat::Backend::new(),
            codes: Vec::new(),
        };
        save(group.0, executable(&program(&group), true, &mut flat));
        declined += flat.codes.iter().filter(|it| it.is_empty()).count();

        let (answers, subjects) = flat.codes[..flat.codes.len() - 1].split_at(2);
        let mut line = String::new();
        for (index, code) in subjects.iter().enumerate() {
            if index % CONDITIONS.len() == 0 {
                line.push(' ');
            }
            line.push(match answers.iter().position(|it| it == code) {
                Some(0) => '0',
                Some(_) => '1',
                None => '?',
            });
        }
        println!("{}:{line}", group.0);
    }
    println!("declined: {declined}");
}
