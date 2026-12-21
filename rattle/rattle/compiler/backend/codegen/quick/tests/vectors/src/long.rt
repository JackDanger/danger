// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Integers of 128 bits between this backend's functions and the simplest backend's.

use crate::checked;
use crate::harness::{Group, NEVER_INLINED, Subject, helper_id};
use crate::writer::{BYTE, WORD, Writer};
use base::ItemId;
use mir::BinaryOp::{Add, BitOr, BitXor, Mul, Rem, Shr, Sub};
use mir::Mode::{Strict, Wrapping};
use mir::Operand::{Constant, Copy, WideConstant};
use mir::{FunctionRef, IntTy, Intrinsic, List, Operand, PackedFunction, Rvalue, Statement, Ty};

const UNSIGNED: Ty = Ty::Int(IntTy::U128);

const SIGNED: Ty = Ty::Int(IntTy::I128);

/// The first of the functions that are left to the simplest backend.
const OUTSIDE: u64 = 910;

/// The same, for those that give a pointer to a function.
const POINTERS: u64 = 600;

/// How many words come before the first integer. With five it misses the registers by one.
const WORDS_BEFORE: [usize; 3] = [0, 5, 7];

#[derive(Clone, Copy)]
enum Road {
    Direct,
    Pointer,
}

pub fn long() -> Group {
    let mut group = Group::new("long");
    for (index, &before) in WORDS_BEFORE.iter().enumerate() {
        let index = index as u64;
        let (inside, outside) = (helper_id(NEVER_INLINED + index), outside_id(3 * index));
        for id in [inside, outside] {
            group.helpers.push((id, callee(before)));
            group.helpers.push((pointer_id(id), pointer_to(id)));
        }
        group.wanted.push(inside);

        for (number, road, name) in [(1, Road::Direct, "direct"), (2, Road::Pointer, "pointer")] {
            let relay_id = outside_id(3 * index + number);
            group.helpers.push((relay_id, relay(inside, road, before)));
            caller(
                &mut group,
                &format!("out {} {}", name, before),
                outside,
                road,
                before,
            );
            caller(
                &mut group,
                &format!("within {} {}", name, before),
                inside,
                road,
                before,
            );
            caller(
                &mut group,
                &format!("in {} {}", name, before),
                relay_id,
                Road::Direct,
                before,
            );
        }
    }
    aligned(&mut group);
    checked::add_to(&mut group);
    group
}

fn outside_id(index: u64) -> ItemId {
    ItemId::from_bits(OUTSIDE + index)
}

fn pointer_id(to: ItemId) -> ItemId {
    ItemId::from_bits(POINTERS + to.to_bits() % 200)
}

fn pointer_to(to: ItemId) -> PackedFunction {
    let mut w = Writer::new(0);
    let direct = FunctionRef::Function(to, List::empty());
    let pointer = w.compute(Ty::NonNull, Rvalue::FunctionPointer(direct));
    w.finish(Ty::NonNull, pointer)
}

fn parameters(w: &mut Writer, before: usize) -> Vec<Operand> {
    let mut all = Vec::new();
    for _ in 0..before {
        all.push(w.parameter(WORD));
    }
    for ty in [UNSIGNED, BYTE, SIGNED] {
        all.push(w.parameter(ty));
    }
    all
}

fn cast(w: &mut Writer, from: Ty, to: Ty, value: Operand) -> Operand {
    w.compute(to, Rvalue::TruncatingCast(from, to, value))
}

/// Every bit of the result depends on every parameter.
fn callee(before: usize) -> PackedFunction {
    let mut w = Writer::new(0);
    let all = parameters(&mut w, before);
    let factor = WideConstant(UNSIGNED, 0x9E37_79B9_7F4A_7C15_F39C_C060_5CED_C835);

    let mut total = all[before];
    for &word in &all[..before] {
        let wide = cast(&mut w, WORD, UNSIGNED, word);
        let scaled = w.binary(Mul(Wrapping), UNSIGNED, total, factor);
        total = w.binary(Add(Wrapping), UNSIGNED, scaled, wide);
    }
    let moved = w.binary(Shr(Wrapping), SIGNED, all[before + 2], all[before + 1]);
    let moved = cast(&mut w, SIGNED, UNSIGNED, moved);
    let scaled = w.binary(Mul(Wrapping), UNSIGNED, total, factor);
    let result = w.binary(Sub(Wrapping), UNSIGNED, scaled, moved);
    w.finish(UNSIGNED, result)
}

fn relay(to: ItemId, road: Road, before: usize) -> PackedFunction {
    let mut w = Writer::new(0);
    let all = parameters(&mut w, before);
    let result = call(&mut w, to, road, &all);
    w.finish(UNSIGNED, result)
}

fn call(w: &mut Writer, to: ItemId, road: Road, arguments: &[Operand]) -> Operand {
    let Road::Pointer = road else {
        return w.call(UNSIGNED, to, arguments);
    };
    let pointer = w.call(Ty::NonNull, pointer_id(to), &[]);
    let (local, callee) = (w.local(UNSIGNED), FunctionRef::Indirect(pointer));
    w.push(Statement::Call(local, callee, List::new(arguments)));
    Copy(local)
}

fn caller(group: &mut Group, name: &str, to: ItemId, road: Road, before: usize) {
    let mut s = Subject::new();
    let mut arguments = Vec::new();
    for index in 0..before {
        arguments.push(s.w.load(s.data, 8 * index as u64, WORD));
    }
    arguments.push(s.w.load(s.data, 64, UNSIGNED));
    arguments.push(s.w.truncated(BYTE, s.word));
    arguments.push(s.w.load(s.data, 80, SIGNED));

    let result = call(&mut s.w, to, road, &arguments);
    s.w.store(s.data, 96, UNSIGNED, result);
    let high =
        s.w.binary(Shr(Strict), UNSIGNED, result, Constant(BYTE, 64));
    let both = s.w.binary(BitXor, UNSIGNED, result, high);
    let word = cast(&mut s.w, UNSIGNED, WORD, both);
    group.add(name, s, word);
}

/// Storage after a byte's, and after a word's.
fn aligned(group: &mut Group) {
    let mut s = Subject::new();
    let remainders = s.w.variable(Ty::Usize, Constant(Ty::Usize, 0));
    let types = [BYTE, UNSIGNED, WORD, SIGNED];
    let mut pointers = Vec::new();
    for _ in types {
        pointers.push(s.w.open_storage());
    }
    for index in [1, 3] {
        let (pointer, ty) = ([Copy(pointers[index])], types[index]);
        let value = s.w.load(s.data, 16 * index as u64, ty);
        s.w.store(pointer[0], 0, ty, value);
        let address = Rvalue::Intrinsic(Intrinsic::Addr, List::new(&pointer));
        let address = s.w.compute(Ty::Usize, address);
        let rest =
            s.w.binary(Rem(Strict), Ty::Usize, address, Constant(Ty::Usize, 16));
        let either = s.w.binary(BitOr, Ty::Usize, Copy(remainders), rest);
        s.w.assign(remainders, either);
        let back = s.w.load(pointer[0], 0, ty);
        s.w.store(s.data, 64 + 16 * index as u64, ty, back);
    }
    for index in (0..types.len()).rev() {
        s.w.close_storage(pointers[index], types[index]);
    }
    let word = cast(&mut s.w, Ty::Usize, WORD, Copy(remainders));
    group.add("aligned", s, word);
}
