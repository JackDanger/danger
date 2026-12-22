// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each body has one group of features.

use crate::families;
use crate::library::{id, no_generics};
use crate::sketch::{Sketch, site};
use base::{ItemId, Name};
use body::{
    BinaryOp, Callee, Coroutine, Function, Home, Operand, Rvalue, Statement, Step, Variable,
};
use scribe::Plan;
use types::{Access, FloatTy, Generics, Head, IntTy, Parameter, Scalar, Ty};

pub fn functions() -> Vec<(&'static str, Function)> {
    vec![
        ("flags", flags()),
        ("unpacking", unpacking()),
        ("elements", elements()),
        ("calls", calls()),
        ("intrinsics", intrinsics()),
        ("generics", generics()),
        ("exits", exits()),
        ("casts", casts()),
        ("rare values", rare_values()),
        ("rare intrinsics", rare_intrinsics()),
        ("pointer as closure", pointer_as_closure()),
        ("family", families::types()),
        ("family calls", families::calls()),
    ]
}

/// Moves one field on a branch, and drops what is left.
fn flags() -> Function {
    let mut it = Sketch::new(0);
    let (unit, loud) = (it.unit(), it.named("Loud", &[]));
    let test = it.ty(Head::Scalar(Scalar::Bool), &[]);
    let pair = it.ty(Head::Tuple, &[loud, loud]);
    let drop = it.ty(Head::Impl(id("LoudDrop")), &[]);
    let (given, moves) = (
        it.declare(pair, Home::InLocal),
        it.declare(test, Home::InLocal),
    );
    let (kept, taken) = (
        it.declare(pair, Home::OnStack),
        it.declare(loud, Home::InLocal),
    );
    let whole = it.place(kept);
    let first = it.builder.step(whole, Step::Field(0), loud);
    let second = it.builder.step(whole, Step::Field(1), loud);
    it.builder.flag(second);
    it.builder.flag(first);

    it.builder.begin_scope(site());
    it.push(Statement::Write(whole, Operand::Move(given)));
    it.builder.begin_branch(site(), Operand::Copy(moves));
    it.assign(taken, Rvalue::Take(first));
    it.builder.begin_otherwise();
    it.push(Statement::Replace(second, Operand::Move(taken), drop));
    it.builder.end();
    it.push(Statement::Drop(first, drop));
    it.push(Statement::Drop(second, drop));
    it.push(Statement::Return(Operand::Constant(unit, 0)));
    it.builder.end_scope(&[kept]);
    it.finish(no_generics(), 2, unit)
}

/// Takes apart what an owning reference points to.
fn unpacking() -> Function {
    let mut it = Sketch::new(0);
    let (unit, loud) = (it.unit(), it.named("Loud", &[]));
    let option = it.named("Option", &[loud]);
    let owner = it.reference(Access::Owning, option);
    let lent = it.reference(Access::Owning, loud);
    let drop = it.ty(Head::Impl(id("LoudDrop")), &[]);
    let (given, borrowed) = (
        it.declare(owner, Home::InLocal),
        it.declare(lent, Home::InLocal),
    );
    let pointer = it.place(given);
    let whole = it.builder.step(pointer, Step::Deref, option);
    let step = Step::Payload {
        variant: 1,
        index: 0,
    };
    let inside = it.builder.step(whole, step, loud);
    it.builder.flag(whole);
    it.builder.flag(inside);

    it.builder.begin_switch(site(), whole, &[1, 2]);
    it.push(Statement::Unpack(whole, 1));
    it.assign(borrowed, Rvalue::Borrow(Access::Owning, inside));
    it.builder.begin_otherwise();
    it.push(Statement::Unreachable);
    it.builder.end();
    it.push(Statement::Drop(inside, drop));
    it.push(Statement::Return(Operand::Constant(unit, 0)));
    it.finish(no_generics(), 1, unit)
}

/// `slice[i][i][i]`, through a slice, an array and a slice in memory.
fn elements() -> Function {
    let mut it = Sketch::new(0);
    let (byte, word) = (it.int(IntTy::U8), it.int(IntTy::Usize));
    let two = it.ty(Head::Number(2), &[]);
    let bytes = it.slice(byte);
    let array = it.ty(Head::Array, &[bytes, two]);
    let arrays = it.slice(array);
    let to_array = it.reference(Access::Shared, array);
    let slices = it.slice(bytes);
    let (given, index) = (
        it.declare(arrays, Home::InLocal),
        it.declare(word, Home::InLocal),
    );
    let (read, copied) = (
        it.declare(byte, Home::InLocal),
        it.declare(bytes, Home::InLocal),
    );
    let (borrowed, widened) = (
        it.declare(to_array, Home::InLocal),
        it.declare(slices, Home::InLocal),
    );
    let root = it.place(given);
    let first = it.builder.step(root, Step::Element(index), array);
    let second = it.builder.step(first, Step::Element(index), bytes);
    let third = it.builder.step(second, Step::Element(index), byte);

    it.assign(copied, Rvalue::Reborrow(second));
    it.assign(borrowed, Rvalue::Borrow(Access::Shared, first));
    it.assign(widened, Rvalue::ToSlice(Operand::Move(borrowed), two));
    it.assign(read, Rvalue::Read(third));
    it.push(Statement::Return(Operand::Copy(read)));
    it.finish(no_generics(), 2, byte)
}

/// Through a box's table, an impl's own method, a default method and a pointer.
fn calls() -> Function {
    let mut it = Sketch::new(0);
    let (byte, loud) = (it.int(IntTy::U8), it.named("Loud", &[]));
    let head = Head::Bound {
        trait_id: id("Shape"),
        binds: 0,
        has_self: false,
    };
    let bound = it.ty(head, &[]);
    let head = Head::Bound {
        trait_id: id("Drop"),
        binds: 0,
        has_self: false,
    };
    let owned = it.ty(head, &[]);
    let object = it.object(&[bound, owned]);
    let boxed = it.named("BoxDyn", &[object]);
    let shape = it.ty(Head::Impl(id("LoudShape")), &[]);
    let drop = it.ty(Head::Impl(id("LoudDrop")), &[]);
    let bundle = it.ty(Head::DynTable, &[loud, drop, shape]);
    let pointer = it.named("NonNull", &[loud]);
    let head = Head::Function {
        binds: 0,
        is_unsafe: false,
    };
    let measure = it.ty(head, &[byte, pointer]);
    let methods = it.named("Table", &[loud, object]);
    let (given, got) = (
        it.declare(boxed, Home::InLocal),
        it.declare(byte, Home::InLocal),
    );
    let address = it.declare(pointer, Home::InLocal);
    let (code, table) = (
        it.declare(measure, Home::InLocal),
        it.declare(methods, Home::InLocal),
    );
    let arguments = it.builder.arguments(&[], &[]);
    let markers = it.builder.types(&[]);

    let through_table = Callee::DynMethod {
        in_part: Some(2),
        trait_id: id("Shape"),
        index: 1,
        arguments,
    };
    it.call(
        got,
        through_table,
        &[Operand::Move(given), Operand::Copy(got)],
    );
    for index in [0, 2] {
        let method = Callee::Method {
            witness: shape,
            trait_id: id("Shape"),
            index,
            arguments,
        };
        it.call(got, method, &[Operand::Copy(address)]);
        let callee = it.builder.callee(method);
        it.assign(code, Rvalue::ToPointer(callee));
    }
    it.call(got, Callee::Indirect(code), &[Operand::Copy(address)]);
    it.assign(table, Rvalue::ToTable(bundle, markers));
    it.push(Statement::Return(Operand::Copy(got)));
    it.finish(no_generics(), 1, byte)
}

fn intrinsics() -> Function {
    let mut it = Sketch::new(0);
    let (unit, loud) = (it.unit(), it.named("Loud", &[]));
    let (word, signed) = (it.int(IntTy::U32), it.int(IntTy::I32));
    let raw = it.ty(Head::Pointer { is_mutable: true }, &[word]);
    let drop = it.ty(Head::Impl(id("LoudDrop")), &[]);
    let copy = it.ty(Head::Impl(id("LoudCopy")), &[]);
    let (target, value) = (
        Operand::Copy(it.declare(raw, Home::InLocal)),
        it.declare(word, Home::InLocal),
    );
    let nothing = it.declare(unit, Home::InLocal);

    it.call_named(
        nothing,
        "store",
        &[loud, copy],
        &[target, Operand::Copy(value)],
    );
    it.call_named(
        value,
        "swap_seq_cst",
        &[word],
        &[target, Operand::Copy(value)],
    );
    it.call_named(
        value,
        "bit_cast",
        &[signed, word],
        &[Operand::Constant(signed, 7)],
    );
    it.call_named(nothing, "drop_in_place", &[loud, drop], &[target]);
    it.call_named(value, "write", &[], &[Operand::Copy(value), target]);
    it.push(Statement::Unreachable);
    it.finish(no_generics(), 2, unit)
}

/// `fn<T: Copy + Drop>(value: T)`, which passes on a tuple and an array with their witnesses.
fn generics() -> Function {
    let mut it = Sketch::new(3);
    let (own, copy, drop) = (Ty::from_index(0), Ty::from_index(1), Ty::from_index(2));
    let unused = it.ty(Head::Impl(id("LoudShape")), &[]);
    let mut parameters = vec![Parameter::Type(Name::new("T"))];
    for name in ["Copy", "Drop"] {
        let head = Head::Bound {
            trait_id: id(name),
            binds: 0,
            has_self: true,
        };
        parameters.push(Parameter::Witness(it.ty(head, &[own])));
    }
    let (never, three) = (it.ty(Head::Never, &[]), it.ty(Head::Number(3), &[]));
    let pair = it.ty(Head::Tuple, &[own, own]);
    let array = it.ty(Head::Array, &[own, three]);
    let pair_copy = it.ty(Head::BuiltIn(id("Copy")), &[pair, copy, copy]);
    let pair_drop = it.ty(Head::BuiltIn(id("Drop")), &[pair, drop, drop]);
    let array_drop = it.ty(Head::BuiltIn(id("Drop")), &[array, drop]);
    let self_part = it.ty(Head::Part(0), &[drop]);
    let (value, made) = (
        it.declare(own, Home::InLocal),
        it.declare(pair, Home::InLocal),
    );
    let (filled, end) = (
        it.declare(array, Home::InLocal),
        it.declare(never, Home::InLocal),
    );
    let place = it.place(value);

    it.push(Statement::Note(body::Note::Requires(place, unused)));
    let fields = it
        .builder
        .operands(&[Operand::Copy(value), Operand::Copy(value)]);
    it.assign(made, Rvalue::Construct(0, fields));
    it.assign(filled, Rvalue::Repeat(Operand::Copy(value), three));
    let terms = [pair, pair_copy, pair_drop, array_drop, self_part];
    it.call_named(
        end,
        "consume",
        &terms,
        &[Operand::Move(made), Operand::Move(filled)],
    );
    it.push(Statement::Unreachable);

    let generics = Generics::new(Vec::new(), parameters, Vec::new(), Vec::new(), 0);
    it.finish(generics, 1, never)
}

/// Each way out of nested scopes.
fn exits() -> Function {
    let mut it = Sketch::new(0);
    let (byte, loud) = (it.int(IntTy::U8), it.named("Loud", &[]));
    let pair = it.ty(Head::Tuple, &[loud, byte]);
    let key = it.declare(byte, Home::InLocal);
    let (outer, inner, other) = (
        it.declare(pair, Home::OnStack),
        it.declare(loud, Home::OnStack),
        it.declare(pair, Home::OnStack),
    );
    let tested = it.place(key);

    it.builder.begin_block(site());
    it.builder.begin_scope(site());
    it.builder.begin_loop(site());
    it.builder.begin_scope(site());
    it.builder.begin_switch(site(), tested, &[0]);
    it.push(Statement::Exit(0));
    it.builder.begin_arm(&[1]);
    it.push(Statement::Exit(1));
    it.builder.begin_otherwise();
    it.push(Statement::Return(Operand::Copy(key)));
    it.builder.end();
    it.builder.end_scope(&[inner, other]);
    it.builder.end();
    it.builder.end_scope(&[outer]);
    it.builder.end();
    it.push(Statement::Return(Operand::Constant(byte, 9)));
    it.finish(no_generics(), 1, byte)
}

fn casts() -> Function {
    let mut it = Sketch::new(0);
    let (byte, word) = (it.int(IntTy::U8), it.int(IntTy::Usize));
    let raw = it.ty(Head::Pointer { is_mutable: false }, &[byte]);
    let raw_raw = it.ty(Head::Pointer { is_mutable: true }, &[raw]);
    let (pointer, number) = (
        it.declare(raw_raw, Home::InLocal),
        it.declare(word, Home::InLocal),
    );
    let (small, other) = (
        it.declare(byte, Home::InLocal),
        it.declare(raw, Home::InLocal),
    );
    let root = it.place(pointer);
    let once = it.builder.step(root, Step::Deref, raw);
    let twice = it.builder.step(once, Step::Deref, byte);

    it.assign(number, Rvalue::Cast(Operand::Copy(pointer)));
    it.assign(other, Rvalue::Cast(Operand::Copy(pointer)));
    it.assign(other, Rvalue::Cast(Operand::Copy(number)));
    it.assign(other, Rvalue::Cast(Operand::Constant(word, 8)));
    it.assign(small, Rvalue::Read(twice));
    it.assign(number, Rvalue::Cast(Operand::Copy(small)));
    let sum = Rvalue::Binary(BinaryOp::Shl, Operand::Copy(number), Operand::Copy(small));
    it.assign(number, sum);
    for op in [BinaryOp::Add, BinaryOp::Lt] {
        let value = Rvalue::Binary(op, Operand::Copy(small), Operand::Constant(byte, 1));
        it.assign(small, value);
    }
    it.assign(other, Rvalue::BorrowStatic(ItemId::root("a")));
    it.assign(other, Rvalue::ThreadLocal(ItemId::root("b")));
    it.push(Statement::Return(Operand::Copy(number)));
    it.finish(no_generics(), 1, word)
}

/// `fn<const N: usize>`, with tags, a const argument and the other built-in drops.
fn rare_values() -> Function {
    let mut it = Sketch::new(1);
    let (word, tag, loud) = (
        it.int(IntTy::Usize),
        it.int(IntTy::U32),
        it.named("Loud", &[]),
    );
    let option = it.named("Option", &[loud]);
    let blank = it.ty(Head::MaybeUninit, &[option]);
    let owner = it.reference(Access::OwningPinned, loud);
    let drop = it.ty(Head::Impl(id("LoudDrop")), &[]);
    let drop_owner = it.ty(Head::BuiltIn(id("Drop")), &[owner, drop]);
    let drop_nothing = it.ty(Head::BuiltIn(id("Drop")), &[blank]);
    let (given, found, count) = (
        it.declare(option, Home::InLocal),
        it.declare(tag, Home::InLocal),
        it.declare(word, Home::InLocal),
    );
    let (stored, owned, empty) = (
        it.declare(option, Home::OnStack),
        it.declare(owner, Home::OnStack),
        it.declare(blank, Home::OnStack),
    );
    let (in_local, in_memory) = (it.place(given), it.place(stored));
    let (owning, unwritten) = (it.place(owned), it.place(empty));

    it.builder.begin_scope(site());
    it.assign(found, Rvalue::VariantOf(in_local));
    it.push(Statement::Write(in_memory, Operand::Move(given)));
    it.assign(found, Rvalue::VariantOf(in_memory));
    it.assign(count, Rvalue::ConstValue(Ty::from_index(0)));
    it.push(Statement::Write(unwritten, Operand::Constant(blank, 0)));
    it.push(Statement::Drop(owning, drop_owner));
    it.push(Statement::Drop(unwritten, drop_nothing));
    it.push(Statement::Return(Operand::Copy(count)));
    it.builder.end_scope(&[stored, owned, empty]);

    let parameters = vec![Parameter::Const(Name::new("N"))];
    let generics = Generics::new(Vec::new(), parameters, Vec::new(), Vec::new(), 0);
    it.finish(generics, 1, word)
}

fn rare_intrinsics() -> Function {
    let mut it = Sketch::new(0);
    let (unit, loud) = (it.unit(), it.named("Loud", &[]));
    let (byte, word) = (it.int(IntTy::U8), it.int(IntTy::Isize));
    let test = it.ty(Head::Scalar(Scalar::Bool), &[]);
    let float = it.ty(Head::Scalar(Scalar::Float(FloatTy::Binary64)), &[]);
    let raw = it.ty(Head::Pointer { is_mutable: true }, &[byte]);
    let shape = it.ty(Head::Impl(id("LoudShape")), &[]);
    let drop = it.ty(Head::Impl(id("LoudDrop")), &[]);
    let (pointer, real) = (
        it.declare(raw, Home::InLocal),
        it.declare(float, Home::InLocal),
    );
    let (apart, small) = (
        it.declare(word, Home::InLocal),
        it.declare(byte, Home::InLocal),
    );
    let (same, nothing) = (
        it.declare(test, Home::InLocal),
        it.declare(unit, Home::InLocal),
    );
    let (address, number) = (Operand::Copy(pointer), Operand::Copy(real));

    it.call_named(pointer, "table_of", &[loud, shape], &[]);
    it.call_named(same, "is_same", &[], &[address, address]);
    let operands = [
        number,
        Operand::Constant(float, 1),
        Operand::Constant(float, 2),
    ];
    it.call_named(real, "mul_add", &[float], &operands);
    it.call_named(
        apart,
        "distance",
        &[byte],
        &[address, Operand::Constant(raw, 8)],
    );
    it.call_named(
        small,
        "truncating_cast",
        &[word, byte],
        &[Operand::Copy(apart)],
    );
    it.call_named(pointer, "offset", &[byte], &[address, Operand::Copy(apart)]);
    it.call_named(nothing, "spin_loop", &[], &[]);
    it.call_named(nothing, "fence", &[], &[]);
    it.push(Statement::Return(Operand::Copy(same)));
    it.finish(no_generics(), 2, test)
}

/// Calls a function pointer through `Fn`, with a value that has to be moved.
fn pointer_as_closure() -> Function {
    let mut it = Sketch::new(0);
    let (byte, loud) = (it.int(IntTy::U8), it.named("Loud", &[]));
    let head = Head::Function {
        binds: 0,
        is_unsafe: false,
    };
    let pointer = it.ty(head, &[byte, loud]);
    let arguments = it.ty(Head::Tuple, &[loud]);
    let witness = it.ty(Head::BuiltIn(id("Fn")), &[pointer, arguments]);
    let (given, value) = (
        it.declare(pointer, Home::InLocal),
        it.declare(loud, Home::InLocal),
    );
    let got = it.declare(byte, Home::InLocal);
    let place = it.place(value);
    it.builder.require_move(place);

    let method = Callee::Method {
        witness,
        trait_id: id("Fn"),
        index: 0,
        arguments: it.builder.arguments(&[], &[]),
    };
    it.call(got, method, &[Operand::Copy(given), Operand::Move(value)]);
    it.push(Statement::Return(Operand::Copy(got)));
    it.finish(no_generics(), 2, byte)
}

/// An intrinsic has no body to point to.
pub fn pointer_to_intrinsic() -> Function {
    let mut it = Sketch::new(0);
    let unit = it.unit();
    let head = Head::Function {
        binds: 0,
        is_unsafe: false,
    };
    let pointer = it.ty(head, &[unit]);
    let address = it.declare(pointer, Home::InLocal);
    let arguments = it.builder.arguments(&[], &[]);
    let callee = it.builder.callee(Callee::Function(id("fence"), arguments));

    it.assign(address, Rvalue::ToPointer(callee));
    it.push(Statement::Return(Operand::Copy(address)));
    it.finish(no_generics(), 0, pointer)
}

/// `async fn<T: Drop, F: Future>(value: T, count: u8)`, which keeps a flagged value in its frame.
pub fn coroutine(is_linear: bool) -> Coroutine {
    let mut it = Sketch::new(4);
    let (own, waited) = (Ty::from_index(0), Ty::from_index(1));
    let (drop, future) = (Ty::from_index(2), Ty::from_index(3));
    let mut parameters = vec![
        Parameter::Type(Name::new("T")),
        Parameter::Type(Name::new("F")),
    ];
    for (name, ty) in [("Drop", own), ("Future", waited)] {
        let head = Head::Bound {
            trait_id: id(name),
            binds: 0,
            has_self: true,
        };
        parameters.push(Parameter::Witness(it.ty(head, &[ty])));
    }
    let (byte, loud) = (it.int(IntTy::U8), it.named("Loud", &[]));
    let frame = it.named("Frame", &[own, waited, drop, future]);
    let poll = it.named("Poll", &[byte]);
    let (value, count) = (
        it.declare(own, Home::InLocal),
        it.declare(byte, Home::InLocal),
    );
    let (held, polled) = (
        it.declare(own, Home::InFrame),
        it.declare(poll, Home::InLocal),
    );
    let (first, second) = (
        it.declare(loud, Home::InFrame),
        it.declare(loud, Home::InFrame),
    );
    let place = it.place(held);
    it.builder.flag(place);

    it.builder.begin_scope(site());
    it.push(Statement::Write(place, Operand::Move(value)));
    for pending in [first, second] {
        it.builder.begin_scope(site());
        let kept = [count, held, pending];
        it.builder
            .begin_await(site(), count, pending, polled, future, &kept);
        it.push(Statement::Drop(place, drop));
        it.builder.end();
        it.builder.end_scope(&[pending]);
    }
    it.push(Statement::Drop(place, drop));
    it.push(Statement::Return(Operand::Copy(count)));
    it.builder.end_scope(&[held]);
    it.end_body(2);
    it.builder.begin_cancel();
    it.push(Statement::Unreachable);

    let generics = Generics::new(Vec::new(), parameters, Vec::new(), Vec::new(), 0);
    let shared: Vec<(Ty, Vec<Variable>)> = vec![(loud, vec![first, second])];
    let plan = Plan {
        frame,
        poll,
        shared,
        is_linear,
    };
    it.finish_coroutine(generics, 2, byte, plan)
}
