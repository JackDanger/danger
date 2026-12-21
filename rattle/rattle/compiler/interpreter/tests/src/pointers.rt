// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Provenance: what pointers may and may not be used for.

use crate::build::*;
use interpreter::{Fault, Outcome, Program};
use mir::{BinaryOp, IntTy, Intrinsic, Operand, Rvalue, Term, Ty};

/// Returns the `u64` at the pointer.
fn reading(mut f: Code, pointer: Operand) -> Program {
    let number = f.load(pointer, U64);
    f.returns(number);
    link(vec![f])
}

/// Keeps a flag in a pointer's low bit, which needs only strict provenance.
fn tagging(mask: u64) -> Program {
    let mut f = Code::new("main", U64);
    let x = f.storage(U64);
    f.store(x, U64, long(42));
    let tagged = f.map_address(x, BinaryOp::BitOr, 1);
    let untagged = f.map_address(tagged, BinaryOp::BitXor, mask);
    reading(f, untagged)
}

#[test]
#[unconfined]
fn pointer_tagging() {
    gives(&tagging(1), 42);
    faults(&tagging(0), Fault::Misaligned);
}

/// Takes the address of 16 mapped bytes, and reads from a pointer that is cast from one after it.
fn round_trip(to_address: Intrinsic<'_>, offset: u64) -> Program {
    let mut f = Code::new("main", U64);
    let page = f.map_pages(16);
    let start = f.intrinsic(U64, to_address, &[page]);
    let address = f.binary(ADD, start, long(offset));
    let pointer = f.intrinsic(Ty::RawPointer, Intrinsic::WithExposedProvenance, &[address]);
    reading(f, pointer)
}

#[test]
#[unconfined]
fn a_cast_finds_the_exposed_block_that_it_is_inside() {
    gives(&round_trip(Intrinsic::ExposeProvenance, 8), 0);
    faults(
        &round_trip(Intrinsic::ExposeProvenance, 16),
        Fault::NoProvenance,
    );
    faults(&round_trip(Intrinsic::Addr, 8), Fault::NoProvenance);
}

/// Frees a page and maps another. If that lands at the same address, it reads through one of the
/// two pointers, and otherwise it returns 1.
fn reuse(is_stale: bool) -> Program {
    let mut f = Code::new("main", U64);
    let old = f.map_pages(4096);
    f.intrinsic(Ty::Unit, Intrinsic::UnmapPages, &[old, long(4096)]);
    let new = f.map_pages(4096);

    let old_address = f.intrinsic(U64, Intrinsic::Addr, &[old]);
    let new_address = f.intrinsic(U64, Intrinsic::Addr, &[new]);
    let has_moved = f.bind(
        Ty::Bool,
        Rvalue::Binary(BinaryOp::Ne, U64, old_address, new_address),
    );
    f.begin(Scope::If(has_moved));
    f.returns(long(1));
    f.end();
    reading(f, if is_stale { old } else { new })
}

#[test]
#[unconfined]
fn an_address_is_reused_but_a_block_is_not() {
    ends(&reuse(false), &[Outcome::Returned(1), Outcome::Returned(0)]);
    ends(
        &reuse(true),
        &[Outcome::Returned(1), Outcome::Faulted(Fault::UseAfterFree)],
    );
}

#[test]
#[unconfined]
fn storage_ends_with_its_scope() {
    let mut f = Code::new("main", U64);
    let x = f.storage(U64);
    f.store(x, U64, long(1));
    f.end();
    faults(&reading(f, x), Fault::UseAfterFree);
}

#[test]
#[unconfined]
fn storage_ends_at_a_return() {
    let mut dangle = Code::new("dangle", Ty::NonNull);
    let x = dangle.storage(U64);
    dangle.store(x, U64, long(1));
    dangle.returns(x);

    let mut f = Code::new("main", U64);
    let pointer = f.call(Ty::NonNull, function("dangle", &[]), &[]);
    f.load(pointer, U64);
    faults(&link(vec![f, dangle]), Fault::UseAfterFree);
}

#[test]
#[unconfined]
fn storage_cannot_be_unmapped() {
    let mut f = Code::new("main", U64);
    let x = f.storage(U64);
    f.intrinsic(Ty::Unit, Intrinsic::UnmapPages, &[x, long(8)]);
    faults(&link(vec![f]), Fault::InvalidFree);
}

/// Unmaps part of two and a half pages, and then reads at an offset.
fn after_unmapping(start: u64, size: u64, offset: u64) -> Program {
    let mut f = Code::new("main", U64);
    let pages = f.map_pages(10240);
    let (hole, pointer) = (
        f.map_address(pages, ADD, start),
        f.map_address(pages, ADD, offset),
    );
    f.intrinsic(Ty::Unit, Intrinsic::UnmapPages, &[hole, long(size)]);
    reading(f, pointer)
}

#[test]
#[unconfined]
fn any_run_of_pages_can_be_unmapped() {
    gives(&after_unmapping(4096, 4096, 8192), 0);
    gives(&after_unmapping(8192, 2048, 0), 0);
    faults(&after_unmapping(4096, 4096, 8184), Fault::UseAfterFree);
    faults(&after_unmapping(4096, 2048, 0), Fault::InvalidFree);
}

#[test]
#[unconfined]
fn a_cast_finds_nothing_in_an_unmapped_page() {
    let mut f = Code::new("main", U64);
    let pages = f.map_pages(8192);
    let address = f.intrinsic(U64, Intrinsic::ExposeProvenance, &[pages]);
    f.intrinsic(Ty::Unit, Intrinsic::UnmapPages, &[pages, long(4096)]);
    let first = f.intrinsic(Ty::RawPointer, Intrinsic::WithExposedProvenance, &[address]);
    let second = f.map_address(first, ADD, 4096);
    faults(&reading(f, second), Fault::NoProvenance);
}

/// Stores 7 in a mapping of 16 bytes, grows it, and reads at an offset through one of its pointers.
fn after_remapping(is_stale: bool, offset: u64) -> Program {
    let mut f = Code::new("main", U64);
    let old = f.map_pages(16);
    f.store(old, U64, long(7));
    let new = f.intrinsic(
        Ty::RawPointer,
        Intrinsic::RemapPages,
        &[old, long(16), long(24)],
    );
    let pointer = f.map_address(if is_stale { old } else { new }, ADD, offset);
    reading(f, pointer)
}

#[test]
#[unconfined]
fn a_remap_moves_the_bytes_to_a_new_block() {
    gives(&after_remapping(false, 0), 7);
    faults(&after_remapping(false, 16), Fault::Uninitialized);
    faults(&after_remapping(true, 0), Fault::UseAfterFree);
}

/// Stores a value in eight bytes of storage, and loads a type from some offset into it.
fn reinterpret(from: Ty, bits: u64, offset: u64, to: Ty) -> Program {
    let mut f = Code::new("main", to);
    let x = f.storage(U64);
    f.store(x, from, constant(from, bits));
    let moved = f.map_address(x, ADD, offset);
    let value = f.load(moved, to);
    f.returns(value);
    link(vec![f])
}

#[test]
#[unconfined]
fn loads_check_their_bytes() {
    gives(&reinterpret(U64, 0xff0201, 2, Ty::Int(IntTy::I8)), 0xff);
    faults(&reinterpret(U8, 1, 0, U64), Fault::Uninitialized);
    faults(&reinterpret(U64, 1, 1, U16), Fault::Misaligned);
    faults(&reinterpret(U64, 1, 8, U8), Fault::OutOfBounds);
    faults(&reinterpret(U64, 2, 0, Ty::Bool), Fault::InvalidValue);
    faults(&reinterpret(U64, 0, 0, Ty::NonNull), Fault::InvalidValue);
    gives(&reinterpret(U64, 1, 100, Ty::Unit), 0);
}

/// Loads a stored pointer at some type, stores that back, and then uses the pointer.
fn copied_as(term: Term<'_>) -> Program {
    let mut f = Code::new("main", U64);
    let ty = f.ty(term);
    let (x, slot) = (f.storage(U64), f.storage(Ty::NonNull));
    f.store(x, U64, long(7));
    f.store(slot, Ty::NonNull, x);

    let copy = f.load(slot, ty);
    f.store(slot, ty, copy);
    let pointer = f.load(slot, Ty::NonNull);
    reading(f, pointer)
}

#[test]
#[unconfined]
fn only_integers_lose_provenance() {
    gives(&copied_as(Term::Type(Ty::RawPointer)), 7);
    gives(&copied_as(Term::MaybeUninit(U64)), 7);
    faults(&copied_as(Term::Type(Ty::Usize)), Fault::NoProvenance);
}

#[test]
#[unconfined]
fn a_spliced_pointer_has_no_provenance() {
    let mut f = Code::new("main", U64);
    let any_byte = f.ty(Term::MaybeUninit(U8));
    let (x, slot) = (f.storage(U64), f.storage(Ty::NonNull));
    let last = f.map_address(slot, ADD, 7);
    f.store(x, U64, long(7));

    f.store(slot, Ty::NonNull, slot);
    let piece = f.load(last, any_byte);
    f.store(slot, Ty::NonNull, x);
    f.store(last, any_byte, piece);
    let pointer = f.load(slot, Ty::NonNull);
    faults(&reading(f, pointer), Fault::NoProvenance);
}
