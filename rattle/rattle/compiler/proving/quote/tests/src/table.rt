// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each of MIR's variants, beside the syntax that it has to become.

use crate::{Cases, id, place};
use mir::{
    AbortKind, BinaryOp, BulkOp, Format, FunctionRef, GenericArg, ImplConstant, IntTy, Intrinsic,
    List, Mask, Mode, Operand, Ordering, Rounding, Rvalue, Statement, SystemCall, Ty, UnaryOp,
    VectorOp, WideOp,
};

pub fn add_all(cases: &mut Cases) {
    each_statement(cases);
    each_rvalue(cases);
    each_unary_op(cases);
    each_binary_op(cases);
    each_intrinsic(cases);
    each_vector_op(cases);
    each_ty(cases);
    each_int_ty(cases);
    each_format(cases);
    each_mode(cases);
    each_rounding(cases);
    each_wide_op(cases);
    each_ordering(cases);
    each_bulk_op(cases);
    each_abort_kind(cases);
    each_mask(cases);
    each_generic_arg(cases);
    each_function_ref(cases);
    each_impl_constant(cases);
}

pub fn x(local: u32) -> Operand {
    Operand::Copy(local)
}

fn t(index: u32) -> Ty {
    Ty::Term(index)
}

fn each_statement(cases: &mut Cases) {
    cases.statement(
        Statement::Assign(1, Rvalue::Operand(x(2))),
        "assign 1 (operand (copy 2))",
    );
    cases.statement(
        Statement::Store(place(&[]), x(2)),
        "store (deref (copy 0) bool) (copy 2)",
    );
    cases.statement(
        Statement::Vector(1, VectorOp::LaneIndices),
        "vector 1 lane_indices",
    );
    cases.statement(
        Statement::Bulk(1, BulkOp::FillBytes, List::empty()),
        "bulk 1 fill_bytes List.[]",
    );
    cases.statement(
        Statement::Call(1, FunctionRef::Indirect(x(2)), List::empty()),
        "call 1 (indirect (copy 2)) List.[]",
    );
    cases.statement(
        Statement::ReadConstant(1, GenericArg::Known(2), id(), 3),
        "read_constant 1 (known 2) ID 3",
    );
    cases.statement(Statement::Exit(1), "exit 1");
    cases.statement(Statement::Return(x(1)), "return (copy 1)");
    cases.statement(Statement::Label(1), "label 1");
    cases.statement(Statement::Abort(AbortKind::UserAbort), "abort user_abort");
    cases.statement(Statement::Unreachable, "unreachable");
}

fn each_rvalue(cases: &mut Cases) {
    cases.rvalue(Rvalue::Operand(x(1)), "operand (copy 1)");
    cases.rvalue(
        Rvalue::Unary(UnaryOp::Not, t(2), x(3)),
        "unary not (generic 2) (copy 3)",
    );
    cases.rvalue(
        Rvalue::Binary(BinaryOp::BitOr, t(2), x(3), x(4)),
        "binary bit_or (generic 2) (copy 3) (copy 4)",
    );
    cases.rvalue(
        Rvalue::MulAdd(Mode::Strict, t(2), x(3), x(4), x(5)),
        "mul_add strict (generic 2) (copy 3) (copy 4) (copy 5)",
    );
    cases.rvalue(
        Rvalue::Cast(t(1), t(2), x(3)),
        "cast (generic 1) (generic 2) (copy 3)",
    );
    cases.rvalue(
        Rvalue::TruncatingCast(t(1), t(2), x(3)),
        "truncating_cast (generic 1) (generic 2) (copy 3)",
    );
    cases.rvalue(
        Rvalue::SaturatingCast(t(1), t(2), x(3)),
        "saturating_cast (generic 1) (generic 2) (copy 3)",
    );
    cases.rvalue(
        Rvalue::BitCast(t(1), t(2), x(3)),
        "bit_cast (generic 1) (generic 2) (copy 3)",
    );
    cases.rvalue(
        Rvalue::RoundingCast(Mode::Strict, t(2), t(3), x(4)),
        "rounding_cast strict (generic 2) (generic 3) (copy 4)",
    );
    cases.rvalue(
        Rvalue::ChooseBits(Format::Binary32, x(2)),
        "choose_bits Float.binary32 (copy 2)",
    );
    cases.rvalue(
        Rvalue::Construct(t(1), 2, List::empty()),
        "construct (generic 1) 2 List.[]",
    );
    cases.rvalue(Rvalue::Extract(x(1), 2, 3), "extract (copy 1) 2 3");
    cases.rvalue(Rvalue::VariantOf(x(1)), "variant_of (copy 1)");
    cases.rvalue(Rvalue::Load(place(&[])), "load (deref (copy 0) bool)");
    cases.rvalue(
        Rvalue::AddressOf(place(&[])),
        "address_of (deref (copy 0) bool)",
    );
    cases.rvalue(
        Rvalue::VariantAt(place(&[])),
        "variant_at (deref (copy 0) bool)",
    );
    cases.rvalue(Rvalue::SizeOf(t(1)), "size_of (generic 1)");
    cases.rvalue(Rvalue::AlignOf(t(1)), "align_of (generic 1)");
    cases.rvalue(
        Rvalue::SizeFrom(GenericArg::Known(1)),
        "size_from (known 1)",
    );
    cases.rvalue(
        Rvalue::AlignFrom(GenericArg::Known(1)),
        "align_from (known 1)",
    );
    cases.rvalue(Rvalue::ConstValue(1), "const_value 1");
    cases.rvalue(
        Rvalue::IsSame(GenericArg::Known(1), GenericArg::Known(2)),
        "is_same (known 1) (known 2)",
    );
    cases.rvalue(
        Rvalue::FunctionPointer(FunctionRef::Indirect(x(1))),
        "function_pointer (indirect (copy 1))",
    );
    cases.rvalue(Rvalue::CFunctionPointer(id()), "c_function_pointer ID");
    cases.rvalue(Rvalue::TablePointer(1), "table_pointer 1");
    cases.rvalue(Rvalue::StaticPointer(id()), "static_pointer ID");
    cases.rvalue(Rvalue::ThreadLocalPointer(id()), "thread_local_pointer ID");
    cases.rvalue(
        Rvalue::Intrinsic(Intrinsic::Fence, List::empty()),
        "intrinsic fence List.[]",
    );
}

fn each_unary_op(cases: &mut Cases) {
    cases.unary(UnaryOp::Neg, "neg");
    cases.unary(UnaryOp::Not, "not");
    cases.unary(UnaryOp::Abs(Mode::Strict), "abs strict");
    cases.unary(UnaryOp::LeadingZeros, "leading_zeros");
    cases.unary(UnaryOp::TrailingZeros, "trailing_zeros");
    cases.unary(UnaryOp::CountOnes, "count_ones");
    cases.unary(UnaryOp::SwapBytes, "swap_bytes");
    cases.unary(UnaryOp::ReverseBits, "reverse_bits");
    cases.unary(UnaryOp::IsNan, "is_nan");
    cases.unary(UnaryOp::Canonical, "canonical");
    cases.unary(UnaryOp::Sqrt(Mode::Strict), "sqrt strict");
    cases.unary(
        UnaryOp::ToWhole(Mode::Strict, Rounding::TiesEven),
        "to_whole strict Arithmetic.ties_even",
    );
}

fn each_binary_op(cases: &mut Cases) {
    cases.binary(BinaryOp::Add(Mode::Strict), "add strict");
    cases.binary(BinaryOp::Sub(Mode::Strict), "sub strict");
    cases.binary(BinaryOp::Mul(Mode::Strict), "mul strict");
    cases.binary(BinaryOp::Div(Mode::Strict), "div strict");
    cases.binary(BinaryOp::Rem(Mode::Strict), "rem strict");
    cases.binary(BinaryOp::Min(Mode::Strict), "min strict");
    cases.binary(BinaryOp::Max(Mode::Strict), "max strict");
    cases.binary(BinaryOp::Minimum(Mode::Strict), "minimum strict");
    cases.binary(BinaryOp::Maximum(Mode::Strict), "maximum strict");
    cases.binary(BinaryOp::CopySign, "copy_sign");
    cases.binary(BinaryOp::BitAnd, "bit_and");
    cases.binary(BinaryOp::BitOr, "bit_or");
    cases.binary(BinaryOp::BitXor, "bit_xor");
    cases.binary(BinaryOp::BitNand, "bit_nand");
    cases.binary(BinaryOp::Shl(Mode::Strict), "shl strict");
    cases.binary(BinaryOp::Shr(Mode::Strict), "shr strict");
    cases.binary(BinaryOp::RotateLeft, "rotate_left");
    cases.binary(BinaryOp::RotateRight, "rotate_right");
    cases.binary(BinaryOp::BitDeposit, "bit_deposit");
    cases.binary(BinaryOp::BitExtract, "bit_extract");
    cases.binary(BinaryOp::CarrylessMul, "carryless_mul");
    cases.binary(BinaryOp::Eq, "eq");
    cases.binary(BinaryOp::Ne, "ne");
    cases.binary(BinaryOp::Lt, "lt");
    cases.binary(BinaryOp::Le, "le");
    cases.binary(BinaryOp::Gt, "gt");
    cases.binary(BinaryOp::Ge, "ge");
    cases.binary(BinaryOp::ThreeWay, "three_way");
}

fn each_intrinsic(cases: &mut Cases) {
    cases.intrinsic(
        Intrinsic::Wide(WideOp::WideningMul, t(2)),
        "wide widening_mul (generic 2)",
    );
    cases.intrinsic(Intrinsic::FunnelShl, "funnel_shl");
    cases.intrinsic(Intrinsic::FunnelShr, "funnel_shr");
    cases.intrinsic(Intrinsic::Select(t(1)), "select (generic 1)");
    cases.intrinsic(Intrinsic::Repeat(t(1)), "repeat (generic 1)");
    cases.intrinsic(Intrinsic::BlackBox(t(1)), "black_box (generic 1)");
    cases.intrinsic(
        Intrinsic::Transmute(t(1), t(2)),
        "transmute (generic 1) (generic 2)",
    );
    cases.intrinsic(Intrinsic::Prefetch, "prefetch");
    cases.intrinsic(Intrinsic::SpinLoop, "spin_loop");
    cases.intrinsic(Intrinsic::Offset, "offset");
    cases.intrinsic(Intrinsic::Distance, "distance");
    cases.intrinsic(Intrinsic::Addr, "addr");
    cases.intrinsic(Intrinsic::WithAddr, "with_addr");
    cases.intrinsic(Intrinsic::ExposeProvenance, "expose_provenance");
    cases.intrinsic(Intrinsic::WithExposedProvenance, "with_exposed_provenance");
    cases.intrinsic(Intrinsic::MapPages, "map_pages");
    cases.intrinsic(Intrinsic::UnmapPages, "unmap_pages");
    cases.intrinsic(Intrinsic::RemapPages, "remap_pages");
    cases.intrinsic(
        Intrinsic::AtomicLoad(Ordering::SeqCst, t(2)),
        "atomic_load seq_cst (generic 2)",
    );
    cases.intrinsic(
        Intrinsic::AtomicStore(Ordering::SeqCst, t(2)),
        "atomic_store seq_cst (generic 2)",
    );
    cases.intrinsic(
        Intrinsic::Swap(Ordering::SeqCst, t(2)),
        "swap seq_cst (generic 2)",
    );
    cases.intrinsic(
        Intrinsic::CompareExchange(Ordering::SeqCst, t(2)),
        "compare_exchange seq_cst (generic 2)",
    );
    cases.intrinsic(
        Intrinsic::Fetch(BinaryOp::BitOr, Ordering::SeqCst, t(3)),
        "fetch bit_or seq_cst (generic 3)",
    );
    cases.intrinsic(Intrinsic::Fence, "fence");
    cases.intrinsic(Intrinsic::Spawn, "spawn");
    cases.intrinsic(Intrinsic::Wait, "wait");
    cases.intrinsic(Intrinsic::Wake, "wake");
    cases.intrinsic(
        Intrinsic::SystemCall(SystemCall::new(b"read")),
        "system_call \"read\"",
    );
}

fn each_vector_op(cases: &mut Cases) {
    cases.vector(
        VectorOp::EachLane(Rvalue::Operand(x(1))),
        "each_lane (operand (copy 1))",
    );
    cases.vector(
        VectorOp::AllOnesIf(Rvalue::Operand(x(1))),
        "all_ones_if (operand (copy 1))",
    );
    cases.vector(VectorOp::LaneIndices, "lane_indices");
    cases.vector(
        VectorOp::Select(Mask::TopBits(x(1)), x(2), x(3)),
        "select (top_bits (copy 1)) (copy 2) (copy 3)",
    );
    cases.vector(
        VectorOp::Fold(BinaryOp::BitOr, x(2), x(3)),
        "fold bit_or (copy 2) (copy 3)",
    );
    cases.vector(VectorOp::GetLane(x(1), x(2)), "get_lane (copy 1) (copy 2)");
    cases.vector(
        VectorOp::SetLane(x(1), x(2), x(3)),
        "set_lane (copy 1) (copy 2) (copy 3)",
    );
    cases.vector(
        VectorOp::Shuffle(x(1), x(2), List::empty()),
        "shuffle (copy 1) (copy 2) List.[]",
    );
    cases.vector(
        VectorOp::ShuffleBy(x(1), x(2), x(3)),
        "shuffle_by (copy 1) (copy 2) (copy 3)",
    );
    cases.vector(
        VectorOp::Swizzle(Some(1), x(2), x(3)),
        "swizzle (Option.some 1) (copy 2) (copy 3)",
    );
    cases.vector(
        VectorOp::ToBools(Mask::TopBits(x(1))),
        "to_bools (top_bits (copy 1))",
    );
    cases.vector(VectorOp::ToBitmask(x(1)), "to_bitmask (copy 1)");
    cases.vector(VectorOp::FromArray(x(1)), "from_array (copy 1)");
    cases.vector(VectorOp::ToArray(x(1)), "to_array (copy 1)");
    cases.vector(VectorOp::Reinterpret(x(1)), "reinterpret (copy 1)");
    cases.vector(
        VectorOp::MaskedLoad(Mask::TopBits(x(1)), x(2), x(3)),
        "masked_load (top_bits (copy 1)) (copy 2) (copy 3)",
    );
    cases.vector(
        VectorOp::Gather(Mask::TopBits(x(1)), x(2), x(3)),
        "gather (top_bits (copy 1)) (copy 2) (copy 3)",
    );
    cases.vector(
        VectorOp::MaskedStore(Mask::TopBits(x(1)), x(2), x(3)),
        "masked_store (top_bits (copy 1)) (copy 2) (copy 3)",
    );
    cases.vector(
        VectorOp::Scatter(Mask::TopBits(x(1)), x(2), x(3)),
        "scatter (top_bits (copy 1)) (copy 2) (copy 3)",
    );
    cases.vector(
        VectorOp::Sha256Rounds(x(1), x(2)),
        "sha256_rounds (copy 1) (copy 2)",
    );
    cases.vector(VectorOp::Sha256Schedule(x(1)), "sha256_schedule (copy 1)");
}

fn each_ty(cases: &mut Cases) {
    cases.ty(Ty::Unit, "unit");
    cases.ty(Ty::Bool, "bool");
    cases.ty(Ty::Usize, "usize");
    cases.ty(Ty::Isize, "isize");
    cases.ty(Ty::RawPointer, "raw_pointer");
    cases.ty(Ty::NonNull, "non_null");
    cases.ty(Ty::Int(IntTy::U8), "int u8");
    cases.ty(Ty::Float(Format::Binary32), "float Float.binary32");
    cases.ty(Ty::MaybeNan(Format::Binary32), "maybe_nan Float.binary32");
    cases.ty(Ty::Term(1), "generic 1");
}

fn each_int_ty(cases: &mut Cases) {
    cases.ty(Ty::Int(IntTy::U8), "int u8");
    cases.ty(Ty::Int(IntTy::U16), "int u16");
    cases.ty(Ty::Int(IntTy::U32), "int u32");
    cases.ty(Ty::Int(IntTy::U64), "int u64");
    cases.ty(Ty::Int(IntTy::U128), "int u128");
    cases.ty(Ty::Int(IntTy::I8), "int i8");
    cases.ty(Ty::Int(IntTy::I16), "int i16");
    cases.ty(Ty::Int(IntTy::I32), "int i32");
    cases.ty(Ty::Int(IntTy::I64), "int i64");
    cases.ty(Ty::Int(IntTy::I128), "int i128");
}

fn each_format(cases: &mut Cases) {
    cases.ty(Ty::Float(Format::Binary32), "float Float.binary32");
    cases.ty(Ty::Float(Format::Binary64), "float Float.binary64");
}

fn each_mode(cases: &mut Cases) {
    cases.binary(BinaryOp::Add(Mode::Strict), "add strict");
    cases.binary(BinaryOp::Add(Mode::Wrapping), "add wrapping");
    cases.binary(BinaryOp::Add(Mode::Saturating), "add saturating");
    cases.binary(BinaryOp::Add(Mode::AnyNan), "add any_nan");
}

fn each_rounding(cases: &mut Cases) {
    cases.unary(
        UnaryOp::ToWhole(Mode::Strict, Rounding::TowardZero),
        "to_whole strict Arithmetic.toward_zero",
    );
    cases.unary(
        UnaryOp::ToWhole(Mode::Strict, Rounding::TowardNegative),
        "to_whole strict Arithmetic.toward_negative",
    );
    cases.unary(
        UnaryOp::ToWhole(Mode::Strict, Rounding::TowardPositive),
        "to_whole strict Arithmetic.toward_positive",
    );
    cases.unary(
        UnaryOp::ToWhole(Mode::Strict, Rounding::TiesAway),
        "to_whole strict Arithmetic.ties_away",
    );
    cases.unary(
        UnaryOp::ToWhole(Mode::Strict, Rounding::TiesEven),
        "to_whole strict Arithmetic.ties_even",
    );
}

fn each_wide_op(cases: &mut Cases) {
    cases.intrinsic(
        Intrinsic::Wide(WideOp::OverflowingAdd, t(0)),
        "wide overflowing_add (generic 0)",
    );
    cases.intrinsic(
        Intrinsic::Wide(WideOp::OverflowingSub, t(0)),
        "wide overflowing_sub (generic 0)",
    );
    cases.intrinsic(
        Intrinsic::Wide(WideOp::OverflowingMul, t(0)),
        "wide overflowing_mul (generic 0)",
    );
    cases.intrinsic(
        Intrinsic::Wide(WideOp::WideningMul, t(0)),
        "wide widening_mul (generic 0)",
    );
    cases.intrinsic(
        Intrinsic::Wide(WideOp::WideningCarrylessMul, t(0)),
        "wide widening_carryless_mul (generic 0)",
    );
}

fn each_ordering(cases: &mut Cases) {
    cases.intrinsic(
        Intrinsic::Swap(Ordering::AcquireRelease, t(0)),
        "swap acquire_release (generic 0)",
    );
    cases.intrinsic(
        Intrinsic::Swap(Ordering::SeqCst, t(0)),
        "swap seq_cst (generic 0)",
    );
}

fn each_bulk_op(cases: &mut Cases) {
    cases.statement(
        Statement::Bulk(0, BulkOp::CopyBytes, List::empty()),
        "bulk 0 copy_bytes List.[]",
    );
    cases.statement(
        Statement::Bulk(0, BulkOp::CopyNonoverlapping, List::empty()),
        "bulk 0 copy_nonoverlapping List.[]",
    );
    cases.statement(
        Statement::Bulk(0, BulkOp::FillBytes, List::empty()),
        "bulk 0 fill_bytes List.[]",
    );
    cases.statement(
        Statement::Bulk(0, BulkOp::CompareBytes, List::empty()),
        "bulk 0 compare_bytes List.[]",
    );
}

fn each_impl_constant(cases: &mut Cases) {
    cases.impl_constant(ImplConstant::InStatic(id()), "in_static ID");
    cases.impl_constant(ImplConstant::Forwarded(1, id(), 2), "forwarded 1 ID 2");
    cases.impl_constant(ImplConstant::ConstParameter(1), "const_parameter 1");
}

fn each_abort_kind(cases: &mut Cases) {
    cases.statement(Statement::Abort(AbortKind::UserAbort), "abort user_abort");
    cases.statement(
        Statement::Abort(AbortKind::StackOverflow),
        "abort stack_overflow",
    );
    cases.statement(
        Statement::Abort(AbortKind::HeapOverflow),
        "abort heap_overflow",
    );
    cases.statement(
        Statement::Abort(AbortKind::TypeOverflow),
        "abort type_overflow",
    );
    cases.statement(
        Statement::Abort(AbortKind::TableOverflow),
        "abort table_overflow",
    );
}

fn each_mask(cases: &mut Cases) {
    cases.vector(
        VectorOp::ToBools(Mask::TrueLanes(x(1))),
        "to_bools (true_lanes (copy 1))",
    );
    cases.vector(
        VectorOp::ToBools(Mask::TopBits(x(1))),
        "to_bools (top_bits (copy 1))",
    );
    cases.vector(
        VectorOp::ToBools(Mask::SetBits(x(1))),
        "to_bools (set_bits (copy 1))",
    );
    cases.vector(
        VectorOp::ToBools(Mask::FirstLanes(x(1))),
        "to_bools (first_lanes (copy 1))",
    );
}

fn each_generic_arg(cases: &mut Cases) {
    cases.rvalue(
        Rvalue::SizeFrom(GenericArg::Known(1)),
        "size_from (known 1)",
    );
    cases.rvalue(
        Rvalue::SizeFrom(GenericArg::FromTable(x(1))),
        "size_from (from_table (copy 1))",
    );
    cases.rvalue(
        Rvalue::SizeFrom(GenericArg::TablePart(x(1), 2)),
        "size_from (table_part (copy 1) 2)",
    );
}

fn each_function_ref(cases: &mut Cases) {
    cases.rvalue(
        Rvalue::FunctionPointer(FunctionRef::Function(id(), List::empty())),
        "function_pointer (function ID List.[])",
    );
    cases.rvalue(
        Rvalue::FunctionPointer(FunctionRef::Method(GenericArg::Known(1), id(), 3, List::empty())),
        "function_pointer (method (known 1) ID 3 List.[])",
    );
    cases.rvalue(
        Rvalue::FunctionPointer(FunctionRef::Indirect(x(1))),
        "function_pointer (indirect (copy 1))",
    );
    cases.rvalue(
        Rvalue::FunctionPointer(FunctionRef::IndirectC(x(1))),
        "function_pointer (indirect_c (copy 1))",
    );
}
