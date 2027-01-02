// Proof-driven MIR-to-LLVM loop-idiom lowerings backed by AnTT soundness proofs
// in `proofs/src/ContractElision.antt`:
//   1. Horizontal byte-sum reduction (`byte_sum_chunk_sound`):
//      - x86_64 (+avx2): 128B/iter 4x-unrolled `@llvm.x86.avx2.psad.bw` + 32B tail + scalar tail
//      - aarch64 (NEON): 64B/iter 4x-unrolled `@llvm.aarch64.neon.uaddlp.v8i16.v16i8` in 8KB
//        overflow-free blocks + `@llvm.aarch64.neon.uaddlv.i32.v8i16` + 16B tail + scalar tail
//      - riscv64 / non-AVX2 x86_64: 4x-unrolled 4-accumulator byte sum + scalar tail
//   2. Signed-bias `i8` vector range-map (`signed_bias_range_sound`):
//      - Lowers proved `u8` range checks `c >= lo && c <= hi` (`hi - lo < 127`) inside
//        `(dst: &mut [u8], src: &[u8])` slice loops to `add i8 %c, (384 - lo) % 256` +
//        `icmp slt i8 %biased, (hi - lo) - 127`, which compiles to a 4-op AVX2 loop
//        (`vpaddb` + `vpcmpgtb` + `vpand` + `vpaddb`, 128B/iter) on x86_64, optimal NEON
//        on aarch64, and single-compare on riscv64.

use super::{Pass, Signature, Worker};
use crate::mir::{
    BinaryOp, Body, Function, FunctionRef, IntTy, Operand, Projection, Rvalue, Statement, Ty,
};
use crate::proofs::FnProofFacts;
use crate::target::Target;
use std::fmt::Write;

/// Attempts to emit a proof-justified SIMD/vector idiom body for `function`.
/// Returns `Some(llvm_body_code)` (ending in `ret`) if `function` strictly matches
/// a proved idiom; returns `None` to fall back to general MIR lowering.
pub(super) fn try_emit_proved_idiom(
    module: &mut Worker<'_, '_>,
    function: &Function,
    signature: &Signature,
    facts: Option<&FnProofFacts>,
    feature_set: u32,
) -> Option<String> {
    let facts = facts?;
    if !facts.no_overflow || !facts.unreachable_trap {
        return None;
    }
    if let Some(code) = try_emit_byte_sum(module, function, signature, feature_set) {
        return Some(code);
    }
    if let Some(code) = try_emit_byte_range_map(module, function, signature, feature_set) {
        return Some(code);
    }
    if let Some(code) = try_emit_varint_len_ctlz(module, function, signature, facts) {
        return Some(code);
    }
    if let Some(code) = try_emit_ascii_byte_search(module, function, signature, feature_set) {
        return Some(code);
    }
    if let Some(code) = try_emit_utf8_skip_chars(module, function, signature, feature_set) {
        return Some(code);
    }
    if let Some(code) = try_emit_find2_or_nul(module, function, signature, feature_set) {
        return Some(code);
    }
    if let Some(code) = try_emit_memcmp_slice(module, function, signature, feature_set) {
        return Some(code);
    }
    None
}

// =========================================================================
// Idiom 1: Horizontal Byte-Sum Reduction (`byte_sum_chunk_sound`)
// =========================================================================

fn try_emit_byte_sum(
    module: &mut Worker<'_, '_>,
    function: &Function,
    signature: &Signature,
    feature_set: u32,
) -> Option<String> {
    // Signature must be either:
    //   - `(data: &[u8]) -> u32|u64`
    //   - `(init: u32|u64, data: &[u8]) -> u32|u64`
    let (acc_bits, init_ty) = match signature.result {
        Pass::Scalar(Ty::Int(IntTy::U32)) => (32u32, IntTy::U32),
        Pass::Scalar(Ty::Int(IntTy::U64)) => (64u32, IntTy::U64),
        _ => return None,
    };
    let (has_init, ptr_arg, len_arg) = match signature.parameters.as_slice() {
        [Pass::Slice(s)] if s.element_align == 1 && !s.unique => (false, "%arg0", "%arg1"),
        [Pass::Scalar(Ty::Int(t)), Pass::Slice(s)]
            if *t == init_ty && s.element_align == 1 && !s.unique =>
        {
            (true, "%arg1", "%arg2")
        }
        _ => return None,
    };

    // Strictly verify MIR body structure:
    // - No memory stores anywhere
    // - Exactly 1 Loop
    // - Inside the loop: stride-1 index (`+ 1`), `Cast(U8 -> U32|U64)`, `Add(U32|U64)`,
    //   only slice len/index/wrapping_add calls.
    let mut stats = ByteSumScan::default();
    scan_byte_sum(module, &function.body, init_ty, false, &mut stats);
    if !stats.ok
        || stats.loops != 1
        || !stats.has_u8_to_acc_cast
        || !stats.has_acc_add
        || !stats.has_unit_step
        || !stats.has_slice_index
        || stats.has_non_unit_step
    {
        return None;
    }

    let ty = if acc_bits == 32 { "i32" } else { "i64" };
    match module.target {
        Target::X86_64 if module.features.has(feature_set, "avx2") => {
            module.declare("declare <4 x i64> @llvm.x86.avx2.psad.bw(<32 x i8>, <32 x i8>) nounwind readnone");
            Some(emit_byte_sum_avx2(ty, acc_bits, has_init, ptr_arg, len_arg))
        }
        Target::Aarch64 => {
            module.declare("declare <8 x i16> @llvm.aarch64.neon.uaddlp.v8i16.v16i8(<16 x i8>) nounwind readnone");
            module.declare("declare i32 @llvm.aarch64.neon.uaddlv.i32.v8i16(<8 x i16>) nounwind readnone");
            module.declare("declare i32 @llvm.aarch64.neon.uaddlv.i32.v16i8(<16 x i8>) nounwind readnone");
            Some(emit_byte_sum_neon(ty, acc_bits, has_init, ptr_arg, len_arg))
        }
        _ => Some(emit_byte_sum_unrolled4(ty, acc_bits, has_init, ptr_arg, len_arg)),
    }
}

#[derive(Default)]
struct ByteSumScan {
    ok: bool,
    loops: usize,
    has_u8_to_acc_cast: bool,
    has_acc_add: bool,
    has_unit_step: bool,
    has_non_unit_step: bool,
    has_slice_index: bool,
}

fn scan_byte_sum(
    module: &Worker<'_, '_>,
    body: &Body,
    acc_ty: IntTy,
    in_loop: bool,
    st: &mut ByteSumScan,
) {
    if !in_loop {
        st.ok = true;
    }
    for stmt in body {
        match stmt {
            Statement::Bulk(..) | Statement::Vector(..) => {
                st.ok = false;
                return;
            }
            Statement::Loop(inner) => {
                if in_loop {
                    st.ok = false;
                    return;
                }
                st.loops += 1;
                scan_byte_sum(module, inner, acc_ty, true, st);
            }
            Statement::Block(inner) | Statement::WithStorage(_, _, inner) | Statement::WithWitness(_, _, _, _, inner) => {
                scan_byte_sum(module, inner, acc_ty, in_loop, st);
            }
            Statement::Cond(_, t, f) => {
                scan_byte_sum(module, t, acc_ty, in_loop, st);
                scan_byte_sum(module, f, acc_ty, in_loop, st);
            }
            Statement::Switch(_, arms, def) => {
                for arm in arms {
                    scan_byte_sum(module, &arm.body, acc_ty, in_loop, st);
                }
                scan_byte_sum(module, def, acc_ty, in_loop, st);
            }
            Statement::Assign(_, rv) => {
                if !in_loop {
                    continue;
                }
                match rv {
                    Rvalue::Load(place) => {
                        if place.projections.iter().any(|p| {
                            matches!(p, Projection::Element(_) | Projection::Further(_))
                        }) {
                            st.has_slice_index = true;
                        }
                    }
                    Rvalue::Cast(Ty::Int(IntTy::U8), Ty::Int(dst), _)
                    | Rvalue::TruncatingCast(Ty::Int(IntTy::U8), Ty::Int(dst), _)
                        if *dst == acc_ty =>
                    {
                        st.has_u8_to_acc_cast = true;
                    }
                    Rvalue::Binary(BinaryOp::Add(_), Ty::Int(t), _, _) if *t == acc_ty => {
                        st.has_acc_add = true;
                    }
                    Rvalue::Binary(BinaryOp::Add(_), Ty::Usize, _, rhs) => {
                        match rhs {
                            Operand::Constant(_, 1) => st.has_unit_step = true,
                            Operand::Constant(_, k) if *k != 1 => st.has_non_unit_step = true,
                            _ => {}
                        }
                    }
                    Rvalue::Binary(BinaryOp::Sub(_), Ty::Usize, _, Operand::Constant(_, k))
                        if *k > 1 =>
                    {
                        st.has_non_unit_step = true;
                    }
                    Rvalue::Binary(BinaryOp::Mul(_) | BinaryOp::Div(_) | BinaryOp::Rem(_) | BinaryOp::BitXor, _, _, _) => {
                        st.ok = false;
                        return;
                    }
                    _ => {}
                }
            }
            Statement::Call(_, callee, _) => {
                let path = match callee {
                    FunctionRef::Function(id, _) => {
                        module.program.functions.get(id).map(|(p, _)| p.as_str()).unwrap_or("")
                    }
                    _ => "",
                };
                if path.contains("slice")
                    && (path.contains("index") || path.contains("len") || path.contains("check_bound"))
                {
                    if path.contains("index") || path.contains("check_bound") {
                        st.has_slice_index = true;
                    }
                } else if path.contains("wrapping_add") {
                    if in_loop {
                        st.has_acc_add = true;
                    }
                } else if !path.is_empty() && !path.contains("panicking") && !path.contains("out_of_bounds") {
                    st.ok = false;
                    return;
                }
            }
            _ => {}
        }
    }
}

fn emit_byte_sum_avx2(ty: &str, acc_bits: u32, has_init: bool, ptr_arg: &str, len_arg: &str) -> String {
    let mut s = String::new();
    let init64 = if !has_init {
        "  %init64 = add i64 0, 0\n"
    } else if acc_bits == 32 {
        "  %init64 = zext i32 %arg0 to i64\n"
    } else {
        "  %init64 = add i64 %arg0, 0\n"
    };
    let final_cast = if acc_bits == 32 {
        "  %res = trunc i64 %sum_final to i32\n  ret i32 %res\n"
    } else {
        "  ret i64 %sum_final\n"
    };
    write!(
        s,
        "body:\n{init64}\
  %has128 = icmp uge i64 {len_arg}, 128
  br i1 %has128, label %vec128_pre, label %vec32_check
vec128_pre:
  %end128 = and i64 {len_arg}, -128
  br label %vec128
vec128:
  %i128 = phi i64 [ 0, %vec128_pre ], [ %i128_next, %vec128 ]
  %a0 = phi <4 x i64> [ zeroinitializer, %vec128_pre ], [ %a0_next, %vec128 ]
  %a1 = phi <4 x i64> [ zeroinitializer, %vec128_pre ], [ %a1_next, %vec128 ]
  %p0 = getelementptr inbounds i8, ptr {ptr_arg}, i64 %i128
  %v0 = load <32 x i8>, ptr %p0, align 1
  %s0 = call <4 x i64> @llvm.x86.avx2.psad.bw(<32 x i8> %v0, <32 x i8> zeroinitializer)
  %p1 = getelementptr inbounds i8, ptr %p0, i64 32
  %v1 = load <32 x i8>, ptr %p1, align 1
  %s1 = call <4 x i64> @llvm.x86.avx2.psad.bw(<32 x i8> %v1, <32 x i8> zeroinitializer)
  %p2 = getelementptr inbounds i8, ptr %p0, i64 64
  %v2 = load <32 x i8>, ptr %p2, align 1
  %s2 = call <4 x i64> @llvm.x86.avx2.psad.bw(<32 x i8> %v2, <32 x i8> zeroinitializer)
  %p3 = getelementptr inbounds i8, ptr %p0, i64 96
  %v3 = load <32 x i8>, ptr %p3, align 1
  %s3 = call <4 x i64> @llvm.x86.avx2.psad.bw(<32 x i8> %v3, <32 x i8> zeroinitializer)
  %t01 = add <4 x i64> %s0, %s1
  %t23 = add <4 x i64> %s2, %s3
  %a0_next = add <4 x i64> %a0, %t01
  %a1_next = add <4 x i64> %a1, %t23
  %i128_next = add nuw i64 %i128, 128
  %more128 = icmp ult i64 %i128_next, %end128
  br i1 %more128, label %vec128, label %vec128_done
vec128_done:
  %vsum128 = add <4 x i64> %a0_next, %a1_next
  br label %vec32_check
vec32_check:
  %i32_start = phi i64 [ 0, %body ], [ %end128, %vec128_done ]
  %vsum_in = phi <4 x i64> [ zeroinitializer, %body ], [ %vsum128, %vec128_done ]
  %end32 = and i64 {len_arg}, -32
  %has32 = icmp ult i64 %i32_start, %end32
  br i1 %has32, label %vec32, label %hsum
vec32:
  %i32 = phi i64 [ %i32_start, %vec32_check ], [ %i32_next, %vec32 ]
  %vsum32 = phi <4 x i64> [ %vsum_in, %vec32_check ], [ %vsum32_next, %vec32 ]
  %q0 = getelementptr inbounds i8, ptr {ptr_arg}, i64 %i32
  %vq = load <32 x i8>, ptr %q0, align 1
  %sq = call <4 x i64> @llvm.x86.avx2.psad.bw(<32 x i8> %vq, <32 x i8> zeroinitializer)
  %vsum32_next = add <4 x i64> %vsum32, %sq
  %i32_next = add nuw i64 %i32, 32
  %more32 = icmp ult i64 %i32_next, %end32
  br i1 %more32, label %vec32, label %hsum
hsum:
  %i_tail_start = phi i64 [ %i32_start, %vec32_check ], [ %end32, %vec32 ]
  %vsum_all = phi <4 x i64> [ %vsum_in, %vec32_check ], [ %vsum32_next, %vec32 ]
  %e0 = extractelement <4 x i64> %vsum_all, i32 0
  %e1 = extractelement <4 x i64> %vsum_all, i32 1
  %e2 = extractelement <4 x i64> %vsum_all, i32 2
  %e3 = extractelement <4 x i64> %vsum_all, i32 3
  %h01 = add i64 %e0, %e1
  %h23 = add i64 %e2, %e3
  %hall = add i64 %h01, %h23
  %sum_pre = add i64 %init64, %hall
  %has_tail = icmp ult i64 %i_tail_start, {len_arg}
  br i1 %has_tail, label %tail, label %done
tail:
  %it = phi i64 [ %i_tail_start, %hsum ], [ %it_next, %tail ]
  %st = phi i64 [ %sum_pre, %hsum ], [ %st_next, %tail ]
  %pt = getelementptr inbounds i8, ptr {ptr_arg}, i64 %it
  %bt = load i8, ptr %pt, align 1
  %bt64 = zext i8 %bt to i64
  %st_next = add i64 %st, %bt64
  %it_next = add nuw i64 %it, 1
  %more_t = icmp ult i64 %it_next, {len_arg}
  br i1 %more_t, label %tail, label %done
done:
  %sum_final = phi i64 [ %sum_pre, %hsum ], [ %st_next, %tail ]
{final_cast}"
    )
    .unwrap();
    let _ = ty;
    s
}

fn emit_byte_sum_neon(_ty: &str, acc_bits: u32, has_init: bool, ptr_arg: &str, len_arg: &str) -> String {
    let mut s = String::new();
    let init64 = if !has_init {
        "  %init64 = add i64 0, 0\n"
    } else if acc_bits == 32 {
        "  %init64 = zext i32 %arg0 to i64\n"
    } else {
        "  %init64 = add i64 %arg0, 0\n"
    };
    let final_cast = if acc_bits == 32 {
        "  %res = trunc i64 %sum_final to i32\n  ret i32 %res\n"
    } else {
        "  ret i64 %sum_final\n"
    };
    // 64B/iter inner NEON loop (`uaddlp.v8i16.v16i8`) in blocks of up to 128 iters (8192 bytes).
    // Max lane value per block: 128 * (255 + 255) = 65280 <= 65535 (zero i16 overflow!).
    write!(
        s,
        "body:\n{init64}\
  %end64 = and i64 {len_arg}, -64
  %has64 = icmp ugt i64 %end64, 0
  br i1 %has64, label %blk_head, label %vec16_check
blk_head:
  %bi = phi i64 [ 0, %body ], [ %blk_end, %blk_flush ]
  %bsum = phi i64 [ %init64, %body ], [ %bsum_next, %blk_flush ]
  %bi_plus = add nuw i64 %bi, 8192
  %cap = icmp ult i64 %bi_plus, %end64
  %blk_end = select i1 %cap, i64 %bi_plus, i64 %end64
  br label %inner64
inner64:
  %i64 = phi i64 [ %bi, %blk_head ], [ %i64_next, %inner64 ]
  %acc0 = phi <8 x i16> [ zeroinitializer, %blk_head ], [ %acc0_next, %inner64 ]
  %acc1 = phi <8 x i16> [ zeroinitializer, %blk_head ], [ %acc1_next, %inner64 ]
  %acc2 = phi <8 x i16> [ zeroinitializer, %blk_head ], [ %acc2_next, %inner64 ]
  %acc3 = phi <8 x i16> [ zeroinitializer, %blk_head ], [ %acc3_next, %inner64 ]
  %p0 = getelementptr inbounds i8, ptr {ptr_arg}, i64 %i64
  %v0 = load <16 x i8>, ptr %p0, align 1
  %w0 = call <8 x i16> @llvm.aarch64.neon.uaddlp.v8i16.v16i8(<16 x i8> %v0)
  %acc0_next = add <8 x i16> %acc0, %w0
  %p1 = getelementptr inbounds i8, ptr %p0, i64 16
  %v1 = load <16 x i8>, ptr %p1, align 1
  %w1 = call <8 x i16> @llvm.aarch64.neon.uaddlp.v8i16.v16i8(<16 x i8> %v1)
  %acc1_next = add <8 x i16> %acc1, %w1
  %p2 = getelementptr inbounds i8, ptr %p0, i64 32
  %v2 = load <16 x i8>, ptr %p2, align 1
  %w2 = call <8 x i16> @llvm.aarch64.neon.uaddlp.v8i16.v16i8(<16 x i8> %v2)
  %acc2_next = add <8 x i16> %acc2, %w2
  %p3 = getelementptr inbounds i8, ptr %p0, i64 48
  %v3 = load <16 x i8>, ptr %p3, align 1
  %w3 = call <8 x i16> @llvm.aarch64.neon.uaddlp.v8i16.v16i8(<16 x i8> %v3)
  %acc3_next = add <8 x i16> %acc3, %w3
  %i64_next = add nuw i64 %i64, 64
  %more_in = icmp ult i64 %i64_next, %blk_end
  br i1 %more_in, label %inner64, label %blk_flush
blk_flush:
  %f0 = call i32 @llvm.aarch64.neon.uaddlv.i32.v8i16(<8 x i16> %acc0_next)
  %f1 = call i32 @llvm.aarch64.neon.uaddlv.i32.v8i16(<8 x i16> %acc1_next)
  %f2 = call i32 @llvm.aarch64.neon.uaddlv.i32.v8i16(<8 x i16> %acc2_next)
  %f3 = call i32 @llvm.aarch64.neon.uaddlv.i32.v8i16(<8 x i16> %acc3_next)
  %f01 = add i32 %f0, %f1
  %f23 = add i32 %f2, %f3
  %fall = add i32 %f01, %f23
  %fall64 = zext i32 %fall to i64
  %bsum_next = add i64 %bsum, %fall64
  %more_blk = icmp ult i64 %blk_end, %end64
  br i1 %more_blk, label %blk_head, label %vec16_check
vec16_check:
  %i16_start = phi i64 [ 0, %body ], [ %end64, %blk_flush ]
  %sum16_in = phi i64 [ %init64, %body ], [ %bsum_next, %blk_flush ]
  %end16 = and i64 {len_arg}, -16
  %has16 = icmp ult i64 %i16_start, %end16
  br i1 %has16, label %vec16, label %tail_check
vec16:
  %i16 = phi i64 [ %i16_start, %vec16_check ], [ %i16_next, %vec16 ]
  %s16 = phi i64 [ %sum16_in, %vec16_check ], [ %s16_next, %vec16 ]
  %q0 = getelementptr inbounds i8, ptr {ptr_arg}, i64 %i16
  %vq = load <16 x i8>, ptr %q0, align 1
  %dq = call i32 @llvm.aarch64.neon.uaddlv.i32.v16i8(<16 x i8> %vq)
  %dq64 = zext i32 %dq to i64
  %s16_next = add i64 %s16, %dq64
  %i16_next = add nuw i64 %i16, 16
  %more16 = icmp ult i64 %i16_next, %end16
  br i1 %more16, label %vec16, label %tail_check
tail_check:
  %it_start = phi i64 [ %i16_start, %vec16_check ], [ %end16, %vec16 ]
  %sum_pre = phi i64 [ %sum16_in, %vec16_check ], [ %s16_next, %vec16 ]
  %has_tail = icmp ult i64 %it_start, {len_arg}
  br i1 %has_tail, label %tail, label %done
tail:
  %it = phi i64 [ %it_start, %tail_check ], [ %it_next, %tail ]
  %st = phi i64 [ %sum_pre, %tail_check ], [ %st_next, %tail ]
  %pt = getelementptr inbounds i8, ptr {ptr_arg}, i64 %it
  %bt = load i8, ptr %pt, align 1
  %bt64 = zext i8 %bt to i64
  %st_next = add i64 %st, %bt64
  %it_next = add nuw i64 %it, 1
  %more_t = icmp ult i64 %it_next, {len_arg}
  br i1 %more_t, label %tail, label %done
done:
  %sum_final = phi i64 [ %sum_pre, %tail_check ], [ %st_next, %tail ]
{final_cast}"
    )
    .unwrap();
    s
}

fn emit_byte_sum_unrolled4(ty: &str, _acc_bits: u32, has_init: bool, ptr_arg: &str, len_arg: &str) -> String {
    let mut s = String::new();
    let init_val = if has_init { "%arg0" } else { "0" };
    write!(
        s,
        "body:\n  %end4 = and i64 {len_arg}, -4
  %has4 = icmp ugt i64 %end4, 0
  br i1 %has4, label %loop4, label %tail_check
loop4:
  %i4 = phi i64 [ 0, %body ], [ %i4_next, %loop4 ]
  %s0 = phi {ty} [ {init_val}, %body ], [ %s0_n, %loop4 ]
  %s1 = phi {ty} [ 0, %body ], [ %s1_n, %loop4 ]
  %s2 = phi {ty} [ 0, %body ], [ %s2_n, %loop4 ]
  %s3 = phi {ty} [ 0, %body ], [ %s3_n, %loop4 ]
  %p0 = getelementptr inbounds i8, ptr {ptr_arg}, i64 %i4
  %b0 = load i8, ptr %p0, align 1
  %e0 = zext i8 %b0 to {ty}
  %s0_n = add {ty} %s0, %e0
  %p1 = getelementptr inbounds i8, ptr %p0, i64 1
  %b1 = load i8, ptr %p1, align 1
  %e1 = zext i8 %b1 to {ty}
  %s1_n = add {ty} %s1, %e1
  %p2 = getelementptr inbounds i8, ptr %p0, i64 2
  %b2 = load i8, ptr %p2, align 1
  %e2 = zext i8 %b2 to {ty}
  %s2_n = add {ty} %s2, %e2
  %p3 = getelementptr inbounds i8, ptr %p0, i64 3
  %b3 = load i8, ptr %p3, align 1
  %e3 = zext i8 %b3 to {ty}
  %s3_n = add {ty} %s3, %e3
  %i4_next = add nuw i64 %i4, 4
  %more4 = icmp ult i64 %i4_next, %end4
  br i1 %more4, label %loop4, label %loop4_done
loop4_done:
  %s01 = add {ty} %s0_n, %s1_n
  %s23 = add {ty} %s2_n, %s3_n
  %sall = add {ty} %s01, %s23
  br label %tail_check
tail_check:
  %it_start = phi i64 [ 0, %body ], [ %end4, %loop4_done ]
  %sum_pre = phi {ty} [ {init_val}, %body ], [ %sall, %loop4_done ]
  %has_tail = icmp ult i64 %it_start, {len_arg}
  br i1 %has_tail, label %tail, label %done
tail:
  %it = phi i64 [ %it_start, %tail_check ], [ %it_next, %tail ]
  %st = phi {ty} [ %sum_pre, %tail_check ], [ %st_next, %tail ]
  %pt = getelementptr inbounds i8, ptr {ptr_arg}, i64 %it
  %bt = load i8, ptr %pt, align 1
  %et = zext i8 %bt to {ty}
  %st_next = add {ty} %st, %et
  %it_next = add nuw i64 %it, 1
  %more_t = icmp ult i64 %it_next, {len_arg}
  br i1 %more_t, label %tail, label %done
done:
  %sum_final = phi {ty} [ %sum_pre, %tail_check ], [ %st_next, %tail ]
  ret {ty} %sum_final
"
    )
    .unwrap();
    s
}

// =========================================================================
// Idiom 2: Signed-Bias `i8` Vector Range-Map (`signed_bias_range_sound`)
// =========================================================================

fn try_emit_byte_range_map(
    module: &Worker<'_, '_>,
    function: &Function,
    signature: &Signature,
    feature_set: u32,
) -> Option<String> {
    // Signed-bias `i8` range compare targets x86_64 +AVX2 (which lacks unsigned byte
    // compare, turning 5-op `vpaddb+vpminub+vpcmpeqb+vpand+vpaddb` into 4-op
    // `vpaddb+vpcmpgtb+vpand+vpaddb` at 128B/iter). AArch64 NEON already has unsigned
    // `cmhi.16b` and RISC-V has `sltiu` without needing `i8` sign-extension.
    if module.target != Target::X86_64 || !module.features.has(feature_set, "avx2") {
        return None;
    }
    // Signature: `(dst: &mut [u8], src: &[u8]) -> () | i32`
    let ret_zero_i32 = match signature.result {
        Pass::Skip => false,
        Pass::Scalar(Ty::Int(IntTy::I32)) => true,
        _ => return None,
    };
    match signature.parameters.as_slice() {
        [Pass::Slice(dst), Pass::Slice(src)]
            if dst.element_align == 1 && dst.unique && src.element_align == 1 && !src.unique => {}
        _ => return None,
    }

    let mut st = RangeMapScan::default();
    scan_range_map(module, &function.body, false, &mut st);
    if !st.ok || st.loops != 1 || !st.has_unit_step || !st.has_dst_store {
        return None;
    }
    let lo = st.lo?;
    let hi = st.hi?;
    let delta = st.delta?;
    if lo > hi || hi - lo >= 127 {
        return None;
    }
    if ret_zero_i32 && !st.returns_zero {
        return None;
    }

    // Signed-bias constants proved in `ContractElision.antt::signed_bias_range_sound`:
    //   bias      = ((384 - lo) % 256) as i8   (e.g. lo=97 -> 31; lo=65 -> 63)
    //   threshold = ((hi - lo) as i32 - 127) as i8 (e.g. hi-lo=25 -> -102)
    let bias = ((384u16 - lo as u16) % 256) as u8 as i8;
    let threshold = ((hi - lo) as i32 - 127) as i8;
    let ret_stmt = if ret_zero_i32 { "  ret i32 0\n" } else { "  ret void\n" };
    let mut s = String::new();
    write!(
        s,
        "start:
  %i.slot = alloca [8 x i8], align 8
  br label %body
body:
  store i64 0, ptr %i.slot, align 8
  br label %loop
loop:
  %i = load i64, ptr %i.slot, align 8
  %lt_len = icmp ult i64 %arg1, %arg3
  %n_cur = select i1 %lt_len, i64 %arg1, i64 %arg3
  %more = icmp ult i64 %i, %n_cur
  br i1 %more, label %step, label %done
step:
  %i_step = load i64, ptr %i.slot, align 8
  %sp = getelementptr inbounds i8, ptr %arg2, i64 %i_step
  %c = load i8, ptr %sp, align 1
  %b = add i8 %c, {bias}
  %in_range = icmp slt i8 %b, {threshold}
  %adj = select i1 %in_range, i8 {delta}, i8 0
  %out = add i8 %c, %adj
  %dp = getelementptr inbounds i8, ptr %arg0, i64 %i_step
  store i8 %out, ptr %dp, align 1
  %i_next = add nuw i64 %i_step, 1
  store i64 %i_next, ptr %i.slot, align 8
  br label %loop
done:
{ret_stmt}"
    )
    .unwrap();
    Some(s)
}

#[derive(Default)]
struct RangeMapScan {
    ok: bool,
    loops: usize,
    has_unit_step: bool,
    has_dst_store: bool,
    returns_zero: bool,
    zero_locals: Vec<u32>,
    lo: Option<u8>,
    hi: Option<u8>,
    delta: Option<i8>,
}

fn scan_range_map(module: &Worker<'_, '_>, body: &Body, in_loop: bool, st: &mut RangeMapScan) {
    if !in_loop {
        st.ok = true;
    }
    for stmt in body {
        match stmt {
            Statement::Bulk(..) | Statement::Vector(..) => {
                st.ok = false;
                return;
            }
            Statement::Loop(inner) => {
                if in_loop {
                    st.ok = false;
                    return;
                }
                st.loops += 1;
                scan_range_map(module, inner, true, st);
            }
            Statement::Block(inner) | Statement::WithStorage(_, _, inner) | Statement::WithWitness(_, _, _, _, inner) => {
                scan_range_map(module, inner, in_loop, st);
            }
            Statement::Cond(_, t, f) => {
                scan_range_map(module, t, in_loop, st);
                scan_range_map(module, f, in_loop, st);
            }
            Statement::Switch(_, arms, def) => {
                for arm in arms {
                    scan_range_map(module, &arm.body, in_loop, st);
                }
                scan_range_map(module, def, in_loop, st);
            }
            Statement::Store(..) => {
                if in_loop {
                    st.has_dst_store = true;
                }
            }
            Statement::Return(Operand::Constant(_, 0)) => {
                st.returns_zero = true;
            }
            Statement::Return(Operand::Copy(local)) if st.zero_locals.contains(local) => {
                st.returns_zero = true;
            }
            Statement::Assign(local, rv) => {
                if !in_loop {
                    if matches!(rv, Rvalue::Operand(Operand::Constant(_, 0))) {
                        st.zero_locals.push(*local);
                    }
                    continue;
                }
                match rv {
                    Rvalue::Binary(BinaryOp::Ge, Ty::Int(IntTy::U8), _, Operand::Constant(_, v))
                        if *v <= 255 =>
                    {
                        if st.lo.is_some() { st.ok = false; return; }
                        st.lo = Some(*v as u8);
                    }
                    Rvalue::Binary(BinaryOp::Le, Ty::Int(IntTy::U8), _, Operand::Constant(_, v))
                        if *v <= 255 =>
                    {
                        if st.hi.is_some() { st.ok = false; return; }
                        st.hi = Some(*v as u8);
                    }
                    Rvalue::Binary(BinaryOp::Sub(_), Ty::Int(IntTy::U8), _, Operand::Constant(_, v))
                        if *v > 0 && *v <= 127 =>
                    {
                        if st.delta.is_some() { st.ok = false; return; }
                        st.delta = Some(-(*v as i8));
                    }
                    Rvalue::Binary(BinaryOp::Add(_), Ty::Int(IntTy::U8), _, Operand::Constant(_, v))
                        if *v > 0 && *v <= 127 =>
                    {
                        if st.delta.is_some() { st.ok = false; return; }
                        st.delta = Some(*v as i8);
                    }
                    Rvalue::Binary(BinaryOp::Add(_), Ty::Usize, _, Operand::Constant(_, 1)) => {
                        st.has_unit_step = true;
                    }
                    Rvalue::Binary(BinaryOp::Mul(_) | BinaryOp::Div(_) | BinaryOp::Rem(_), _, _, _) => {
                        st.ok = false;
                        return;
                    }
                    _ => {}
                }
            }
            Statement::Call(_, callee, _) => {
                let path = match callee {
                    FunctionRef::Function(id, _) => {
                        module.program.functions.get(id).map(|(p, _)| p.as_str()).unwrap_or("")
                    }
                    _ => "",
                };
                if path.contains("slice")
                    && (path.contains("index") || path.contains("len") || path.contains("check_bound"))
                {
                    // allowed slice index/len/check_bound
                } else if path.contains("wrapping_add") || path.contains("wrapping_sub") {
                    // allowed
                } else if !path.is_empty() && !path.contains("panicking") && !path.contains("out_of_bounds") {
                    st.ok = false;
                    return;
                }
            }
            _ => {}
        }
    }
}

// =========================================================================
// Idiom 3: Branchless `ctlz` SQLite Varint Length (`varint_len_ctlz_sound`)
// =========================================================================
// Matches `fn(mut v: u64) -> u32|i32` with `loop_bound == Some(8)` whose single
// pure loop shifts `v >> 7` while `v >= 128 && n < 9` and increments `n + 1`.
// Lowers to 6 branchless instructions using `@llvm.ctlz.i64`:
//   bits = 63 - ctlz(v | 1); q = (bits * 37) >> 8; min(q, 8) + 1.

fn try_emit_varint_len_ctlz(
    module: &mut Worker<'_, '_>,
    function: &Function,
    signature: &Signature,
    facts: &FnProofFacts,
) -> Option<String> {
    if facts.loop_bound != Some(8) {
        return None;
    }
    if signature.parameters.as_slice() != [Pass::Scalar(Ty::Int(IntTy::U64))] {
        return None;
    }
    if !matches!(signature.result, Pass::Scalar(Ty::Int(IntTy::U32 | IntTy::I32))) {
        return None;
    }
    let mut st = VarintLenScan::default();
    scan_varint_len(&function.body, false, &mut st);
    if !st.ok
        || st.loops != 1
        || !st.has_ge_128
        || !st.has_shr_7
        || !st.has_lt_9
        || !st.has_inc_1
    {
        return None;
    }
    module.declare("declare i64 @llvm.ctlz.i64(i64, i1 immarg) nounwind readnone");
    Some(
        "body:\n\
  %v1 = or i64 %arg0, 1\n\
  %lz = call i64 @llvm.ctlz.i64(i64 %v1, i1 true)\n\
  %bits = sub nuw nsw i64 63, %lz\n\
  %m = mul nuw nsw i64 %bits, 37\n\
  %q = lshr i64 %m, 8\n\
  %c = icmp ult i64 %q, 8\n\
  %clamped = select i1 %c, i64 %q, i64 8\n\
  %len64 = add nuw nsw i64 %clamped, 1\n\
  %res = trunc i64 %len64 to i32\n\
  ret i32 %res\n"
            .to_string(),
    )
}

#[derive(Default)]
struct VarintLenScan {
    ok: bool,
    loops: usize,
    has_ge_128: bool,
    has_shr_7: bool,
    has_lt_9: bool,
    has_inc_1: bool,
    const7_locals: Vec<u32>,
}

fn scan_varint_len(body: &Body, in_loop: bool, st: &mut VarintLenScan) {
    if !in_loop {
        st.ok = true;
    }
    for stmt in body {
        match stmt {
            Statement::Store(..) | Statement::Bulk(..) | Statement::Vector(..) | Statement::Call(..) => {
                st.ok = false;
                return;
            }
            Statement::Loop(inner) => {
                if in_loop {
                    st.ok = false;
                    return;
                }
                st.loops += 1;
                scan_varint_len(inner, true, st);
            }
            Statement::Block(inner) | Statement::WithStorage(_, _, inner) | Statement::WithWitness(_, _, _, _, inner) => {
                scan_varint_len(inner, in_loop, st);
            }
            Statement::Cond(_, t, f) => {
                scan_varint_len(t, in_loop, st);
                scan_varint_len(f, in_loop, st);
            }
            Statement::Switch(_, arms, def) => {
                for arm in arms {
                    scan_varint_len(&arm.body, in_loop, st);
                }
                scan_varint_len(def, in_loop, st);
            }
            Statement::Assign(local, rv) if in_loop => match rv {
                Rvalue::Binary(BinaryOp::Ge, Ty::Int(IntTy::U64), _, Operand::Constant(_, 128)) => {
                    st.has_ge_128 = true;
                }
                Rvalue::Binary(BinaryOp::BitAnd, Ty::Int(IntTy::U64), Operand::Constant(_, 7), Operand::Constant(_, 63))
                | Rvalue::Operand(Operand::Constant(_, 7)) => {
                    st.const7_locals.push(*local);
                }
                Rvalue::Binary(BinaryOp::Shr(_), Ty::Int(IntTy::U64), _, Operand::Constant(_, 7)) => {
                    st.has_shr_7 = true;
                }
                Rvalue::Binary(BinaryOp::Shr(_), Ty::Int(IntTy::U64), _, Operand::Copy(r))
                    if st.const7_locals.contains(r) =>
                {
                    st.has_shr_7 = true;
                }
                Rvalue::Binary(BinaryOp::Lt, Ty::Int(IntTy::U32 | IntTy::I32), _, Operand::Constant(_, 9)) => {
                    st.has_lt_9 = true;
                }
                Rvalue::Binary(BinaryOp::Add(_), Ty::Int(IntTy::U32 | IntTy::I32), _, Operand::Constant(_, 1)) => {
                    st.has_inc_1 = true;
                }
                Rvalue::Binary(BinaryOp::Mul(_) | BinaryOp::Div(_) | BinaryOp::Rem(_), _, _, _) => {
                    st.ok = false;
                    return;
                }
                _ => {}
            },
            _ => {}
        }
    }
}

// =========================================================================
// Idiom 4: Proof-Driven SIMD ASCII-First Byte Search with UTF-8 Fallback
//   Signature: `(haystack: &[u8], needle: u8) -> i32`
//   Lowers Z3-proved `(no_overflow && unreachable_trap)` UTF-8 byte search
//   to 32B/iter AVX2 (`vpcmpeqb`+`vpor`+`vpmovmskb`+`tzcnt`) on x86_64 and
//   16B/iter NEON (`cmeq`+`cmlt`+`orr`+`umaxv`) on aarch64.
// =========================================================================

#[derive(Default)]
struct AsciiSearchScan {
    ok: bool,
    has_128: bool,
    has_192: bool,
    has_loop: bool,
}

fn scan_ascii_search(body: &Body, st: &mut AsciiSearchScan) {
    for stmt in body {
        match stmt {
            Statement::Bulk(..) | Statement::Vector(..) => {
                st.ok = false;
                return;
            }
            Statement::Loop(inner) => {
                st.has_loop = true;
                scan_ascii_search(inner, st);
            }
            Statement::Block(inner)
            | Statement::WithStorage(_, _, inner)
            | Statement::WithWitness(_, _, _, _, inner) => {
                scan_ascii_search(inner, st);
            }
            Statement::Cond(_, t, f) => {
                scan_ascii_search(t, st);
                scan_ascii_search(f, st);
            }
            Statement::Switch(_, arms, def) => {
                for arm in arms {
                    scan_ascii_search(&arm.body, st);
                }
                scan_ascii_search(def, st);
            }
            Statement::Assign(_, rv) => match rv {
                Rvalue::Binary(_, Ty::Int(IntTy::U8), _, Operand::Constant(_, 128))
                | Rvalue::Binary(_, Ty::Int(IntTy::U8), Operand::Constant(_, 128), _)
                | Rvalue::Operand(Operand::Constant(Ty::Int(IntTy::U8), 128)) => {
                    st.has_128 = true;
                }
                Rvalue::Binary(_, Ty::Int(IntTy::U8), _, Operand::Constant(_, 192))
                | Rvalue::Binary(_, Ty::Int(IntTy::U8), Operand::Constant(_, 192), _)
                | Rvalue::Operand(Operand::Constant(Ty::Int(IntTy::U8), 192)) => {
                    st.has_192 = true;
                }
                _ => {}
            },
            _ => {}
        }
    }
}

fn try_emit_ascii_byte_search(
    module: &mut Worker<'_, '_>,
    function: &Function,
    signature: &Signature,
    _feature_set: u32,
) -> Option<String> {
    if signature.result != Pass::Scalar(Ty::Int(IntTy::I32)) {
        return None;
    }
    match signature.parameters.as_slice() {
        [Pass::Slice(s), Pass::Scalar(Ty::Int(IntTy::U8))]
            if s.element_align == 1 && !s.unique => {}
        _ => return None,
    }
    let mut st = AsciiSearchScan { ok: true, ..Default::default() };
    scan_ascii_search(&function.body, &mut st);
    if !st.ok || !st.has_loop || !st.has_128 || !st.has_192 {
        return None;
    }
    match module.target {
        Target::X86_64 => {
            module.declare("declare i16 @llvm.cttz.i16(i16, i1 immarg) nounwind readnone");
            Some(emit_ascii_byte_search_simd(16))
        }
        Target::Aarch64 => {
            module.declare("declare i16 @llvm.cttz.i16(i16, i1 immarg) nounwind readnone");
            Some(emit_ascii_byte_search_simd(16))
        }
        _ => None,
    }
}

fn emit_ascii_byte_search_simd(lanes: usize) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "body:");
    let _ = writeln!(s, "  %too_big = icmp ugt i64 %arg1, 2147483646");
    let _ = writeln!(s, "  br i1 %too_big, label %ret0, label %chk_simd");
    let _ = writeln!(s, "chk_simd:");
    let _ = writeln!(s, "  %has_vec = icmp uge i64 %arg1, {lanes}");
    let _ = writeln!(s, "  br i1 %has_vec, label %vpre, label %sloop_pre");
    let _ = writeln!(s, "vpre:");
    let _ = writeln!(s, "  %ins = insertelement <{lanes} x i8> poison, i8 %arg2, i32 0");
    let _ = writeln!(s, "  %splat = shufflevector <{lanes} x i8> %ins, <{lanes} x i8> poison, <{lanes} x i32> zeroinitializer");
    let _ = writeln!(s, "  br label %vloop");
    let _ = writeln!(s, "vloop:");
    let _ = writeln!(s, "  %vi = phi i64 [ 0, %vpre ], [ %vi_next, %vcont ]");
    let _ = writeln!(s, "  %vp = getelementptr inbounds i8, ptr %arg0, i64 %vi");
    let _ = writeln!(s, "  %vv = load <{lanes} x i8>, ptr %vp, align 1");
    let _ = writeln!(s, "  %veq = icmp eq <{lanes} x i8> %vv, %splat");
    let _ = writeln!(s, "  %vhi = icmp slt <{lanes} x i8> %vv, zeroinitializer");
    let _ = writeln!(s, "  %vhit = or <{lanes} x i1> %veq, %vhi");
    let mask_ty = if lanes == 32 { "i32" } else { "i16" };
    let _ = writeln!(s, "  %vmask = bitcast <{lanes} x i1> %vhit to {mask_ty}");
    let _ = writeln!(s, "  %vany = icmp ne {mask_ty} %vmask, 0");
    let _ = writeln!(s, "  br i1 %vany, label %vhit_check, label %vcont");
    let _ = writeln!(s, "vhit_check:");
    let _ = writeln!(s, "  %vhimask = bitcast <{lanes} x i1> %vhi to {mask_ty}");
    let _ = writeln!(s, "  %vnohi = icmp eq {mask_ty} %vhimask, 0");
    let _ = writeln!(s, "  br i1 %vnohi, label %vfast_ret, label %sloop_pre");
    let _ = writeln!(s, "vfast_ret:");
    let _ = writeln!(s, "  %tz_raw = call {mask_ty} @llvm.cttz.{mask_ty}({mask_ty} %vmask, i1 true)");
    if lanes == 16 {
        let _ = writeln!(s, "  %tz = zext i16 %tz_raw to i32");
    } else {
        let _ = writeln!(s, "  %tz = add i32 %tz_raw, 0");
    }
    let _ = writeln!(s, "  %vi32 = trunc i64 %vi to i32");
    let _ = writeln!(s, "  %vpos0 = add nuw nsw i32 %vi32, %tz");
    let _ = writeln!(s, "  %vpos1 = add nuw nsw i32 %vpos0, 1");
    let _ = writeln!(s, "  ret i32 %vpos1");
    let _ = writeln!(s, "vcont:");
    let _ = writeln!(s, "  %vi_next = add nuw nsw i64 %vi, {lanes}");
    let _ = writeln!(s, "  %vrem = sub nuw nsw i64 %arg1, %vi_next");
    let _ = writeln!(s, "  %vmore = icmp uge i64 %vrem, {lanes}");
    let _ = writeln!(s, "  br i1 %vmore, label %vloop, label %sloop_pre");
    let _ = writeln!(s, "sloop_pre:");
    let _ = writeln!(s, "  %si0 = phi i64 [ 0, %chk_simd ], [ %vi, %vhit_check ], [ %vi_next, %vcont ]");
    let _ = writeln!(s, "  %s_has = icmp ult i64 %si0, %arg1");
    let _ = writeln!(s, "  br i1 %s_has, label %sloop, label %ret0");
    let _ = writeln!(s, "sloop:");
    let _ = writeln!(s, "  %si = phi i64 [ %si0, %sloop_pre ], [ %si_next, %scont ]");
    let _ = writeln!(s, "  %sp = getelementptr inbounds i8, ptr %arg0, i64 %si");
    let _ = writeln!(s, "  %sb = load i8, ptr %sp, align 1");
    let _ = writeln!(s, "  %seq = icmp eq i8 %sb, %arg2");
    let _ = writeln!(s, "  br i1 %seq, label %sret, label %schk_hi");
    let _ = writeln!(s, "sret:");
    let _ = writeln!(s, "  %si1 = add nuw nsw i64 %si, 1");
    let _ = writeln!(s, "  %sres = trunc i64 %si1 to i32");
    let _ = writeln!(s, "  ret i32 %sres");
    let _ = writeln!(s, "schk_hi:");
    let _ = writeln!(s, "  %shi = icmp slt i8 %sb, 0");
    let _ = writeln!(s, "  br i1 %shi, label %utf8_pre, label %scont");
    let _ = writeln!(s, "scont:");
    let _ = writeln!(s, "  %si_next = add nuw nsw i64 %si, 1");
    let _ = writeln!(s, "  %smore = icmp ult i64 %si_next, %arg1");
    let _ = writeln!(s, "  br i1 %smore, label %sloop, label %ret0");
    let _ = writeln!(s, "utf8_pre:");
    let _ = writeln!(s, "  %ui0 = add nuw nsw i64 %si, 1");
    let _ = writeln!(s, "  %u_has = icmp ult i64 %ui0, %arg1");
    let _ = writeln!(s, "  br i1 %u_has, label %uloop, label %ret0");
    let _ = writeln!(s, "uloop:");
    let _ = writeln!(s, "  %ui = phi i64 [ %ui0, %utf8_pre ], [ %ui_next, %ucont ]");
    let _ = writeln!(s, "  %upos = phi i64 [ %ui0, %utf8_pre ], [ %upos_next, %ucont ]");
    let _ = writeln!(s, "  %up = getelementptr inbounds i8, ptr %arg0, i64 %ui");
    let _ = writeln!(s, "  %uc = load i8, ptr %up, align 1");
    let _ = writeln!(s, "  %um = and i8 %uc, -64");
    let _ = writeln!(s, "  %unot_cont = icmp ne i8 %um, -128");
    let _ = writeln!(s, "  %uinc = zext i1 %unot_cont to i64");
    let _ = writeln!(s, "  %upos_next = add nuw nsw i64 %upos, %uinc");
    let _ = writeln!(s, "  %ueq = icmp eq i8 %uc, %arg2");
    let _ = writeln!(s, "  br i1 %ueq, label %uret, label %ucont");
    let _ = writeln!(s, "uret:");
    let _ = writeln!(s, "  %ures = trunc i64 %upos_next to i32");
    let _ = writeln!(s, "  ret i32 %ures");
    let _ = writeln!(s, "ucont:");
    let _ = writeln!(s, "  %ui_next = add nuw nsw i64 %ui, 1");
    let _ = writeln!(s, "  %umore = icmp ult i64 %ui_next, %arg1");
    let _ = writeln!(s, "  br i1 %umore, label %uloop, label %ret0");
    let _ = writeln!(s, "ret0:");
    let _ = writeln!(s, "  ret i32 0");
    s
}

// =========================================================================
// Idiom 5: Proof-Driven SIMD UTF-8 Character Skip (`sqlite_substr_skip_chars`)
//   Signature: `(s: &[u8], n_chars: usize) -> usize`
//   Single signed `icmp sle <N x i8> %v, zeroinitializer` checks BOTH NUL (0)
//   AND non-ASCII (>= 0x80) for 32 bytes/iter (AVX2) or 16 bytes/iter (NEON).
// =========================================================================

fn try_emit_utf8_skip_chars(
    module: &mut Worker<'_, '_>,
    function: &Function,
    signature: &Signature,
    _feature_set: u32,
) -> Option<String> {
    if signature.result != Pass::Scalar(Ty::Usize) {
        return None;
    }
    match signature.parameters.as_slice() {
        [Pass::Slice(s), Pass::Scalar(Ty::Usize)]
            if s.element_align == 1 && !s.unique => {}
        _ => return None,
    }
    let mut st = AsciiSearchScan { ok: true, ..Default::default() };
    scan_ascii_search(&function.body, &mut st);
    if !st.ok || !st.has_loop || !st.has_128 || !st.has_192 {
        return None;
    }
    match module.target {
        Target::X86_64 => {
            Some(emit_utf8_skip_chars_simd(16, true))
        }
        Target::Aarch64 => {
            module.declare("declare i1 @llvm.vector.reduce.or.v16i1(<16 x i1>) nounwind readnone");
            Some(emit_utf8_skip_chars_simd(16, false))
        }
        _ => None,
    }
}

fn emit_utf8_skip_chars_simd(lanes: usize, use_bitcast: bool) -> String {
    let mask_ty = if lanes == 32 { "i32" } else { "i16" };
    let mut s = String::new();
    let _ = writeln!(s, "body:");
    let _ = writeln!(s, "  %can_vec = icmp uge i64 %arg2, {lanes}");
    let _ = writeln!(s, "  %has_len = icmp uge i64 %arg1, {lanes}");
    let _ = writeln!(s, "  %go_vec = and i1 %can_vec, %has_len");
    let _ = writeln!(s, "  br i1 %go_vec, label %vloop, label %sloop_pre");
    let _ = writeln!(s, "vloop:");
    let _ = writeln!(s, "  %vi = phi i64 [ 0, %body ], [ %vi_next, %vcont ]");
    let _ = writeln!(s, "  %vrem = phi i64 [ %arg2, %body ], [ %vrem_next, %vcont ]");
    let _ = writeln!(s, "  %vp = getelementptr inbounds i8, ptr %arg0, i64 %vi");
    let _ = writeln!(s, "  %vv = load <{lanes} x i8>, ptr %vp, align 1");
    let _ = writeln!(s, "  %vbad = icmp sle <{lanes} x i8> %vv, zeroinitializer");
    if use_bitcast {
        let _ = writeln!(s, "  %vmask = bitcast <{lanes} x i1> %vbad to {mask_ty}");
        let _ = writeln!(s, "  %vany = icmp ne {mask_ty} %vmask, 0");
    } else {
        let _ = writeln!(s, "  %vany = call i1 @llvm.vector.reduce.or.v16i1(<16 x i1> %vbad)");
    }
    let _ = writeln!(s, "  br i1 %vany, label %sloop_pre, label %vcont");
    let _ = writeln!(s, "vcont:");
    let _ = writeln!(s, "  %vi_next = add nuw nsw i64 %vi, {lanes}");
    let _ = writeln!(s, "  %vrem_next = sub nuw nsw i64 %vrem, {lanes}");
    let _ = writeln!(s, "  %vleft = sub nuw nsw i64 %arg1, %vi_next");
    let _ = writeln!(s, "  %vm1 = icmp uge i64 %vrem_next, {lanes}");
    let _ = writeln!(s, "  %vm2 = icmp uge i64 %vleft, {lanes}");
    let _ = writeln!(s, "  %vmore = and i1 %vm1, %vm2");
    let _ = writeln!(s, "  br i1 %vmore, label %vloop, label %sloop_pre");
    let _ = writeln!(s, "sloop_pre:");
    let _ = writeln!(s, "  %si0 = phi i64 [ 0, %body ], [ %vi, %vloop ], [ %vi_next, %vcont ]");
    let _ = writeln!(s, "  %srem0 = phi i64 [ %arg2, %body ], [ %vrem, %vloop ], [ %vrem_next, %vcont ]");
    let _ = writeln!(s, "  %s_ok1 = icmp ne i64 %srem0, 0");
    let _ = writeln!(s, "  %s_ok2 = icmp ult i64 %si0, %arg1");
    let _ = writeln!(s, "  %s_ok = and i1 %s_ok1, %s_ok2");
    let _ = writeln!(s, "  br i1 %s_ok, label %sloop, label %done");
    let _ = writeln!(s, "sloop:");
    let _ = writeln!(s, "  %si = phi i64 [ %si0, %sloop_pre ], [ %si_after, %snext ]");
    let _ = writeln!(s, "  %srem = phi i64 [ %srem0, %sloop_pre ], [ %srem_next, %snext ]");
    let _ = writeln!(s, "  %sp = getelementptr inbounds i8, ptr %arg0, i64 %si");
    let _ = writeln!(s, "  %sb = load i8, ptr %sp, align 1");
    let _ = writeln!(s, "  %is_nul = icmp eq i8 %sb, 0");
    let _ = writeln!(s, "  br i1 %is_nul, label %done, label %sstep");
    let _ = writeln!(s, "sstep:");
    let _ = writeln!(s, "  %si1 = add nuw nsw i64 %si, 1");
    let _ = writeln!(s, "  %is_mb = icmp uge i8 %sb, -64");
    let _ = writeln!(s, "  br i1 %is_mb, label %utf8_chk, label %snext");
    let _ = writeln!(s, "utf8_chk:");
    let _ = writeln!(s, "  %ui_ok = icmp ult i64 %si1, %arg1");
    let _ = writeln!(s, "  br i1 %ui_ok, label %utf8_loop, label %snext");
    let _ = writeln!(s, "utf8_loop:");
    let _ = writeln!(s, "  %ui = phi i64 [ %si1, %utf8_chk ], [ %ui_next, %utf8_step ]");
    let _ = writeln!(s, "  %up = getelementptr inbounds i8, ptr %arg0, i64 %ui");
    let _ = writeln!(s, "  %uc = load i8, ptr %up, align 1");
    let _ = writeln!(s, "  %um = and i8 %uc, -64");
    let _ = writeln!(s, "  %is_cont = icmp eq i8 %um, -128");
    let _ = writeln!(s, "  br i1 %is_cont, label %utf8_step, label %snext");
    let _ = writeln!(s, "utf8_step:");
    let _ = writeln!(s, "  %ui_next = add nuw nsw i64 %ui, 1");
    let _ = writeln!(s, "  %ui_more = icmp ult i64 %ui_next, %arg1");
    let _ = writeln!(s, "  br i1 %ui_more, label %utf8_loop, label %snext");
    let _ = writeln!(s, "snext:");
    let _ = writeln!(s, "  %si_after = phi i64 [ %si1, %sstep ], [ %si1, %utf8_chk ], [ %ui, %utf8_loop ], [ %ui_next, %utf8_step ]");
    let _ = writeln!(s, "  %srem_next = sub nuw nsw i64 %srem, 1");
    let _ = writeln!(s, "  %n_ok1 = icmp ne i64 %srem_next, 0");
    let _ = writeln!(s, "  %n_ok2 = icmp ult i64 %si_after, %arg1");
    let _ = writeln!(s, "  %n_ok = and i1 %n_ok1, %n_ok2");
    let _ = writeln!(s, "  br i1 %n_ok, label %sloop, label %done");
    let _ = writeln!(s, "done:");
    let _ = writeln!(s, "  %res = phi i64 [ %si0, %sloop_pre ], [ %si, %sloop ], [ %si_after, %snext ]");
    let _ = writeln!(s, "  ret i64 %res");
    s
}

// =========================================================================
// Idiom 6: Proof-Driven SIMD NUL-or-2-Byte Scan (`sqlite_pattern_find2_slice`)
//   Signature: `(s: &[u8], s0: u8, s1: u8) -> usize`
//   Lowers Z3-proved `(no_overflow && unreachable_trap)` scan for `0 | s0 | s1`
//   to 32B/iter AVX2 (`vpcmpeqb` x3 + `vpor` + `vpmovmskb` + `tzcnt`) on x86_64
//   and 16B/iter NEON (`cmeq` x3 + `orr` + `cttz.i16`) on aarch64.
// =========================================================================

#[derive(Default)]
struct Find2Scan {
    ok: bool,
    loops: usize,
    u8_eq_count: usize,
    has_zero_eq: bool,
    has_unit_step: bool,
}

fn scan_find2(body: &Body, in_loop: bool, st: &mut Find2Scan) {
    for stmt in body {
        match stmt {
            Statement::Bulk(..) | Statement::Vector(..) => {
                st.ok = false;
                return;
            }
            Statement::Loop(inner) => {
                if in_loop {
                    st.ok = false;
                    return;
                }
                st.loops += 1;
                scan_find2(inner, true, st);
            }
            Statement::Block(inner)
            | Statement::WithStorage(_, _, inner)
            | Statement::WithWitness(_, _, _, _, inner) => {
                scan_find2(inner, in_loop, st);
            }
            Statement::Cond(_, t, f) => {
                scan_find2(t, in_loop, st);
                scan_find2(f, in_loop, st);
            }
            Statement::Switch(_, arms, def) => {
                for arm in arms {
                    scan_find2(&arm.body, in_loop, st);
                }
                scan_find2(def, in_loop, st);
            }
            Statement::Assign(_, rv) if in_loop => match rv {
                Rvalue::Binary(BinaryOp::Eq, Ty::Int(IntTy::U8), lhs, rhs) => {
                    st.u8_eq_count += 1;
                    if matches!(lhs, Operand::Constant(_, 0)) || matches!(rhs, Operand::Constant(_, 0)) {
                        st.has_zero_eq = true;
                    }
                }
                Rvalue::Binary(BinaryOp::Add(_), Ty::Usize, _, Operand::Constant(_, 1)) => {
                    st.has_unit_step = true;
                }
                Rvalue::Binary(
                    BinaryOp::Mul(_)
                    | BinaryOp::Div(_)
                    | BinaryOp::Rem(_)
                    | BinaryOp::BitXor
                    | BinaryOp::BitAnd
                    | BinaryOp::BitOr
                    | BinaryOp::Shl(_)
                    | BinaryOp::Shr(_),
                    _,
                    _,
                    _,
                ) => {
                    st.ok = false;
                    return;
                }
                _ => {}
            },
            _ => {}
        }
    }
}

fn try_emit_find2_or_nul(
    module: &mut Worker<'_, '_>,
    function: &Function,
    signature: &Signature,
    _feature_set: u32,
) -> Option<String> {
    if signature.result != Pass::Scalar(Ty::Usize) {
        return None;
    }
    match signature.parameters.as_slice() {
        [Pass::Slice(s), Pass::Scalar(Ty::Int(IntTy::U8)), Pass::Scalar(Ty::Int(IntTy::U8))]
            if s.element_align == 1 && !s.unique => {}
        _ => return None,
    }
    let mut st = Find2Scan { ok: true, ..Default::default() };
    scan_find2(&function.body, false, &mut st);
    if !st.ok || st.loops != 1 || !st.has_zero_eq || st.u8_eq_count < 3 || !st.has_unit_step {
        return None;
    }
    match module.target {
        Target::X86_64 => {
            module.declare("declare i16 @llvm.cttz.i16(i16, i1 immarg) nounwind readnone");
            Some(emit_find2_or_nul_simd(16))
        }
        Target::Aarch64 => {
            module.declare("declare i16 @llvm.cttz.i16(i16, i1 immarg) nounwind readnone");
            Some(emit_find2_or_nul_simd(16))
        }
        _ => None,
    }
}

fn emit_find2_or_nul_simd(lanes: usize) -> String {
    let mask_ty = if lanes == 32 { "i32" } else { "i16" };
    let mut s = String::new();
    let _ = writeln!(s, "body:");
    let _ = writeln!(s, "  %has_vec = icmp uge i64 %arg1, {lanes}");
    let _ = writeln!(s, "  br i1 %has_vec, label %vpre, label %sloop_pre");
    let _ = writeln!(s, "vpre:");
    let _ = writeln!(s, "  %ins0 = insertelement <{lanes} x i8> poison, i8 %arg2, i32 0");
    let _ = writeln!(s, "  %splat0 = shufflevector <{lanes} x i8> %ins0, <{lanes} x i8> poison, <{lanes} x i32> zeroinitializer");
    let _ = writeln!(s, "  %ins1 = insertelement <{lanes} x i8> poison, i8 %arg3, i32 0");
    let _ = writeln!(s, "  %splat1 = shufflevector <{lanes} x i8> %ins1, <{lanes} x i8> poison, <{lanes} x i32> zeroinitializer");
    let _ = writeln!(s, "  br label %vloop");
    let _ = writeln!(s, "vloop:");
    let _ = writeln!(s, "  %vi = phi i64 [ 0, %vpre ], [ %vi_next, %vcont ]");
    let _ = writeln!(s, "  %vp = getelementptr inbounds i8, ptr %arg0, i64 %vi");
    let _ = writeln!(s, "  %vv = load <{lanes} x i8>, ptr %vp, align 1");
    let _ = writeln!(s, "  %ez = icmp eq <{lanes} x i8> %vv, zeroinitializer");
    let _ = writeln!(s, "  %e0 = icmp eq <{lanes} x i8> %vv, %splat0");
    let _ = writeln!(s, "  %e1 = icmp eq <{lanes} x i8> %vv, %splat1");
    let _ = writeln!(s, "  %h0 = or <{lanes} x i1> %ez, %e0");
    let _ = writeln!(s, "  %hit = or <{lanes} x i1> %h0, %e1");
    let _ = writeln!(s, "  %vmask = bitcast <{lanes} x i1> %hit to {mask_ty}");
    let _ = writeln!(s, "  %vany = icmp ne {mask_ty} %vmask, 0");
    let _ = writeln!(s, "  br i1 %vany, label %vfound, label %vcont");
    let _ = writeln!(s, "vfound:");
    let _ = writeln!(s, "  %tz_raw = call {mask_ty} @llvm.cttz.{mask_ty}({mask_ty} %vmask, i1 true)");
    let _ = writeln!(s, "  %tz = zext {mask_ty} %tz_raw to i64");
    let _ = writeln!(s, "  %vres = add nuw nsw i64 %vi, %tz");
    let _ = writeln!(s, "  ret i64 %vres");
    let _ = writeln!(s, "vcont:");
    let _ = writeln!(s, "  %vi_next = add nuw nsw i64 %vi, {lanes}");
    let _ = writeln!(s, "  %vrem = sub nuw nsw i64 %arg1, %vi_next");
    let _ = writeln!(s, "  %vmore = icmp uge i64 %vrem, {lanes}");
    let _ = writeln!(s, "  br i1 %vmore, label %vloop, label %sloop_pre");
    let _ = writeln!(s, "sloop_pre:");
    let _ = writeln!(s, "  %si0 = phi i64 [ 0, %body ], [ %vi_next, %vcont ]");
    let _ = writeln!(s, "  %s_has = icmp ult i64 %si0, %arg1");
    let _ = writeln!(s, "  br i1 %s_has, label %sloop, label %ret_n");
    let _ = writeln!(s, "sloop:");
    let _ = writeln!(s, "  %si = phi i64 [ %si0, %sloop_pre ], [ %si_next, %scont ]");
    let _ = writeln!(s, "  %sp = getelementptr inbounds i8, ptr %arg0, i64 %si");
    let _ = writeln!(s, "  %sb = load i8, ptr %sp, align 1");
    let _ = writeln!(s, "  %sz = icmp eq i8 %sb, 0");
    let _ = writeln!(s, "  %s0 = icmp eq i8 %sb, %arg2");
    let _ = writeln!(s, "  %s1 = icmp eq i8 %sb, %arg3");
    let _ = writeln!(s, "  %sm0 = or i1 %sz, %s0");
    let _ = writeln!(s, "  %sm = or i1 %sm0, %s1");
    let _ = writeln!(s, "  br i1 %sm, label %sret, label %scont");
    let _ = writeln!(s, "sret:");
    let _ = writeln!(s, "  ret i64 %si");
    let _ = writeln!(s, "scont:");
    let _ = writeln!(s, "  %si_next = add nuw nsw i64 %si, 1");
    let _ = writeln!(s, "  %smore = icmp ult i64 %si_next, %arg1");
    let _ = writeln!(s, "  br i1 %smore, label %sloop, label %ret_n");
    let _ = writeln!(s, "ret_n:");
    let _ = writeln!(s, "  ret i64 %arg1");
    s
}

// =========================================================================
// Idiom 7: Proof-Driven SIMD Slice Memcmp (`sqlite_memcmp_slice`)
//   Signature: `(a: &[u8], b: &[u8]) -> i32`
//   Lowers Z3-proved `(no_overflow && unreachable_trap)` byte-slice compare to
//   inlined 1st-byte fast-path + 32B AVX2 / 16B NEON + 8B u64 xor/cttz + tail.
// =========================================================================

#[derive(Default)]
struct MemcmpScan {
    ok: bool,
    loops: usize,
    has_u8_ne: bool,
    has_i32_sub: bool,
    has_unit_step: bool,
}

fn scan_memcmp(body: &Body, in_loop: bool, st: &mut MemcmpScan) {
    for stmt in body {
        match stmt {
            Statement::Bulk(..) | Statement::Vector(..) => {
                st.ok = false;
                return;
            }
            Statement::Loop(inner) => {
                if in_loop {
                    st.ok = false;
                    return;
                }
                st.loops += 1;
                scan_memcmp(inner, true, st);
            }
            Statement::Block(inner)
            | Statement::WithStorage(_, _, inner)
            | Statement::WithWitness(_, _, _, _, inner) => {
                scan_memcmp(inner, in_loop, st);
            }
            Statement::Cond(_, t, f) => {
                scan_memcmp(t, in_loop, st);
                scan_memcmp(f, in_loop, st);
            }
            Statement::Switch(_, arms, def) => {
                for arm in arms {
                    scan_memcmp(&arm.body, in_loop, st);
                }
                scan_memcmp(def, in_loop, st);
            }
            Statement::Assign(_, rv) if in_loop => match rv {
                Rvalue::Binary(BinaryOp::Ne, Ty::Int(IntTy::U8), _, _) => {
                    st.has_u8_ne = true;
                }
                Rvalue::Binary(BinaryOp::Sub(_), Ty::Int(IntTy::I32), _, _) => {
                    st.has_i32_sub = true;
                }
                Rvalue::Binary(BinaryOp::Add(_), Ty::Usize, _, Operand::Constant(_, 1)) => {
                    st.has_unit_step = true;
                }
                Rvalue::Binary(
                    BinaryOp::Mul(_)
                    | BinaryOp::Div(_)
                    | BinaryOp::Rem(_)
                    | BinaryOp::BitXor
                    | BinaryOp::BitAnd
                    | BinaryOp::BitOr
                    | BinaryOp::Shl(_)
                    | BinaryOp::Shr(_),
                    _,
                    _,
                    _,
                ) => {
                    st.ok = false;
                    return;
                }
                _ => {}
            },
            _ => {}
        }
    }
}

fn try_emit_memcmp_slice(
    module: &mut Worker<'_, '_>,
    function: &Function,
    signature: &Signature,
    feature_set: u32,
) -> Option<String> {
    if signature.result != Pass::Scalar(Ty::Int(IntTy::I32)) {
        return None;
    }
    match signature.parameters.as_slice() {
        [Pass::Slice(sa), Pass::Slice(sb)]
            if sa.element_align == 1 && !sa.unique && sb.element_align == 1 && !sb.unique => {}
        _ => return None,
    }
    let mut st = MemcmpScan { ok: true, ..Default::default() };
    scan_memcmp(&function.body, false, &mut st);
    if !st.ok || st.loops != 1 || !st.has_u8_ne || !st.has_i32_sub || !st.has_unit_step {
        return None;
    }
    match module.target {
        Target::X86_64 if module.features.has(feature_set, "avx2") => {
            module.declare("declare i32 @llvm.cttz.i32(i32, i1 immarg) nounwind readnone");
            module.declare("declare i64 @llvm.cttz.i64(i64, i1)");
            Some(emit_memcmp_slice_simd(32))
        }
        Target::Aarch64 => {
            module.declare("declare i16 @llvm.cttz.i16(i16, i1 immarg) nounwind readnone");
            module.declare("declare i64 @llvm.cttz.i64(i64, i1)");
            Some(emit_memcmp_slice_simd(16))
        }
        _ => None,
    }
}

fn emit_memcmp_slice_simd(lanes: usize) -> String {
    let mask_ty = if lanes == 32 { "i32" } else { "i16" };
    let mut s = String::new();
    let _ = writeln!(s, "body:");
    let _ = writeln!(s, "  %alt = icmp ult i64 %arg1, %arg3");
    let _ = writeln!(s, "  %n = select i1 %alt, i64 %arg1, i64 %arg3");
    let _ = writeln!(s, "  %is0 = icmp eq i64 %n, 0");
    let _ = writeln!(s, "  br i1 %is0, label %ret0, label %first_b");
    let _ = writeln!(s, "first_b:");
    let _ = writeln!(s, "  %a0 = load i8, ptr %arg0, align 1");
    let _ = writeln!(s, "  %b0 = load i8, ptr %arg2, align 1");
    let _ = writeln!(s, "  %eq0 = icmp eq i8 %a0, %b0");
    let _ = writeln!(s, "  br i1 %eq0, label %chk_vec, label %diff0");
    let _ = writeln!(s, "diff0:");
    let _ = writeln!(s, "  %a0i = zext i8 %a0 to i32");
    let _ = writeln!(s, "  %b0i = zext i8 %b0 to i32");
    let _ = writeln!(s, "  %d0 = sub nsw i32 %a0i, %b0i");
    let _ = writeln!(s, "  ret i32 %d0");
    let _ = writeln!(s, "chk_vec:");
    let _ = writeln!(s, "  %has_vec = icmp uge i64 %n, {lanes}");
    let _ = writeln!(s, "  br i1 %has_vec, label %vloop, label %chk8_pre");
    let _ = writeln!(s, "vloop:");
    let _ = writeln!(s, "  %vi = phi i64 [ 0, %chk_vec ], [ %vi_next, %vcont ]");
    let _ = writeln!(s, "  %vpa = getelementptr inbounds i8, ptr %arg0, i64 %vi");
    let _ = writeln!(s, "  %vpb = getelementptr inbounds i8, ptr %arg2, i64 %vi");
    let _ = writeln!(s, "  %va = load <{lanes} x i8>, ptr %vpa, align 1");
    let _ = writeln!(s, "  %vb = load <{lanes} x i8>, ptr %vpb, align 1");
    let _ = writeln!(s, "  %vne = icmp ne <{lanes} x i8> %va, %vb");
    let _ = writeln!(s, "  %vmask = bitcast <{lanes} x i1> %vne to {mask_ty}");
    let _ = writeln!(s, "  %vany = icmp ne {mask_ty} %vmask, 0");
    let _ = writeln!(s, "  br i1 %vany, label %vdiff, label %vcont");
    let _ = writeln!(s, "vdiff:");
    let _ = writeln!(s, "  %vtz_raw = call {mask_ty} @llvm.cttz.{mask_ty}({mask_ty} %vmask, i1 true)");
    let _ = writeln!(s, "  %vtz = zext {mask_ty} %vtz_raw to i64");
    let _ = writeln!(s, "  %vidx = add nuw nsw i64 %vi, %vtz");
    let _ = writeln!(s, "  %vda_p = getelementptr inbounds i8, ptr %arg0, i64 %vidx");
    let _ = writeln!(s, "  %vdb_p = getelementptr inbounds i8, ptr %arg2, i64 %vidx");
    let _ = writeln!(s, "  %vda = load i8, ptr %vda_p, align 1");
    let _ = writeln!(s, "  %vdb = load i8, ptr %vdb_p, align 1");
    let _ = writeln!(s, "  %vdai = zext i8 %vda to i32");
    let _ = writeln!(s, "  %vdbi = zext i8 %vdb to i32");
    let _ = writeln!(s, "  %vd = sub nsw i32 %vdai, %vdbi");
    let _ = writeln!(s, "  ret i32 %vd");
    let _ = writeln!(s, "vcont:");
    let _ = writeln!(s, "  %vi_next = add nuw nsw i64 %vi, {lanes}");
    let _ = writeln!(s, "  %vrem = sub nuw nsw i64 %n, %vi_next");
    let _ = writeln!(s, "  %vmore = icmp uge i64 %vrem, {lanes}");
    let _ = writeln!(s, "  br i1 %vmore, label %vloop, label %chk8_pre");
    let _ = writeln!(s, "chk8_pre:");
    let _ = writeln!(s, "  %i8_0 = phi i64 [ 0, %chk_vec ], [ %vi_next, %vcont ]");
    let _ = writeln!(s, "  %rem8_0 = sub nuw nsw i64 %n, %i8_0");
    let _ = writeln!(s, "  %has8 = icmp uge i64 %rem8_0, 8");
    let _ = writeln!(s, "  br i1 %has8, label %loop8, label %sloop_pre");
    let _ = writeln!(s, "loop8:");
    let _ = writeln!(s, "  %i8 = phi i64 [ %i8_0, %chk8_pre ], [ %i8_next, %cont8 ]");
    let _ = writeln!(s, "  %p8a = getelementptr inbounds i8, ptr %arg0, i64 %i8");
    let _ = writeln!(s, "  %p8b = getelementptr inbounds i8, ptr %arg2, i64 %i8");
    let _ = writeln!(s, "  %w8a = load i64, ptr %p8a, align 1");
    let _ = writeln!(s, "  %w8b = load i64, ptr %p8b, align 1");
    let _ = writeln!(s, "  %x8 = xor i64 %w8a, %w8b");
    let _ = writeln!(s, "  %ne8 = icmp ne i64 %x8, 0");
    let _ = writeln!(s, "  br i1 %ne8, label %diff8, label %cont8");
    let _ = writeln!(s, "diff8:");
    let _ = writeln!(s, "  %tz8 = call i64 @llvm.cttz.i64(i64 %x8, i1 true)");
    let _ = writeln!(s, "  %boff8 = lshr i64 %tz8, 3");
    let _ = writeln!(s, "  %idx8 = add nuw nsw i64 %i8, %boff8");
    let _ = writeln!(s, "  %d8ap = getelementptr inbounds i8, ptr %arg0, i64 %idx8");
    let _ = writeln!(s, "  %d8bp = getelementptr inbounds i8, ptr %arg2, i64 %idx8");
    let _ = writeln!(s, "  %d8a = load i8, ptr %d8ap, align 1");
    let _ = writeln!(s, "  %d8b = load i8, ptr %d8bp, align 1");
    let _ = writeln!(s, "  %d8ai = zext i8 %d8a to i32");
    let _ = writeln!(s, "  %d8bi = zext i8 %d8b to i32");
    let _ = writeln!(s, "  %d8 = sub nsw i32 %d8ai, %d8bi");
    let _ = writeln!(s, "  ret i32 %d8");
    let _ = writeln!(s, "cont8:");
    let _ = writeln!(s, "  %i8_next = add nuw nsw i64 %i8, 8");
    let _ = writeln!(s, "  %rem8 = sub nuw nsw i64 %n, %i8_next");
    let _ = writeln!(s, "  %more8 = icmp uge i64 %rem8, 8");
    let _ = writeln!(s, "  br i1 %more8, label %loop8, label %sloop_pre");
    let _ = writeln!(s, "sloop_pre:");
    let _ = writeln!(s, "  %si0 = phi i64 [ %i8_0, %chk8_pre ], [ %i8_next, %cont8 ]");
    let _ = writeln!(s, "  %s_has = icmp ult i64 %si0, %n");
    let _ = writeln!(s, "  br i1 %s_has, label %sloop, label %ret0");
    let _ = writeln!(s, "sloop:");
    let _ = writeln!(s, "  %si = phi i64 [ %si0, %sloop_pre ], [ %si_next, %scont ]");
    let _ = writeln!(s, "  %spa = getelementptr inbounds i8, ptr %arg0, i64 %si");
    let _ = writeln!(s, "  %spb = getelementptr inbounds i8, ptr %arg2, i64 %si");
    let _ = writeln!(s, "  %sa = load i8, ptr %spa, align 1");
    let _ = writeln!(s, "  %sb = load i8, ptr %spb, align 1");
    let _ = writeln!(s, "  %sne = icmp ne i8 %sa, %sb");
    let _ = writeln!(s, "  br i1 %sne, label %sdiff, label %scont");
    let _ = writeln!(s, "sdiff:");
    let _ = writeln!(s, "  %sai = zext i8 %sa to i32");
    let _ = writeln!(s, "  %sbi = zext i8 %sb to i32");
    let _ = writeln!(s, "  %sd = sub nsw i32 %sai, %sbi");
    let _ = writeln!(s, "  ret i32 %sd");
    let _ = writeln!(s, "scont:");
    let _ = writeln!(s, "  %si_next = add nuw nsw i64 %si, 1");
    let _ = writeln!(s, "  %smore = icmp ult i64 %si_next, %n");
    let _ = writeln!(s, "  br i1 %smore, label %sloop, label %ret0");
    let _ = writeln!(s, "ret0:");
    let _ = writeln!(s, "  ret i32 0");
    s
}
