use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Lanes {
    lane: Ty,
    count: u64,
}

impl Lanes {
    fn vector(self) -> String {
        vector_type(self.lane, self.count)
    }

    fn suffix(self) -> String {
        vector_suffix(self.lane, self.count)
    }
}

fn vector_type(lane: Ty, count: u64) -> String {
    format!("<{count} x {}>", value_type(lane))
}

fn vector_suffix(lane: Ty, count: u64) -> String {
    let element = if is_float(lane) { float_suffix(lane).to_string() } else { format!("i{}", bits_of(lane)) };
    format!("v{count}{element}")
}

fn constant_vector(lane: Ty, count: u64, mut each: impl FnMut(u64) -> String) -> String {
    let t = value_type(lane);
    let parts: Vec<String> = (0..count).map(|index| format!("{t} {}", each(index))).collect();
    format!("<{}>", parts.join(", "))
}

fn mask_vector(indices: impl Iterator<Item = u64>) -> String {
    let parts: Vec<String> = indices.map(|index| format!("i32 {index}")).collect();
    format!("<{} x i32> <{}>", parts.len(), parts.join(", "))
}

fn fits_in_lanes(lane: Ty) -> bool {
    (is_integer(lane) && bits_of(lane) <= 64) || is_float(lane)
}

impl FunctionEmitter<'_, '_, '_> {
    fn lanes_of(&mut self, ty: Concrete) -> Option<Lanes> {
        let Node::Simd(lane, count) = self.module.terms.node(ty).clone() else { return None };
        let lane = self.concrete_scalar(lane)?;
        (fits_in_lanes(lane) && count.is_power_of_two() && count <= 64).then_some(Lanes { lane, count })
    }

    fn bool_lanes_of(&mut self, ty: Concrete) -> Option<u64> {
        let Node::Simd(lane, count) = self.module.terms.node(ty).clone() else { return None };
        (self.concrete_scalar(lane) == Some(Ty::Bool) && count.is_power_of_two() && count <= 64).then_some(count)
    }

    fn load_lanes(&mut self, operand: &Operand, ty: Concrete, vector: &str) -> Result<Option<String>> {
        let Value::Memory(_, pointer) = self.operand(operand)? else { return Ok(None) };
        let align = self.module.layout(ty)?.align;
        let loaded = self.fresh();
        self.line(&format!("{loaded} = load {vector}, ptr {pointer}, align {align}"));
        Ok(Some(loaded))
    }

    fn splat(&mut self, lanes: Lanes, scalar: &str) -> String {
        let (one, all) = (self.fresh(), self.fresh());
        let vector = lanes.vector();
        self.line(&format!("{one} = insertelement {vector} poison, {} {scalar}, i64 0", value_type(lanes.lane)));
        self.line(&format!("{all} = shufflevector {vector} {one}, {vector} poison, <{} x i32> zeroinitializer", lanes.count));
        all
    }

    fn lanes_operand(&mut self, operand: &Operand, count: u64) -> Result<Option<(Ty, String)>> {
        let ty = self.operand_type(operand)?;
        if let Some(lanes) = self.lanes_of(ty) {
            if lanes.count != count {
                return Ok(None);
            }
            return Ok(self.load_lanes(operand, ty, &lanes.vector())?.map(|loaded| (lanes.lane, loaded)));
        }
        let Some(scalar) = self.concrete_scalar(ty) else { return Ok(None) };
        if !fits_in_lanes(scalar) {
            return Ok(None);
        }
        let (_, text) = self.scalar_operand(operand)?;
        Ok(Some((scalar, self.splat(Lanes { lane: scalar, count }, &text))))
    }

    fn lanes_operand_as(&mut self, operand: &Operand, lanes: Lanes) -> Result<Option<String>> {
        Ok(self.lanes_operand(operand, lanes.count)?.filter(|(have, _)| value_type(*have) == value_type(lanes.lane)).map(|(_, text)| text))
    }

    fn convert_lanes(&mut self, from: Ty, text: &str, width: u32, signed: bool, count: u64) -> String {
        let have = if from == Ty::Bool { 1 } else { bits_of(from) };
        if have == width {
            return text.to_string();
        }
        let op = if have > width {
            "trunc"
        } else if signed && from != Ty::Bool {
            "sext"
        } else {
            "zext"
        };
        let converted = self.fresh();
        self.line(&format!("{converted} = {op} <{count} x i{have}> {text} to <{count} x i{width}>"));
        converted
    }

    fn fit_lanes(&mut self, value: (Ty, String), want: Ty, count: u64) -> Option<String> {
        let (have, text) = value;
        if value_type(have) == value_type(want) {
            return Some(text);
        }
        let integer_like = |ty: Ty| is_integer(ty) || ty == Ty::Bool;
        if integer_like(have) && is_integer(want) {
            return Some(self.convert_lanes(have, &text, bits_of(want), is_signed(have), count));
        }
        None
    }

    fn lanes_call(&mut self, result: &str, name: &str, arguments: &[(&str, &str)]) -> String {
        let types: Vec<&str> = arguments.iter().map(|(ty, _)| *ty).collect();
        let values: Vec<String> = arguments.iter().map(|(ty, value)| format!("{ty} {value}")).collect();
        self.module.declare(&format!("declare {result} @{name}({})", types.join(", ")));
        let called = self.fresh();
        self.line(&format!("{called} = call {result} @{name}({})", values.join(", ")));
        called
    }

    pub(super) fn vector_in_registers(&mut self, target: Local, op: &VectorOp) -> Result<bool> {
        match op {
            VectorOp::Fold(fold, start, source) => return self.fold_lanes(target, *fold, start, source),
            VectorOp::ToBitmask(source) => return self.bitmask_lanes(target, source),
            VectorOp::MaskedStore(mask, pointer, source) | VectorOp::Scatter(mask, pointer, source) => {
                return self.store_masked_lanes(matches!(op, VectorOp::Scatter(..)), mask, pointer, source);
            }
            _ => {}
        }
        let target_ty = self.locals[target as usize].ty;
        let Some(lanes) = self.lanes_of(target_ty) else { return Ok(false) };
        let count = lanes.count;
        let vector = lanes.vector();
        let value = match op {
            VectorOp::EachLane(rvalue) => {
                let Some(value) = self.lanes_rvalue(rvalue, count)? else { return Ok(false) };
                let Some(value) = self.fit_lanes(value, lanes.lane, count) else { return Ok(false) };
                value
            }
            VectorOp::AllOnesIf(test) => {
                let Some((Ty::Bool, holds)) = self.lanes_rvalue(test, count)? else { return Ok(false) };
                if !is_integer(lanes.lane) {
                    return Ok(false);
                }
                let ones = self.fresh();
                self.line(&format!("{ones} = sext <{count} x i1> {holds} to {vector}"));
                ones
            }
            VectorOp::LaneIndices => {
                if !is_integer(lanes.lane) {
                    return Ok(false);
                }
                constant_vector(lanes.lane, count, |index| index.to_string())
            }
            VectorOp::Select(mask, on_true, on_false) => {
                let Some(active) = self.mask_lanes(mask, count)? else { return Ok(false) };
                let Some(yes) = self.lanes_operand_as(on_true, lanes)? else { return Ok(false) };
                let Some(no) = self.lanes_operand_as(on_false, lanes)? else { return Ok(false) };
                let chosen = self.fresh();
                self.line(&format!("{chosen} = select <{count} x i1> {active}, {vector} {yes}, {vector} {no}"));
                chosen
            }
            VectorOp::SetLane(source, position, new) => {
                let Some(old) = self.lanes_operand_as(source, lanes)? else { return Ok(false) };
                let lane_ty = self.module.terms.scalar(lanes.lane);
                let new = self.operand(new)?;
                let Value::Scalar(_, new) = self.coerce(new, lane_ty)? else { return Ok(false) };
                let position = self.integer_operand(position, 64)?;
                let (inside, safe, inserted, chosen) = (self.fresh(), self.fresh(), self.fresh(), self.fresh());
                self.line(&format!("{inside} = icmp ult i64 {position}, {count}"));
                self.line(&format!("{safe} = select i1 {inside}, i64 {position}, i64 0"));
                self.line(&format!("{inserted} = insertelement {vector} {old}, {} {new}, i64 {safe}", value_type(lanes.lane)));
                self.line(&format!("{chosen} = select i1 {inside}, {vector} {inserted}, {vector} {old}"));
                chosen
            }
            VectorOp::Shuffle(first, second, indices) => {
                let first_ty = self.operand_type(first)?;
                let second_ty = self.operand_type(second)?;
                let Some(source) = self.lanes_of(first_ty) else { return Ok(false) };
                if first_ty != second_ty || value_type(source.lane) != value_type(lanes.lane) || indices.len() as u64 != count {
                    return Ok(false);
                }
                if indices.iter().any(|&index| index as u64 >= 2 * source.count) {
                    return Ok(false);
                }
                let source_vector = source.vector();
                let Some(a) = self.load_lanes(first, first_ty, &source_vector)? else { return Ok(false) };
                let Some(b) = self.load_lanes(second, second_ty, &source_vector)? else { return Ok(false) };
                let shuffled = self.fresh();
                let mask = mask_vector(indices.iter().map(|&index| index as u64));
                self.line(&format!("{shuffled} = shufflevector {source_vector} {a}, {source_vector} {b}, {mask}"));
                shuffled
            }
            VectorOp::Swizzle(block, table, indices) => {
                let Some(swizzled) = self.swizzle_lanes(lanes, *block, table, indices)? else { return Ok(false) };
                swizzled
            }
            VectorOp::MaskedLoad(mask, pointer, fallback) | VectorOp::Gather(mask, pointer, fallback) => {
                let gathered = matches!(op, VectorOp::Gather(..));
                let Some(active) = self.mask_lanes(mask, count)? else { return Ok(false) };
                let Some(fallback) = self.lanes_operand_as(fallback, lanes)? else { return Ok(false) };
                let lane_ty = self.module.terms.scalar(lanes.lane);
                let align = self.module.layout(lane_ty)?.align;
                let suffix = lanes.suffix();
                if gathered {
                    let Some(pointers) = self.pointer_lanes(pointer, count)? else { return Ok(false) };
                    let addresses = format!("<{count} x ptr>");
                    self.lanes_call(
                        &vector,
                        &format!("llvm.masked.gather.{suffix}.v{count}p0"),
                        &[(&addresses, &pointers), ("i32", &align.to_string()), (&format!("<{count} x i1>"), &active), (&vector, &fallback)],
                    )
                } else {
                    let base = self.pointer_operand(pointer)?;
                    self.lanes_call(
                        &vector,
                        &format!("llvm.masked.load.{suffix}.p0"),
                        &[("ptr", &base), ("i32", &align.to_string()), (&format!("<{count} x i1>"), &active), (&vector, &fallback)],
                    )
                }
            }
            _ => return Ok(false),
        };
        let slot = self.locals[target as usize].slot.clone();
        let align = self.locals[target as usize].layout.align;
        if let Some(slot) = slot {
            self.line(&format!("store {vector} {value}, ptr {slot}, align {align}"));
        }
        Ok(true)
    }

    fn pointer_lanes(&mut self, operand: &Operand, count: u64) -> Result<Option<String>> {
        let ty = self.operand_type(operand)?;
        let Node::Simd(lane, have) = self.module.terms.node(ty).clone() else { return Ok(None) };
        if have != count || !self.concrete_scalar(lane).is_some_and(is_pointer) {
            return Ok(None);
        }
        self.load_lanes(operand, ty, &format!("<{count} x ptr>"))
    }

    fn mask_lanes(&mut self, mask: &Mask, count: u64) -> Result<Option<String>> {
        let bits = format!("<{count} x i1>");
        match mask {
            Mask::TrueLanes(source) => {
                let ty = self.operand_type(source)?;
                if self.bool_lanes_of(ty) != Some(count) {
                    return Ok(None);
                }
                let Some(bytes) = self.load_lanes(source, ty, &format!("<{count} x i8>"))? else { return Ok(None) };
                let active = self.fresh();
                self.line(&format!("{active} = trunc <{count} x i8> {bytes} to {bits}"));
                Ok(Some(active))
            }
            Mask::TopBits(source) => {
                let Some((lane, values)) = self.lanes_operand(source, count)? else { return Ok(None) };
                if !is_integer(lane) {
                    return Ok(None);
                }
                let negative = self.fresh();
                self.line(&format!("{negative} = icmp slt {} {values}, zeroinitializer", vector_type(lane, count)));
                Ok(Some(negative))
            }
            Mask::SetBits(source) => {
                let (ty, bits_text) = self.scalar_operand(source)?;
                if !is_integer(ty) {
                    return Ok(None);
                }
                let word = self.convert_integer(ty, &bits_text, count as u32, false);
                let active = self.fresh();
                self.line(&format!("{active} = bitcast i{count} {word} to {bits}"));
                Ok(Some(active))
            }
            Mask::FirstLanes(source) => {
                let limit = self.integer_operand(source, 64)?;
                let lanes = Lanes { lane: Ty::Int(IntTy::U64), count };
                let limits = self.splat(lanes, &limit);
                let indices = constant_vector(lanes.lane, count, |index| index.to_string());
                let active = self.fresh();
                self.line(&format!("{active} = icmp ult {} {indices}, {limits}", lanes.vector()));
                Ok(Some(active))
            }
        }
    }

    fn swizzle_lanes(&mut self, lanes: Lanes, block: Option<u32>, table: &Operand, indices: &Operand) -> Result<Option<String>> {
        let table_ty = self.operand_type(table)?;
        let Some(source) = self.lanes_of(table_ty) else { return Ok(None) };
        let count = lanes.count;
        let bytes = |lane: Ty| is_integer(lane) && bits_of(lane) == 8;
        if !bytes(lanes.lane) || !bytes(source.lane) {
            return Ok(None);
        }
        let halves = match (block, source.count, count) {
            (None, 16, 16) | (Some(16), 16, 16) => false,
            (Some(16), 32, 32) => true,
            _ => return Ok(None),
        };
        let Some((index_lane, index)) = self.lanes_operand(indices, count)? else { return Ok(None) };
        if !bytes(index_lane) {
            return Ok(None);
        }
        let vector = lanes.vector();
        let Some(table) = self.load_lanes(table, table_ty, &vector)? else { return Ok(None) };
        match self.module.target {
            Target::X86_64 => {
                let set = self.feature_set;
                let wide = halves && self.module.features.has(set, "avx2");
                if !self.module.features.has(set, "ssse3") {
                    return Ok(None);
                }
                let (inside, cleared) = (self.fresh(), self.fresh());
                let limit = constant_vector(Ty::Int(IntTy::U8), count, |_| "16".into());
                let high = constant_vector(Ty::Int(IntTy::U8), count, |_| "-128".into());
                self.line(&format!("{inside} = icmp ult {vector} {index}, {limit}"));
                self.line(&format!("{cleared} = select <{count} x i1> {inside}, {vector} {index}, {vector} {high}"));
                if wide || !halves {
                    let name = if wide { "llvm.x86.avx2.pshuf.b" } else { "llvm.x86.ssse3.pshuf.b.128" };
                    return Ok(Some(self.lanes_call(&vector, name, &[(&vector, &table), (&vector, &cleared)])));
                }
                Ok(Some(self.by_halves(&table, &cleared, "llvm.x86.ssse3.pshuf.b.128")))
            }
            Target::Aarch64 => {
                if !halves {
                    return Ok(Some(self.lanes_call(&vector, "llvm.aarch64.neon.tbl1.v16i8", &[(&vector, &table), (&vector, &index)])));
                }
                Ok(Some(self.by_halves(&table, &index, "llvm.aarch64.neon.tbl1.v16i8")))
            }
            Target::Riscv64 => Ok(None),
        }
    }

    fn by_halves(&mut self, table: &str, index: &str, name: &str) -> String {
        let half = "<16 x i8>";
        let mut results = Vec::new();
        for start in [0u64, 16] {
            let picks = mask_vector(start..start + 16);
            let (table_half, index_half) = (self.fresh(), self.fresh());
            self.line(&format!("{table_half} = shufflevector <32 x i8> {table}, <32 x i8> poison, {picks}"));
            self.line(&format!("{index_half} = shufflevector <32 x i8> {index}, <32 x i8> poison, {picks}"));
            results.push(self.lanes_call(half, name, &[(half, &table_half), (half, &index_half)]));
        }
        let joined = self.fresh();
        self.line(&format!("{joined} = shufflevector {half} {}, {half} {}, {}", results[0], results[1], mask_vector(0..32)));
        joined
    }

    fn fold_lanes(&mut self, target: Local, op: BinaryOp, start: &Operand, source: &Operand) -> Result<bool> {
        let source_ty = self.operand_type(source)?;
        let Some(lanes) = self.lanes_of(source_ty) else { return Ok(false) };
        let (start_ty, start) = self.scalar_operand(start)?;
        if value_type(start_ty) != value_type(lanes.lane) {
            return Ok(false);
        }
        let suffix = lanes.suffix();
        let vector = lanes.vector();
        let t = value_type(start_ty);
        if is_float(start_ty) {
            let name = match op {
                BinaryOp::Add(_) => "fadd",
                BinaryOp::Mul(_) => "fmul",
                _ => return Ok(false),
            };
            let Some(values) = self.load_lanes(source, source_ty, &vector)? else { return Ok(false) };
            let total = self.lanes_call(t, &format!("llvm.vector.reduce.{name}.{suffix}"), &[(t, &start), (&vector, &values)]);
            self.write_local(target, Value::Scalar(start_ty, total))?;
            return Ok(true);
        }
        if !is_integer(start_ty) {
            return Ok(false);
        }
        let signed = is_signed(start_ty);
        let name = match op {
            BinaryOp::Add(mode) if mode != Mode::Saturating => "add",
            BinaryOp::Mul(mode) if mode != Mode::Saturating => "mul",
            BinaryOp::BitAnd => "and",
            BinaryOp::BitOr => "or",
            BinaryOp::BitXor => "xor",
            BinaryOp::Min(_) => if signed { "smin" } else { "umin" },
            BinaryOp::Max(_) => if signed { "smax" } else { "umax" },
            _ => return Ok(false),
        };
        let Some(values) = self.load_lanes(source, source_ty, &vector)? else { return Ok(false) };
        let reduced = self.lanes_call(t, &format!("llvm.vector.reduce.{name}.{suffix}"), &[(&vector, &values)]);
        let accumulator = self.module.terms.scalar(start_ty);
        let total = self.binary_values(op, start_ty, start, start_ty, reduced, accumulator)?;
        self.write_local(target, total)?;
        Ok(true)
    }

    fn bitmask_lanes(&mut self, target: Local, source: &Operand) -> Result<bool> {
        let source_ty = self.operand_type(source)?;
        let (count, active) = if let Some(count) = self.bool_lanes_of(source_ty) {
            let Some(active) = self.mask_lanes(&Mask::TrueLanes(*source), count)? else { return Ok(false) };
            (count, active)
        } else {
            let Some(lanes) = self.lanes_of(source_ty) else { return Ok(false) };
            if !is_integer(lanes.lane) {
                return Ok(false);
            }
            let Some(active) = self.mask_lanes(&Mask::TopBits(*source), lanes.count)? else { return Ok(false) };
            (lanes.count, active)
        };
        let word = self.fresh();
        self.line(&format!("{word} = bitcast <{count} x i1> {active} to i{count}"));
        let bits = if count == 64 {
            word
        } else {
            let widened = self.fresh();
            self.line(&format!("{widened} = zext i{count} {word} to i64"));
            widened
        };
        self.write_local(target, Value::Scalar(Ty::Int(IntTy::U64), bits))?;
        Ok(true)
    }

    fn store_masked_lanes(&mut self, scattered: bool, mask: &Mask, pointer: &Operand, source: &Operand) -> Result<bool> {
        let source_ty = self.operand_type(source)?;
        let Some(lanes) = self.lanes_of(source_ty) else { return Ok(false) };
        let count = lanes.count;
        let vector = lanes.vector();
        let Some(active) = self.mask_lanes(mask, count)? else { return Ok(false) };
        let lane_ty = self.module.terms.scalar(lanes.lane);
        let align = self.module.layout(lane_ty)?.align.to_string();
        let suffix = lanes.suffix();
        let bits = format!("<{count} x i1>");
        let (name, place_type, place) = if scattered {
            let Some(pointers) = self.pointer_lanes(pointer, count)? else { return Ok(false) };
            (format!("llvm.masked.scatter.{suffix}.v{count}p0"), format!("<{count} x ptr>"), pointers)
        } else {
            (format!("llvm.masked.store.{suffix}.p0"), "ptr".to_string(), self.pointer_operand(pointer)?)
        };
        let Some(values) = self.load_lanes(source, source_ty, &vector)? else { return Ok(false) };
        self.module.declare(&format!("declare void @{name}({vector}, {place_type}, i32, {bits})"));
        self.line(&format!("call void @{name}({vector} {values}, {place_type} {place}, i32 {align}, {bits} {active})"));
        Ok(true)
    }

    fn lanes_rvalue(&mut self, rvalue: &Rvalue, count: u64) -> Result<Option<(Ty, String)>> {
        match rvalue {
            Rvalue::Operand(operand) => self.lanes_operand(operand, count),
            Rvalue::Binary(op, ty, left, right) => {
                let ty = self.scalar_of(*ty)?;
                if !fits_in_lanes(ty) {
                    return Ok(None);
                }
                let Some(a) = self.lanes_operand_as(left, Lanes { lane: ty, count })? else { return Ok(None) };
                let Some((right_ty, b)) = self.lanes_operand(right, count)? else { return Ok(None) };
                self.lanes_binary(*op, ty, a, right_ty, b, count)
            }
            Rvalue::Unary(op, ty, operand) => {
                let ty = self.scalar_of(*ty)?;
                if !fits_in_lanes(ty) {
                    return Ok(None);
                }
                let Some(a) = self.lanes_operand_as(operand, Lanes { lane: ty, count })? else { return Ok(None) };
                self.lanes_unary(*op, ty, a, count)
            }
            Rvalue::MulAdd(_, ty, a, b, c) => {
                let ty = self.scalar_of(*ty)?;
                if !fits_in_lanes(ty) {
                    return Ok(None);
                }
                let lanes = Lanes { lane: ty, count };
                let (Some(a), Some(b), Some(c)) =
                    (self.lanes_operand_as(a, lanes)?, self.lanes_operand_as(b, lanes)?, self.lanes_operand_as(c, lanes)?)
                else {
                    return Ok(None);
                };
                let vector = lanes.vector();
                if is_float(ty) {
                    let name = format!("llvm.fma.{}", lanes.suffix());
                    return Ok(Some((ty, self.lanes_call(&vector, &name, &[(&vector, &a), (&vector, &b), (&vector, &c)]))));
                }
                let (product, sum) = (self.fresh(), self.fresh());
                self.line(&format!("{product} = mul {vector} {a}, {b}"));
                self.line(&format!("{sum} = add {vector} {product}, {c}"));
                Ok(Some((ty, sum)))
            }
            Rvalue::Cast(from, to, operand) | Rvalue::RoundingCast(_, from, to, operand) => self.lanes_cast(*from, *to, operand, CastKind::Exact, count),
            Rvalue::TruncatingCast(from, to, operand) => self.lanes_cast(*from, *to, operand, CastKind::Truncating, count),
            Rvalue::SaturatingCast(from, to, operand) => self.lanes_cast(*from, *to, operand, CastKind::Saturating, count),
            Rvalue::BitCast(from, to, operand) => {
                let to = self.scalar_of(*to)?;
                let _ = self.scalar_of(*from)?;
                let Some((have, text)) = self.lanes_operand(operand, count)? else { return Ok(None) };
                if !fits_in_lanes(to) || bits_of(have) != bits_of(to) {
                    return Ok(None);
                }
                let cast = self.fresh();
                self.line(&format!("{cast} = bitcast {} {text} to {}", vector_type(have, count), vector_type(to, count)));
                Ok(Some((to, cast)))
            }
            _ => Ok(None),
        }
    }

    fn lanes_binary(&mut self, op: BinaryOp, ty: Ty, a: String, right_ty: Ty, b: String, count: u64) -> Result<Option<(Ty, String)>> {
        let lanes = Lanes { lane: ty, count };
        let v = lanes.vector();
        let suffix = lanes.suffix();
        let bools = format!("<{count} x i1>");
        if is_float(ty) {
            if value_type(right_ty) != value_type(ty) {
                return Ok(None);
            }
            let instruction = match op {
                BinaryOp::Add(_) => Some("fadd"),
                BinaryOp::Sub(_) => Some("fsub"),
                BinaryOp::Mul(_) => Some("fmul"),
                BinaryOp::Div(_) => Some("fdiv"),
                BinaryOp::Rem(_) => Some("frem"),
                _ => None,
            };
            if let Some(instruction) = instruction {
                let result = self.fresh();
                self.line(&format!("{result} = {instruction} {v} {a}, {b}"));
                return Ok(Some((ty, result)));
            }
            let predicate = match op {
                BinaryOp::Eq => Some("oeq"),
                BinaryOp::Ne => Some("une"),
                BinaryOp::Lt => Some("olt"),
                BinaryOp::Le => Some("ole"),
                BinaryOp::Gt => Some("ogt"),
                BinaryOp::Ge => Some("oge"),
                _ => None,
            };
            if let Some(predicate) = predicate {
                let result = self.fresh();
                self.line(&format!("{result} = fcmp {predicate} {v} {a}, {b}"));
                return Ok(Some((Ty::Bool, result)));
            }
            return Ok(match op {
                BinaryOp::Min(_) | BinaryOp::Max(_) => {
                    let (lesser, greater) = if matches!(op, BinaryOp::Min(_)) { (&b, &a) } else { (&a, &b) };
                    let (a_is_nan, b_beats_a, keep_b, result) = (self.fresh(), self.fresh(), self.fresh(), self.fresh());
                    self.line(&format!("{a_is_nan} = fcmp uno {v} {a}, {a}"));
                    self.line(&format!("{b_beats_a} = fcmp olt {v} {lesser}, {greater}"));
                    self.line(&format!("{keep_b} = or {bools} {a_is_nan}, {b_beats_a}"));
                    self.line(&format!("{result} = select {bools} {keep_b}, {v} {b}, {v} {a}"));
                    Some((ty, result))
                }
                BinaryOp::Minimum(_) | BinaryOp::Maximum(_) | BinaryOp::CopySign => {
                    let name = match op {
                        BinaryOp::Minimum(_) => "minimum",
                        BinaryOp::Maximum(_) => "maximum",
                        _ => "copysign",
                    };
                    Some((ty, self.lanes_call(&v, &format!("llvm.{name}.{suffix}"), &[(&v, &a), (&v, &b)])))
                }
                _ => None,
            });
        }
        if !is_integer(ty) || !is_integer(right_ty) {
            return Ok(None);
        }
        let signed = is_signed(ty);
        let predicate = match op {
            BinaryOp::Eq => Some("eq"),
            BinaryOp::Ne => Some("ne"),
            BinaryOp::Lt => Some(if signed { "slt" } else { "ult" }),
            BinaryOp::Le => Some(if signed { "sle" } else { "ule" }),
            BinaryOp::Gt => Some(if signed { "sgt" } else { "ugt" }),
            BinaryOp::Ge => Some(if signed { "sge" } else { "uge" }),
            _ => None,
        };
        let shifts = matches!(op, BinaryOp::Shl(_) | BinaryOp::Shr(_) | BinaryOp::RotateLeft | BinaryOp::RotateRight);
        let b = if bits_of(right_ty) != bits_of(ty) {
            if !shifts {
                return Ok(None);
            }
            self.convert_lanes(right_ty, &b, bits_of(ty), false, count)
        } else {
            b
        };
        if let Some(predicate) = predicate {
            let result = self.fresh();
            self.line(&format!("{result} = icmp {predicate} {v} {a}, {b}"));
            return Ok(Some((Ty::Bool, result)));
        }
        let width = bits_of(ty);
        let all_ones = constant_vector(ty, count, |_| "-1".into());
        let plain = |instruction: &str| Some(instruction.to_string());
        let instruction = match op {
            BinaryOp::Add(Mode::Saturating) | BinaryOp::Sub(Mode::Saturating) => {
                let name = format!("{}{}.sat", if signed { "s" } else { "u" }, if matches!(op, BinaryOp::Add(_)) { "add" } else { "sub" });
                return Ok(Some((ty, self.lanes_call(&v, &format!("llvm.{name}.{suffix}"), &[(&v, &a), (&v, &b)]))));
            }
            BinaryOp::Add(_) => plain("add"),
            BinaryOp::Sub(_) => plain("sub"),
            BinaryOp::Mul(Mode::Saturating) => None,
            BinaryOp::Mul(_) => plain("mul"),
            BinaryOp::BitAnd => plain("and"),
            BinaryOp::BitOr => plain("or"),
            BinaryOp::BitXor => plain("xor"),
            BinaryOp::BitNand => {
                let (both, result) = (self.fresh(), self.fresh());
                self.line(&format!("{both} = and {v} {a}, {b}"));
                self.line(&format!("{result} = xor {v} {both}, {all_ones}"));
                return Ok(Some((ty, result)));
            }
            BinaryOp::Min(_) | BinaryOp::Max(_) => {
                let name = match (matches!(op, BinaryOp::Min(_)), signed) {
                    (true, true) => "smin",
                    (true, false) => "umin",
                    (false, true) => "smax",
                    (false, false) => "umax",
                };
                return Ok(Some((ty, self.lanes_call(&v, &format!("llvm.{name}.{suffix}"), &[(&v, &a), (&v, &b)]))));
            }
            BinaryOp::Shl(mode) | BinaryOp::Shr(mode) => {
                let amount = if mode == Mode::Wrapping {
                    let masked = self.fresh();
                    let limit = constant_vector(ty, count, |_| (width - 1).to_string());
                    self.line(&format!("{masked} = and {v} {b}, {limit}"));
                    masked
                } else {
                    b.clone()
                };
                let instruction = match (matches!(op, BinaryOp::Shl(_)), signed) {
                    (true, _) => "shl",
                    (false, true) => "ashr",
                    (false, false) => "lshr",
                };
                let result = self.fresh();
                self.line(&format!("{result} = {instruction} {v} {a}, {amount}"));
                return Ok(Some((ty, result)));
            }
            BinaryOp::RotateLeft | BinaryOp::RotateRight => {
                let name = if op == BinaryOp::RotateLeft { "fshl" } else { "fshr" };
                return Ok(Some((ty, self.lanes_call(&v, &format!("llvm.{name}.{suffix}"), &[(&v, &a), (&v, &a), (&v, &b)]))));
            }
            _ => None,
        };
        let Some(instruction) = instruction else { return Ok(None) };
        let result = self.fresh();
        self.line(&format!("{result} = {instruction} {v} {a}, {b}"));
        Ok(Some((ty, result)))
    }

    fn lanes_unary(&mut self, op: UnaryOp, ty: Ty, a: String, count: u64) -> Result<Option<(Ty, String)>> {
        let lanes = Lanes { lane: ty, count };
        let v = lanes.vector();
        let suffix = lanes.suffix();
        let one = |emitter: &mut Self, name: &str, a: &str| emitter.lanes_call(&v, &format!("llvm.{name}.{suffix}"), &[(&v, a)]);
        let result = match op {
            UnaryOp::Neg if is_float(ty) => {
                let result = self.fresh();
                self.line(&format!("{result} = fneg {v} {a}"));
                result
            }
            UnaryOp::Neg => {
                let result = self.fresh();
                self.line(&format!("{result} = sub {v} zeroinitializer, {a}"));
                result
            }
            UnaryOp::Not if is_integer(ty) => {
                let result = self.fresh();
                self.line(&format!("{result} = xor {v} {a}, {}", constant_vector(ty, count, |_| "-1".into())));
                result
            }
            UnaryOp::Abs(_) if is_float(ty) => one(self, "fabs", &a),
            UnaryOp::Abs(_) if !is_signed(ty) => a,
            UnaryOp::Abs(mode) => {
                let name = format!("llvm.abs.{suffix}");
                let absolute = self.lanes_call(&v, &name, &[(&v, &a), ("i1", "false")]);
                if mode != Mode::Saturating {
                    absolute
                } else {
                    let (negative, result) = (self.fresh(), self.fresh());
                    let largest = constant_vector(ty, count, |_| ((1u128 << (bits_of(ty) - 1)) - 1).to_string());
                    self.line(&format!("{negative} = icmp slt {v} {absolute}, zeroinitializer"));
                    self.line(&format!("{result} = select <{count} x i1> {negative}, {v} {largest}, {v} {absolute}"));
                    result
                }
            }
            UnaryOp::LeadingZeros | UnaryOp::TrailingZeros if is_integer(ty) => {
                let name = if op == UnaryOp::LeadingZeros { "ctlz" } else { "cttz" };
                self.lanes_call(&v, &format!("llvm.{name}.{suffix}"), &[(&v, &a), ("i1", "false")])
            }
            UnaryOp::CountOnes if is_integer(ty) => one(self, "ctpop", &a),
            UnaryOp::SwapBytes if is_integer(ty) && bits_of(ty) == 8 => a,
            UnaryOp::SwapBytes if is_integer(ty) => one(self, "bswap", &a),
            UnaryOp::ReverseBits if is_integer(ty) => one(self, "bitreverse", &a),
            UnaryOp::IsNan if is_float(ty) => {
                let result = self.fresh();
                self.line(&format!("{result} = fcmp uno {v} {a}, {a}"));
                return Ok(Some((Ty::Bool, result)));
            }
            UnaryOp::Canonical => a,
            UnaryOp::Sqrt(_) if is_float(ty) => one(self, "sqrt", &a),
            UnaryOp::ToWhole(_, rounding) if is_float(ty) => {
                let name = match rounding {
                    Rounding::TowardZero => "trunc",
                    Rounding::TowardNegative => "floor",
                    Rounding::TowardPositive => "ceil",
                    Rounding::TiesAway => "round",
                    Rounding::TiesEven => "roundeven",
                };
                one(self, name, &a)
            }
            _ => return Ok(None),
        };
        Ok(Some((ty, result)))
    }

    fn lanes_cast(&mut self, from: Ty, to: Ty, operand: &Operand, kind: CastKind, count: u64) -> Result<Option<(Ty, String)>> {
        let _ = self.scalar_of(from)?;
        let to = self.scalar_of(to)?;
        let Some((from, text)) = self.lanes_operand(operand, count)? else { return Ok(None) };
        if !fits_in_lanes(to) {
            return Ok(None);
        }
        if value_type(from) == value_type(to) {
            return Ok(Some((to, text)));
        }
        let (f, t) = (vector_type(from, count), vector_type(to, count));
        let result = self.fresh();
        if is_integer(from) && is_integer(to) {
            if kind == CastKind::Saturating && (bits_of(to) < bits_of(from) || is_signed(from) != is_signed(to)) {
                return Ok(None);
            }
            return Ok(Some((to, self.convert_lanes(from, &text, bits_of(to), is_signed(from), count))));
        }
        if is_integer(from) && is_float(to) {
            let instruction = if is_signed(from) { "sitofp" } else { "uitofp" };
            self.line(&format!("{result} = {instruction} {f} {text} to {t}"));
        } else if is_float(from) && is_integer(to) {
            if kind == CastKind::Saturating {
                let name = format!("llvm.{}.sat.{}.{}", if is_signed(to) { "fptosi" } else { "fptoui" }, vector_suffix(to, count), vector_suffix(from, count));
                return Ok(Some((to, self.lanes_call(&t, &name, &[(&f, &text)]))));
            }
            let instruction = if is_signed(to) { "fptosi" } else { "fptoui" };
            self.line(&format!("{result} = {instruction} {f} {text} to {t}"));
        } else if is_float(from) && is_float(to) {
            let instruction = if bits_of(from) < bits_of(to) { "fpext" } else { "fptrunc" };
            self.line(&format!("{result} = {instruction} {f} {text} to {t}"));
        } else {
            return Ok(None);
        }
        Ok(Some((to, result)))
    }
}
