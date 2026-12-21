use crate::mir::*;

fn payload_start(file: &[u8]) -> Result<usize, String> {
    let header_end = file.iter().position(|&b| b == b'\n').ok_or("no header line")? + 1;
    let versions = u64::from_le_bytes(file[header_end..header_end + 8].try_into().unwrap()) as usize;
    Ok(header_end + 8 + versions + 12)
}

pub fn checksum_matches(file: &[u8]) -> Result<bool, String> {
    let start = payload_start(file)?;
    let (payload, stored) = file[start..].split_at(file.len() - start - 8);
    Ok(checksum(payload).to_le_bytes() == stored)
}

pub fn unit_file(template: &[u8], functions: &[(ItemId, String, Function)]) -> Result<Vec<u8>, String> {
    let payload_start = payload_start(template)?;
    let mut file = template[..payload_start].to_vec();
    let mut payload = Vec::new();
    compact(&mut payload, functions.len());
    for (id, name, function) in functions {
        payload.extend_from_slice(&id.to_le_bytes());
        compact(&mut payload, name.len());
        payload.extend_from_slice(name.as_bytes());
        let packed = packed_function(function);
        payload.extend_from_slice(&(packed.len() as u32).to_le_bytes());
        payload.extend_from_slice(&packed);
    }
    compact(&mut payload, 0);
    compact(&mut payload, 0);
    let sum = checksum(&payload);
    file.extend_from_slice(&payload);
    file.extend_from_slice(&sum.to_le_bytes());
    Ok(file)
}

fn compact(out: &mut Vec<u8>, value: usize) {
    if value < 255 {
        out.push(value as u8);
    } else {
        out.push(255);
        out.extend_from_slice(&(value as u32).to_le_bytes());
    }
}

const FOR_WORD: u64 = 0xd6b1_4c93_7e25_a8f7;
const FOR_STATE: u64 = 0x8f3a_d52c_69e4_1b7d;

fn mix(state: u64, word: u64) -> u64 {
    (state ^ word.wrapping_mul(FOR_WORD)).rotate_left(29).wrapping_mul(FOR_STATE)
}

pub fn checksum(bytes: &[u8]) -> u64 {
    let mut lanes = [FOR_STATE; 4];
    let (blocks, remainder) = bytes.as_chunks::<32>();
    for block in blocks {
        for (k, lane) in lanes.iter_mut().enumerate() {
            *lane = mix(*lane, u64::from_le_bytes(block[k * 8..k * 8 + 8].try_into().unwrap()));
        }
    }
    let mut last = [0u8; 32];
    last[..remainder.len()].copy_from_slice(remainder);
    for (k, lane) in lanes.iter_mut().enumerate() {
        *lane = mix(*lane, u64::from_le_bytes(last[k * 8..k * 8 + 8].try_into().unwrap()));
    }
    lanes.iter().fold(bytes.len() as u64, |state, &lane| mix(state, lane))
}

#[derive(Default)]
struct Packer {
    bytes: Vec<u8>,
}

impl Packer {
    fn byte(&mut self, value: u8) {
        self.bytes.push(value);
    }

    fn u32(&mut self, value: u32) {
        if value < 255 {
            self.byte(value as u8);
        } else {
            self.byte(255);
            self.bytes.extend_from_slice(&value.to_le_bytes());
        }
    }

    fn u64(&mut self, value: u64) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    fn u128(&mut self, value: u128) {
        if value <= u32::MAX as u128 {
            self.byte(0);
            self.u32(value as u32);
        } else if value <= u64::MAX as u128 {
            self.byte(1);
            self.u64(value as u64);
        } else {
            self.byte(2);
            self.u64(value as u64);
            self.u64((value >> 64) as u64);
        }
    }

    fn option<T>(&mut self, value: &Option<T>, write: impl FnOnce(&mut Self, &T)) {
        match value {
            None => self.byte(0),
            Some(inner) => {
                self.byte(1);
                write(self, inner);
            }
        }
    }

    fn list<T>(&mut self, items: &[T], mut write: impl FnMut(&mut Packer, &T)) {
        if items.is_empty() {
            self.u32(0);
            return;
        }
        let mut elements = Packer::default();
        for item in items {
            write(&mut elements, item);
        }
        self.u32(items.len() as u32 + 1);
        self.bytes.extend_from_slice(&(elements.bytes.len() as u32).to_le_bytes());
        self.bytes.extend_from_slice(&elements.bytes);
    }

    fn int_ty(&mut self, ty: IntTy) {
        self.byte(match ty {
            IntTy::U8 => 0,
            IntTy::U16 => 1,
            IntTy::U32 => 2,
            IntTy::U64 => 3,
            IntTy::U128 => 4,
            IntTy::I8 => 5,
            IntTy::I16 => 6,
            IntTy::I32 => 7,
            IntTy::I64 => 8,
            IntTy::I128 => 9,
        });
    }

    fn format(&mut self, format: Format) {
        self.byte(match format {
            Format::Binary32 => 0,
            Format::Binary64 => 1,
        });
    }

    fn ty(&mut self, ty: &Ty) {
        match ty {
            Ty::Unit => self.byte(0),
            Ty::Bool => self.byte(1),
            Ty::Usize => self.byte(2),
            Ty::Isize => self.byte(3),
            Ty::RawPointer => self.byte(4),
            Ty::NonNull => self.byte(5),
            Ty::Int(int) => {
                self.byte(6);
                self.int_ty(*int);
            }
            Ty::Float(format) => {
                self.byte(7);
                self.format(*format);
            }
            Ty::MaybeNan(format) => {
                self.byte(8);
                self.format(*format);
            }
            Ty::Term(index) => {
                self.byte(9);
                self.u32(*index);
            }
        }
    }

    fn indices(&mut self, indices: &[u32]) {
        self.list(indices, |p, &index| p.u32(index));
    }

    fn term(&mut self, term: &Term) {
        match term {
            Term::Type(ty) => {
                self.byte(0);
                self.ty(ty);
            }
            Term::FixedArray(ty, count) => {
                self.byte(1);
                self.ty(ty);
                self.u64(*count);
            }
            Term::FixedSimd(ty, count) => {
                self.byte(2);
                self.ty(ty);
                self.u32(*count);
            }
            Term::MaybeUninit(ty) => {
                self.byte(3);
                self.ty(ty);
            }
            Term::Named(id, arguments) => {
                self.byte(4);
                self.u64(*id);
                self.indices(arguments);
            }
            Term::Const(value) => {
                self.byte(5);
                self.u64(*value);
            }
            Term::Array(element, count) => {
                self.byte(6);
                self.u32(*element);
                self.u32(*count);
            }
            Term::Simd(lane, count) => {
                self.byte(7);
                self.u32(*lane);
                self.u32(*count);
            }
            Term::Impl(id, arguments) => {
                self.byte(8);
                self.u64(*id);
                self.indices(arguments);
            }
            Term::Part(witness, index) => {
                self.byte(9);
                self.u32(*witness);
                self.u32(*index);
            }
            Term::Apply(witness, arguments) => {
                self.byte(10);
                self.u32(*witness);
                self.indices(arguments);
            }
        }
    }

    fn mode(&mut self, mode: Mode) {
        self.byte(match mode {
            Mode::Strict => 0,
            Mode::Wrapping => 1,
            Mode::Saturating => 2,
            Mode::AnyNan => 3,
        });
    }

    fn binary_op(&mut self, op: BinaryOp) {
        let (tag, mode) = match op {
            BinaryOp::Add(mode) => (0, Some(mode)),
            BinaryOp::Sub(mode) => (1, Some(mode)),
            BinaryOp::Mul(mode) => (2, Some(mode)),
            BinaryOp::Div(mode) => (3, Some(mode)),
            BinaryOp::Rem(mode) => (4, Some(mode)),
            BinaryOp::Min(mode) => (5, Some(mode)),
            BinaryOp::Max(mode) => (6, Some(mode)),
            BinaryOp::Minimum(mode) => (7, Some(mode)),
            BinaryOp::Maximum(mode) => (8, Some(mode)),
            BinaryOp::CopySign => (9, None),
            BinaryOp::BitAnd => (10, None),
            BinaryOp::BitOr => (11, None),
            BinaryOp::BitXor => (12, None),
            BinaryOp::BitNand => (13, None),
            BinaryOp::Shl(mode) => (14, Some(mode)),
            BinaryOp::Shr(mode) => (15, Some(mode)),
            BinaryOp::RotateLeft => (16, None),
            BinaryOp::RotateRight => (17, None),
            BinaryOp::BitDeposit => (18, None),
            BinaryOp::BitExtract => (19, None),
            BinaryOp::CarrylessMul => (20, None),
            BinaryOp::Eq => (21, None),
            BinaryOp::Ne => (22, None),
            BinaryOp::Lt => (23, None),
            BinaryOp::Le => (24, None),
            BinaryOp::Gt => (25, None),
            BinaryOp::Ge => (26, None),
            BinaryOp::ThreeWay => (27, None),
        };
        self.byte(tag);
        if let Some(mode) = mode {
            self.mode(mode);
        }
    }

    fn ordering(&mut self, ordering: Ordering) {
        self.byte(match ordering {
            Ordering::AcquireRelease => 0,
            Ordering::SeqCst => 1,
        });
    }

    fn intrinsic(&mut self, intrinsic: &Intrinsic) {
        match intrinsic {
            Intrinsic::Wide(op, ty) => {
                self.byte(0);
                self.byte(match op {
                    WideOp::OverflowingAdd => 0,
                    WideOp::OverflowingSub => 1,
                    WideOp::OverflowingMul => 2,
                    WideOp::WideningMul => 3,
                    WideOp::WideningCarrylessMul => 4,
                });
                self.ty(ty);
            }
            Intrinsic::FunnelShl => self.byte(1),
            Intrinsic::FunnelShr => self.byte(2),
            Intrinsic::Select(ty) => {
                self.byte(3);
                self.ty(ty);
            }
            Intrinsic::Repeat(ty) => {
                self.byte(4);
                self.ty(ty);
            }
            Intrinsic::BlackBox(ty) => {
                self.byte(5);
                self.ty(ty);
            }
            Intrinsic::Transmute(from, to) => {
                self.byte(6);
                self.ty(from);
                self.ty(to);
            }
            Intrinsic::Prefetch => self.byte(7),
            Intrinsic::SpinLoop => self.byte(8),
            Intrinsic::Offset => self.byte(9),
            Intrinsic::Distance => self.byte(10),
            Intrinsic::Addr => self.byte(11),
            Intrinsic::WithAddr => self.byte(12),
            Intrinsic::ExposeProvenance => self.byte(13),
            Intrinsic::WithExposedProvenance => self.byte(14),
            Intrinsic::MapPages => self.byte(15),
            Intrinsic::UnmapPages => self.byte(16),
            Intrinsic::AtomicLoad(ordering, ty) => {
                self.byte(17);
                self.ordering(*ordering);
                self.ty(ty);
            }
            Intrinsic::AtomicStore(ordering, ty) => {
                self.byte(18);
                self.ordering(*ordering);
                self.ty(ty);
            }
            Intrinsic::Swap(ordering, ty) => {
                self.byte(19);
                self.ordering(*ordering);
                self.ty(ty);
            }
            Intrinsic::CompareExchange(ordering, ty) => {
                self.byte(20);
                self.ordering(*ordering);
                self.ty(ty);
            }
            Intrinsic::Fetch(op, ordering, ty) => {
                self.byte(21);
                self.binary_op(*op);
                self.ordering(*ordering);
                self.ty(ty);
            }
            Intrinsic::Fence => self.byte(22),
            Intrinsic::Spawn => self.byte(23),
            Intrinsic::Wait => self.byte(24),
            Intrinsic::Wake => self.byte(25),
            Intrinsic::SystemCall(name) => {
                self.byte(26);
                self.bytes.extend_from_slice(&(name.len() as u32).to_le_bytes());
                self.bytes.extend_from_slice(name.as_bytes());
            }
            Intrinsic::RemapPages => self.byte(27),
            Intrinsic::MapFile => self.byte(28),
            Intrinsic::AdviseFile => self.byte(29),
        }
    }

    fn operand(&mut self, operand: &Operand) {
        match operand {
            Operand::Copy(local) => {
                self.byte(0);
                self.u32(*local);
            }
            Operand::Constant(ty, value) if *value <= u64::MAX as u128 => {
                self.byte(1);
                self.ty(ty);
                self.u64(*value as u64);
            }
            Operand::Constant(ty, value) => {
                self.byte(2);
                self.ty(ty);
                self.u128(*value);
            }
        }
    }

    fn operands(&mut self, operands: &[Operand]) {
        self.list(operands, |p, operand| p.operand(operand));
    }

    fn place(&mut self, place: &Place) {
        self.operand(&place.pointer);
        self.ty(&place.ty);
        self.list(&place.projections, |p, projection| match projection {
            Projection::Field(variant, field) => {
                p.byte(0);
                p.u32(*variant);
                p.u32(*field);
            }
            Projection::Element(index) => {
                p.byte(1);
                p.operand(index);
            }
            Projection::Further(count) => {
                p.byte(2);
                p.operand(count);
            }
            Projection::Unaligned => p.byte(3),
        });
    }

    fn generic_arg(&mut self, argument: &GenericArg) {
        match argument {
            GenericArg::Known(index) => {
                self.byte(0);
                self.u32(*index);
            }
            GenericArg::FromTable(table) => {
                self.byte(1);
                self.operand(table);
            }
            GenericArg::TablePart(table, part) => {
                self.byte(2);
                self.operand(table);
                self.u32(*part);
            }
        }
    }

    fn generic_args(&mut self, arguments: &[GenericArg]) {
        self.list(arguments, |p, argument| p.generic_arg(argument));
    }

    fn function_ref(&mut self, callee: &FunctionRef) {
        match callee {
            FunctionRef::Function(id, arguments) => {
                self.byte(0);
                self.u64(*id);
                self.generic_args(arguments);
            }
            FunctionRef::Method(witness, trait_id, index, arguments) => {
                self.byte(1);
                self.generic_arg(witness);
                self.u64(*trait_id);
                self.u32(*index);
                self.generic_args(arguments);
            }
            FunctionRef::Indirect(pointer) => {
                self.byte(2);
                self.operand(pointer);
            }
            FunctionRef::IndirectC(pointer) => {
                self.byte(3);
                self.operand(pointer);
            }
        }
    }

    fn mask(&mut self, mask: &Mask) {
        let (tag, operand) = match mask {
            Mask::TrueLanes(operand) => (0, operand),
            Mask::TopBits(operand) => (1, operand),
            Mask::SetBits(operand) => (2, operand),
            Mask::FirstLanes(operand) => (3, operand),
        };
        self.byte(tag);
        self.operand(operand);
    }

    fn vector_op(&mut self, op: &VectorOp) {
        match op {
            VectorOp::EachLane(rvalue) => {
                self.byte(0);
                self.rvalue(rvalue);
            }
            VectorOp::AllOnesIf(rvalue) => {
                self.byte(1);
                self.rvalue(rvalue);
            }
            VectorOp::LaneIndices => self.byte(2),
            VectorOp::Select(mask, yes, no) => {
                self.byte(3);
                self.mask(mask);
                self.operand(yes);
                self.operand(no);
            }
            VectorOp::Fold(op, start, source) => {
                self.byte(4);
                self.binary_op(*op);
                self.operand(start);
                self.operand(source);
            }
            VectorOp::GetLane(source, position) => {
                self.byte(5);
                self.operand(source);
                self.operand(position);
            }
            VectorOp::SetLane(source, position, new) => {
                self.byte(6);
                self.operand(source);
                self.operand(position);
                self.operand(new);
            }
            VectorOp::Shuffle(first, second, indices) => {
                self.byte(7);
                self.operand(first);
                self.operand(second);
                self.indices(indices);
            }
            VectorOp::ShuffleBy(first, second, indices) => {
                self.byte(8);
                self.operand(first);
                self.operand(second);
                self.operand(indices);
            }
            VectorOp::Swizzle(block, table, indices) => {
                self.byte(9);
                self.option(block, |p, &size| p.u32(size));
                self.operand(table);
                self.operand(indices);
            }
            VectorOp::ToBools(mask) => {
                self.byte(10);
                self.mask(mask);
            }
            VectorOp::ToBitmask(source) => {
                self.byte(11);
                self.operand(source);
            }
            VectorOp::FromArray(source) => {
                self.byte(12);
                self.operand(source);
            }
            VectorOp::ToArray(source) => {
                self.byte(13);
                self.operand(source);
            }
            VectorOp::Reinterpret(source) => {
                self.byte(14);
                self.operand(source);
            }
            VectorOp::MaskedLoad(mask, pointer, fallback) => {
                self.byte(15);
                self.mask(mask);
                self.operand(pointer);
                self.operand(fallback);
            }
            VectorOp::Gather(mask, pointers, fallback) => {
                self.byte(16);
                self.mask(mask);
                self.operand(pointers);
                self.operand(fallback);
            }
            VectorOp::MaskedStore(mask, pointer, source) => {
                self.byte(17);
                self.mask(mask);
                self.operand(pointer);
                self.operand(source);
            }
            VectorOp::Scatter(mask, pointers, source) => {
                self.byte(18);
                self.mask(mask);
                self.operand(pointers);
                self.operand(source);
            }
            VectorOp::Sha256Rounds(state, words) => {
                self.byte(19);
                self.operand(state);
                self.operand(words);
            }
            VectorOp::Sha256Schedule(words) => {
                self.byte(20);
                self.operand(words);
            }
        }
    }

    fn rvalue(&mut self, rvalue: &Rvalue) {
        match rvalue {
            Rvalue::Operand(operand) => {
                self.byte(0);
                self.operand(operand);
            }
            Rvalue::Unary(op, ty, source) => {
                self.byte(1);
                self.unary_op(*op);
                self.ty(ty);
                self.operand(source);
            }
            Rvalue::Binary(op, ty, left, right) => {
                self.byte(2);
                self.binary_op(*op);
                self.ty(ty);
                self.operand(left);
                self.operand(right);
            }
            Rvalue::MulAdd(mode, ty, a, b, c) => {
                self.byte(3);
                self.mode(*mode);
                self.ty(ty);
                self.operand(a);
                self.operand(b);
                self.operand(c);
            }
            Rvalue::Cast(from, to, source)
            | Rvalue::TruncatingCast(from, to, source)
            | Rvalue::SaturatingCast(from, to, source)
            | Rvalue::BitCast(from, to, source) => {
                self.byte(match rvalue {
                    Rvalue::Cast(..) => 4,
                    Rvalue::TruncatingCast(..) => 5,
                    Rvalue::SaturatingCast(..) => 6,
                    _ => 7,
                });
                self.ty(from);
                self.ty(to);
                self.operand(source);
            }
            Rvalue::RoundingCast(mode, from, to, source) => {
                self.byte(8);
                self.mode(*mode);
                self.ty(from);
                self.ty(to);
                self.operand(source);
            }
            Rvalue::ChooseBits(format, source) => {
                self.byte(9);
                self.format(*format);
                self.operand(source);
            }
            Rvalue::Construct(ty, variant, operands) => {
                self.byte(10);
                self.ty(ty);
                self.u32(*variant);
                self.operands(operands);
            }
            Rvalue::Extract(source, variant, field) => {
                self.byte(11);
                self.operand(source);
                self.u32(*variant);
                self.u32(*field);
            }
            Rvalue::VariantOf(source) => {
                self.byte(12);
                self.operand(source);
            }
            Rvalue::Load(place) | Rvalue::AddressOf(place) | Rvalue::VariantAt(place) => {
                self.byte(match rvalue {
                    Rvalue::Load(_) => 13,
                    Rvalue::AddressOf(_) => 14,
                    _ => 15,
                });
                self.place(place);
            }
            Rvalue::SizeOf(ty) | Rvalue::AlignOf(ty) => {
                self.byte(if matches!(rvalue, Rvalue::SizeOf(_)) { 16 } else { 17 });
                self.ty(ty);
            }
            Rvalue::SizeFrom(argument) | Rvalue::AlignFrom(argument) => {
                self.byte(if matches!(rvalue, Rvalue::SizeFrom(_)) { 18 } else { 19 });
                self.generic_arg(argument);
            }
            Rvalue::ConstValue(index) | Rvalue::TablePointer(index) => {
                self.byte(if matches!(rvalue, Rvalue::ConstValue(_)) { 20 } else { 24 });
                self.u32(*index);
            }
            Rvalue::IsSame(left, right) => {
                self.byte(21);
                self.generic_arg(left);
                self.generic_arg(right);
            }
            Rvalue::FunctionPointer(callee) => {
                self.byte(22);
                self.function_ref(callee);
            }
            Rvalue::CFunctionPointer(id) | Rvalue::StaticPointer(id) | Rvalue::ThreadLocalPointer(id) => {
                self.byte(match rvalue {
                    Rvalue::CFunctionPointer(_) => 23,
                    Rvalue::StaticPointer(_) => 25,
                    _ => 26,
                });
                self.u64(*id);
            }
            Rvalue::Intrinsic(intrinsic, operands) => {
                self.byte(27);
                self.intrinsic(intrinsic);
                self.operands(operands);
            }
        }
    }

    fn unary_op(&mut self, op: UnaryOp) {
        match op {
            UnaryOp::Neg => self.byte(0),
            UnaryOp::Not => self.byte(1),
            UnaryOp::Abs(mode) => {
                self.byte(2);
                self.mode(mode);
            }
            UnaryOp::LeadingZeros => self.byte(3),
            UnaryOp::TrailingZeros => self.byte(4),
            UnaryOp::CountOnes => self.byte(5),
            UnaryOp::SwapBytes => self.byte(6),
            UnaryOp::ReverseBits => self.byte(7),
            UnaryOp::IsNan => self.byte(8),
            UnaryOp::Canonical => self.byte(9),
            UnaryOp::Sqrt(mode) => {
                self.byte(10);
                self.mode(mode);
            }
            UnaryOp::ToWhole(mode, rounding) => {
                self.byte(11);
                self.mode(mode);
                self.byte(match rounding {
                    Rounding::TowardZero => 0,
                    Rounding::TowardNegative => 1,
                    Rounding::TowardPositive => 2,
                    Rounding::TiesAway => 3,
                    Rounding::TiesEven => 4,
                });
            }
        }
    }

    fn statement(&mut self, statement: &Statement) {
        match statement {
            Statement::Assign(target, rvalue) => {
                self.byte(0);
                self.u32(*target);
                self.rvalue(rvalue);
            }
            Statement::Store(place, value) => {
                self.byte(1);
                self.place(place);
                self.operand(value);
            }
            Statement::Vector(target, op) => {
                self.byte(2);
                self.u32(*target);
                self.vector_op(op);
            }
            Statement::Bulk(target, op, operands) => {
                self.byte(3);
                self.u32(*target);
                self.byte(match op {
                    BulkOp::CopyBytes => 0,
                    BulkOp::CopyNonoverlapping => 1,
                    BulkOp::FillBytes => 2,
                    BulkOp::CompareBytes => 3,
                });
                self.operands(operands);
            }
            Statement::Call(target, callee, arguments) => {
                self.byte(4);
                self.u32(*target);
                self.function_ref(callee);
                self.operands(arguments);
            }
            Statement::ReadConstant(target, witness, trait_id, index) => {
                self.byte(5);
                self.u32(*target);
                self.generic_arg(witness);
                self.u64(*trait_id);
                self.u32(*index);
            }
            Statement::WithStorage(local, ty, body) => {
                self.byte(6);
                self.u32(*local);
                self.ty(ty);
                self.body(body);
            }
            Statement::WithWitness(table, impl_id, terms, types, body) => {
                self.byte(7);
                self.operand(table);
                self.u64(*impl_id);
                self.list(terms, |p, term| p.term(term));
                self.list(types, |p, ty| p.ty(ty));
                self.body(body);
            }
            Statement::Cond(test, yes, no) => {
                self.byte(8);
                self.operand(test);
                self.body(yes);
                self.body(no);
            }
            Statement::Switch(test, arms, otherwise) => {
                self.byte(9);
                self.operand(test);
                self.list(arms, |p, arm| {
                    p.list(&arm.keys, |k, &key| k.u128(key));
                    p.body(&arm.body);
                });
                self.body(otherwise);
            }
            Statement::Block(body) => {
                self.byte(10);
                self.body(body);
            }
            Statement::Loop(body) => {
                self.byte(11);
                self.body(body);
            }
            Statement::Exit(depth) => {
                self.byte(12);
                self.u32(*depth);
            }
            Statement::Return(value) => {
                self.byte(13);
                self.operand(value);
            }
            Statement::Label(label) => {
                self.byte(14);
                self.u32(*label);
            }
            Statement::Abort(kind) => {
                self.byte(15);
                self.byte(match kind {
                    AbortKind::UserAbort => 0,
                    AbortKind::StackOverflow => 1,
                    AbortKind::HeapOverflow => 2,
                    AbortKind::TypeOverflow => 3,
                    AbortKind::TableOverflow => 4,
                });
            }
            Statement::Unreachable => self.byte(16),
        }
    }

    fn body(&mut self, body: &[Statement]) {
        self.list(body, |p, statement| p.statement(statement));
    }

    fn function(&mut self, function: &Function) {
        self.u32(function.generics.parameter_count);
        self.list(&function.generics.terms, |p, term| p.term(term));
        self.list(&function.parameters, |p, ty| p.ty(ty));
        self.ty(&function.result);
        self.list(&function.variables, |p, ty| p.ty(ty));
        match &function.entry {
            Entry::Start => self.byte(0),
            Entry::Resume(place, local, count) => {
                self.byte(1);
                self.place(place);
                self.u32(*local);
                self.u32(*count);
            }
        }
        self.body(&function.body);
    }
}

pub fn packed_function(function: &Function) -> Vec<u8> {
    let mut packer = Packer::default();
    packer.function(function);
    packer.bytes
}
