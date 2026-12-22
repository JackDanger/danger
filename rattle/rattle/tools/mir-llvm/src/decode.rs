use crate::mir::*;

pub type Result<T> = std::result::Result<T, String>;

struct Outer<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Outer<'a> {
    fn take(&mut self, count: usize) -> Result<&'a [u8]> {
        let end = self.at + count;
        if end > self.bytes.len() {
            return Err(format!("the file ends at byte {} inside an item", self.bytes.len()));
        }
        let slice = &self.bytes[self.at..end];
        self.at = end;
        Ok(slice)
    }

    fn u8(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }

    fn u32(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }

    fn u64(&mut self) -> Result<u64> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }

    fn compact(&mut self) -> Result<usize> {
        let first = self.u8()?;
        Ok(if first < 255 { first as usize } else { self.u32()? as usize })
    }

    fn name(&mut self) -> Result<String> {
        let length = self.compact()?;
        String::from_utf8(self.take(length)?.to_vec()).map_err(|e| e.to_string())
    }

    fn rope(&mut self) -> Result<()> {
        for _ in 0..self.compact()? {
            let length = self.u64()? as usize;
            self.take(length)?;
            self.u64()?;
        }
        Ok(())
    }

    fn packed(&mut self) -> Result<&'a [u8]> {
        let length = self.u32()? as usize;
        self.take(length)
    }

    fn named_list(&mut self) -> Result<Vec<(ItemId, String, &'a [u8])>> {
        let count = self.compact()?;
        let mut list = Vec::with_capacity(count);
        for _ in 0..count {
            let id = self.u64()?;
            let name = self.name()?;
            list.push((id, name, self.packed()?));
        }
        Ok(list)
    }

    fn entries(&mut self) -> Result<Entries<'a>> {
        let functions = self.named_list()?;
        let declarations = self.named_list()?;
        Ok(Entries { functions, declarations, foreign: Vec::new() })
    }
}

pub struct Entries<'a> {
    pub functions: Vec<(ItemId, String, &'a [u8])>,
    pub declarations: Vec<(ItemId, String, &'a [u8])>,
    pub foreign: Vec<String>,
}

pub fn entries(file: &[u8]) -> Result<Entries<'_>> {
    let mut outer = Outer { bytes: file, at: 0 };
    let header_end = file.iter().position(|&b| b == b'\n').ok_or("no header line")?;
    let header = std::str::from_utf8(&file[..header_end]).map_err(|e| e.to_string())?;
    if !header.starts_with("rattle ") || !header.ends_with(" mir") {
        return Err(format!("not a MIR file: {header}"));
    }
    outer.at = header_end + 1;
    let versions = outer.u64()? as usize;
    outer.take(versions)?;
    outer.take(12)?;
    let payload_end = file.len() - 8;
    let mut payload = Outer { bytes: &file[..payload_end], at: outer.at };
    let mut entries = payload.entries()?;
    for _ in 0..payload.compact()? {
        entries.foreign.push(payload.name()?);
    }
    if payload.at != payload_end {
        return Err(format!("{} bytes follow the unit", payload_end - payload.at));
    }
    Ok(entries)
}

pub fn function(bytes: &[u8]) -> Result<Function> {
    Inner::new(bytes).function()
}

pub fn unit(file: &[u8]) -> Result<Unit> {
    unit_of(entries(file)?)
}

/// A verdict's whole program, as `rattle verdict --mir` writes it: the payload of
/// `((CompilationConfig, main), (crates, hints))`, then the claim's `steps` if the verdict has any,
/// then its checksum.
pub struct WholeProgram {
    pub main: ItemId,
    pub crates: Vec<Unit>,
    pub steps: Vec<ItemId>,
}

pub fn whole_program(file: &[u8]) -> Result<WholeProgram> {
    if file.len() < 8 {
        return Err("the file is too short to hold a checksum".into());
    }
    let (payload, stored) = file.split_at(file.len() - 8);
    if crate::encode::checksum(payload).to_le_bytes() != stored {
        return Err("the checksum differs from the one the verdict wrote".into());
    }
    let mut outer = Outer { bytes: payload, at: 0 };
    outer.u32()?;
    let main = outer.u64()?;
    let mut crates = Vec::new();
    for _ in 0..outer.compact()? {
        crates.push(unit_of(outer.entries()?)?);
    }
    outer.rope()?;
    let mut steps = Vec::new();
    if outer.at < payload.len() {
        for _ in 0..outer.compact()? {
            steps.push(outer.u64()?);
        }
    }
    if outer.at != payload.len() {
        return Err(format!("{} bytes follow the claim's steps", payload.len() - outer.at));
    }
    Ok(WholeProgram { main, crates, steps })
}

fn unit_of(entries: Entries<'_>) -> Result<Unit> {
    let mut unit = Unit::default();
    for (id, name, bytes) in entries.functions {
        let function = function(bytes).map_err(|e| format!("{name}: {e}"))?;
        unit.functions.push((id, name, function));
    }
    for (id, name, bytes) in entries.declarations {
        let declaration = Inner::new(bytes).declaration().map_err(|e| format!("{name}: {e}"))?;
        unit.declarations.push((id, name, declaration));
    }
    unit.foreign = entries.foreign;
    Ok(unit)
}

struct Inner<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Inner<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Inner { bytes, at: 0 }
    }

    fn take(&mut self, count: usize) -> Result<&'a [u8]> {
        let end = self.at + count;
        if end > self.bytes.len() {
            return Err(format!("packed bytes end at {} reading {count} at {}", self.bytes.len(), self.at));
        }
        let slice = &self.bytes[self.at..end];
        self.at = end;
        Ok(slice)
    }

    fn byte(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }

    fn bool(&mut self) -> Result<bool> {
        Ok(self.byte()? != 0)
    }

    fn fixed_u32(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }

    fn u32(&mut self) -> Result<u32> {
        let first = self.byte()?;
        if first < 255 { Ok(first as u32) } else { self.fixed_u32() }
    }

    fn u64(&mut self) -> Result<u64> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }

    fn u128(&mut self) -> Result<u128> {
        match self.byte()? {
            0 => Ok(self.u32()? as u128),
            1 => Ok(self.u64()? as u128),
            2 => {
                let low = self.u64()? as u128;
                let high = self.u64()? as u128;
                Ok(low | high << 64)
            }
            tag => Err(format!("u128 tag {tag}")),
        }
    }

    fn i64(&mut self) -> Result<i64> {
        let negative = self.bool()?;
        let magnitude = self.u64()? as i64;
        Ok(if negative { -1 - magnitude } else { magnitude })
    }

    fn option<T>(&mut self, read: impl FnOnce(&mut Self) -> Result<T>) -> Result<Option<T>> {
        match self.byte()? {
            0 => Ok(None),
            1 => Ok(Some(read(self)?)),
            tag => Err(format!("option tag {tag}")),
        }
    }

    fn list<T>(&mut self, mut read: impl FnMut(&mut Inner<'a>) -> Result<T>) -> Result<Vec<T>> {
        let counted = self.u32()?;
        if counted == 0 {
            return Ok(Vec::new());
        }
        let byte_length = self.fixed_u32()? as usize;
        let mut elements = Inner::new(self.take(byte_length)?);
        let mut items = Vec::with_capacity(counted as usize - 1);
        for _ in 1..counted {
            items.push(read(&mut elements)?);
        }
        Ok(items)
    }

    fn constants(&mut self) -> Result<Vec<Constant>> {
        let counted = self.u32()?;
        if counted == 0 {
            return Ok(Vec::new());
        }
        let byte_length = self.fixed_u32()? as usize;
        let bytes = self.take(byte_length)?;
        if counted == 1 {
            return Ok(bytes.iter().map(|&b| Constant::Scalar(Ty::Int(IntTy::U8), b as u128)).collect());
        }
        let mut elements = Inner::new(bytes);
        (1..counted).map(|_| elements.constant()).collect()
    }

    fn body(&mut self) -> Result<Body> {
        self.list(|r| r.statement())
    }

    fn int_ty(&mut self) -> Result<IntTy> {
        Ok(match self.byte()? {
            0 => IntTy::U8,
            1 => IntTy::U16,
            2 => IntTy::U32,
            3 => IntTy::U64,
            4 => IntTy::U128,
            5 => IntTy::I8,
            6 => IntTy::I16,
            7 => IntTy::I32,
            8 => IntTy::I64,
            9 => IntTy::I128,
            tag => return Err(format!("IntTy tag {tag}")),
        })
    }

    fn format(&mut self) -> Result<Format> {
        Ok(match self.byte()? {
            0 => Format::Binary32,
            1 => Format::Binary64,
            tag => return Err(format!("Format tag {tag}")),
        })
    }

    fn ty(&mut self) -> Result<Ty> {
        Ok(match self.byte()? {
            0 => Ty::Unit,
            1 => Ty::Bool,
            2 => Ty::Usize,
            3 => Ty::Isize,
            4 => Ty::RawPointer,
            5 => Ty::NonNull,
            6 => Ty::Int(self.int_ty()?),
            7 => Ty::Float(self.format()?),
            8 => Ty::MaybeNan(self.format()?),
            9 => Ty::Term(self.u32()?),
            tag => return Err(format!("Ty tag {tag}")),
        })
    }

    fn indices(&mut self) -> Result<Vec<u32>> {
        self.list(|r| r.u32())
    }

    fn term(&mut self) -> Result<Term> {
        Ok(match self.byte()? {
            0 => Term::Type(self.ty()?),
            1 => Term::FixedArray(self.ty()?, self.u64()?),
            2 => Term::FixedSimd(self.ty()?, self.u32()?),
            3 => Term::MaybeUninit(self.ty()?),
            4 => Term::Named(self.u64()?, self.indices()?),
            5 => Term::Const(self.u64()?),
            6 => Term::Array(self.u32()?, self.u32()?),
            7 => Term::Simd(self.u32()?, self.u32()?),
            8 => Term::Impl(self.u64()?, self.indices()?),
            9 => Term::Part(self.u32()?, self.u32()?),
            10 => Term::Apply(self.u32()?, self.indices()?),
            tag => return Err(format!("Term tag {tag}")),
        })
    }

    fn terms(&mut self) -> Result<Vec<Term>> {
        self.list(|r| r.term())
    }

    fn generics(&mut self) -> Result<Generics> {
        Ok(Generics { parameter_count: self.u32()?, terms: self.terms()? })
    }

    fn mode(&mut self) -> Result<Mode> {
        Ok(match self.byte()? {
            0 => Mode::Strict,
            1 => Mode::Wrapping,
            2 => Mode::Saturating,
            3 => Mode::AnyNan,
            tag => return Err(format!("Mode tag {tag}")),
        })
    }

    fn rounding(&mut self) -> Result<Rounding> {
        Ok(match self.byte()? {
            0 => Rounding::TowardZero,
            1 => Rounding::TowardNegative,
            2 => Rounding::TowardPositive,
            3 => Rounding::TiesAway,
            4 => Rounding::TiesEven,
            tag => return Err(format!("Rounding tag {tag}")),
        })
    }

    fn unary_op(&mut self) -> Result<UnaryOp> {
        Ok(match self.byte()? {
            0 => UnaryOp::Neg,
            1 => UnaryOp::Not,
            2 => UnaryOp::Abs(self.mode()?),
            3 => UnaryOp::LeadingZeros,
            4 => UnaryOp::TrailingZeros,
            5 => UnaryOp::CountOnes,
            6 => UnaryOp::SwapBytes,
            7 => UnaryOp::ReverseBits,
            8 => UnaryOp::IsNan,
            9 => UnaryOp::Canonical,
            10 => UnaryOp::Sqrt(self.mode()?),
            11 => UnaryOp::ToWhole(self.mode()?, self.rounding()?),
            tag => return Err(format!("UnaryOp tag {tag}")),
        })
    }

    fn binary_op(&mut self) -> Result<BinaryOp> {
        Ok(match self.byte()? {
            0 => BinaryOp::Add(self.mode()?),
            1 => BinaryOp::Sub(self.mode()?),
            2 => BinaryOp::Mul(self.mode()?),
            3 => BinaryOp::Div(self.mode()?),
            4 => BinaryOp::Rem(self.mode()?),
            5 => BinaryOp::Min(self.mode()?),
            6 => BinaryOp::Max(self.mode()?),
            7 => BinaryOp::Minimum(self.mode()?),
            8 => BinaryOp::Maximum(self.mode()?),
            9 => BinaryOp::CopySign,
            10 => BinaryOp::BitAnd,
            11 => BinaryOp::BitOr,
            12 => BinaryOp::BitXor,
            13 => BinaryOp::BitNand,
            14 => BinaryOp::Shl(self.mode()?),
            15 => BinaryOp::Shr(self.mode()?),
            16 => BinaryOp::RotateLeft,
            17 => BinaryOp::RotateRight,
            18 => BinaryOp::BitDeposit,
            19 => BinaryOp::BitExtract,
            20 => BinaryOp::CarrylessMul,
            21 => BinaryOp::Eq,
            22 => BinaryOp::Ne,
            23 => BinaryOp::Lt,
            24 => BinaryOp::Le,
            25 => BinaryOp::Gt,
            26 => BinaryOp::Ge,
            27 => BinaryOp::ThreeWay,
            tag => return Err(format!("BinaryOp tag {tag}")),
        })
    }

    fn ordering(&mut self) -> Result<Ordering> {
        Ok(match self.byte()? {
            0 => Ordering::AcquireRelease,
            1 => Ordering::SeqCst,
            tag => return Err(format!("Ordering tag {tag}")),
        })
    }

    fn intrinsic(&mut self) -> Result<Intrinsic> {
        Ok(match self.byte()? {
            0 => {
                let op = match self.byte()? {
                    0 => WideOp::OverflowingAdd,
                    1 => WideOp::OverflowingSub,
                    2 => WideOp::OverflowingMul,
                    3 => WideOp::WideningMul,
                    4 => WideOp::WideningCarrylessMul,
                    tag => return Err(format!("WideOp tag {tag}")),
                };
                Intrinsic::Wide(op, self.ty()?)
            }
            1 => Intrinsic::FunnelShl,
            2 => Intrinsic::FunnelShr,
            3 => Intrinsic::Select(self.ty()?),
            4 => Intrinsic::Repeat(self.ty()?),
            5 => Intrinsic::BlackBox(self.ty()?),
            6 => Intrinsic::Transmute(self.ty()?, self.ty()?),
            7 => Intrinsic::Prefetch,
            8 => Intrinsic::SpinLoop,
            9 => Intrinsic::Offset,
            10 => Intrinsic::Distance,
            11 => Intrinsic::Addr,
            12 => Intrinsic::WithAddr,
            13 => Intrinsic::ExposeProvenance,
            14 => Intrinsic::WithExposedProvenance,
            15 => Intrinsic::MapPages,
            16 => Intrinsic::UnmapPages,
            17 => Intrinsic::AtomicLoad(self.ordering()?, self.ty()?),
            18 => Intrinsic::AtomicStore(self.ordering()?, self.ty()?),
            19 => Intrinsic::Swap(self.ordering()?, self.ty()?),
            20 => Intrinsic::CompareExchange(self.ordering()?, self.ty()?),
            21 => Intrinsic::Fetch(self.binary_op()?, self.ordering()?, self.ty()?),
            22 => Intrinsic::Fence,
            23 => Intrinsic::Spawn,
            24 => Intrinsic::Wait,
            25 => Intrinsic::Wake,
            26 => {
                let length = self.fixed_u32()? as usize;
                let name = self.take(length)?;
                Intrinsic::SystemCall(String::from_utf8_lossy(name).into_owned())
            }
            27 => Intrinsic::RemapPages,
            28 => Intrinsic::MapFile,
            29 => Intrinsic::AdviseFile,
            tag => return Err(format!("Intrinsic tag {tag}")),
        })
    }

    fn operand(&mut self) -> Result<Operand> {
        Ok(match self.byte()? {
            0 => Operand::Copy(self.u32()?),
            1 => Operand::Constant(self.ty()?, self.u64()? as u128),
            2 => Operand::Constant(self.ty()?, self.u128()?),
            tag => return Err(format!("Operand tag {tag}")),
        })
    }

    fn operands(&mut self) -> Result<Vec<Operand>> {
        self.list(|r| r.operand())
    }

    fn projection(&mut self) -> Result<Projection> {
        Ok(match self.byte()? {
            0 => Projection::Field(self.u32()?, self.u32()?),
            1 => Projection::Element(self.operand()?),
            2 => Projection::Further(self.operand()?),
            3 => Projection::Unaligned,
            tag => return Err(format!("Projection tag {tag}")),
        })
    }

    fn place(&mut self) -> Result<Place> {
        Ok(Place {
            pointer: self.operand()?,
            ty: self.ty()?,
            projections: self.list(|r| r.projection())?,
        })
    }

    fn generic_arg(&mut self) -> Result<GenericArg> {
        Ok(match self.byte()? {
            0 => GenericArg::Known(self.u32()?),
            1 => GenericArg::FromTable(self.operand()?),
            2 => GenericArg::TablePart(self.operand()?, self.u32()?),
            tag => return Err(format!("GenericArg tag {tag}")),
        })
    }

    fn generic_args(&mut self) -> Result<Vec<GenericArg>> {
        self.list(|r| r.generic_arg())
    }

    fn function_ref(&mut self) -> Result<FunctionRef> {
        Ok(match self.byte()? {
            0 => FunctionRef::Function(self.u64()?, self.generic_args()?),
            1 => FunctionRef::Method(self.generic_arg()?, self.u64()?, self.u32()?, self.generic_args()?),
            2 => FunctionRef::Indirect(self.operand()?),
            3 => FunctionRef::IndirectC(self.operand()?),
            tag => return Err(format!("FunctionRef tag {tag}")),
        })
    }

    fn mask(&mut self) -> Result<Mask> {
        Ok(match self.byte()? {
            0 => Mask::TrueLanes(self.operand()?),
            1 => Mask::TopBits(self.operand()?),
            2 => Mask::SetBits(self.operand()?),
            3 => Mask::FirstLanes(self.operand()?),
            tag => return Err(format!("Mask tag {tag}")),
        })
    }

    fn vector_op(&mut self) -> Result<VectorOp> {
        Ok(match self.byte()? {
            0 => VectorOp::EachLane(self.rvalue()?),
            1 => VectorOp::AllOnesIf(self.rvalue()?),
            2 => VectorOp::LaneIndices,
            3 => VectorOp::Select(self.mask()?, self.operand()?, self.operand()?),
            4 => VectorOp::Fold(self.binary_op()?, self.operand()?, self.operand()?),
            5 => VectorOp::GetLane(self.operand()?, self.operand()?),
            6 => VectorOp::SetLane(self.operand()?, self.operand()?, self.operand()?),
            7 => VectorOp::Shuffle(self.operand()?, self.operand()?, self.indices()?),
            8 => VectorOp::ShuffleBy(self.operand()?, self.operand()?, self.operand()?),
            9 => VectorOp::Swizzle(self.option(|r| r.u32())?, self.operand()?, self.operand()?),
            10 => VectorOp::ToBools(self.mask()?),
            11 => VectorOp::ToBitmask(self.operand()?),
            12 => VectorOp::FromArray(self.operand()?),
            13 => VectorOp::ToArray(self.operand()?),
            14 => VectorOp::Reinterpret(self.operand()?),
            15 => VectorOp::MaskedLoad(self.mask()?, self.operand()?, self.operand()?),
            16 => VectorOp::Gather(self.mask()?, self.operand()?, self.operand()?),
            17 => VectorOp::MaskedStore(self.mask()?, self.operand()?, self.operand()?),
            18 => VectorOp::Scatter(self.mask()?, self.operand()?, self.operand()?),
            19 => VectorOp::Sha256Rounds(self.operand()?, self.operand()?),
            20 => VectorOp::Sha256Schedule(self.operand()?),
            tag => return Err(format!("VectorOp tag {tag}")),
        })
    }

    fn rvalue(&mut self) -> Result<Rvalue> {
        Ok(match self.byte()? {
            0 => Rvalue::Operand(self.operand()?),
            1 => Rvalue::Unary(self.unary_op()?, self.ty()?, self.operand()?),
            2 => Rvalue::Binary(self.binary_op()?, self.ty()?, self.operand()?, self.operand()?),
            3 => Rvalue::MulAdd(self.mode()?, self.ty()?, self.operand()?, self.operand()?, self.operand()?),
            4 => Rvalue::Cast(self.ty()?, self.ty()?, self.operand()?),
            5 => Rvalue::TruncatingCast(self.ty()?, self.ty()?, self.operand()?),
            6 => Rvalue::SaturatingCast(self.ty()?, self.ty()?, self.operand()?),
            7 => Rvalue::BitCast(self.ty()?, self.ty()?, self.operand()?),
            8 => Rvalue::RoundingCast(self.mode()?, self.ty()?, self.ty()?, self.operand()?),
            9 => Rvalue::ChooseBits(self.format()?, self.operand()?),
            10 => Rvalue::Construct(self.ty()?, self.u32()?, self.operands()?),
            11 => Rvalue::Extract(self.operand()?, self.u32()?, self.u32()?),
            12 => Rvalue::VariantOf(self.operand()?),
            13 => Rvalue::Load(self.place()?),
            14 => Rvalue::AddressOf(self.place()?),
            15 => Rvalue::VariantAt(self.place()?),
            16 => Rvalue::SizeOf(self.ty()?),
            17 => Rvalue::AlignOf(self.ty()?),
            18 => Rvalue::SizeFrom(self.generic_arg()?),
            19 => Rvalue::AlignFrom(self.generic_arg()?),
            20 => Rvalue::ConstValue(self.u32()?),
            21 => Rvalue::IsSame(self.generic_arg()?, self.generic_arg()?),
            22 => Rvalue::FunctionPointer(self.function_ref()?),
            23 => Rvalue::CFunctionPointer(self.u64()?),
            24 => Rvalue::TablePointer(self.u32()?),
            25 => Rvalue::StaticPointer(self.u64()?),
            26 => Rvalue::ThreadLocalPointer(self.u64()?),
            27 => Rvalue::Intrinsic(self.intrinsic()?, self.operands()?),
            tag => return Err(format!("Rvalue tag {tag}")),
        })
    }

    fn abort_kind(&mut self) -> Result<AbortKind> {
        Ok(match self.byte()? {
            0 => AbortKind::UserAbort,
            1 => AbortKind::StackOverflow,
            2 => AbortKind::HeapOverflow,
            3 => AbortKind::TypeOverflow,
            4 => AbortKind::TableOverflow,
            tag => return Err(format!("AbortKind tag {tag}")),
        })
    }

    fn statement(&mut self) -> Result<Statement> {
        Ok(match self.byte()? {
            0 => Statement::Assign(self.u32()?, self.rvalue()?),
            1 => Statement::Store(self.place()?, self.operand()?),
            2 => Statement::Vector(self.u32()?, self.vector_op()?),
            3 => {
                let target = self.u32()?;
                let op = match self.byte()? {
                    0 => BulkOp::CopyBytes,
                    1 => BulkOp::CopyNonoverlapping,
                    2 => BulkOp::FillBytes,
                    3 => BulkOp::CompareBytes,
                    tag => return Err(format!("BulkOp tag {tag}")),
                };
                Statement::Bulk(target, op, self.operands()?)
            }
            4 => Statement::Call(self.u32()?, self.function_ref()?, self.operands()?),
            5 => Statement::ReadConstant(self.u32()?, self.generic_arg()?, self.u64()?, self.u32()?),
            6 => Statement::WithStorage(self.u32()?, self.ty()?, self.body()?),
            7 => Statement::WithWitness(
                self.operand()?,
                self.u64()?,
                self.terms()?,
                self.list(|r| r.ty())?,
                self.body()?,
            ),
            8 => Statement::Cond(self.operand()?, self.body()?, self.body()?),
            9 => Statement::Switch(
                self.operand()?,
                self.list(|r| Ok(Arm { keys: r.list(|k| k.u128())?, body: r.body()? }))?,
                self.body()?,
            ),
            10 => Statement::Block(self.body()?),
            11 => Statement::Loop(self.body()?),
            12 => Statement::Exit(self.u32()?),
            13 => Statement::Return(self.operand()?),
            14 => Statement::Label(self.u32()?),
            15 => Statement::Abort(self.abort_kind()?),
            16 => Statement::Unreachable,
            tag => return Err(format!("Statement tag {tag} at {}", self.at - 1)),
        })
    }

    fn function(&mut self) -> Result<Function> {
        Ok(Function {
            generics: self.generics()?,
            parameters: self.list(|r| r.ty())?,
            result: self.ty()?,
            variables: self.list(|r| r.ty())?,
            entry: match self.byte()? {
                0 => Entry::Start,
                1 => Entry::Resume(self.place()?, self.u32()?, self.u32()?),
                tag => return Err(format!("Entry tag {tag}")),
            },
            body: self.body()?,
        })
    }

    fn constant(&mut self) -> Result<Constant> {
        Ok(match self.byte()? {
            0 => Constant::Scalar(self.ty()?, self.u128()?),
            1 => Constant::Aggregate(self.ty()?, self.u32()?, self.constants()?),
            2 => Constant::Function(self.u64()?, self.indices()?),
            3 => Constant::Table(self.u32()?),
            4 => Constant::Static(self.u64()?, self.u64()?),
            5 => {
                let ty = self.ty()?;
                let count = self.u64()?;
                let mut repeated = self.list(|r| r.constant())?;
                if repeated.len() != 1 {
                    return Err(format!("a repeat of {} constants", repeated.len()));
                }
                Constant::Repeat(ty, count, Box::new(repeated.pop().unwrap()))
            }
            tag => return Err(format!("Constant tag {tag}")),
        })
    }

    fn repr(&mut self) -> Result<Repr> {
        Ok(Repr {
            orders: self.list(|r| r.indices())?,
            discriminants: self.list(|r| r.i64())?,
            tag: self.option(|r| r.int_ty())?,
            align: self.u64()?,
            valid: self.option(|r| Ok((r.u64()?, r.u64()?)))?,
            pack: self.option(|r| r.u64())?,
            form: match self.byte()? {
                0 => Form::Rust,
                1 => Form::CPayloads,
                2 => Form::Overlaid,
                tag => return Err(format!("Form tag {tag}")),
            },
        })
    }

    fn declaration(&mut self) -> Result<Declaration> {
        Ok(match self.byte()? {
            0 => Declaration::Type(TypeDefinition {
                generics: self.generics()?,
                variants: self.list(|r| r.list(|f| f.ty()))?,
                repr: self.repr()?,
                hides_niche: self.bool()?,
            }),
            1 => Declaration::Impl(Impl {
                trait_id: self.u64()?,
                generics: self.generics()?,
                parts: self.indices()?,
                constants: self.list(|r| {
                    Ok(match r.byte()? {
                        0 => ImplConstant::InStatic(r.u64()?),
                        1 => ImplConstant::Forwarded(r.u32()?, r.u64()?, r.u32()?),
                        2 => ImplConstant::ConstParameter(r.u32()?),
                        tag => return Err(format!("ImplConstant tag {tag}")),
                    })
                })?,
                methods: self.list(|r| Ok(Method { function: r.u64()?, arguments: r.indices()? }))?,
            }),
            2 => Declaration::ThreadLocal(ThreadLocal { terms: self.terms()?, ty: self.ty()? }),
            3 => Declaration::Static(Static {
                id: self.u64()?,
                terms: self.terms()?,
                ty: self.ty()?,
                initial: self.constant()?,
                writable: self.bool()?,
            }),
            tag => return Err(format!("Declaration tag {tag}")),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn whole_program_file(main: ItemId) -> Vec<u8> {
        whole_program_file_with_steps(main, None)
    }

    fn whole_program_file_with_steps(main: ItemId, steps: Option<&[ItemId]>) -> Vec<u8> {
        let mut payload = Vec::new();
        payload.extend_from_slice(&64u32.to_le_bytes());
        payload.extend_from_slice(&main.to_le_bytes());
        payload.extend_from_slice(&[2, 0, 0, 0, 0]);
        payload.push(1);
        payload.extend_from_slice(&5u64.to_le_bytes());
        payload.extend_from_slice(b"hints");
        payload.extend_from_slice(&0u64.to_le_bytes());
        if let Some(steps) = steps {
            payload.push(steps.len() as u8);
            for step in steps {
                payload.extend_from_slice(&step.to_le_bytes());
            }
        }
        let checksum = crate::encode::checksum(&payload);
        payload.extend_from_slice(&checksum.to_le_bytes());
        payload
    }

    #[test]
    fn reads_main_and_crates() {
        let whole = whole_program(&whole_program_file(0x1234)).unwrap();
        assert_eq!(whole.main, 0x1234);
        assert_eq!(whole.crates.len(), 2);
        assert!(whole.steps.is_empty());
    }

    #[test]
    fn reads_the_claims_steps_after_the_hints() {
        let whole = whole_program(&whole_program_file_with_steps(0x1234, Some(&[0x55, 0x66]))).unwrap();
        assert_eq!(whole.crates.len(), 2);
        assert_eq!(whole.steps, vec![0x55, 0x66]);
    }

    #[test]
    fn refuses_a_changed_byte() {
        let mut file = whole_program_file(0x1234);
        file[5] ^= 1;
        assert!(whole_program(&file).is_err());
    }
}
