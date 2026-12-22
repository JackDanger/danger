use crate::mir::*;
use crate::program::item_id;

const PAIR: ItemId = 6131031293254680128;

struct Builder {
    terms: Vec<Term>,
    variables: Vec<Ty>,
    scopes: Vec<Vec<Statement>>,
}

impl Builder {
    fn new() -> Self {
        Builder { terms: Vec::new(), variables: Vec::new(), scopes: vec![Vec::new()] }
    }

    fn term(&mut self, term: Term) -> Ty {
        let index = match self.terms.iter().position(|known| format!("{known:?}") == format!("{term:?}")) {
            Some(index) => index,
            None => {
                self.terms.push(term);
                self.terms.len() - 1
            }
        };
        Ty::Term(index as u32)
    }

    fn simd(&mut self, lane: Ty, count: u32) -> Ty {
        self.term(Term::FixedSimd(lane, count))
    }

    fn array(&mut self, element: Ty, count: u64) -> Ty {
        self.term(Term::FixedArray(element, count))
    }

    fn local(&mut self, ty: Ty) -> Local {
        self.variables.push(ty);
        (self.variables.len() - 1) as Local
    }

    fn push(&mut self, statement: Statement) {
        self.scopes.last_mut().unwrap().push(statement);
    }

    fn assign(&mut self, ty: Ty, rvalue: Rvalue) -> Local {
        let local = self.local(ty);
        self.push(Statement::Assign(local, rvalue));
        local
    }

    fn vector(&mut self, ty: Ty, op: VectorOp) -> Local {
        let local = self.local(ty);
        self.push(Statement::Vector(local, op));
        local
    }

    fn with_storage(&mut self, ty: Ty, fill: impl FnOnce(&mut Builder, Local)) {
        let pointer = self.local(Ty::NonNull);
        self.scopes.push(Vec::new());
        fill(self, pointer);
        let body = self.scopes.pop().unwrap();
        self.push(Statement::WithStorage(pointer, ty, body));
    }

    fn array_of(&mut self, element: Ty, values: &[u128]) -> (Ty, Local) {
        let ty = self.array(element, values.len() as u64);
        let operands = values.iter().map(|&value| Operand::Constant(element, value)).collect();
        (ty, self.assign(ty, Rvalue::Construct(ty, 0, operands)))
    }

    fn vector_of(&mut self, lane: Ty, values: &[u128]) -> (Ty, Local) {
        let (_, array) = self.array_of(lane, values);
        let ty = self.simd(lane, values.len() as u32);
        (ty, self.vector(ty, VectorOp::FromArray(Operand::Copy(array))))
    }

    fn write_bytes(&mut self, pointer: Local, size: u64) {
        let written = self.local(Ty::Int(IntTy::I64));
        self.push(Statement::Assign(
            written,
            Rvalue::Intrinsic(
                Intrinsic::SystemCall("write".into()),
                vec![
                    Operand::Constant(Ty::Int(IntTy::U32), 1),
                    Operand::Copy(pointer),
                    Operand::Constant(Ty::Usize, size as u128),
                ],
            ),
        ));
    }

    fn show(&mut self, ty: Ty, value: Local, size: u64) {
        self.with_storage(ty, |b, pointer| {
            b.push(Statement::Store(whole(pointer, ty), Operand::Copy(value)));
            b.write_bytes(pointer, size);
        });
    }

    fn function(self) -> Function {
        let mut scopes = self.scopes;
        let mut body = scopes.pop().unwrap();
        body.push(Statement::Return(Operand::Constant(Ty::Int(IntTy::U8), 0)));
        Function {
            generics: Generics { parameter_count: 0, terms: self.terms },
            parameters: Vec::new(),
            result: Ty::Int(IntTy::U8),
            variables: self.variables,
            entry: Entry::Start,
            body,
        }
    }
}

fn whole(pointer: Local, ty: Ty) -> Place {
    Place { pointer: Operand::Copy(pointer), ty, projections: Vec::new() }
}

fn element(pointer: Local, ty: Ty, index: u64) -> Place {
    Place {
        pointer: Operand::Copy(pointer),
        ty,
        projections: vec![Projection::Element(Operand::Constant(Ty::Usize, index as u128))],
    }
}

fn bit_operations(b: &mut Builder) {
    let cases: [(IntTy, u128, u128); 6] = [
        (IntTy::U8, 0b1011_0110, 0b0101_1100),
        (IntTy::U32, 0xdead_beef, 0x0ff0_f00f),
        (IntTy::U64, 0x0123_4567_89ab_cdef, 0xf0f0_0ff0_aa55_33cc),
        (IntTy::U64, u64::MAX as u128, 0x8000_0000_0000_0001),
        (IntTy::U128, 0x1234_5678_9abc_def0_0fed_cba9_8765_4321, 0xffff_0000_ffff_0000_00ff_00ff_00ff_00ff),
        (IntTy::U128, u128::MAX, 1 << 127 | 3),
    ];
    for (int, x, y) in cases {
        let ty = Ty::Int(int);
        let size = int_size(int);
        for op in [BinaryOp::BitDeposit, BinaryOp::BitExtract, BinaryOp::CarrylessMul] {
            let result = b.assign(ty, Rvalue::Binary(op, ty, Operand::Constant(ty, x), Operand::Constant(ty, y)));
            b.show(ty, result, size);
        }
    }
    for (int, x, y) in [(IntTy::U64, 0x8765_4321_0fed_cba9u128, 0xffff_ffff_0000_0003u128), (IntTy::U32, 0xffff_ffff, 0x8000_0001)] {
        let lane = Ty::Int(int);
        let lane_index = b.term(Term::Type(lane));
        let Ty::Term(lane_index) = lane_index else { unreachable!() };
        let pair = b.term(Term::Named(PAIR, vec![lane_index, lane_index]));
        let product = b.assign(
            pair,
            Rvalue::Intrinsic(Intrinsic::Wide(WideOp::WideningCarrylessMul, pair), vec![Operand::Constant(lane, x), Operand::Constant(lane, y)]),
        );
        for field in 0..2 {
            let half = b.assign(lane, Rvalue::Extract(Operand::Copy(product), 0, field));
            b.show(lane, half, int_size(int));
        }
    }
}

fn lane_operations(b: &mut Builder) {
    let u32_ty = Ty::Int(IntTy::U32);
    let u8_ty = Ty::Int(IntTy::U8);
    let (quad, a) = b.vector_of(u32_ty, &[1, 2, 3, 4]);
    let (_, other) = b.vector_of(u32_ty, &[10, 20, 30, 40]);

    let folded = b.vector(u32_ty, VectorOp::Fold(BinaryOp::Add(Mode::Wrapping), Operand::Constant(u32_ty, 5), Operand::Copy(a)));
    b.show(u32_ty, folded, 4);
    let picked = b.vector(u32_ty, VectorOp::GetLane(Operand::Copy(other), Operand::Constant(Ty::Usize, 2)));
    b.show(u32_ty, picked, 4);
    let replaced = b.vector(quad, VectorOp::SetLane(Operand::Copy(a), Operand::Constant(Ty::Usize, 1), Operand::Constant(u32_ty, 99)));
    b.show(quad, replaced, 16);
    let (_, order) = b.vector_of(u32_ty, &[7, 0, 5, 2]);
    let shuffled = b.vector(quad, VectorOp::ShuffleBy(Operand::Copy(a), Operand::Copy(other), Operand::Copy(order)));
    b.show(quad, shuffled, 16);

    let (octet, table) = b.vector_of(u8_ty, &[11, 12, 13, 14, 15, 16, 17, 18]);
    let (_, indices) = b.vector_of(u8_ty, &[1, 0, 3, 2, 0, 1, 9, 1]);
    for block in [Some(2), Some(4), None] {
        let swizzled = b.vector(octet, VectorOp::Swizzle(block, Operand::Copy(table), Operand::Copy(indices)));
        b.show(octet, swizzled, 8);
    }

    let (array_ty, _) = b.array_of(u32_ty, &[0, 0, 0, 0]);
    let (_, stored) = b.array_of(u32_ty, &[100, 200, 300, 400]);
    b.with_storage(array_ty, |b, memory| {
        b.push(Statement::Store(whole(memory, array_ty), Operand::Copy(stored)));
        let loaded = b.vector(
            quad,
            VectorOp::MaskedLoad(Mask::FirstLanes(Operand::Constant(Ty::Usize, 3)), Operand::Copy(memory), Operand::Copy(a)),
        );
        b.show(quad, loaded, 16);
        let unit = b.local(Ty::Unit);
        b.push(Statement::Vector(
            unit,
            VectorOp::MaskedStore(Mask::SetBits(Operand::Constant(u8_ty, 0b1010)), Operand::Copy(memory), Operand::Copy(other)),
        ));
        b.write_bytes(memory, 16);

        let pointer_array = b.array(Ty::NonNull, 4);
        let mut pointers = Vec::new();
        for index in [3, 1, 0, 2] {
            pointers.push(Operand::Copy(b.assign(Ty::NonNull, Rvalue::AddressOf(element(memory, array_ty, index)))));
        }
        let pointer_list = b.assign(pointer_array, Rvalue::Construct(pointer_array, 0, pointers));
        let pointer_ty = b.simd(Ty::NonNull, 4);
        let addresses = b.vector(pointer_ty, VectorOp::FromArray(Operand::Copy(pointer_list)));
        let (_, chosen) = b.vector_of(Ty::Bool, &[1, 0, 1, 1]);
        let gathered = b.vector(
            quad,
            VectorOp::Gather(Mask::TrueLanes(Operand::Copy(chosen)), Operand::Copy(addresses), Operand::Copy(a)),
        );
        b.show(quad, gathered, 16);
        let (_, signs) = b.vector_of(u32_ty, &[0xffff_ffff, 0, 0x8000_0005, 7]);
        let unit = b.local(Ty::Unit);
        b.push(Statement::Vector(
            unit,
            VectorOp::Scatter(Mask::TopBits(Operand::Copy(signs)), Operand::Copy(addresses), Operand::Copy(a)),
        ));
        b.write_bytes(memory, 16);
    });

    let (octuple, state) = b.vector_of(u32_ty, &[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]);
    let (_, sums) = b.vector_of(u32_ty, &[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5]);
    let rounds = b.vector(octuple, VectorOp::Sha256Rounds(Operand::Copy(state), Operand::Copy(sums)));
    b.show(octuple, rounds, 32);
    let words: Vec<u128> = (0..16u128).map(|i| i.wrapping_mul(0x9e37_79b9) & 0xffff_ffff).collect();
    let (_, words) = b.vector_of(u32_ty, &words);
    let schedule = b.vector(quad, VectorOp::Sha256Schedule(Operand::Copy(words)));
    b.show(quad, schedule, 16);
}

fn int_size(int: IntTy) -> u64 {
    match int {
        IntTy::U8 | IntTy::I8 => 1,
        IntTy::U16 | IntTy::I16 => 2,
        IntTy::U32 | IntTy::I32 => 4,
        IntTy::U64 | IntTy::I64 => 8,
        IntTy::U128 | IntTy::I128 => 16,
    }
}

pub fn program(crate_name: &str) -> Vec<(ItemId, String, Function)> {
    let mut builder = Builder::new();
    bit_operations(&mut builder);
    lane_operations(&mut builder);
    vec![(item_id(&[crate_name, "main"]), format!("{crate_name}::main"), builder.function())]
}
