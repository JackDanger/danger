// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An adapter's code. It saves the registers that it was given, and then fills its callee's slots.
//!
//! The stack arguments that it was given are at `r10`, and it saves the registers in the red zone below
//! them. From `rsp` up, its frame has the callee's stack arguments, the result, and a red zone's room.

use crate::classes::Value;
use crate::plan::{FLOAT_REGISTERS, Piece, Plan, Slot, WORD_REGISTERS, aligned};
use assembler::AluOp::{Add, And, Cmp};
use assembler::Instruction::{
    Alu, CallIndirect, Cmov, FromXmm, Lea, Mov, MovAbs, Relative, Ret, SignExtend, Store, ToXmm,
    ZeroExtend,
};
use assembler::Register::{R8, R9, R10, R11, R15, Rax, Rbp, Rcx, Rdi, Rdx, Rsi, Rsp};
use assembler::RelativeOp::{Call, Jump, JumpIf, LoadAddress};
use assembler::Source::{Imm, Mem, Reg};
use assembler::Width::{Bits8, Bits16, Bits32, Bits64};
use assembler::{
    Address, Assembler, Condition, Instruction, Precision, Register, RelativeOp, Source, Xmm,
};
use base::ItemId;
use limits::MAX_TYPE_BYTES;
use object::{Code, Runtime, Symbol};

/// Where the caller wants a large result.
const RESULT_ADDRESS: Address = Address {
    base: Rbp,
    offset: -8,
};

/// The bytes below the return address that a function may use with no frame. An adapter fills them
/// exactly, with `rbp`, the result's address and the fourteen argument registers.
pub const RED_ZONE_BYTES: i32 = 128;

/// Rattle gives a result of up to this many bytes back in these registers.
const MAX_RETURNED: u64 = 56;

const WIDE_RESULT: [Register; 7] = [Rax, Rdx, Rcx, Rsi, Rdi, R8, R9];

const JUMP_BYTES: u32 = 5;

/// An address for an empty slice of any type.
const DANGLING: i32 = 4096;

/// A variadic function needs a bound in `al` on the float registers in use. A direct call may overwrite
/// `al`, so this goes in an import's stub, or just before a call through a pointer.
pub fn bound_floats() -> Instruction {
    Mov(Rax, Imm(FLOAT_REGISTERS as i32))
}

/// Rattle calls this, and it calls a C function, or else its own first argument.
pub fn call(plan: &Plan, callee: Option<ItemId>) -> Option<Code> {
    let mut adapter = Adapter::new(plan, Direction::ToC);
    adapter.save_arguments();
    adapter.open_frame()?;
    adapter.pass_arguments();

    if let Some(id) = callee {
        adapter.refer(Call, Symbol::Function(id));
    } else {
        adapter.read(R11, Slot::Word(0));
        adapter.emit(bound_floats());
        adapter.emit(CallIndirect(R11));
    }
    adapter.finish()
}

/// C calls this, and it calls a Rattle function.
pub fn entry(plan: &Plan, function: ItemId) -> Option<Code> {
    let mut adapter = Adapter::new(plan, Direction::FromC);
    adapter.save_arguments();
    adapter.emit(Relative(LoadAddress(R11), JUMP_BYTES));
    adapter.refer(Jump, crate::enter().symbol());

    adapter.open_frame()?;
    adapter.pass_arguments();
    adapter.refer(Call, Symbol::Function(function));
    adapter.finish()
}

#[derive(Clone, Copy)]
enum Direction {
    ToC,
    FromC,
}

impl Direction {
    /// The caller's slot, and the callee's.
    fn slots(self, piece: Piece) -> (Slot, Slot) {
        match self {
            Direction::ToC => (piece.ours, piece.theirs),
            Direction::FromC => (piece.theirs, piece.ours),
        }
    }

    /// The same, for the address of a large result.
    fn result_addresses(self) -> (Register, Register) {
        match self {
            Direction::ToC => (R11, Rdi),
            Direction::FromC => (Rdi, R11),
        }
    }
}

#[derive(Drop)]
struct Adapter<'a> {
    steps: Vec<Step>,
    plan: &'a Plan,
    direction: Direction,
}

impl<'a> Adapter<'a> {
    fn new(plan: &'a Plan, direction: Direction) -> Self {
        Adapter {
            steps: Vec::new(),
            plan,
            direction,
        }
    }

    fn emit(&mut self, instruction: Instruction) {
        self.steps.push(Step::Emit(instruction));
    }

    fn refer(&mut self, op: RelativeOp, symbol: Symbol) {
        self.steps.push(Step::Refer(op, symbol));
    }

    /// Where the frame holds a large result. Each side may need more of a result's place than the
    /// other gives: C its alignment, and Rattle its padding.
    fn result_offset(&self) -> u64 {
        let (ours, theirs) = self.plan.arguments.stack_bytes();
        match self.direction {
            Direction::ToC => aligned(theirs),
            Direction::FromC => aligned(ours),
        }
    }

    fn open_frame(&mut self) -> Option<()> {
        let result_end = self
            .result_offset()
            .saturating_add(aligned(self.plan.returned.size));
        let size = result_end.saturating_add(RED_ZONE_BYTES as u64);
        let (_, theirs) = self.plan.arguments.stack_bytes();
        if size > MAX_TYPE_BYTES || theirs > MAX_TYPE_BYTES {
            return None;
        }

        self.emit(Store(Bits64, at(Rsp, -8), Rbp));
        self.emit(Lea(Rbp, at(Rsp, -8)));
        self.emit(MovAbs(Rax, size.wrapping_neg()));
        self.emit(Alu(Add, Rax, Reg(Rsp)));
        self.emit(Alu(And, Rax, Imm(-16)));

        // This is signed, so it also catches a frame that would start below address 0.
        self.emit(Alu(Cmp, Rax, Reg(R15)));
        self.refer(JumpIf(Condition::Less), Symbol::Runtime(Runtime::Overflow));
        self.emit(Mov(Rsp, Reg(Rax)));
        Some(())
    }

    /// The first word may be a callee or a result's address, which no piece names.
    fn save_arguments(&mut self) {
        let plan = self.plan;
        self.emit(Lea(R10, at(Rsp, 8)));
        self.save(Slot::Word(0), Rdi);
        for &piece in plan.arguments.as_slice() {
            let (from, _) = self.direction.slots(piece);
            self.save(from, argument_register(from));
        }
    }

    fn pass_arguments(&mut self) {
        let (plan, (given, wanted)) = (self.plan, self.direction.result_addresses());
        if plan.returned.is_large() {
            self.read(Rdi, Slot::Word(0));
            self.emit(Store(Bits64, RESULT_ADDRESS, given));
        }

        // A copy takes argument registers, so these come before any is filled.
        'copy: for &piece in plan.arguments.as_slice() {
            self.copy_if_large(piece);
        }
        'pass: for &piece in plan.arguments.as_slice() {
            self.pass(piece);
        }

        if plan.returned.is_large() {
            self.point(wanted, Rsp, self.result_offset());
        }
    }

    fn copy_if_large(&mut self, piece: Piece) {
        if let (Direction::ToC, Slot::Stack(offset)) = (self.direction, piece.theirs)
            && piece.value.is_large()
        {
            self.read(Rsi, piece.ours);
            self.point(Rdi, Rsp, offset);
            self.copy(piece.value.size);
            self.emit(Lea(R10, at(Rbp, 16)));
        }
    }

    fn pass(&mut self, piece: Piece) {
        let (from, to) = self.direction.slots(piece);
        let carrier = argument_register(to);
        match self.direction {
            _ if !piece.value.is_large() => self.load(carrier, from, piece.value),
            Direction::FromC => {
                let value = self.home(from, carrier);
                self.emit(Lea(carrier, value));
            }
            Direction::ToC => return,
        }
        if piece.value.starts_slice && matches!(self.direction, Direction::FromC) {
            self.emit(Mov(R11, Imm(DANGLING)));
            self.emit(Alu(Cmp, carrier, Imm(0)));
            self.emit(Cmov(Condition::Equal, carrier, R11));
        }
        self.deliver(to, carrier);
    }

    fn finish(mut self) -> Option<Code> {
        if self.plan.returned.is_large() {
            self.return_in_memory();
        } else {
            self.return_in_registers();
        }

        self.emit(Lea(Rsp, at(Rbp, 8)));
        self.emit(Mov(Rbp, Mem(at(Rbp, 0))));
        self.emit(Ret);
        assemble(&self.steps)
    }

    fn return_in_memory(&mut self) {
        if self.plan.returned.size <= MAX_RETURNED {
            self.move_wide_result();
            if let Direction::ToC = self.direction {
                return;
            }
        }
        self.point(Rsi, Rsp, self.result_offset());
        self.emit(Mov(Rdi, Mem(RESULT_ADDRESS)));
        self.copy(self.plan.returned.size);
        self.emit(Mov(Rax, Mem(RESULT_ADDRESS)));
    }

    /// Between the frame, where C has the result, and the registers, where Rattle has it.
    fn move_wide_result(&mut self) {
        self.point(R11, Rsp, self.result_offset());
        for index in 0..7 {
            let (register, word) = (WIDE_RESULT[index], at(R11, 8 * index as i32));
            match self.direction {
                _ if self.plan.returned.size <= 8 * index as u64 => {}
                Direction::ToC => self.emit(Mov(register, Mem(word))),
                Direction::FromC => self.emit(Store(Bits64, word, register)),
            }
        }
    }

    fn return_in_registers(&mut self) {
        let plan = self.plan;
        self.emit(Lea(R10, at(Rbp, 16)));
        'save: for &piece in plan.results.as_slice() {
            let (_, from) = self.direction.slots(piece);
            self.save(from, result_register(from));
        }
        'give: for &piece in plan.results.as_slice() {
            let (to, from) = self.direction.slots(piece);
            self.load(result_register(to), from, piece.value);
            self.deliver(to, result_register(to));
        }
    }

    fn save(&mut self, slot: Slot, carrier: Register) {
        match slot {
            Slot::Word(index) => self.emit(Store(Bits64, saved_word(index), carrier)),
            Slot::Float(index) => {
                self.emit(FromXmm(Precision::Double, carrier, xmm(index)));
                self.emit(Store(Bits64, saved_float(index), carrier));
            }
            Slot::Stack(_) => {}
        }
    }

    /// Where a word that the adapter was given lies, once it is saved. This may set `scratch`.
    fn home(&mut self, slot: Slot, scratch: Register) -> Address {
        match slot {
            Slot::Word(index) => saved_word(index),
            Slot::Float(index) => saved_float(index),
            Slot::Stack(offset) => self.past(R10, offset, scratch),
        }
    }

    fn read(&mut self, to: Register, slot: Slot) {
        let word = self.home(slot, to);
        self.emit(Mov(to, Mem(word)));
    }

    /// Some compilers expect a narrow number to be extended, and others leave any bits above it.
    fn load(&mut self, to: Register, slot: Slot, value: Value) {
        self.read(to, slot);
        let width = match value.size {
            _ if value.is_bool => return self.emit(Alu(And, to, Imm(1))),
            1 => Bits8,
            2 => Bits16,
            4 => Bits32,
            _ => return,
        };
        self.emit(if value.is_signed {
            SignExtend(to, width)
        } else {
            ZeroExtend(to, width)
        });
    }

    fn deliver(&mut self, slot: Slot, carrier: Register) {
        match slot {
            Slot::Word(_) => {}
            Slot::Float(index) => self.emit(ToXmm(xmm(index), carrier)),
            Slot::Stack(offset) => {
                let word = self.past(Rsp, offset, R11);
                self.emit(Store(Bits64, word, carrier));
            }
        }
    }

    /// From `rsi` to `rdi`.
    fn copy(&mut self, size: u64) {
        if let Imm(small) = self.number(size, Rdx) {
            self.emit(Mov(Rdx, Imm(small)));
        }
        self.refer(Call, Symbol::Runtime(Runtime::Copy));
    }

    /// It goes in `scratch` if an instruction can't hold it.
    fn number(&mut self, value: u64, scratch: Register) -> Source {
        if let Ok(small) = i32::try_from(value) {
            return Imm(small);
        }
        self.emit(MovAbs(scratch, value));
        Reg(scratch)
    }

    /// The address `offset` bytes past `base`, which goes in `scratch` if it is too far.
    fn past(&mut self, base: Register, offset: u64, scratch: Register) -> Address {
        if let Imm(small) = self.number(offset, scratch) {
            return at(base, small);
        }
        self.emit(Alu(Add, scratch, Reg(base)));
        at(scratch, 0)
    }

    fn point(&mut self, to: Register, base: Register, offset: u64) {
        let address = self.past(base, offset, to);
        self.emit(Lea(to, address));
    }
}

#[derive(Clone, Copy)]
enum Step {
    Emit(Instruction),
    Refer(RelativeOp, Symbol),
}

fn assemble(steps: &[Step]) -> Option<Code> {
    let mut asm = Assembler::new();
    for &step in steps {
        match step {
            Step::Emit(instruction) => asm.emit(instruction),
            Step::Refer(op, symbol) => asm.refer(op, symbol),
        }
    }
    asm.finish().ok()
}

fn saved_word(index: u8) -> Address {
    at(R10, -32 - 8 * index as i32)
}

fn saved_float(index: u8) -> Address {
    at(R10, -32 - 8 * (WORD_REGISTERS as i32 + index as i32))
}

/// The slot's own register, or one that carries its word.
fn argument_register(slot: Slot) -> Register {
    match slot {
        Slot::Word(0) => Rdi,
        Slot::Word(1) => Rsi,
        Slot::Word(2) => Rdx,
        Slot::Word(3) => Rcx,
        Slot::Word(4) => R8,
        Slot::Word(_) => R9,
        Slot::Float(_) | Slot::Stack(_) => Rax,
    }
}

fn result_register(slot: Slot) -> Register {
    match slot {
        Slot::Word(0) => Rax,
        Slot::Word(_) => Rdx,
        Slot::Float(_) | Slot::Stack(_) => Rcx,
    }
}

fn xmm(index: u8) -> Xmm {
    match index {
        0 => Xmm::Xmm0,
        1 => Xmm::Xmm1,
        2 => Xmm::Xmm2,
        3 => Xmm::Xmm3,
        4 => Xmm::Xmm4,
        5 => Xmm::Xmm5,
        6 => Xmm::Xmm6,
        _ => Xmm::Xmm7,
    }
}

fn at(base: Register, offset: i32) -> Address {
    Address { base, offset }
}
