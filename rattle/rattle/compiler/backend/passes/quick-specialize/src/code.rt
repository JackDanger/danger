// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function as a flat list of instructions, with MIR's structured control flow.
//!
//! A *value* is the position of the instruction that gives it, or a constant. It never changes. A
//! *variable* holds a value from a `Set` to a `Get`. A place is a chain of addresses, one for each
//! step.

ghost {
  from Rattle.specializer.specs.Internal.Building use
    AddsConstant, HasBits, HasConstant, IsNewStore, row_of
};
ghost {
  from Rattle.specializer.specs.Internal.Tables use
    flags_of, has_flag, names_place, op_of, tables_of
};
ghost { from Rattle.specializer.types use code-Op as Kind };
ghost { from Rattle.specializer_rules.specs.Moves use HasArms, arm_of };
ghost { from RattleLemmas.Options use MatchOption };

use crate::table::{EMPTY, NONE, Span, Table};
use crate::terms::TermId;
use limits::HUGE_BLOCK_BYTES;
use mir::{AbortKind, BinaryOp, Body, UnaryOp};

pub type Value = u32;

/// A value with this bit is an index into `constants`.
pub const CONSTANT: u32 = 1 << 31;

pub const UNIT_VALUE: Value = CONSTANT;

/// As a place's type, it means the type that its address reaches.
pub const REACHED: TermId = u32::MAX - 1;

/// What a `Store` has for its type. Any other number says that the place may be at any address.
pub const ALIGNED: u32 = 0;

pub const UNALIGNED: u32 = 1;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Op {
    Nothing,
    /// Parameter number `a`.
    Parameter,
    /// A constant that is wide or has a generic type. Its halves are the constants `a` and `b`.
    Literal,
    /// Of the term `c`.
    SizeOf,
    AlignOf,
    ConstValue,

    /// Variable `c`.
    Get,
    Set,

    // The operands are `a` and `b`, and `c` is their type.
    Unary(UnaryOp),
    Binary(BinaryOp),
    Cast,
    TruncatingCast,
    Addr,
    WithAddr,

    /// Variant `c`, from the list at `a` of `b` values.
    Construct,
    /// `b` has the variant and the index, as in `Field`.
    Extract,
    VariantOf,

    // `a` points to a `c`. The first three give the address of a `ty`.
    Field,
    Element,
    Further,
    Load,
    VariantAt,
    Store,

    /// The instance `c`, with a list as in `Construct`.
    Call,
    /// Any other leaf, which is number `c` of the `others`. Its list is followed by its terms.
    Other,

    /// It has room for a `c`.
    Storage,
    EndStorage,
    Block,
    /// Like `EndLoop` and `Exit`, it has its opener's position in `c`.
    EndBlock,
    Loop,
    EndLoop,
    /// It tests `a`. Its `b` arms have their keys in `arms`, from `c` on.
    Switch,
    /// Like `EndSwitch`, it has the switch's position in `c`.
    Case,
    EndSwitch,

    Exit,
    Return,
    Abort(AbortKind),
    Unreachable,
}

#[derive(Clone, Copy)]
pub struct Instruction {
    pub op: Op,
    pub flags: u8,
    pub ty: TermId,
    pub a: u32,
    pub b: u32,
    pub c: u32,
}

const ROWS_IN_HUGE_BLOCK: usize = HUGE_BLOCK_BYTES / size_of::<Instruction>();

// An instruction's flags follow from its operation. The decoder may add `PURE` and `FOLDS`.
pub const READS_A: u8 = 1;

pub const READS_B: u8 = 2;

pub const READS_LIST: u8 = 4;

/// It can be dropped if its value isn't used.
pub const PURE: u8 = 8;

pub const CLOSES: u8 = 16;

/// `a` is the address of a place.
pub const ACCESS: u8 = 32;

pub const OPENS: u8 = 64;

/// Only the next step of its place reads this address.
pub const FOLDS: u8 = 128;

#[inline(always)]
#[total]
pub fn instruction(op: Op, ty: TermId, a: u32, b: u32, c: u32) -> Instruction
    ensures { result ≡ row_of op (flags_of (op_of op)) ty a b c }
{
    let flags = match op {
        Op::Nothing
        | Op::Parameter
        | Op::Literal
        | Op::SizeOf
        | Op::AlignOf
        | Op::ConstValue
        | Op::Get => PURE,
        Op::Unary(_) | Op::Cast | Op::TruncatingCast | Op::Addr | Op::Extract | Op::VariantOf => {
            PURE | READS_A
        }
        Op::Binary(_) | Op::WithAddr => PURE | READS_A | READS_B,
        Op::Construct => PURE | READS_LIST,
        Op::Field => PURE | READS_A | ACCESS,
        Op::Element | Op::Further => PURE | READS_A | READS_B | ACCESS,
        Op::Load | Op::VariantAt => PURE | READS_A | ACCESS,
        Op::Store => READS_A | READS_B | ACCESS,
        Op::Set | Op::Return => READS_A,
        Op::Call | Op::Other => READS_LIST,
        Op::Storage | Op::Block | Op::Loop => OPENS,
        Op::Switch => OPENS | READS_A,
        Op::EndStorage | Op::EndBlock | Op::EndLoop | Op::EndSwitch => CLOSES,
        Op::Case => OPENS | CLOSES,
        Op::Exit | Op::Abort(_) | Op::Unreachable => 0,
    };
    Instruction {
        op,
        flags,
        ty,
        a,
        b,
        c,
    }
}

#[inline(always)]
#[total]
pub fn marker(op: Op, c: u32) -> Instruction
    ensures { result ≡ row_of op (flags_of (op_of op)) 0 0 0 c }
{
    instruction(op, 0, 0, 0, c)
}

impl Instruction {
    #[inline(always)]
    #[total]
    pub fn has(self, flags: u8) -> bool
        ensures { result ≡ has_flag self flags }
    {
        self.flags & flags != 0
    }

    /// It is a step of a place.
    #[inline(always)]
    #[total]
    pub fn is_address(self) -> bool
        ensures { result ≡ names_place self }
    {
        matches!(self.op, Op::Field | Op::Element | Op::Further)
    }

    #[inline(always)]
    #[total]
    pub fn list(self) -> Span
        ensures { (result.start ≡ self.a) × (result.len ≡ self.b) }
    {
        Span {
            start: self.a,
            len: self.b,
        }
    }
}

/// A function in the `Store`.
#[derive(Clone, Copy)]
pub struct Code {
    /// The parameters come first.
    pub instructions: Span,
    /// Their types, in `lists`.
    pub variables: Span,
    /// Its terms and its callees, in `lists`.
    pub terms: Span,
    /// Which of those have to be types, since locals have them.
    pub types: Span,
    pub parameter_count: u32,
    pub result: TermId,
    /// About how many statements it is.
    pub size: u32,
    pub has_loop: bool,
    /// Whether it has a `Return` that isn't its last step.
    pub returns_early: bool,
    /// Whether it may wait on a futex.
    pub sleeps: bool,
    /// Whether it may ask for pages, a thread or a late table. No function does both.
    pub asks: bool,
}

pub const NO_CODE: Code = Code {
    instructions: EMPTY,
    variables: EMPTY,
    terms: EMPTY,
    types: EMPTY,
    parameter_count: 0,
    result: 0,
    size: 0,
    has_loop: false,
    returns_early: false,
    sleeps: false,
    asks: false,
};

#[derive(Clone, Copy)]
pub struct Constant {
    pub bits: u64,
    pub ty: TermId,
    /// The type that it is known to be the size of.
    pub size_of: TermId,
}

/// A leaf that is only copied.
#[derive(Drop)]
pub struct Other<'a> {
    /// It is the first statement of this.
    pub statement: Body<'a>,
    pub term_count: u32,
}

/// The instructions, and everything that they refer to.
#[derive(Drop)]
pub struct Store<'a> {
    pub instructions: Table<Instruction>,
    pub lists: Table<u32>,
    pub constants: Table<Constant>,
    /// Spans of `keys`. A switch's last arm has none.
    pub arms: Table<Span>,
    pub keys: Table<u128>,
    pub others: Vec<Other<'a>>,
}

/// How many instructions there is room for at first.
const ROOM: usize = 4096;

/// Where the arms of a `Cond` are.
pub const COND: u32 = 0;

impl<'a> Store<'a> {
    #[never_panics]
    pub fn new() -> Self
        ensures { IsNewStore result }
    {
        let mut store = Store {
            instructions: Table::with_capacity(ROOM),
            lists: Table::with_capacity(ROOM),
            constants: Table::with_capacity(ROOM / 4),
            arms: Table::new(),
            keys: Table::new(),
            others: Vec::new(),
        };
        store.instructions.leap_to(ROWS_IN_HUGE_BLOCK);
        store.constants.push(Constant {
            bits: 0,
            ty: 0,
            size_of: NONE,
        });
        store.keys.push(1);
        store.arms.push(Span { start: 0, len: 1 });
        store.arms.push(Span { start: 0, len: 0 });
        store
    }

    #[inline]
    #[never_panics]
    pub fn constant(&mut self, ty: TermId, bits: u64) -> Value
        ensures adds { AddsConstant self.old self.new ty bits result }
        ensures there { HasConstant self.old (2 ^ 31) → HasConstant self.new result }
    {
        if ty == 0 {
            UNIT_VALUE
        } else {
            self.constants.push(Constant {
                bits,
                ty,
                size_of: NONE,
            }) | CONSTANT
        }
    }

    #[inline]
    #[never_panics]
    pub fn bits(&self, value: Value) -> Option<u64>
        requires { HasConstant self.now value }
        ensures { MatchOption result (value < 2 ^ 31) (HasBits self.now value) }
    {
        if value >= CONSTANT {
            Some(self.constants.item(value ^ CONSTANT).bits)
        } else {
            None
        }
    }

    /// How many operands and keys it holds.
    #[never_panics]
    pub fn listed(&self) -> u32 {
        self.lists.len().saturating_add(self.keys.len())
    }

    /// How many an instruction has.
    #[never_panics]
    pub(crate) fn listed_by(&self, it: Instruction) -> u32
        requires { it.op ≡ Kind.Switch → HasArms (tables_of self.now) it.c it.b }
    {
        match it.op {
            Op::Switch => {
                let last = self.arms.later(it.c, it.b - 1);
                last.start.saturating_sub(self.arms.item(it.c).start)
            }
            _ if it.has(READS_LIST) => it.b,
            _ => 0,
        }
    }

    /// Which of a switch's arms a key takes.
    #[never_panics]
    pub(crate) fn arm(&self, switch: Instruction, key: u64) -> u32
        requires { HasArms (tables_of self.now) switch.c switch.b }
        ensures { result ≡ arm_of (tables_of self.now) switch.c switch.b key }
    {
        'arms: for arm in 0..switch.b {
            let keys = self.arms.later(switch.c, arm);
            'keys: for index in 0..keys.len {
                if self.keys.later(keys.start, index) == key as u128 {
                    return arm;
                }
            }
        }
        switch.b - 1
    }
}
