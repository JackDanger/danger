// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Encodes instructions. Jumps are left out until the end, when each gets its shortest form.

ghost { from Rattle.flat.specs.Internal.Writing.Finished use before_of, resumes };
ghost {
  from Rattle.flat.specs.Internal.Writing.Forms use IsOperand, IsSize, IsWidth, rm_of, signed
};
ghost {
  from Rattle.flat.specs.Internal.Writing.Ordered use
    Aims, AreAimed, AreBetween, AreEnclosed, AreInOrder, AreReached, AreWithin, FollowAtMost
};
ghost { from Rattle.flat_machine.specs.Lines use IsEncoded };
ghost { from Rattle.object.specs.Code use width };
ghost { use Rattle.parts.specs.Lay };
ghost { from Rattle.parts.specs.Lay use lay_disp, lay_rm, little, mode_of, optionally };
ghost { from Rattle.parts.specs.Spells use Encodable, bytes_of };
ghost { from Rattle.parts.specs.Table use Fit, needs_rex };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

pub mod control;
mod finish;
pub mod floats;
mod outline;
mod routes;
pub mod vectors;
pub mod words;

use crate::table::Table;
use flat_ir::*;
use limits::MAX_OFFSET;
use object::{Code, Field, Symbol};
use x64::Inst;
use x64_encode::MAX_LENGTH;

pub const ALWAYS: u8 = 16;

/// The same in a table, where each jump has five bytes.
pub const ENTRY: u8 = 17;

pub const NO_INDEX: u8 = RSP;

/// As a scale, it means the base register itself.
pub const DIRECT: u8 = 4;

#[derive(Clone, Copy)]
pub struct Rm {
    pub base: u8,
    pub index: u8,
    pub scale: u8,
    pub offset: u32,
}

#[inline(always)]
#[total]
pub fn direct(register: u8) -> Rm
    ensures { result ≡ record { base = register % 16; index = 4; scale = 4; offset = 0 } }
{
    Rm {
        base: register % 16,
        index: NO_INDEX,
        scale: DIRECT,
        offset: 0,
    }
}

#[inline(always)]
#[total]
pub fn memory(base: u8, offset: u32) -> Rm
    ensures { result ≡ record { base = base; index = 4; scale = 0; offset = offset } }
{
    Rm {
        base,
        index: NO_INDEX,
        scale: 0,
        offset,
    }
}

/// A place in the code: so many bytes, and so many jumps.
#[derive(Clone, Copy)]
struct Point {
    bytes: usize,
    jumps: u32,
}

const UNUSED: Point = Point {
    bytes: NONE as usize,
    jumps: 0,
};

#[derive(Clone, Copy)]
struct Jump {
    bytes: usize,
    label: Label,
    condition: u8,
    /// The size of the jumps before it.
    before: u32,
}

/// A relocation, before the jumps have their sizes.
#[derive(Clone, Copy)]
struct Reference {
    start: Point,
    field: Field,
    target: Symbol,
}

#[derive(Drop)]
pub struct Encoder {
    bytes: Vec<u8>,
    jumps: Table<Jump>,
    labels: Table<Point>,
    references: Table<Reference>,
    /// The code with its jumps.
    whole: Vec<u8>,
    routes: routes::Routes,
    /// The jumps that end code that is seldom run.
    rare: Table<u32>,
    outline: outline::Outline,
    ghost starts: { before_of jumps 0 ≡ 0 },
    ghost in_order: { AreInOrder jumps (length jumps) (length bytes) (length labels) },
    ghost follow: { FollowAtMost labels (length jumps) },
    ghost reached: { AreReached labels (length bytes) },
    ghost aimed: { AreAimed jumps labels (length jumps) (length bytes) },
    ghost within: { AreWithin references (length bytes) (length jumps) },
    ghost between: { AreBetween labels jumps },
    ghost enclosed: { AreEnclosed references jumps },
}

impl Encoder {
    ghost { from Rattle.flat.specs.Internal.Writing.Bytes use Puts, Refers, laid, laid_in_opcode };
    ghost { from Rattle.flat.specs.Written use Binds, IsClear, Jumps, Spells, is_used };

    pub fn new() -> Encoder {
        Encoder {
            bytes: Vec::new(),
            jumps: Table::new(),
            labels: Table::new(),
            references: Table::new(),
            whole: Vec::new(),
            routes: routes::Routes::new(),
            rare: Table::new(),
            outline: outline::Outline::new(),
        }
    }

    pub fn is_empty(&self) -> bool
        ensures { IsTrue result ↔ (length self.now.bytes ≡ 0) }
    {
        self.bytes.is_empty()
    }

    pub fn clear(&mut self)
        ensures { IsClear self.new }
    {
        self.bytes.clear();
        self.jumps.clear();
        self.references.clear();
        self.labels.clear();
        self.rare.clear();
    }

    #[inline(always)]
    fn byte(&mut self, byte: u8)
        ensures { Puts self.old self.new [ byte ] }
    {
        self.bytes.push(byte);
    }

    #[inline(always)]
    fn byte_if(&mut self, is_needed: bool, byte: u8)
        ensures { Puts self.old self.new (optionally is_needed byte []) }
    {
        if is_needed {
            self.byte(byte);
        }
    }

    #[inline(always)]
    fn four(&mut self, number: u32)
        ensures { Puts self.old self.new (little 4 number []) }
    {
        push_four(&mut self.bytes, number);
    }

    /// The opcode's bytes are its prefix, a 1 for the escape `0F`, and itself.
    /// A width of 1 is for an instruction with any byte register.
    #[inline(always)]
    fn op(&mut self, width: u8, opcode: u32, register: u8, rm: Rm)
        ensures {
            IsWidth width × IsOperand rm
            → Puts self.old self.new (laid width opcode (register % 16) (rm_of rm) [])
        }
    {
        self.byte_if(width == 2, 0x66);
        self.byte_if(opcode >> 16 != 0, byte(opcode >> 16));

        let register = register % 16;
        let rex = width / 8 % 2 * 8 + register / 8 * 4 + rm.index / 8 * 2 + rm.base / 8;
        self.byte_if(rex != 0 || names_byte(width, register, rm), 0x40 + rex);
        self.byte_if(opcode / 256 % 2 != 0, 0x0F);
        self.byte(byte(opcode));
        self.operands(register, rm);
    }

    /// By the encoder that has every form, which is slower.
    fn general(&mut self, inst: &Inst)
        requires { Encodable inst.now }
        ensures { Fit inst.now × Puts self.old self.new (bytes_of inst.now) }
    {
        let mut room = [0u8; MAX_LENGTH];
        let end = x64_encode::encode(inst, &mut room, 0);
        for index in 0..end {
            self.byte(room[index]);
        }
    }

    #[inline(always)]
    fn operands(&mut self, register: u8, rm: Rm)
        ensures { IsOperand rm → Puts self.old self.new (lay_rm register (rm_of rm) []) }
    {
        if rm.scale == DIRECT {
            return self.byte(fields(3, register, rm.base));
        }

        let mode = mode(rm);
        let has_index = rm.index != NO_INDEX || rm.base % 8 == 4;
        self.byte(fields(mode, register, if has_index { 4 } else { rm.base }));
        self.byte_if(has_index, fields(rm.scale, rm.index, rm.base));
        self.offset(mode, rm.offset);
    }

    #[inline(always)]
    fn offset(&mut self, mode: u8, offset: u32)
        ensures { mode < 3 → Puts self.old self.new (lay_disp mode (signed offset) []) }
    {
        if mode == 1 {
            self.byte(byte(offset));
        } else if mode == 2 {
            self.four(offset);
        }
    }

    /// An opcode with the register in its low bits.
    #[inline(always)]
    fn with_register(&mut self, width: u8, opcode: u8, register: u8)
        requires { opcode + 7 < 256 }
        ensures {
            IsSize width × (register < 16)
            → Puts self.old self.new (laid_in_opcode width opcode register [])
        }
    {
        let rex = width / 8 % 2 * 8 + register / 8;
        self.byte_if(rex != 0, 0x40 + rex);
        self.byte(opcode + register % 8);
    }

    #[inline(always)]
    fn here(&self) -> Point
        ensures {
            result ≡ record { bytes = length self.now.bytes; jumps = length self.now.jumps }
        }
    {
        Point {
            bytes: self.bytes.len(),
            jumps: self.jumps.len(),
        }
    }

    /// Ends an instruction with four bytes for a distance. The field may start before them.
    fn refer(&mut self, field: Field, target: Symbol)
        requires {
            resumes self.old.jumps (length self.old.jumps) + width field
            ≤ length self.old.bytes + 4
        }
        ensures { Refers self.old self.new field target }
    {
        self.four(0);
        let end = self.here();
        let start = Point {
            bytes: end.bytes - field.width() as usize,
            jumps: end.jumps,
        };
        self.references.push(Reference {
            start,
            field,
            target,
        });
    }

    pub fn jump<level l>(&mut self, condition: u8, label: Label)
    where
        l >= 1,
        logic l
        requires { condition ≤ 17 }
        ensures { Jumps self.old self.new condition label }
    {
        let is_used = self.is_used(label);
        self.jumps.push(Jump {
            bytes: self.bytes.len(),
            label,
            condition,
            before: 0,
        });
        if !is_used {
            aim(&mut self.labels, label, Point { bytes: 0, jumps: 0 });
        }
    }

    /// The same, at the end of code that is seldom run.
    pub fn jump_from_rare<level l>(&mut self, label: Label)
    where
        l >= 1,
        logic l
        ensures { Jumps self.old self.new 16 label }
    {
        self.rare.push(self.jumps.len());
        self.jump(ALWAYS, label);
    }

    #[inline(always)]
    pub fn is_used(&self, label: Label) -> bool
        ensures { result ≡ is_used self.now label }
    {
        label < self.labels.len() && self.labels.item(label).bytes != UNUSED.bytes
    }

    pub fn bind<level l>(&mut self, label: Label)
    where
        l >= 1,
        logic l
        ensures { Binds self.old self.new label }
    {
        let here = self.here();
        aim(&mut self.labels, label, here);
    }

    /// `None` is for code that passes `MAX_OFFSET` if its jumps are long. It uses up the jumps and references.
    pub fn finish<level l>(&mut self) -> Option<Code>
    where
        l >= 1,
        logic l
        ensures encodes {
            IfSome result λ code. (lines : _) → Spells self.old lines → IsEncoded lines code
        }
        ensures is_short { IfSome result λ _. length self.old.bytes < 2 ^ 31 }
        ensures has_bytes { IfSome result λ code. length self.old.bytes ≤ length code.bytes }
    {
        let count = self.jumps.len();
        if self.bytes.len() + 6 * count as usize > MAX_OFFSET as usize {
            return None;
        }
        self.outline.lay(
            &self.bytes,
            &self.jumps,
            &self.labels,
            &self.references,
            &self.rare,
        );
        let laid = &self.outline;
        self.routes
            .find(&laid.jumps, &laid.targets, laid.bytes.len());
        finish::size_jumps(&mut self.routes.jumps, &self.routes.targets, count);
        finish::weave(
            &mut self.whole,
            &laid.bytes,
            &self.routes.jumps,
            &self.routes.targets,
            count,
        );
        let relocations = finish::relocations(&laid.references, &self.routes.jumps);
        self.jumps.clear();
        self.labels.clear();
        self.references.clear();

        let mut bytes = Vec::new();
        bytes.extend_from_slice(&self.whole);
        Some(Code::new(bytes, relocations))
    }
}

/// The table grows to hold the label.
#[inline(always)]
fn aim(labels: &mut Table<Point>, label: Label, point: Point)
    ensures { Aims labels.old labels.new label point }
{
    if label < labels.len() {
        labels.put(label, point);
    } else {
        labels.grow(label, UNUSED);
        labels.push(point);
    }
}

/// Without a REX prefix, some numbers stand for the second byte of a register.
#[inline(always)]
fn names_byte(width: u8, register: u8, rm: Rm) -> bool
    ensures { result ≡ (eqb width 1 && (leb 4 register || needs_rex (rm_of rm))) }
{
    width == 1 && (register >= 4 || rm.scale == DIRECT && rm.base >= 4)
}

/// A ModRM or SIB byte.
#[inline(always)]
fn fields(top: u8, middle: u8, low: u8) -> u8
    ensures { top < 4 → result ≡ Lay.fields top middle low }
{
    top % 4 * 64 + middle % 8 * 8 + low % 8
}

/// 0, 1 or 2, for an offset of no, one or four bytes.
#[inline(always)]
fn mode(rm: Rm) -> u8
    ensures value { result ≡ mode_of rm.base (signed rm.offset) }
    ensures small { result < 3 }
{
    if rm.offset == 0 && rm.base % 8 != 5 {
        0
    } else if rm.offset.wrapping_add(128) < 256 {
        1
    } else {
        2
    }
}

#[inline(always)]
fn push_four(out: &mut Vec<u8>, number: u32)
    ensures { out.new ≡ out.old ++ little 4 number [] }
{
    out.push(byte(number));
    out.push(byte(number >> 8));
    out.push(byte(number >> 16));
    out.push(byte(number >> 24));
}
