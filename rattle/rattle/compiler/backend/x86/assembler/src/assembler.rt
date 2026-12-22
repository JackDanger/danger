// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Turns instructions and labels into code.

ghost {
  from Rattle.assembler.specs.Assembler use Draft, IsValid, draft, field_for, label_offset, shifted
};
ghost { from Rattle.assembler.specs.Labels use AreAimed, IsBoundIn };
ghost { from Rattle.object.specs.Code use AreInside, relocate };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from native.List use get_elem? as slice_get };
ghost { from std.List use map };

use crate::instruction::{Instruction, RelativeOp};
use crate::{encode, fields};
use limits::MAX_OFFSET;
use object::{Code, Field, Relocation, Symbol};
use std::marker::Model;

/// A place in the code. A jump may name it before it is bound.
#[derive(Clone, Copy)]
pub struct Label {
    index: usize,
}

impl Model for Label {
    ghost Value = { ℕ };

    ghost Label = {
        λ index. index
    };
}

/// The right to bind a label. It can't be copied, and binding uses it up. A label is only a number,
/// so another assembler that has that number open can bind it too, which does no harm.
#[derive(Drop)]
pub struct Unbound {
    label: Label,
}

impl Model for Unbound {
    ghost Value = { ℕ };

    ghost Unbound = {
        λ label. label
    };
}

impl Unbound {
    /// What a jump names.
    #[inline(always)]
    pub fn label(&self) -> Label
        ensures { result ≡ self.now }
    {
        self.label
    }
}

/// There are more than `MAX_OFFSET` bytes of code.
#[derive(Clone, Copy, Debug)]
pub struct TooLarge {}

#[derive(Drop)]
pub struct Assembler {
    bytes: Vec<u8>,
    relocations: Vec<Relocation<Symbol>>,
    jumps: Vec<Relocation<Label>>,
    labels: Vec<Option<u32>>,
    ghost invariant: {
        let it = draft bytes relocations jumps labels in
          IsValid it × AreAimed it
    },
}

impl Model for Assembler {
    ghost Value = { Draft };

    ghost Assembler = {
        λ bytes relocations jumps labels. draft bytes relocations jumps labels
    };
}

impl Assembler {
    ghost { from Rattle.limits.specs.TheConstants use MAX_OFFSET };
    ghost { from RattleLemmas.Results use IfOk, IsOk };
    ghost {
      from Rattle.assembler.specs.Assembler use
        AddsAtMost, Appends, Binds, Contains, Fragment, Is, IsValid, Meets, Nothing, RefersToLabel,
        RefersToSymbol, Separately, empty, ◌▹◌
    };
    ghost {
      from Rattle.assembler.specs.Labels use Closes, IsComplete, IsMade, IsOpen, Opens, Settles
    };

    pub fn new() -> Assembler
        ensures value { result ≡ empty }
        ensures complete { IsComplete result }
    {
        // These capacities hold a typical function without growing.
        Assembler {
            bytes: Vec::with_capacity(1024),
            relocations: Vec::with_capacity(16),
            jumps: Vec::with_capacity(16),
            labels: Vec::with_capacity(16),
        }
    }

    #[inline(always)]
    pub fn emit(&mut self, instruction: Instruction)
        ensures appends { Appends self.old self.new (Is instruction) }
        ensures labels { Settles self.old self.new }
        ensures size { AddsAtMost self.old self.new 15 }
    {
        encode::encode(&mut self.bytes, instruction);
    }

    /// Emits an instruction that refers to a symbol. A call, or a jump that is taken, may overwrite
    /// `rax`. Code that loads an address into `rsp` only links in an executable of under 2 GiB.
    pub fn refer(&mut self, op: RelativeOp, symbol: Symbol)
        ensures appends { Appends self.old self.new (RefersToSymbol op symbol) }
        ensures labels { Settles self.old self.new }
        ensures size { AddsAtMost self.old self.new 15 }
    {
        encode::relative_opcode(&mut self.bytes, op);
        encode::four_bytes(&mut self.bytes, 0);

        if is_short(self.bytes.len()) {
            let field = field_for(op);
            let offset = self.bytes.len() - field.width() as usize;
            self.relocations.push(relocation_at(offset, field, symbol));
        }
    }

    /// Emits an instruction that refers to a label.
    pub fn jump(&mut self, op: RelativeOp, label: Label)
        requires { IsMade self.old label }
        ensures appends { Appends self.old self.new (RefersToLabel op label) }
        ensures labels { Settles self.old self.new }
        ensures size { AddsAtMost self.old self.new 15 }
    {
        encode::relative_opcode(&mut self.bytes, op);
        let offset = self.bytes.len();
        encode::four_bytes(&mut self.bytes, 0);

        if is_short(self.bytes.len()) {
            self.jumps.push(relocation_at(offset, Field::Near, label));
        }
    }

    pub fn new_label(&mut self) -> Unbound
        ensures appends { Appends self.old self.new Nothing }
        ensures labels { Opens self.old self.new result }
        ensures size { AddsAtMost self.old self.new 0 }
    {
        let index = self.labels.len();
        self.labels.push(None);
        Unbound {
            label: Label { index },
        }
    }

    /// A new label before the next instruction, for jumps back to it.
    pub fn label_here(&mut self) -> Label
        ensures appends { Appends self.old self.new (Binds result) }
        ensures labels { Settles self.old self.new × IsMade self.new result }
        ensures size { AddsAtMost self.old self.new 0 }
    {
        let index = self.labels.len();
        self.labels.push(Some(nearest_offset(self.bytes.len())));
        Label { index }
    }

    /// Puts a label before the next instruction. Later jumps can still name it.
    pub fn bind(&mut self, unbound: Unbound)
        requires { IsOpen self.old unbound }
        ensures appends { Appends self.old self.new (Binds unbound) }
        ensures labels { Closes self.old self.new unbound }
        ensures size { AddsAtMost self.old self.new 0 }
    {
        self.place(unbound.label);
    }

    fn place(&mut self, label: Label)
        requires { slice_get self.old.labels label ≡ Some None }
        ensures appends { Appends self.old self.new (Binds label) }
        ensures labels { Closes self.old self.new label }
        ensures size { AddsAtMost self.old self.new 0 }
    {
        self.labels[label.index] = Some(nearest_offset(self.bytes.len()));
    }

    /// Empties it, and keeps its buffers.
    pub fn clear(&mut self)
        ensures { self.new ≡ empty }
    {
        self.bytes.clear();
        self.relocations.clear();
        self.jumps.clear();
        self.labels.clear();
    }

    /// Copies the code out and fills in its jumps.
    pub fn finish<level l>(&self) -> Result<Code, TooLarge>
    where
        l >= 1,
        logic l
        requires { IsComplete self.now }
        ensures meets {
            IfOk result
              λ code. (fragment : Fragment) → Appends empty self.now fragment → Meets code fragment
        }
        ensures size { IfOk result λ code. length code.bytes ≡ length self.now.code.bytes }
        ensures is_valid { IfOk result λ _. IsValid self.now }
        ensures fits { IsOk result ↔ (length self.now.code.bytes ≤ MAX_OFFSET) }
    {
        if !is_short(self.bytes.len()) {
            return Err(TooLarge {});
        }
        Ok(self.finish_short())
    }

    /// The same for code whose size is known.
    pub fn finish_short<level l>(&self) -> Code
    where
        l >= 1,
        logic l
        requires complete { IsComplete self.now }
        requires short { length self.now.code.bytes ≤ MAX_OFFSET }
        ensures meets {
            (fragment : Fragment) → Appends empty self.now fragment → Meets result fragment
        }
        ensures size { length result.bytes ≡ length self.now.code.bytes }
        ensures is_valid { IsValid self.now }
    {
        // This brings in the invariant.
        let _ = &self.jumps;
        self.copy_out()
    }

    fn copy_out<level l>(&self) -> Code
    where
        l >= 1,
        logic l
        requires bound { All (λ jump. IsBoundIn self.now.labels jump.target) self.now.jumps }
        requires short { length self.now.code.bytes < 2 ^ 31 }
        ensures meets {
            (fragment : Fragment) → Appends empty self.now fragment → Meets result fragment
        }
        ensures size { length result.bytes ≡ length self.now.code.bytes }
        ensures is_valid { IsValid self.now }
    {
        let bytes = with_jumps(copied(&self.bytes), &self.jumps, &self.labels);

        Code::new(bytes, copied(&self.relocations))
    }

    /// Finishes this code with `rest` after it, so that a prologue can be written after its body.
    /// Each has its own labels.
    pub fn finish_before<level l>(&mut self, rest: &Assembler) -> Result<Code, TooLarge>
    where
        l >= 1,
        logic l
        requires { IsComplete self.old × IsComplete rest.now }
        ensures meets {
            IfOk result λ code. (First Rest : Fragment)
              → Appends empty self.old First
              → Appends empty rest.now Rest
              → Meets code (First ▹ Separately Rest)
        }
        ensures size {
            IfOk result
              λ code. length code.bytes ≡ length self.old.code.bytes + length rest.now.code.bytes
        }
        ensures fits {
            IsOk result ↔ (length self.old.code.bytes + length rest.now.code.bytes ≤ MAX_OFFSET)
        }
    {
        self.append(&rest.finish()?);
        self.finish()
    }

    pub fn append(&mut self, code: &Code)
        ensures appends { Appends self.old self.new (Contains code.now) }
        ensures labels { Settles self.old self.new }
        ensures size {
            length self.new.code.bytes ≡ length self.old.code.bytes + length code.now.bytes
        }
    {
        let start = self.bytes.len();
        self.bytes.extend_from_slice(code.bytes());

        if is_short(self.bytes.len()) {
            push_shifted(&mut self.relocations, code.relocations(), start as u32);
        }
    }
}

fn with_jumps(mut bytes: Vec<u8>, jumps: &[Relocation<Label>], labels: &[Option<u32>]) -> Vec<u8>
    requires inside { AreInside jumps.now (length bytes) }
    requires bound { All (λ jump. IsBoundIn labels.now jump.target) jumps.now }
    ensures value { result ≡ relocate (label_offset labels.now) 0 jumps.now bytes }
    ensures size { length result ≡ length bytes }
{
    for jump in jumps {
        jump.apply(&mut bytes, 0, bound_offset(labels, jump.target()) as u64);
    }
    bytes
}

fn copied<T: Copy>(items: &[T]) -> Vec<T>
    ensures { result ≡ items.now }
{
    let mut copy = Vec::with_capacity(items.len());
    copy.extend_from_copies(items);
    copy
}

fn push_shifted(out: &mut Vec<Relocation<Symbol>>, relocations: &[Relocation<Symbol>], start: u32)
    requires { AreInside relocations.now (2 ^ 32 - start) }
    ensures { out.new ≡ out.old ++ map (shifted start) relocations.now }
{
    for relocation in relocations {
        let offset = start as usize + relocation.offset() as usize;
        out.push(relocation_at(offset, relocation.field(), relocation.target()));
    }
}

#[inline(always)]
fn field_for(op: RelativeOp) -> Field
    ensures { result ≡ field_for op }
{
    match op {
        RelativeOp::LoadAddress(r) => Field::Address(fields::number(r)),
        _ => Field::Near,
    }
}

#[inline(always)]
fn relocation_at<T: Copy>(offset: usize, field: Field, target: T) -> Relocation<T>
    requires { offset < 2 ^ 32 }
    ensures { result ≡ record { offset = offset; field = field; target = target } }
{
    Relocation::new(offset as u32, field, target)
}

fn bound_offset(labels: &[Option<u32>], label: Label) -> u32
    requires { IsBoundIn labels.now label }
    ensures { slice_get labels.now label ≡ Some (Some result) }
{
    match labels.get(label.index) {
        Some(&Some(offset)) => offset,
        _ => unreachable!(),
    }
}

/// Longer code can't be finished, so nothing is noted past this.
fn is_short(len: usize) -> bool
    ensures short { result ≡ true → len < 2 ^ 31 }
    ensures long { result ≡ false → 2 ^ 31 ≤ len }
{
    len <= MAX_OFFSET as usize
}

fn nearest_offset(len: usize) -> u32
    ensures inside { (result ≤ len) × (result < 2 ^ 31) }
    ensures exact { len < 2 ^ 31 → result ≡ len }
{
    if is_short(len) {
        len as u32
    } else {
        MAX_OFFSET
    }
}
