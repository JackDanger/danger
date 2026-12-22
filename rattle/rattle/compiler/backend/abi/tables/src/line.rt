// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Assembles a listing.

ghost { from Rattle.assembler.specs.Assembler use AddsAtMost, Appends, Meets, Nothing };
ghost { from Rattle.assembler.specs.Labels use IsComplete };
ghost { from Rattle.table_listings.types use Line as listed_Line_ };
ghost {
  from Rattle.tables.specs.Labels use
    AreNamed, Awaits, HasNamed, IsLabeled, are_aimed, are_distinct, binds, is_aimed, label_of
};
ghost { from Rattle.tables.specs.Listings use AreListed, IsListed, IsListing, limit_value };
ghost { from native.List use get_elem? as slice_get };

use assembler::{Assembler, Instruction, Label, RelativeOp, Unbound};
use limits::CompilationConfig;
use object::{Code, Runtime, Symbol};
use table_listings::{Limit, Line};

/// One for each number that a line can name.
const MAX_LABELS: usize = 256;

pub fn assemble(lines: &[Line], config: CompilationConfig) -> Code
    requires { IsLabeled lines.now }
    ensures { Meets result (IsListing config lines.now) }
{
    let mut asm = Assembler::new();
    let mut named = vec![None; MAX_LABELS];
    let mut unbound = Vec::new();

    name_all(&mut asm, &mut named, &mut unbound, lines);
    add_all(&mut asm, &named, &mut unbound, lines, config);
    asm.finish_short()
}

/// Makes a label for each number that is bound. The first to be bound ends on top of `unbound`.
fn name_all(
    asm: &mut Assembler,
    named: &mut [Option<Label>],
    unbound: &mut Vec<Unbound>,
    lines: &[Line],
)
    requires room { length named.old ≡ 256 }
    requires none { HasNamed asm.old named.old unbound.old [] }
    requires once { are_distinct (binds lines.now) ≡ true }
    ensures appends { Appends asm.old asm.new Nothing }
    ensures size { AddsAtMost asm.old asm.new 0 }
    ensures named { HasNamed asm.new named.new unbound.new lines.now }
{
    for position in (0..lines.len()).rev() {
        name(asm, named, unbound, lines[position]);
    }
}

fn name(asm: &mut Assembler, named: &mut [Option<Label>], unbound: &mut Vec<Unbound>, line: Line)
    requires { length named.old ≡ 256 }
    ensures appends { Appends asm.old asm.new Nothing }
    ensures size { AddsAtMost asm.old asm.new 0 }
    ensures room { length named.new ≡ 256 }
    ensures named {
        (rest : List listed_Line_)
        → are_distinct (binds (line ∷ rest)) ≡ true
        → HasNamed asm.old named.old unbound.old rest
        → HasNamed asm.new named.new unbound.new (line ∷ rest)
    }
{
    if let Line::Bind(number) = line {
        let label = asm.new_label();
        named[number as usize] = Some(label.label());
        unbound.push(label);
    }
}

fn add_all(
    asm: &mut Assembler,
    named: &[Option<Label>],
    unbound: &mut Vec<Unbound>,
    lines: &[Line],
    config: CompilationConfig,
)
    requires named { HasNamed asm.old named.now unbound.old lines.now }
    requires aimed { are_aimed (binds lines.now) lines.now ≡ true }
    ensures appends { Appends asm.old asm.new (AreListed config (label_of named.now) lines.now) }
    ensures size { AddsAtMost asm.old asm.new (90 * length lines.now) }
    ensures complete { IsComplete asm.new }
{
    for line in lines {
        add(asm, named, unbound, *line, config);
    }
}

fn add(
    asm: &mut Assembler,
    named: &[Option<Label>],
    unbound: &mut Vec<Unbound>,
    line: Line,
    config: CompilationConfig,
)
    requires aimed {
        (numbers : List ℕ) × (is_aimed numbers line ≡ true) × AreNamed asm.old named.now numbers
    }
    requires awaits {
        (rest : List listed_Line_) × Awaits asm.old named.now unbound.old (binds (line ∷ rest))
    }
    ensures appends { Appends asm.old asm.new (IsListed config (label_of named.now) line) }
    ensures size { AddsAtMost asm.old asm.new 90 }
    ensures made { length asm.old.labels ≤ length asm.new.labels }
    ensures awaits {
        (rest : List listed_Line_)
        → Awaits asm.old named.now unbound.old (binds (line ∷ rest))
        → Awaits asm.new named.now unbound.new (binds rest)
    }
{
    match line {
        Line::Emit(instruction) => asm.emit(instruction),
        Line::Refer(op, index) => asm.refer(op, Symbol::Runtime(Runtime::Table(index))),
        Line::FindSettings(to) => asm.refer(
            RelativeOp::LoadAddress(to),
            Symbol::Runtime(Runtime::Settings),
        ),
        Line::LoadLimit(to, which) => asm.emit(Instruction::MovAbs(to, limit(config, which))),
        Line::FindOverflow(to) => asm.refer(
            RelativeOp::LoadAddress(to),
            Symbol::Runtime(Runtime::Overflow),
        ),
        Line::Fail => asm.refer(RelativeOp::Jump, Symbol::Runtime(Runtime::Overflow)),
        Line::Goto(op, number) => asm.jump(op, label(named, number)),
        Line::Bind(_) => asm.bind(unbound.pop().unwrap()),
    }
}

fn limit(config: CompilationConfig, which: Limit) -> u64
    ensures { result ≡ limit_value config which }
{
    match which {
        Limit::TypeDepth => config.max_type_depth() as u64,
    }
}

fn label(named: &[Option<Label>], number: u8) -> Label
    requires { slice_get named.now number ≡ Some (Some (label_of named.now number)) }
    ensures { result ≡ label_of named.now number }
{
    named[number as usize].unwrap()
}
