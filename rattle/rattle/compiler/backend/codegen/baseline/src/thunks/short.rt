// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A thunk that moves the words from register to register. It jumps to its function, or calls it if
//! the result has to be converted.

ghost { from Rattle.assembler.specs.Assembler use Appends, IsValid, Meets };
ghost { from Rattle.assembler.specs.Labels use Settles };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.x64_backend.specs.Meaning use passing_from };
ghost { from Rattle.x64_backend.specs.Frames.Slots use slot_from, taken_from };
ghost {
  from Rattle.x64_backend.specs.Thunks use
    AreMoves, AreOrdered, CanWrite, HasFewParameters, conversion_from, returning_from, move_from,
    plan_of
};
ghost { use Rattle.x64_refinement.specs.Convention as convention };
ghost { from Rattle.x64_refinement.specs.Internal.Codegen use Either };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan, passing_of };
ghost { use Rattle.x64_refinement.specs.Internal.Thunk as spec };
ghost { from RattleLemmas.Options use IfSome };
ghost { from std.List use map };

use super::need::{conversion_of, returning};
use super::{Conversion, Returning, count_parameters, leave, open_frame};
use crate::call::slots::{Slot, Slots, float_register, word_register};
use crate::frame::{Repr, at};
use crate::scratch::{Buffers, Scratch};
use crate::signature::Passing;
use assembler::Assembler;
use assembler::Instruction::{Mov, ToXmm};
use assembler::RelativeOp::{Call, Jump};
use assembler::Source::{Mem, Reg};
use base::ItemId;
use layout::Layouts;
use mir::Function;
use object::{Code, Symbol};

const WORD_REGISTERS: u32 = 6;

const FLOAT_REGISTERS: u32 = 8;

/// One word of the direct call, made from the word that came in register `source`.
#[derive(Clone, Copy)]
pub struct Move {
    source: u32,
    conversion: Conversion,
    slot: Slot,
}

/// Gives `None` if a word goes by the stack, or a table has to be read.
pub fn thunk(
    id: ItemId,
    function: &Function<'_>,
    layouts: &Layouts<'_>,
    scratch: &mut Scratch,
) -> Option<Code>
    requires { HasFewParameters function.now }
    ensures has_bytes { IfSome result λ it. 0 < length it.bytes }
    ensures meets {
        IfSome result λ it.
          (plan : Plan) → Meets it (spec.ShortThunk (plan_of plan function.now layouts.now) id)
    }
{
    if !layouts.terms_have_values() || !needs_no_table(returning(function, layouts)) {
        return None;
    }
    let moves = in_order(&moves_of(function, layouts)?);
    if !is_safe(&moves) {
        return None;
    }

    let Buffers {
        mut body,
        prologue,
        homes,
        scopes,
    } = scratch.take();
    write(&mut body, id, function, layouts, &moves);
    let Ok(code) = body.finish() else {
        return None;
    };
    scratch.put_back(Buffers {
        body,
        prologue,
        homes,
        scopes,
    });
    Some(code)
}

fn write(
    asm: &mut Assembler,
    id: ItemId,
    function: &Function<'_>,
    layouts: &Layouts<'_>,
    moves: &[Move],
)
    requires { HasFewParameters function.now × spec.Every CanWrite moves.now }
    ensures has_bytes { IsValid asm.new → 0 < length asm.new.code.bytes }
    ensures appends {
        (plan : Plan)
        → let own = plan_of plan function.now layouts.now in
          AreOrdered own moves.now
          → Appends asm.old asm.new (Either (spec.JumpingThunk own id) (spec.CallingThunk own id))
    }
    ensures settles { Settles asm.old asm.new }
{
    let way = returning(function, layouts);
    if let Returning::AsItIs = way {
        make_words(asm, moves);
        asm.refer(Jump, Symbol::Function(id));
        return;
    }
    open_frame(asm, function);
    make_words(asm, moves);
    asm.refer(Call, Symbol::Function(id));
    leave(asm, function, way);
}

fn needs_no_table(way: Returning) -> bool
    ensures { result ≡ true → spec.NeedsNoTable (returning_from way) }
{
    !matches!(way, Returning::SpilledIfSmall(_))
}

fn is_fixed(conversion: Conversion) -> bool
    ensures { result ≡ true → spec.IsFixed (conversion_from conversion) }
{
    !matches!(conversion, Conversion::SpilledIfScalar(_))
}

fn moves_of(function: &Function<'_>, layouts: &Layouts<'_>) -> Option<Vec<Move>>
    ensures {
        IfSome result λ it. (plan : Plan)
          → AreMoves
              (plan_of plan function.now layouts.now)
              (map ty_of function.now.parameters)
              it
    }
{
    if count_parameters(function) > WORD_REGISTERS as usize {
        return None;
    }
    let mut moves = Vec::new();
    let mut slots = Slots::new();
    let mut index = 0;
    for ty in function.parameters.clone() {
        let repr = Repr::of(ty, layouts);
        let conversion = conversion_of(function, repr);
        if !is_fixed(conversion) {
            return None;
        }
        add_moves(&mut moves, &mut slots, index, conversion, Passing::of(repr));
        index += 1;
    }
    Some(moves)
}

fn add_moves(
    moves: &mut Vec<Move>,
    slots: &mut Slots,
    source: u32,
    conversion: Conversion,
    passing: Passing,
)
    requires stack { slots.old.stack ≤ 12 }
    requires way { (repr : _) × (passing_from passing ≡ passing_of repr) }
    ensures stack { slots.new.stack ≤ slots.old.stack + 2 }
    ensures taken {
        taken_from slots.new
        ≡ convention.after_argument (passing_from passing) (taken_from slots.old)
    }
    ensures moves {
        map move_from moves.new
        ≡ map move_from moves.old
          ++ spec.moves_for
              (conversion_from conversion)
              (passing_from passing)
              source
              (taken_from slots.old)
    }
{
    match passing {
        Passing::Nothing => {}
        Passing::ManyWords(_) => unreachable!(),
        Passing::TwoWords => {
            moves.push(Move {
                source,
                conversion: Conversion::FirstWord,
                slot: slots.next_word(),
            });
            moves.push(Move {
                source,
                conversion: Conversion::SecondWord,
                slot: slots.next_word(),
            });
        }
        Passing::Word | Passing::Float | Passing::Address => moves.push(Move {
            source,
            conversion,
            slot: slots.next(passing),
        }),
    }
}

fn goes_down(it: Move) -> bool
    ensures { result ≡ spec.goes_down it.source (slot_from it.slot) }
{
    match it.slot {
        Slot::Word(target) => target < it.source,
        Slot::Float(_) | Slot::Stack(_) => true,
    }
}

/// The moves to an earlier register go first, and then the others, backwards.
fn in_order(moves: &[Move]) -> Vec<Move>
    ensures { map move_from result ≡ spec.in_order (map move_from moves.now) }
{
    let mut ordered = Vec::with_capacity(moves.len());
    for index in 0..moves.len() {
        if goes_down(moves[index]) {
            ordered.push(moves[index]);
        }
    }
    let mut left = moves.len();
    while left > 0 {
        left -= 1;
        if !goes_down(moves[left]) {
            ordered.push(moves[left]);
        }
    }
    ordered
}

/// Whether one line makes the word.
fn is_plain(it: Move) -> bool
    ensures { result ≡ true → CanWrite it × (it.source < 6 × spec.IsRegister (slot_from it.slot)) }
{
    it.source < WORD_REGISTERS
        && match (it.conversion, it.slot) {
            (Conversion::SpilledIfScalar(_), _) | (_, Slot::Stack(_)) => false,
            (_, Slot::Word(target)) => target < WORD_REGISTERS,
            (Conversion::Unconverted, Slot::Float(target)) => target < FLOAT_REGISTERS,
            (_, Slot::Float(_)) => false,
        }
}

fn differ(first: Slot, second: Slot) -> bool
    ensures { result ≡ true → ¬ (slot_from first ≡ slot_from second) }
{
    match (first, second) {
        (Slot::Word(a), Slot::Word(b)) => a != b,
        (Slot::Float(a), Slot::Float(b)) => a != b,
        (Slot::Stack(a), Slot::Stack(b)) => a != b,
        _ => true,
    }
}

fn spares_all(first: Move, later: &[Move]) -> bool
    ensures { result ≡ true → spec.Every (spec.Spares (move_from first)) (map move_from later.now) }
{
    let mut left = later.len();
    while left > 0 {
        left -= 1;
        let it = later[left];
        if !differ(first.slot, it.slot) || !differ(first.slot, Slot::Word(it.source)) {
            return false;
        }
    }
    true
}

fn is_safe(moves: &[Move]) -> bool
    ensures {
        result ≡ true → spec.IsSafe (map move_from moves.now) × spec.Every CanWrite moves.now
    }
{
    let mut left = moves.len();
    while left > 0 {
        left -= 1;
        if !is_plain(moves[left]) || !spares_all(moves[left], &moves[left + 1..]) {
            return false;
        }
    }
    true
}

fn make_words(asm: &mut Assembler, moves: &[Move])
    requires { spec.Every CanWrite moves.now }
    ensures appends { Appends asm.old asm.new (spec.MakeWords (map move_from moves.now)) }
    ensures settles { Settles asm.old asm.new }
{
    for index in 0..moves.len() {
        make_word(asm, moves[index]);
    }
}

fn make_word(asm: &mut Assembler, it: Move)
    requires { CanWrite it }
    ensures appends {
        Appends asm.old asm.new
          (spec.MakeWord it.source (conversion_from it.conversion) (slot_from it.slot))
    }
    ensures settles { Settles asm.old asm.new }
{
    let source = word_register(it.source);
    match (it.conversion, it.slot) {
        (Conversion::FirstWord, Slot::Word(target)) => {
            asm.emit(Mov(word_register(target), Mem(at(source, 0))))
        }
        (Conversion::SecondWord, Slot::Word(target)) => {
            asm.emit(Mov(word_register(target), Mem(at(source, 8))))
        }
        (Conversion::Unconverted, Slot::Word(target)) => {
            if target != it.source {
                asm.emit(Mov(word_register(target), Reg(source)));
            }
        }
        (Conversion::Unconverted, Slot::Float(target)) => {
            asm.emit(ToXmm(float_register(target), source))
        }
        _ => {}
    }
}
