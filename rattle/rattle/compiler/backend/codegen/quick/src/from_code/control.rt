// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bodies, and the statements that enclose them.

ghost {
  from Rattle.flat.specs.Internal.Code.Control use
    Arrives, ClosesIfLeft, HasOp, IsRowOf, JumpsOut, Leaves, ReadsBody, Skips, TestsSpan
};
ghost {
  from Rattle.flat.specs.Internal.Code.Entries use GoesOn, GoesOnTo, HoldsExisting, IsBetween
};
ghost { from Rattle.flat.specs.Internal.Code.Handle use Handle, tables_in };
ghost {
  from Rattle.flat.specs.Internal.Code.Reading use
    IsAbout, Source, both, frame_in, value_at, word_type
};
ghost {
  from Rattle.flat.specs.Internal.Code.Scopes use
    CanBegin, CanChoose, CanEnter, ChoosesAndLands, Finishes, Goes, HasReadBody, HasReadFirst,
    HasReadStructure, IsOver, Resumes
};
ghost {
  from Rattle.flat.specs.Internal.Code.Sized use
    AreAimed, CanRead, CanRunAt, EndsAt, HasLanded, IsFitting, KeepsValues, MakesForEnd, NamesType,
    OperandExists, PassesBody, SameSizes, SameText, TablesFit, row_total, rows_of
};
ghost { from Rattle.flat.specs.Internal.Code.Values use ReadsOperand };
ghost { from Rattle.flat.specs.Internal.Existing use LabelExists };
ghost { from Rattle.flat.specs.Internal.Flow use JumpsTo, KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use DatumExists, IsBacked, StaysListed };
ghost { from Rattle.flat.specs.Internal.Operating.Storage use MayAlign };
ghost { from Rattle.flat.specs.Internal.Types use CanTest };
ghost { from Rattle.flat_ir.specs.Program use lasting };
ghost { from Rattle.specializer.types use code-Op as Op };
ghost { from Rattle.specializer_passes.specs.Nested use op_at };
ghost { from Rattle.specializer_rules.specs.Source use closes };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { use RattleSpecializer.Code };
ghost { from RattleSpecializer.Meaning use at };

use crate::data::{Datum, Lowerer, Type, WORD, parts};
use crate::fold;
use crate::from_code::{MISSING, Owner, Reader, name_callee, ops, values};
use flat_ir::{LASTING, Label, Object, low};
use specializer::Written;
use specializer::code::{COND, Instruction, Op};
use specializer::table::Span;
use stack::Stack;

/// What a statement still has to do when one of its bodies ends.
#[derive(Clone, Copy)]
enum Scope {
    Storage { outer: Object },
    Loop { top: Label },
    OnTrue { done: Label, other: Label },
    Arm { next: Label, rest: Arms },
    /// The body of a block, or the last branch of a condition or a switch.
    Last { done: Label },
}

/// The arms of a switch that have not been read.
#[derive(Clone, Copy)]
struct Arms {
    tested: Datum,
    done: Label,
    first: u32,
    left: u32,
}

#[derive(Clone, Copy)]
enum Step {
    /// The statement is finished, and reading goes on at this position.
    Done(u32),
    /// It has a body that begins at this position.
    Enters(Scope, u32),
}

#[derive(Clone, Copy)]
struct Frame {
    scope: Scope,
    /// Where the statement around this one begins.
    around: u32,
}

/// Reads up to the instruction that ends what begins at `start`, or an arm of it. Gives its
/// position.
pub fn body<level l>(r: &mut Reader, s: &mut Written<'_, '_>, from: u32, start: u32) -> u32
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires between { IsBetween r.old }
    requires inside {
        TablesFit r.old s.old
        × (r.old.l.is_supported ≡ true
            → AreAimed (rows_of r.old s.old) r.old from × (from ≤ row_total r.old))
    }
    requires made {
        r.old.l.is_supported ≡ true
        → HasLanded r.old s.old × (r.old.l.b.is_reached ≡ true → CanRunAt r.old s.old from)
    }
    ensures meaning { ReadsBody (both r.old s.old) (both r.new s.new) from start result }
    ensures exists { GoesOn r.old r.new }
    ensures same { PassesBody r.old s.old r.new s.new from start result }
    ensures made { MakesForEnd r.old s.old r.new s.new from start result }
    ensures small { result ≤ 2 ^ 31 }
{
    let mut frames = Stack::new();
    let (mut position, mut begun) = (from, start);
    'bodies: loop {
        'statements: while r.l.b.is_reached && r.l.is_supported && goes_on(r, s, position) {
            match begin(r, s, position) {
                Step::Done(next) => position = next,
                Step::Enters(scope, first) => {
                    let around = begun;
                    frames.push(Frame { scope, around });
                    begun = position;
                    position = first;
                }
            }
        }
        let end = finish(r, s, position, begun);
        let Some(frame) = frames.pop() else {
            return end;
        };
        match resume(r, s, frame.scope, begun, end) {
            Step::Done(next) => {
                begun = frame.around;
                position = next;
            }
            Step::Enters(scope, first) => {
                frames.push(Frame { scope, ..frame });
                position = first;
            }
        }
    }
}

#[inline(always)]
fn goes_on<level l>(r: &Reader, s: &Written<'_, '_>, position: u32) -> bool
where
    l >= 1,
    logic l
    requires { CanRead r.now s.now }
    ensures meaning {
        (source : Source)
        → IsAbout source (both r.now s.now)
        → result ≡ (
            ltb position (length (frame_in source).listing)
            && not (closes (at (frame_in source) position).op))
    }
    ensures same {
        IsTrue result
        → (position < row_total r.now) × (closes (op_at (rows_of r.now s.now) position) ≡ false)
    }
    ensures stops {
        result ≡ false
        → position < row_total r.now
        → closes (op_at (rows_of r.now s.now) position) ≡ true
    }
{
    position < r.code.instructions.len && !ops::closes(r.at(s, position).op)
}

fn finish<level l>(r: &Reader, s: &mut Written<'_, '_>, from: u32, start: u32) -> u32
where
    l >= 1,
    logic l
    requires ready { CanEnter (both r.now s.old) from }
    requires over { IsOver (both r.now s.old) from }
    ensures { HasReadBody (both r.now s.old) (both r.now s.new) from start result }
{
    if !r.l.is_supported {
        // Nothing more is read.
        return 0;
    }
    skip(r, s, from, start)
}

/// No run gets here, but every instance that the code names has to exist.
fn skip<level l>(r: &Reader, s: &mut Written<'_, '_>, from: u32, start: u32) -> u32
where
    l >= 1,
    logic l
    requires { CanRead r.now s.old × (from ≤ row_total r.now) }
    ensures meaning { Skips (both r.now s.old) (both r.now s.new) from start result }
    ensures same { SameText s.old s.new × EndsAt (rows_of r.now s.old) from start result }
    ensures small { result ≤ 2 ^ 31 }
{
    let mut position = from;
    while position < r.code.instructions.len {
        let it = r.at(s, position);
        if ops::closes(it.op) && it.c == start {
            return position;
        } else if let Op::Call = it.op {
            name_callee(r, s, it, position);
        }
        position += 1;
    }
    position
}

#[inline(always)]
fn begin<level l>(r: &mut Reader, s: &mut Written<'_, '_>, position: u32) -> Step
where
    l >= 1,
    logic l
    requires ready { CanBegin (both r.old s.old) position }
    requires goes_on { closes (op_at (rows_of r.old s.old) position) ≡ false }
    ensures { Goes position (HasReadFirst (both r.old s.old) position) (both r.new s.new) result }
{
    let it = r.at(s, position);
    match it.op {
        Op::Storage => storage(r, s, it, position),
        Op::Block => block(r, position),
        Op::Loop => forever(r, position),
        Op::Switch if it.c == COND => cond(r, s, it, position),
        Op::Switch => switch(r, s, it, position),
        _ => Step::Done(r.leaf(s, it, position)),
    }
}

/// Goes on with the statement at `start`, one of whose bodies ends at `end`.
fn resume<level l>(r: &mut Reader, s: &Written<'_, '_>, scope: Scope, start: u32, end: u32) -> Step
where
    l >= 1,
    logic l
    requires { Resumes scope start (both r.old s.now) end }
    ensures { Goes start (Finishes scope start (both r.old s.now) end) (both r.new s.now) result }
{
    match scope {
        Scope::Storage { outer } => {
            r.l.b.scope = outer;
            Step::Done(end + 1)
        }
        Scope::Loop { top } => {
            r.l.b.jump(top);
            r.l.b.end_loop(top);
            Step::Done(end + 1)
        }
        Scope::OnTrue { done, other } => {
            leave(r, start, done);
            r.l.b.bind(other);
            Step::Enters(Scope::Last { done }, end + 1)
        }
        Scope::Arm { next, rest } => {
            leave(r, start, rest.done);
            r.l.b.bind(next);
            next_arm(r, s, start, end, rest)
        }
        Scope::Last { done } => {
            land(r, start, done);
            Step::Done(end + 1)
        }
    }
}

fn storage<level l>(r: &mut Reader, s: &mut Written<'_, '_>, it: Instruction, position: u32) -> Step
where
    l >= 1,
    logic l
    requires ready { CanBegin (both r.old s.old) position }
    requires kind { op_at (rows_of r.old s.old) position ≡ Code.storage }
    requires named { NamesType r.old s.old it.c × NamesType r.old s.old it.ty }
    ensures {
        Goes position
          (HasReadStructure (both r.old s.old) (IsRowOf Code.storage it position) position)
          (both r.new s.new)
          result
    }
{
    let (size, align) = (values::ty(r, s, it.c).size, values::align(r, s, it.c));
    let pointer = values::ty(r, s, it.ty);
    let may = may_allocate(pointer, r.l.b.objects.len(), size, align);
    r.l.is_supported &= may;
    if !r.l.is_supported {
        return Step::Done(position);
    }
    let outer = r.l.b.scope;
    let pads = r.l.pads(size);
    let start = fold::storage::storage(&mut r.l.b, size, low(align), pads);
    r.own.values.put(position, WORD.at(start));
    Step::Enters(Scope::Storage { outer }, position + 1)
}

#[inline(always)]
#[total]
fn may_allocate(pointer: Type, objects: u32, size: u32, align: u64) -> bool
    ensures { result ≡ true → (pointer ≡ word_type) × (MayAlign size align × (objects < lasting)) }
{
    pointer == WORD && objects < LASTING && fold::storage::may_align(size, align)
}

fn block<level l>(r: &mut Reader, position: u32) -> Step
where
    l >= 1,
    logic l
    requires { (s : Handle) × CanBegin (both r.old s) position }
    ensures {
        (s : Handle)
        → CanBegin (both r.old s) position
        → op_at (rows_of r.old s) position ≡ Code.block
        → Goes position
            (HasReadStructure (both r.old s) (HasOp Code.block position) position)
            (both r.new s)
            result
    }
{
    let done = r.l.b.label();
    r.own.values.put(position, MISSING.at(done));
    Step::Enters(Scope::Last { done }, position + 1)
}

pub fn exit(r: &mut Reader, start: u32)
    requires exist { HoldsExisting r.old }
    requires inside {
        (start < length r.old.own.values)
        × (start < length r.old.own.owners)
        × LabelExists r.old.l.b (value_at r.old start).at
    }
    ensures meaning { Leaves r.old r.new start (value_at r.old start).at }
    ensures exists { GoesOn r.old r.new }
    ensures same { SameSizes r.old r.new × (r.new.own.values ≡ r.old.own.values) }
    ensures flows { JumpsOut r.old r.new start (value_at r.old start).at }
{
    let label = r.own.values.item(start).at;
    leave(r, start, label);
}

fn leave(r: &mut Reader, start: u32, label: Label)
    requires exist { HoldsExisting r.old × LabelExists r.old.l.b label }
    requires inside { start < length r.old.own.owners }
    ensures meaning { Leaves r.old r.new start label }
    ensures exists { GoesOn r.old r.new }
    ensures same {
        SameSizes r.old r.new
        × (r.new.own.values ≡ r.old.own.values)
        × (r.new.l.is_supported ≡ r.old.l.is_supported)
    }
    ensures flows { JumpsOut r.old r.new start label }
{
    if r.l.b.is_reached {
        r.own.owners.put(start, Owner::Gone);
        r.l.b.jump(label);
    }
}

/// A label that nothing jumps to needs no place.
fn land(r: &mut Reader, start: u32, done: Label)
    requires exist { HoldsExisting r.old × LabelExists r.old.l.b done }
    requires inside { start < length r.old.own.owners }
    ensures meaning { Arrives r.old r.new start done }
    ensures exists { GoesOn r.old r.new }
    ensures same { r.new ≡ record r.old { l.b = r.new.l.b } }
    ensures flows { ClosesIfLeft r.old r.new start done }
{
    if let Owner::Gone = r.own.owners.item(start) {
        r.l.b.bind(done);
    }
}

fn forever<level l>(r: &mut Reader, position: u32) -> Step
where
    l >= 1,
    logic l
    requires { (s : Handle) × CanBegin (both r.old s) position }
    ensures {
        (s : Handle)
        → CanBegin (both r.old s) position
        → op_at (rows_of r.old s) position ≡ Code.loop
        → Goes position
            (HasReadStructure (both r.old s) (HasOp Code.loop position) position)
            (both r.new s)
            result
    }
{
    let top = r.l.b.label();
    r.own.values.put(position, MISSING.at(top));
    r.l.b.start_loop(top);
    Step::Enters(Scope::Loop { top }, position + 1)
}

fn cond<level l>(r: &mut Reader, s: &mut Written<'_, '_>, it: Instruction, position: u32) -> Step
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires between { IsBetween r.old }
    requires inside {
        IsFitting r.old s.old position it
        × AreAimed (rows_of r.old s.old) r.old position
        × (it.op ≡ Op.Switch)
        × (it.c ≡ 0)
    }
    requires made { HasLanded r.old s.old }
    ensures {
        Goes position
          (HasReadStructure (both r.old s.old) (IsRowOf Code.switch it position) position)
          (both r.new s.new)
          result
    }
{
    let holds = tested(r, s, it.a);
    let (done, other) = (r.l.b.label(), r.l.b.label());
    parts::test_key(&mut r.l, holds, 0, false, other, other);
    Step::Enters(Scope::OnTrue { done, other }, position + 2)
}

fn switch<level l>(r: &mut Reader, s: &mut Written<'_, '_>, it: Instruction, position: u32) -> Step
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires between { IsBetween r.old }
    requires inside {
        IsFitting r.old s.old position it
        × AreAimed (rows_of r.old s.old) r.old position
        × (it.op ≡ Op.Switch)
        × (0 < it.c)
    }
    requires made { HasLanded r.old s.old }
    ensures {
        Goes position
          (HasReadStructure (both r.old s.old) (IsRowOf Code.switch it position) position)
          (both r.new s.new)
          result
    }
{
    let tested = tested(r, s, it.a);
    let done = r.l.b.label();
    let arms = Arms {
        tested,
        done,
        first: it.c,
        left: it.b,
    };
    next_arm(r, s, position, position + 1, arms)
}

fn next_arm<level l>(r: &mut Reader, s: &Written<'_, '_>, start: u32, case: u32, arms: Arms) -> Step
where
    l >= 1,
    logic l
    requires { CanChoose (both r.old s.now) start case arms }
    ensures {
        Goes start (ChoosesAndLands (both r.old s.now) start case arms) (both r.new s.now) result
    }
{
    if arms.left <= 1 || !r.l.is_supported {
        return Step::Enters(Scope::Last { done: arms.done }, case + 1);
    }
    let keys = s.store().arms.item(arms.first);
    let next = r.l.b.label();
    test_keys(&mut r.l, s, arms.tested, keys, next);
    let rest = Arms {
        first: arms.first + 1,
        left: arms.left - 1,
        ..arms
    };
    Step::Enters(Scope::Arm { next, rest }, case + 1)
}

fn tested<level l>(r: &mut Reader, s: &mut Written<'_, '_>, operand: u32) -> Datum
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × OperandExists r.old s.old operand }
    ensures reads { ReadsOperand (both r.old s.old) (both r.new s.new) operand result }
    ensures can_test { r.new.l.is_supported ≡ true → CanTest result.ty }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let value = values::value(r, s, operand);
    r.l.tested(value)
}

/// Goes to `next` unless the number is one of the keys.
fn test_keys<level l>(l: &mut Lowerer, s: &Written<'_, '_>, tested: Datum, keys: Span, next: Label)
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × DatumExists l.old tested × LabelExists l.old.b next }
    requires inside {
        (keys.start + keys.len ≤ length (tables_in s.now).keys)
        × (length (tables_in s.now).keys < 2 ^ 32)
    }
    ensures meaning { TestsSpan l.old l.new s.now tested keys next }
    ensures exists { StaysListed l.old l.new }
    ensures flows { JumpsTo l.old.b l.new.b next }
{
    let mut left = keys.len;
    let taken = if left > 1 { l.b.label() } else { next };
    if left == 0 {
        l.b.jump(next);
    }
    while left > 0 {
        let key = s.store().keys.item(keys.end() - left);
        left -= 1;
        parts::test_key(l, tested, key, left == 0, taken, next);
    }
    if taken != next {
        l.b.bind(taken);
    }
}
