// Modified by Anthropic, 2026-12-14

//! Operations on the lanes of integers of a vector.

ghost { from Rattle.flat.specs.Internal.Data use SameLists };
ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Holding use
    DatumExists, IsBacked, StaysListed, StaysListedWith, YieldsExisting
};
ghost {
  from Rattle.flat.specs.Internal.Operating.Lanes use
    FindsLane, IsEither, IsFull, IsLaneType, IsOne, Spreads, Works, WorksWhole, result_type
};
ghost { from Rattle.flat.specs.Internal.Operating.Listed use HasWork };
ghost {
  from Rattle.flat.specs.Internal.Operating.Long use
    IsTest, OnNone, OnOne, OnThree, OnTwo, TakesSigns, blended, chosen, flip, in_order, on, spread
};
ghost { from Rattle.flat.specs.Internal.Types use HasWidth, is_signed };
ghost { from Rattle.flat.types use lanes-Work as Work };
ghost { from Rattle.layout.specs.Internal.Functions use IsCurrent };
ghost { from Rattle.mir.specs.Meaning use vector_op_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

mod casts;
mod flags;
mod doubling;
mod floats;
mod halving;
mod highs;
mod integers;
pub mod listed;
mod masks;
pub mod moving;
mod packs;
pub mod picks;
mod products;
mod shifts;
pub mod sides;
pub mod slow;
mod sums;
pub mod tasks;
mod threes;
mod tops;
mod weaving;
mod wide;

use crate::data::vectors::{packed, unpacked};
use crate::data::{Datum, Lowerer, Type, WORD};
use crate::fold;
use flat_ir::*;
use layout::{Layouts, ShapeId};
use mir::{BinaryOp, IntTy, Mask, Mode, Rvalue, Ty, UnaryOp, VectorOp};

/// What a statement on vectors does with its operands.
#[derive(Clone, Copy)]
pub enum Work {
    /// It keeps the bytes.
    Moves,
    Fills,
    Computes(BinaryOp),
    Complements,
    Tests(BinaryOp),
    TakesSigns,
    Selects,
    Other,
}

#[total]
pub fn work_of(op: &VectorOp<'_>) -> Work
    ensures { HasWork (vector_op_of op.now) result }
{
    match op {
        VectorOp::FromArray(_) => Work::Moves,
        VectorOp::ToArray(_) => Work::Moves,
        VectorOp::Reinterpret(_) => Work::Moves,
        VectorOp::EachLane(Rvalue::Operand(_)) => Work::Fills,
        VectorOp::EachLane(Rvalue::Binary(operator, _, _, _)) => Work::Computes(*operator),
        VectorOp::EachLane(Rvalue::Unary(UnaryOp::Not, _, _)) => Work::Complements,
        VectorOp::AllOnesIf(Rvalue::Binary(operator, _, _, _)) => Work::Tests(*operator),
        VectorOp::ToBitmask(_) => Work::TakesSigns,
        VectorOp::Select(Mask::TopBits(_), _, _) => Work::Selects,
        _ => Work::Other,
    }
}

/// The type, if it is an integer that can be a lane.
pub fn integer<level l>(l: &mut Lowerer, layouts: &Layouts<'_>, shape: Option<ShapeId>) -> Type
where
    l >= 1,
    logic l
    requires { IsBacked l.old × IfSome shape (IsCurrent layouts.now) }
    ensures meaning { FindsLane IsOne layouts.now l.old l.new shape result }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new × HasWidth result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if let Some(shape) = shape
        && let layout::Kind::Scalar(ty) = layouts.kind(shape)
        && is_integer(ty)
    {
        return l.scalar_type(ty);
    }
    l.decline();
    WORD
}

#[inline(always)]
#[total]
fn is_integer(ty: Ty) -> bool
    ensures { IsTrue result → IsLaneType ty }
{
    match ty {
        Ty::Int(IntTy::U128) | Ty::Int(IntTy::I128) => false,
        Ty::Int(_) => true,
        _ => false,
    }
}

/// The type of the lanes of a vector of integers that has this many bytes.
pub fn lane_of<level l>(
    l: &mut Lowerer,
    layouts: &Layouts<'_>,
    shape: Option<ShapeId>,
    bytes: u32,
) -> Type
where
    l >= 1,
    logic l
    requires { IsBacked l.old × IfSome shape (IsCurrent layouts.now) }
    ensures meaning { FindsLane (IsFull bytes) layouts.now l.old l.new shape result }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new × HasWidth result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if let Some(shape) = shape
        && let layout::Kind::Simd(_) = layouts.kind(shape)
        && layouts.layout(shape).size() == bytes as u64
    {
        return integer(l, layouts, layouts.element(shape));
    }
    l.decline();
    WORD
}

/// The same, of an operand that may also be an integer.
pub fn lane_in<level l>(
    l: &mut Lowerer,
    layouts: &Layouts<'_>,
    shape: Option<ShapeId>,
    bytes: u32,
) -> Type
where
    l >= 1,
    logic l
    requires { IsBacked l.old × IfSome shape (IsCurrent layouts.now) }
    ensures meaning { FindsLane (IsEither bytes) layouts.now l.old l.new shape result }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListed l.old l.new × HasWidth result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let Some(own) = shape else {
        l.decline();
        return WORD;
    };
    match layouts.kind(own) {
        layout::Kind::Scalar(_) => integer(l, layouts, Some(own)),
        _ => lane_of(l, layouts, Some(own), bytes),
    }
}

/// A vector, or an integer in each lane. The lane is what `lane_in` gives for its type.
pub fn in_lanes<level l>(l: &mut Lowerer, value: Datum, lane: Type) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × DatumExists l.old value × HasWidth lane }
    ensures meaning { Spreads l.old l.new value lane result }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if !value.ty.is_scalar() {
        packed(l, value)
    } else if value.ty == lane {
        fold::vectors::broadcast(&mut l.b, lane.width(), value.at)
    } else {
        l.decline()
    }
}

/// On the operands that the work has, a mask first. The result's lanes are as wide as theirs.
pub fn any_vector<level l>(
    l: &mut Lowerer,
    work: Work,
    lane: Type,
    a: Value,
    b: Value,
    c: Value,
) -> Datum
where
    l >= 1,
    logic l
    requires exist {
        IsBacked l.old × ValueExists l.old.b a × ValueExists l.old.b b × ValueExists l.old.b c
    }
    requires sized { HasWidth lane }
    ensures meaning { Works l.old l.new work lane a b c result }
    ensures typed { result.ty ≡ result_type 16 work }
    ensures lists { SameLists l.old l.new }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let vector = match work {
        Work::Fills => a,
        Work::Computes(operator) => computed(l, operator, lane, a, b),
        Work::Complements => flipped(l, a),
        Work::Tests(operator) => compare(l, operator, lane, a, b),
        Work::TakesSigns => return WORD.at(tops::signs(l, lane.width(), a)),
        Work::Selects => select(l, lane.width(), a, b, c),
        _ => l.decline(),
    };
    unpacked(l, vector)
}

pub(crate) fn on_lanes<level l>(
    l: &mut Lowerer,
    code: u8,
    width: u8,
    left: Value,
    right: Value,
) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    ensures meaning { OnTwo l.old l.new result left right (on code width) }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if has_lanes(code, width) {
        fold::vectors::lanes(&mut l.b, code, width, left, right)
    } else {
        l.decline()
    }
}

fn filled<level l>(l: &mut Lowerer, word: u64) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old }
    ensures meaning { OnNone l.old l.new result (spread 8 word) }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let word = fold::constant(&mut l.b, word);
    fold::vectors::broadcast(&mut l.b, 8, word)
}

fn flipped<level l>(l: &mut Lowerer, value: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b value }
    ensures meaning { OnOne l.old l.new result value flip }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let ones = filled(l, u64::MAX);
    on_lanes(l, LANE_XOR, 8, value, ones)
}

/// Some lanes take several operations.
fn computed<level l>(
    l: &mut Lowerer,
    operator: BinaryOp,
    lane: Type,
    left: Value,
    right: Value,
) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    requires sized { HasWidth lane }
    ensures meaning {
        (c : _) → WorksWhole l.old l.new (Work.Computes operator) lane left right c result
    }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    match operator {
        BinaryOp::Shl(Mode::Strict | Mode::Wrapping) => {
            shifts::shift(l, SHL, lane.width(), left, right)
        }
        BinaryOp::Shr(Mode::Strict | Mode::Wrapping) if !lane.is_signed() => {
            shifts::shift(l, SHR, lane.width(), left, right)
        }
        BinaryOp::Shr(Mode::Strict | Mode::Wrapping) if lane.size < 8 => {
            shifts::shift(l, SAR, lane.width(), left, right)
        }
        BinaryOp::Min(Mode::Strict) if lane.size == 8 => wide::least(l, lane, left, right),
        BinaryOp::Max(Mode::Strict) if lane.size == 8 => wide::most(l, lane, left, right),
        BinaryOp::Mul(Mode::Wrapping) if lane.size == 8 => products::of_words(l, lane, left, right),
        BinaryOp::Mul(Mode::Wrapping) if lane.size == 1 => products::of_bytes(l, lane, left, right),
        _ => binary(l, operator, lane, left, right),
    }
}

fn binary<level l>(
    l: &mut Lowerer,
    operator: BinaryOp,
    lane: Type,
    left: Value,
    right: Value,
) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    requires sized { HasWidth lane }
    ensures meaning {
        (c : _) → WorksWhole l.old l.new (Work.Computes operator) lane left right c result
    }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let is_signed = lane.is_signed();
    let code = match operator {
        BinaryOp::Add(Mode::Wrapping) => LANE_ADD,
        BinaryOp::Sub(Mode::Wrapping) => LANE_SUB,
        BinaryOp::Mul(Mode::Wrapping) => LANE_MULTIPLY,
        BinaryOp::Add(Mode::Saturating) if is_signed => LANE_ADD_CLAMPED_SIGNED,
        BinaryOp::Add(Mode::Saturating) => LANE_ADD_CLAMPED,
        BinaryOp::Sub(Mode::Saturating) if is_signed => LANE_SUB_CLAMPED_SIGNED,
        BinaryOp::Sub(Mode::Saturating) => LANE_SUB_CLAMPED,
        BinaryOp::Min(Mode::Strict) if is_signed => LANE_MIN_SIGNED,
        BinaryOp::Min(Mode::Strict) => LANE_MIN,
        BinaryOp::Max(Mode::Strict) if is_signed => LANE_MAX_SIGNED,
        BinaryOp::Max(Mode::Strict) => LANE_MAX,
        BinaryOp::BitAnd => LANE_AND,
        BinaryOp::BitOr => LANE_OR,
        BinaryOp::BitXor => LANE_XOR,
        _ => return l.decline(),
    };
    on_lanes(l, code, lane.width(), left, right)
}

/// All ones in the lanes where the test holds.
fn compare<level l>(
    l: &mut Lowerer,
    operator: BinaryOp,
    lane: Type,
    left: Value,
    right: Value,
) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b left × ValueExists l.old.b right }
    requires sized { HasWidth lane }
    ensures meaning {
        (c : _) → WorksWhole l.old l.new (Work.Tests operator) lane left right c result
    }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    match operator {
        BinaryOp::Eq => on_lanes(l, LANE_EQUAL, lane.width(), left, right),
        BinaryOp::Ne => {
            let same = on_lanes(l, LANE_EQUAL, lane.width(), left, right);
            flipped(l, same)
        }
        BinaryOp::Gt => wide::ordered(l, lane, left, right, true),
        BinaryOp::Lt => wide::ordered(l, lane, right, left, true),
        BinaryOp::Ge => wide::ordered(l, lane, left, right, false),
        BinaryOp::Le => wide::ordered(l, lane, right, left, false),
        _ => l.decline(),
    }
}

/// Whether the first is above the second, or, unless it is strict, the same.
fn ordered<level l>(l: &mut Lowerer, lane: Type, high: Value, low: Value, is_strict: bool) -> Value
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × ValueExists l.old.b high × ValueExists l.old.b low }
    requires sized { HasWidth lane }
    ensures meaning {
        OnTwo l.old l.new result high low
          (in_order (is_signed lane.form) is_strict (min lane.size 8))
    }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let width = lane.width();
    if lane.is_signed() && is_strict {
        on_lanes(l, LANE_GREATER, width, high, low)
    } else if lane.is_signed() {
        let below = on_lanes(l, LANE_GREATER, width, low, high);
        flipped(l, below)
    } else if is_strict {
        let most = on_lanes(l, LANE_MAX, width, high, low);
        let not_above = on_lanes(l, LANE_EQUAL, width, most, low);
        flipped(l, not_above)
    } else {
        let most = on_lanes(l, LANE_MAX, width, high, low);
        on_lanes(l, LANE_EQUAL, width, most, high)
    }
}

fn signs<level l>(l: &mut Lowerer, width: u8, mask: Value) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValueExists l.old.b mask }
    ensures meaning { TakesSigns l.old l.new width mask result }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if matches!(width, 1 | 4 | 8) {
        fold::vectors::signs(&mut l.b, width, mask)
    } else {
        l.decline()
    }
}

/// By the top bit of each lane of the mask.
fn select<level l>(
    l: &mut Lowerer,
    width: u8,
    mask: Value,
    on_true: Value,
    on_false: Value,
) -> Value
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old
        × ValueExists l.old.b mask
        × ValueExists l.old.b on_true
        × ValueExists l.old.b on_false
    }
    ensures meaning { OnThree l.old l.new result mask on_true on_false (chosen width) }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let test = l.b.at(mask);
    if test.kind == Kind::Lanes && test.width == width && is_test(test.x, width) {
        let is_less = test.x == LANE_FLOAT_LESS;
        return if is_less && test.a == on_true && test.b == on_false {
            on_lanes(l, LANE_FLOAT_MIN, width, on_true, on_false)
        } else if is_less && test.a == on_false && test.b == on_true {
            on_lanes(l, LANE_FLOAT_MAX, width, on_true, on_false)
        } else {
            blend(l, mask, on_true, on_false)
        };
    }
    let zero = filled(l, 0);
    let picks = on_lanes(l, LANE_GREATER, width, zero, mask);
    blend(l, picks, on_true, on_false)
}

/// Whether it sets all of a lane's bits or none.
#[total]
fn is_test(code: u8, width: u8) -> bool
    ensures { IsTrue result → IsTest code width }
{
    match code {
        LANE_EQUAL | LANE_GREATER => matches!(width, 1 | 2 | 4 | 8),
        LANE_FLOAT_EQUAL..=LANE_FLOAT_NOT_EQUAL => matches!(width, 4 | 8),
        _ => false,
    }
}

/// By each bit of the mask.
fn blend<level l>(l: &mut Lowerer, picks: Value, on_true: Value, on_false: Value) -> Value
where
    l >= 1,
    logic l
    requires {
        IsBacked l.old
        × ValueExists l.old.b picks
        × ValueExists l.old.b on_true
        × ValueExists l.old.b on_false
    }
    ensures meaning { OnThree l.old l.new result picks on_true on_false blended }
    ensures lists { SameLists l.old l.new }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let first = on_lanes(l, LANE_AND, 8, picks, on_true);
    let second = on_lanes(l, LANE_AND_NOT, 8, picks, on_false);
    on_lanes(l, LANE_OR, 8, first, second)
}
