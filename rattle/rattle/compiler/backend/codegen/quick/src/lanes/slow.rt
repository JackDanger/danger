// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operations on vectors, one lane at a time.

ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Holding use
    ArgumentsExist, DatumExists, IsBacked, SpendsExisting, YieldsExisting
};
ghost { from Rattle.flat.specs.Internal.Operating.Sides use SideExists };
ghost {
  from Rattle.flat.specs.Internal.Operating.Slow use
    CanStart, DoesScalar, DoesTask, DoesVector, FillsIf, IsLike, MakesLane, WorksSlowly, fair_in,
    is_cooked, right_in, side_at
};
ghost { from Rattle.flat.specs.Internal.Types use HasWidth, IsType };
ghost {
  from Rattle.flat.types use data-Form as Form, lanes-tasks-Each as Each, lanes-tasks-Task as Task
};
ghost { from Rattle.limits.specs.TheConstants use MAX_SLOW_LANES };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::data::halves::joined;
use crate::data::vectors::{TWO_WORDS, unpacked};
use crate::data::{Datum, Form, Lowerer, Type, WORD, parts, several};
use crate::lanes::doubling::twice;
use crate::lanes::halving::{half, part};
use crate::lanes::moving::{add_lane, bits, get, is_index};
use crate::lanes::picks::{shuffle, swizzle};
use crate::lanes::sides::{NO_SIDE, Side, Sides, flag, lane, own_lane, pick, sign};
use crate::lanes::tasks::{Each, Recipe, Task};
use crate::lanes::{casts, doubling, flags, floats, halving, integers, masks, sums, threes};
use crate::scalars;
use crate::scalars::floats::mul_add;
use flat_ir::*;
use mir::BinaryOp;

/// Takes the `arguments`. The result has the type `ty`.
pub fn on_arguments<level l>(l: &mut Lowerer, task: Task<'_>, ty: Type, sides: Sides) -> Datum
where
    l >= 1,
    logic l
    requires exist {
        IsBacked l.old × ArgumentsExist l.old × IsType ty × SideExists l.old sides.made
    }
    requires sides {
        SideExists l.old sides.a × SideExists l.old sides.b × SideExists l.old sides.c
    }
    ensures meaning { WorksSlowly l.old l.new task ty sides result }
    ensures exists { SpendsExisting l.old l.new × DatumExists l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let a = argument(l, 0, sides.a, NO_SIDE);
    let b = argument(l, 1, sides.b, a);
    let c = argument(l, 2, sides.c, b);
    if l.arguments.len() != task.operand_count()
        || !can_start(&task, ty, sides)
        || is_large(a)
        || is_large(b)
        || is_large(c)
    {
        return WORD.at(l.decline());
    }
    l.arguments.clear();
    let value = run(l, task, ty, sides.made, a, b, c);
    l.is_supported &= value.ty == ty;
    value
}

fn argument(l: &Lowerer, index: u32, side: Side, otherwise: Side) -> Side
    requires { ArgumentsExist l.now × SideExists l.now side × SideExists l.now otherwise }
    ensures meaning { result ≡ side_at l.now.arguments index side otherwise }
    ensures exists { SideExists l.now result }
{
    if index < l.arguments.len() {
        Side {
            value: l.arguments.item(index).0,
            ..side
        }
    } else {
        otherwise
    }
}

#[inline(always)]
fn is_large(side: Side) -> bool
    ensures { side.value.ty.form ≡ Form.Memory → IsTrue result }
{
    side.value.ty.form == Form::Memory
}

fn can_start(task: &Task<'_>, ty: Type, sides: Sides) -> bool
    requires { HasWidth sides.made.lane × (sides.made.count < 65) }
    ensures { IsTrue result → CanStart task.now ty sides }
{
    let size = sides.made.count * sides.made.lane.size;
    let is_full = ty.form == Form::Words && 0 < size && ty.size == size;
    match task {
        Task::Builds(Each::Sets) => is_full && sides.c.count == 0,
        Task::Builds(Each::Follows) => is_full && sides.a.count == 0,
        Task::Folds(_) => sides.a.count == 0,
        Task::Gets | Task::TakesSigns => true,
        _ => is_full,
    }
}

fn run<level l>(
    l: &mut Lowerer,
    task: Task<'_>,
    ty: Type,
    made: Side,
    a: Side,
    b: Side,
    c: Side,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b × SideExists l.old c }
    requires made { IsType ty × SideExists l.old made }
    ensures meaning { DoesTask l.old l.new task ty made a b c result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    match task {
        Task::Builds(each) => build_short(l, each, ty, made, a, b, c),
        Task::Shuffles(indices) => shuffle(l, indices, ty, made, a, b),
        Task::Swizzles(block) => swizzle(l, block, ty, made, a, b),
        Task::Folds(operator) => fold(l, operator, a, b),
        Task::Gets => get(l, a, b),
        Task::TakesSigns => masks::signs(l, a),
        Task::Other => WORD.at(l.decline()),
    }
}

fn build_short<level l>(
    l: &mut Lowerer,
    each: Each,
    ty: Type,
    made: Side,
    a: Side,
    b: Side,
    c: Side,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b × SideExists l.old c }
    requires made { IsType ty × SideExists l.old made }
    ensures meaning { DoesVector l.old l.new (Task.Builds each) ty made a b c result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if !doubling::fits(each, made, a, b, c) || !doubling::pays(l, each, made, a, b, c) {
        return build_any(l, each, ty, made, a, b, c);
    }
    let own = several::words(2 * halving::bytes(made));
    let x = twice(l, a, made);
    let y = twice(l, b, made);
    let z = twice(l, c, made);
    let both = build_one(l, each, own, doubling::of_result(made), x, y, z);
    if both.ty != own || both.at >= NONE - 2 {
        return WORD.at(l.decline());
    }
    several::part(both, 0)
}

/// Of up to eight vectors a side.
fn build_any<level l>(
    l: &mut Lowerer,
    each: Each,
    ty: Type,
    made: Side,
    a: Side,
    b: Side,
    c: Side,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b × SideExists l.old c }
    requires made { IsType ty × SideExists l.old made }
    ensures meaning { DoesVector l.old l.new (Task.Builds each) ty made a b c result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let count = halving::bytes(made) / 16;
    if count > 8 || !halving::splits(each, 64, made, a, b, c) {
        return build_four(l, each, ty, made, a, b, c);
    }
    let (own, half) = (several::words(8 * count), halving::of_result(made));
    let low = build_four(l, each, own, half, part(a, 0), part(b, 0), part(c, 0));
    let high = build_four(l, each, own, half, part(a, 1), part(b, 1), part(c, 1));
    if low.ty != own || high.ty != own {
        return WORD.at(l.decline());
    }
    several::joined(l, count, low, high)
}

fn build_four<level l>(
    l: &mut Lowerer,
    each: Each,
    ty: Type,
    made: Side,
    a: Side,
    b: Side,
    c: Side,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b × SideExists l.old c }
    requires made { IsType ty × SideExists l.old made }
    ensures meaning { DoesVector l.old l.new (Task.Builds each) ty made a b c result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let count = halving::bytes(made) / 16;
    if count > 8 || !halving::splits(each, 32, made, a, b, c) {
        return build_two(l, each, ty, made, a, b, c);
    }
    let (own, half) = (several::words(8 * count), halving::of_result(made));
    let low = build_two(l, each, own, half, part(a, 0), part(b, 0), part(c, 0));
    let high = build_two(l, each, own, half, part(a, 1), part(b, 1), part(c, 1));
    if low.ty != own || high.ty != own {
        return WORD.at(l.decline());
    }
    several::joined(l, count, low, high)
}

fn build_two<level l>(
    l: &mut Lowerer,
    each: Each,
    ty: Type,
    made: Side,
    a: Side,
    b: Side,
    c: Side,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b × SideExists l.old c }
    requires made { IsType ty × SideExists l.old made }
    ensures meaning { DoesVector l.old l.new (Task.Builds each) ty made a b c result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if !halving::fits(each, made, a, b, c) {
        return build_one(l, each, ty, made, a, b, c);
    }
    if halving::is_splat(each, made, a) {
        let vector = floats::whole(l, a);
        let both = unpacked(l, vector);
        return joined(l, both, both);
    }
    let part = halving::of_result(made);
    let low = build_one(l, each, TWO_WORDS, part, half(a, 0), half(b, 0), half(c, 0));
    let high = build_one(l, each, TWO_WORDS, part, half(a, 1), half(b, 1), half(c, 1));
    if low.ty != TWO_WORDS || high.ty != TWO_WORDS {
        return WORD.at(l.decline());
    }
    joined(l, low, high)
}

fn build_one<level l>(
    l: &mut Lowerer,
    each: Each,
    ty: Type,
    made: Side,
    a: Side,
    b: Side,
    c: Side,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b × SideExists l.old c }
    requires made { IsType ty × SideExists l.old made }
    ensures meaning { DoesVector l.old l.new (Task.Builds each) ty made a b c result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if threes::selects(each, made, a, b, c) {
        threes::select_at_once(l, made, a, b, c)
    } else if threes::fuses(each, made, a, b, c) {
        threes::fuse_at_once(l, made, a, b, c)
    } else {
        build_or_cast(l, each, ty, made, a, b, c)
    }
}

fn build_or_cast<level l>(
    l: &mut Lowerer,
    each: Each,
    ty: Type,
    made: Side,
    a: Side,
    b: Side,
    c: Side,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b × SideExists l.old c }
    requires made { IsType ty × SideExists l.old made }
    ensures meaning { DoesVector l.old l.new (Task.Builds each) ty made a b c result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if casts::keeps(each, made, a) {
        casts::keep(l, a)
    } else if casts::widens(each, made, a) {
        casts::widen(l, a)
    } else if casts::narrows(each, made, a) {
        casts::narrow(l, made, a)
    } else if casts::takes_magnitudes(each, made, a) {
        casts::magnitudes(l, a)
    } else {
        build_or_operate(l, each, ty, made, a, b, c)
    }
}

fn build_or_operate<level l>(
    l: &mut Lowerer,
    each: Each,
    ty: Type,
    made: Side,
    a: Side,
    b: Side,
    c: Side,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b × SideExists l.old c }
    requires made { IsType ty × SideExists l.old made }
    ensures meaning { DoesVector l.old l.new (Task.Builds each) ty made a b c result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if let Some(operator) = integers::operator(each, made, a, b) {
        return integers::compute(l, operator, a, b);
    }
    if let Some(operator) = integers::test(each, made, a, b) {
        return integers::weigh(l, operator, a, b);
    }
    if integers::flips(each, made, a) {
        return integers::flip(l, a);
    }
    build(l, each, ty, made, a, b, c)
}

fn build<level l>(
    l: &mut Lowerer,
    each: Each,
    ty: Type,
    made: Side,
    a: Side,
    b: Side,
    c: Side,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b × SideExists l.old c }
    requires made { IsType ty × SideExists l.old made }
    ensures meaning { DoesVector l.old l.new (Task.Builds each) ty made a b c result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if let Some(way) = floats::way(each, made, a, b) {
        return floats::at_once(l, way, made, a, b);
    }
    if flags::fits(each, made, a, b, c) {
        return flags::at_once(l, made, a, b, c);
    }
    for index in 0..made.count {
        let value = in_lane(l, each, made.lane, index, a, b, c);
        add_lane(l, made, index, value);
    }
    parts::construct(l, ty, ANY)
}

fn in_lane<level l>(
    l: &mut Lowerer,
    each: Each,
    ty: Type,
    index: u32,
    a: Side,
    b: Side,
    c: Side,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b × SideExists l.old c }
    requires made { HasWidth ty × (index < MAX_SLOW_LANES) }
    ensures meaning {
        MakesLane l.old l.new a b c (fair_in ty a b c each) (right_in ty a b c each) index result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    match each {
        Each::Computes(recipe) => compute(l, recipe, ty, index, a, b),
        Each::Tests(recipe) => {
            let answer = compute(l, recipe, ty, index, a, b);
            all_ones(l, ty, answer)
        }
        Each::Selects => select(l, index, a, b, c),
        Each::Follows => follow(l, index, a, b, c),
        Each::Sets => set(l, index, a, b, c),
        Each::Counts => bits(l, ty, index as u64),
        Each::Fuses => fuse(l, index, a, b, c),
    }
}

fn fuse<level l>(l: &mut Lowerer, index: u32, a: Side, b: Side, c: Side) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b × SideExists l.old c }
    requires inside { index < MAX_SLOW_LANES }
    ensures meaning {
        MakesLane l.old l.new a b c
          (fair_in a.lane a b c Each.Fuses)
          (right_in a.lane a b c Each.Fuses)
          index result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let ty = a.lane;
    if !ty.is_float() || b.lane != ty || c.lane != ty {
        return WORD.at(l.decline());
    }
    let left = own_lane(l, a, index);
    let right = own_lane(l, b, index);
    let addend = own_lane(l, c, index);
    ty.at(mul_add(l, ty, left.at, right.at, addend.at))
}

fn compute<level l>(
    l: &mut Lowerer,
    recipe: Recipe,
    ty: Type,
    index: u32,
    a: Side,
    b: Side,
) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b }
    requires made { HasWidth ty × (index < MAX_SLOW_LANES) }
    ensures meaning {
        MakesLane l.old l.new a b b
          (is_cooked ty a b b recipe)
          (λ it own. IsLike result.ty (it.lanes own))
          index result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let first = own_lane(l, a, index);
    match recipe {
        Recipe::Copies => first,
        Recipe::Unary(operator) => scalars::unary(l, operator, first.ty, first.at),
        Recipe::Binary(operator) => {
            let second = own_lane(l, b, index);
            scalars::binary(l, operator, first, second)
        }
        Recipe::Converts => ty.at(scalars::convert(l, first.ty, ty, first.at)),
        Recipe::Truncates => ty.at(scalars::truncate(l, first.ty, ty, first.at)),
        Recipe::Saturates => ty.at(scalars::saturate(l, first.ty, ty, first.at)),
        Recipe::Reinterprets => ty.at(scalars::reinterpret(l, first.ty, ty, first.at)),
    }
}

fn all_ones<level l>(l: &mut Lowerer, ty: Type, answer: Datum) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × DatumExists l.old answer × HasWidth ty }
    ensures meaning { FillsIf l.old l.new ty answer result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if answer.ty.form != Form::Bool {
        return WORD.at(l.decline());
    }
    let ones = bits(l, ty, mask(ty.width()));
    let zero = bits(l, ty, 0);
    pick(l, answer.at, ones, zero)
}

fn select<level l>(l: &mut Lowerer, index: u32, a: Side, b: Side, c: Side) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b × SideExists l.old c }
    requires inside { index < MAX_SLOW_LANES }
    ensures meaning {
        MakesLane l.old l.new a b c
          (fair_in a.lane a b c Each.Selects)
          (right_in a.lane a b c Each.Selects)
          index result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let test = sign(l, a, index);
    let on_true = lane(l, b, index, Form::Unsigned);
    let on_false = lane(l, c, index, Form::Unsigned);
    pick(l, test, on_true, on_false)
}

fn follow<level l>(l: &mut Lowerer, index: u32, a: Side, b: Side, c: Side) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b × SideExists l.old c }
    requires inside { index < MAX_SLOW_LANES }
    ensures meaning {
        MakesLane l.old l.new a b c
          (fair_in a.lane a b c Each.Follows)
          (right_in a.lane a b c Each.Follows)
          index result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let test = flag(l, a, index);
    let on_true = lane(l, b, index, Form::Unsigned);
    let on_false = lane(l, c, index, Form::Unsigned);
    pick(l, test, on_true, on_false)
}

fn set<level l>(l: &mut Lowerer, index: u32, a: Side, b: Side, c: Side) -> Datum
where
    l >= 1,
    logic l
    requires exist { IsBacked l.old × SideExists l.old a × SideExists l.old b × SideExists l.old c }
    requires inside { index < MAX_SLOW_LANES }
    ensures meaning {
        MakesLane l.old l.new a b c
          (fair_in a.lane a b c Each.Sets)
          (right_in a.lane a b c Each.Sets)
          index result
    }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let place = own_lane(l, b, index);
    let test = is_index(l, place, EQUAL, index);
    let new = lane(l, c, index, Form::Unsigned);
    let old = lane(l, a, index, Form::Unsigned);
    pick(l, test, new, old)
}

fn fold<level l>(l: &mut Lowerer, operator: BinaryOp, a: Side, b: Side) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × SideExists l.old a × SideExists l.old b }
    ensures meaning { DoesScalar l.old l.new (Task.Folds operator) a b result }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    if sums::fits(operator, a, b) {
        return sums::at_once(l, a, b);
    }
    let mut total = own_lane(l, a, 0);
    for index in 0..b.count {
        let next = own_lane(l, b, index);
        total = scalars::binary(l, operator, total, next);
    }
    total
}
