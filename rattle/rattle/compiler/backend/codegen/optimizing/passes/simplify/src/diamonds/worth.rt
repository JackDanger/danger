// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a diamond is worth flattening: its arms are short, it tests what a loop has just loaded,
//! or it is a turn of a search that is unrolled.

ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid_flow.types use graph-Graph as Graph };
ghost { from Rattle.simplify.specs.Flattening use AllCheap, Cheaply, Shaped };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::branches::spans::moves_briefly;
use crate::diamonds::costs::{MAX_COST, MAX_LINES, MAX_SELECTS, cost, cost_in_map, selects};
use crate::diamonds::counting::counts_past;
use crate::diamonds::folds::may_end;
use crate::diamonds::picking::{is_better_predicted, keeps_place};
use crate::diamonds::recurrences::Recurrences;
use crate::diamonds::savings::{has_slow_float, moves, shared_addresses, shared_lines};
use crate::diamonds::{Diamond, Wanted, chosen, keys, machines, predicted, rests, running, states};
use crate::ssa::roles::Roles;
use crate::unroll::waiting::carries_floats;
use crate::walk::deciding::ways::is_equality;
use ids::Class;
use machine::Float;
use mid::{BLOCKS, FloatCond, Func, Inst, Operand, Test};
use mid_flow::graph::{EDGES, Graph};
use mid_flow::loops::Loops;
use mid_func::operand::{imm, is_imm, reg, same};

pub fn arm_cost(f: &Func, roles: &Roles, d: &Diamond) -> u32
    requires { Good f.now × Within_ d.now.yes.body f.now.ninsts × Within_ d.now.no.body f.now.ninsts }
    ensures {
        result ≤ 32
        → AllCheap f.now roles.now d.now.yes.body × AllCheap f.now roles.now d.now.no.body
    }
{
    cost(f, roles, d.yes.body) + cost(f, roles, d.no.body)
}

/// The most selects that take the place of a branch which exchanges two values.
const MAX_SWAPPED: u32 = 8;

fn picks_pair(f: &Func, roles: &Roles, d: &Diamond, a: Operand, b: Operand) -> bool
    requires {
        Good f.now × Within_ d.now.yes.inputs f.now.ninsts × Within_ d.now.no.inputs f.now.ninsts
    }
{
    for k in 0..d.yes.inputs.len {
        let inst = f.insts[(d.yes.inputs.first + k) as usize];
        if let Inst::Select { yes, no, .. } = chosen(f, roles, d, inst) {
            if same(yes, a) && same(no, b) {
                return true;
            }
        }
    }
    false
}

/// Whether each select has another that picks the same two values the other way round.
fn swaps(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires {
        Good f.now × Within_ d.now.yes.inputs f.now.ninsts × Within_ d.now.no.inputs f.now.ninsts
    }
{
    for k in 0..d.yes.inputs.len {
        let inst = f.insts[(d.yes.inputs.first + k) as usize];
        if let Inst::Select { yes, no, .. } = chosen(f, roles, d, inst) {
            if !picks_pair(f, roles, d, no, yes) {
                return false;
            }
        }
    }
    true
}

pub fn is_cheap(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
    ensures { T result → Cheaply f.now roles.now d.now }
{
    let cost = arm_cost(f, roles, d);
    let picks = selects(f, roles, d);
    if cost == 0 && MAX_SELECTS < picks && picks <= MAX_SWAPPED {
        return swaps(f, roles, d) && !is_better_predicted(f, roles, d);
    }
    cost <= MAX_COST
        && picks <= MAX_SELECTS
        && cost + picks <= MAX_LINES
        && !is_better_predicted(f, roles, d)
}

/// Whether a select picks the place from which the test loads. Each turn would then wait for the
/// load of the turn before.
fn moves_place(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    let own = f.blocks[d.from.id as usize].insts;
    for k in 0..d.yes.inputs.len {
        let inst = f.insts[(d.yes.inputs.first + k) as usize];
        if let Inst::Select { yes, no, .. } = chosen(f, roles, d, inst) {
            if predicted::tests_at(f, own, d.test, yes) || predicted::tests_at(f, own, d.test, no) {
                return true;
            }
        }
    }
    false
}

/// The most instructions that run speculatively where a loop tests what it has just loaded.
const MAX_COST_ON_DATA: u32 = 8;

/// Whether the branch is in a loop and tests a value that its block loads. Such a test is seldom
/// predicted, so longer arms are worth running.
fn pays_on_data(f: &Func, loops: &Loops, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
    ensures { T result → Cheaply f.now roles.now d.now }
{
    if loops.depth[d.from.id as usize] == 0 {
        return false;
    }
    if !predicted::tests_load(f, f.blocks[d.from.id as usize].insts, d.test) {
        return false;
    }
    let rows = arm_cost(f, roles, d);
    if rows > MAX_ROWS {
        return false;
    }
    let cost = rows.saturating_sub(shared_addresses(f, d.yes.body, d.no.body));
    let picks = selects(f, roles, d);
    cost <= MAX_COST_ON_DATA
        && picks <= MAX_SELECTS
        && !is_better_predicted(f, roles, d)
        && !moves_place(f, roles, d)
}

fn counts(f: &Func, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    counts_past(f, d.yes.body, d.no.inputs) || counts_past(f, d.no.body, d.yes.inputs)
}

/// Whether the diamond, in a loop, tests floats, and picks a float or, by `<`, one number, as a
/// search for the least item does.
fn picks_by_floats(f: &Func, loops: &Loops, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    let Test::Float { cond, .. } = d.test else {
        return false;
    };
    loops.depth[d.from.id as usize] > 0
        && (picks_float(f, roles, d) || (cond == FloatCond::Lt && selects(f, roles, d) == 1))
}

/// The most lines in the arms, of which some cost nothing.
const MAX_ROWS: u32 = 12;

/// Whether the arms are cheap once the lines that both start with count once.
fn pays_by_sharing(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
    ensures { T result → Cheaply f.now roles.now d.now }
{
    let rows = arm_cost(f, roles, d);
    let shared = shared_lines(f, d.yes.body, d.no.body);
    if rows > MAX_ROWS || shared == 0 {
        return false;
    }
    let picks = selects(f, roles, d);
    if picks > MAX_SELECTS {
        return false;
    }
    let cost = rows.saturating_sub(shared);
    cost <= MAX_COST && cost + picks <= MAX_LINES && !is_better_predicted(f, roles, d)
}

/// A test of a float against itself looks for a NaN, and is well predicted.
fn looks_for_nan(test: Test) -> bool {
    match test {
        Test::Float { lhs, rhs, .. } => lhs.id == rhs.id,
        Test::Int { .. } => false,
    }
}

/// So is a test against an infinity, which the block sets.
fn looks_for_infinity(f: &Func, d: &Diamond) -> bool {
    let Test::Float {
        f: format,
        lhs,
        rhs,
        ..
    } = d.test
    else {
        return false;
    };
    let infinity = match format {
        Float::F32 => f32::INFINITY.to_bits() as u64,
        Float::F64 => f64::INFINITY.to_bits(),
    };
    let own = f.blocks[d.from.id as usize % BLOCKS].insts;
    let lines = f.insts.iter().skip(own.first as usize);
    lines.take(own.len as usize).any(|line| match *line {
        Inst::Move { dst, src } => {
            (dst.id == lhs.id || dst.id == rhs.id) && same(src, imm(infinity))
        }
        _ => false,
    })
}

/// Whether the diamond, in a loop, picks a float, and its arms are cheap without their moves.
fn pays_without_moves(f: &Func, loops: &Loops, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
    ensures { T result → Cheaply f.now roles.now d.now }
{
    let rows = cost_in_map(f, roles, d.yes.body) + cost_in_map(f, roles, d.no.body);
    if rows > MAX_ROWS || selects(f, roles, d) > MAX_SELECTS {
        return false;
    }
    let moved = moves(f, roles, d.yes.body) + moves(f, roles, d.no.body);
    loops.depth[d.from.id as usize] > 0
        && rows.saturating_sub(moved) <= MAX_COST
        && picks_float(f, roles, d)
        && !looks_for_nan(d.test)
        && !has_slow_float(f, d.yes.body)
        && !has_slow_float(f, d.no.body)
        && !is_better_predicted(f, roles, d)
}

fn orders_registers(test: Test) -> bool {
    match test {
        Test::Int { cond, rhs, .. } => !is_equality(cond) && !is_imm(rhs),
        Test::Float { .. } => false,
    }
}

/// The most that the arms of a turn of a search may do.
const MAX_SEARCH_COST: u32 = 2;

/// Whether the diamond, in a loop, looks like a turn of a search among integers. One that keeps a
/// place is no worse as a select here, since the walk then picks the item too (`memory/chosen.rt`).
fn searches(f: &Func, loops: &Loops, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
    ensures { T result → Cheaply f.now roles.now d.now }
{
    if !orders_registers(d.test) || arm_cost(f, roles, d) > MAX_SEARCH_COST {
        return false;
    }
    let picks = selects(f, roles, d);
    if picks > MAX_SELECTS {
        return false;
    }
    loops.depth[d.from.id as usize] > 0
        && (!is_better_predicted(f, roles, d) || (picks == 1 && keeps_place(f, roles, d, d.from)))
}

/// Whether whole unrolling has left the diamond worth flattening.
fn pays_unrolled(f: &Func, loops: &Loops, roles: &Roles, waits: &Recurrences, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
    ensures { T result → Cheaply f.now roles.now d.now }
{
    if is_cheap(f, roles, d) && picks_by_floats(f, loops, roles, d) {
        return true;
    }
    searches(f, loops, roles, d) && !waits.waits_at(d.from)
}

pub fn pays(
    f: &Func,
    graph: &Graph,
    loops: &Loops,
    roles: &Roles,
    waits: &Recurrences,
    d: &Diamond,
    wanted: Wanted,
) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
    ensures { T result → Cheaply f.now roles.now d.now }
{
    match wanted {
        Wanted::Left => is_cheap(f, roles, d) && counts(f, d),
        Wanted::Unrolled => {
            pays_unrolled(f, loops, roles, waits, d) && !may_end(f, graph, loops, d.merge)
        }
        Wanted::BeforeThreading | Wanted::Unthreaded => {
            is_cheap(f, roles, d)
                || pays_on_data(f, loops, roles, d)
                || pays_by_sharing(f, roles, d)
                || pays_without_moves(f, loops, roles, d)
        }
    }
}

/// The most instructions that run speculatively in a loop that `vector` may take, where lanes run
/// both arms anyway.
const MAX_COST_IN_MAP: u32 = 32;

const MAX_SELECTS_IN_MAP: u32 = 4;

pub fn fits_map(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
    ensures { T result → Cheaply f.now roles.now d.now }
{
    let cost = cost_in_map(f, roles, d.yes.body) + cost_in_map(f, roles, d.no.body);
    cost <= MAX_COST_IN_MAP && selects(f, roles, d) <= MAX_SELECTS_IN_MAP
}

fn picks_float(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires {
        Good f.now × Within_ d.now.yes.inputs f.now.ninsts × Within_ d.now.no.inputs f.now.ninsts
    }
{
    for k in 0..d.yes.inputs.len {
        let inst = f.insts[(d.yes.inputs.first + k) as usize];
        if let Inst::Select { dst, .. } = chosen(f, roles, d, inst) {
            if f.classes[dst.id as usize] == Class::Float {
                return true;
            }
        }
    }
    false
}

/// Whether the one select picks between the two floats that the test compares, or between one of
/// them and a number.
fn picks_extreme(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    let Test::Float {
        cond: FloatCond::Lt,
        lhs,
        rhs,
        ..
    } = d.test
    else {
        return false;
    };
    if selects(f, roles, d) != 1 || arm_cost(f, roles, d) > 1 {
        return false;
    }
    for k in 0..d.yes.inputs.len {
        let inst = f.insts[(d.yes.inputs.first + k) as usize];
        if let Inst::Select { yes, no, .. } = chosen(f, roles, d, inst) {
            let is_side = |a: Operand| same(a, reg(lhs)) || same(a, reg(rhs));
            return (is_side(yes) && (is_side(no) || is_imm(no))) || (is_imm(yes) && is_side(no));
        }
    }
    false
}

fn picks_register(f: &Func, roles: &Roles, d: &Diamond) -> bool
    requires {
        Good f.now × Within_ d.now.yes.inputs f.now.ninsts × Within_ d.now.no.inputs f.now.ninsts
    }
{
    for k in 0..d.yes.inputs.len {
        let inst = f.insts[(d.yes.inputs.first + k) as usize];
        if let Inst::Select { yes, no, .. } = chosen(f, roles, d, inst) {
            if !is_imm(yes) && !is_imm(no) {
                return true;
            }
        }
    }
    false
}

/// Whether the test orders what an inner loop found, as a comparison of texts does, and that loop
/// loads from where an earlier turn of the loop around it pointed. With a select, each turn would
/// wait for all of the last.
fn follows_scan(
    f: &Func,
    g: &Graph,
    loops: &Loops,
    roles: &Roles,
    waits: &Recurrences,
    d: &Diamond,
) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    let mid_flow::loops::Within::Loop { head } = loops.innermost(d.from) else {
        return false;
    };
    let ways = g.preds[d.from.id as usize];
    let above = g.sources[ways.first as usize % EDGES];
    ways.len == 1
        && loops.depth[above.id as usize % BLOCKS] > loops.depth[d.from.id as usize]
        && orders_registers(d.test)
        && picks_register(f, roles, d)
        && !counts(f, d)
        && waits.loads_by(f, above, head)
}

/// The same search for a place, where a test for a tie came first.
fn keeps_place_past_tie(f: &Func, g: &Graph, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    let ways = g.preds[d.from.id as usize];
    let above = g.sources[ways.first as usize % EDGES];
    ways.len == 1 && moves_briefly(f, d.from) && keeps_place(f, roles, d, above)
}

/// Whether the lesser or the greater is one of several that a loop carries side by side.
fn is_among_extremes(f: &Func, loops: &Loops, roles: &Roles, d: &Diamond) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    let mid_flow::loops::Within::Loop { head } = loops.innermost(d.from) else {
        return false;
    };
    picks_extreme(f, roles, d) && carries_floats(f, roles, head)
}

/// Whether a choice of floats is better left a branch. It is if the test waits for a value that the
/// loop carries, or if the function has operations on `lanes`, since the float may be a word of a
/// vector, which a select would part from its neighbor. The lesser or the greater is no such case,
/// since a line on lanes chooses it. Nor is a running choice that an inner loop hides, if it picks
/// one value where there are lanes.
fn keeps_floats(
    f: &Func,
    graph: &Graph,
    loops: &Loops,
    roles: &Roles,
    waits: &Recurrences,
    lanes: bool,
    d: &Diamond,
) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    let may_part = lanes && !picks_extreme(f, roles, d);
    if !may_part && !waits.waits_at(d.from) {
        return false;
    }
    if !picks_float(f, roles, d) || is_among_extremes(f, loops, roles, d) {
        return false;
    }
    !running::is_hidden(f, graph, loops, roles, d) || (lanes && selects(f, roles, d) != 1)
}

/// Whether the diamond is better left a branch.
pub fn keeps_branch(
    f: &Func,
    graph: &Graph,
    loops: &Loops,
    roles: &Roles,
    waits: &Recurrences,
    lanes: bool,
    d: &Diamond,
) -> bool
    requires { Good f.now × ((g : Graph) × Shaped f.now g d.now) }
{
    keeps_floats(f, graph, loops, roles, waits, lanes, d)
        || (waits.waits_at(d.from) && running::is_long(f, graph, loops, roles, d))
        || rests::leaves_rest(f, graph, loops, roles, d)
        || states::ends_loop(f, loops, d)
        || machines::sets_state(f, graph, loops, roles, d)
        || follows_scan(f, graph, loops, roles, waits, d)
        || keeps_place_past_tie(f, graph, roles, d)
        || keys::keeps_place(f, graph, loops, roles, d)
        || (looks_for_infinity(f, d) && picks_float(f, roles, d))
}
