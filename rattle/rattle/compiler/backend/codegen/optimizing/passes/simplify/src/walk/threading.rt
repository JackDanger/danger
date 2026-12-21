// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search for jump threading: edges along which the next test is decided, or the code becomes
//! simpler, once the blocks in between are copied.

mod evaluating;

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Below as Below_, test_regs };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.mid.types use Func };
ghost { from Rattle.simplify.specs.Bounds.Copying use OnlyListed };
ghost { from Rattle.simplify.specs.TheConstants use walk-threading-COPIES as COPIES };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Renaming use name_of };
ghost { from Rattle.simplify.specs.Rules.Gaps use Asked };
ghost { from Rattle.simplify.specs.Walk.Between use EdgesRead, Framed, Tries };
ghost { from Rattle.simplify.specs.Walk.Conditions use LiveTest };
ghost {
  from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_, WalkOk, out_of, tables_of
};
ghost {
  from Rattle.simplify.specs.Walk.Trying use
    Clean, EdgesBelow, SameCount, SearchKeeps, TakesBack, TermRead, TrialOk, WrittenBy
};
ghost { from Rattle.walk_theory.specs.Renames use on_test };

use crate::analyses::Analyses;
use crate::edit::renamed_test;
use crate::motion::hoist::has_call;
use crate::values::known;
use crate::values::known::Truth;
use crate::walk::deciding::conditions::{decide, simplest};
use crate::walk::deciding::{gaps, sums};
use crate::walk::memory::carrying::are_apart;
use crate::walk::state::{Stage, Tables, Walk};
use crate::walk::tables::edges::narrow_towards;
use crate::walk::tables::values::{Values, def, resolved, writer_of};
use evaluating::evaluate;
use ids::{Label, Run};
use machine::Width;
use mid::{Addr, BLOCKS, BinOp, Cond, Func, Inst, Lengths, Operand, Reg, Term, Test, Work};
use mid_flow::dom::Dom;
use mid_func::operand::{is_imm, reg, same_pair, same_test};
use mid_func::regs::{edge, edges, writes_memory};

/// A proposal: the edge gets its own copy of `blocks` blocks, its target and those that follow by
/// jumps.
#[derive(Clone, Copy)]
pub struct Copied {
    pub from: Label,
    pub to: Label,
    pub blocks: u32,
}

pub const COPIES: usize = wide_limits::THREADED_EDGES;

const MAX_RENAMED: usize = 64;

#[derive(Drop)]
pub struct Copies {
    pub list: [Copied; COPIES],
    pub count: usize,
    /// The registers renamed while an edge is tried.
    pub renamed: [Reg; MAX_RENAMED],
    pub nrenamed: usize,
    /// The phi inputs overwritten while an edge is tried.
    pub saved: [Saved; MAX_RENAMED],
    pub nsaved: usize,
    /// Whether the walk is to propose any: a round of threading is to take them up.
    pub is_wanted: bool,
}

impl Copies {
    /// Empties the list for a pass that keeps some of its rows. Returns how many there were.
    pub fn take_all(&mut self) -> usize
        ensures { OnlyListed self.old self.new × (result ≤ COPIES) }
    {
        let taken = self.count.min(COPIES);
        self.count = 0;
        taken
    }

    pub fn keep(&mut self, edge: Copied)
        ensures { OnlyListed self.old self.new }
    {
        if self.count < COPIES {
            self.list[self.count] = edge;
            self.count += 1;
        }
    }
}

#[derive(Clone, Copy)]
pub struct Saved {
    pub nth: u32,
    pub was: Operand,
}

/// Tries each edge out of the current block.
#[inline(always)]
pub fn try_edges(w: &mut Walk, term: &Term, looks_on: bool)
    requires {
        WalkOk w.old
        × Clean w.old
        × EdgesRead term.now
        × TermRead (out_of w.old) term.now
        × EdgesBelow w.old.f.now (out_of w.old) term.now
        × (w.old.block.id < (out_of w.old).nblocks)
        × Good w.old.f.now
    }
    ensures {
        WalkOk w.new
        × Clean w.new
        × Tries w.old w.new term.now
        × Framed w.old w.new
        × (w.new.block ≡ w.old.block)
        × ((tables_of w.new).edges.entered ≡ (tables_of w.old).edges.entered)
        × (length (tables_of w.new).threading.list ≡ length (tables_of w.old).threading.list)
        × (w.new.versions ≡ w.old.versions)
    }
{
    if !may_try(w, term) {
        return;
    }
    for k in 0..edges(term) {
        let to = edge(w.out, term, k);
        if w.analyses.graph.npreds(to) > 1 && w.t.threading.count < COPIES {
            let mark = w.t.values.nlog;
            narrow_towards(w, term, to);
            let blocks = worth_copying(w, to, looks_on, edge_test(term, k));
            w.undo_to(mark);
            restore(w);
            if blocks > 0 {
                w.t.threading.list[w.t.threading.count] = Copied {
                    from: w.block,
                    to,
                    blocks,
                };
                w.t.threading.count += 1;
            }
        }
    }
}

fn may_try(w: &Walk, term: &Term) -> bool
    requires { (w.now.block.id < BLOCKS) × EdgesRead term.now }
{
    w.stage != Stage::Last
        && w.t.threading.is_wanted
        && edges(term) <= MAX_EDGES
        && !is_idle_arm(w.out, &w.analyses.dom, w.block)
        && !picks_float(w, term)
}

/// Whether the end branches on either of two tests of floats, as `max` and `min` do.
fn joins_float_tests(out: &Func, v: &Values, term: &Term) -> bool {
    let Term::Branch {
        test: Test::Int { lhs: flag, .. },
        ..
    } = *term
    else {
        return false;
    };
    let Inst::Bin {
        op: BinOp::Or,
        lhs,
        rhs,
        ..
    } = writer_of(out, v, flag)
    else {
        return false;
    };
    tests_floats(writer_of(out, v, lhs)) && tests_floats(writer_of(out, v, rhs))
}

fn tests_floats(inst: Inst) -> bool {
    matches!(
        inst,
        Inst::Set {
            test: Test::Float { .. },
            ..
        }
    )
}

/// Whether the block ends in such a branch, or is an arm of one that only names a value. The
/// machine's own choice does it with no branch, once the arms have met.
fn picks_float(w: &Walk, term: &Term) -> bool
    requires { w.now.block.id < BLOCKS }
{
    let above = w.analyses.dom.idom[w.block.id as usize];
    let is_short = w.f.blocks[w.block.id as usize].insts.len <= 2;
    let before = &w.out.blocks[above.id as usize % BLOCKS].term;
    joins_float_tests(w.out, &w.t.values, term)
        || is_short && joins_float_tests(w.out, &w.t.values, before)
}

/// Whether the block is the empty arm of a branch that is about to be dropped.
fn is_idle_arm(out: &Func, dom: &Dom, b: Label) -> bool
    requires { b.id < BLOCKS }
{
    let above = dom.idom[b.id as usize];
    let Term::Branch { yes, no, .. } = out.blocks[above.id as usize % BLOCKS].term else {
        return false;
    };
    (yes.id == b.id && only_jumps(out, b, no)) || (no.id == b.id && only_jumps(out, b, yes))
}

fn only_jumps(f: &Func, from: Label, target: Label) -> bool {
    let block = f.blocks[from.id as usize % BLOCKS];
    match block.term {
        Term::Jump { to } => to.id == target.id && block.insts.len == 0,
        _ => false,
    }
}

/// A test, and its outcome on an edge.
#[derive(Clone, Copy)]
struct Outcome {
    test: Test,
    holds: bool,
}

/// The test whose outcome edge `k` of the end knows.
fn edge_test(term: &Term, k: u32) -> Option<Outcome> {
    match *term {
        Term::Branch { test, .. } => Some(Outcome {
            test,
            holds: k == 0,
        }),
        _ => None,
    }
}

fn restore(w: &mut Walk)
    requires { WalkOk w.old × TrialOk w.old }
    ensures {
        WalkOk w.new
        × Clean w.new
        × TakesBack w.old w.new
        × SameCount w.old w.new
        × Framed w.old w.new
    }
{
    while w.t.threading.nrenamed > 0 {
        w.t.threading.nrenamed -= 1;
        let r = w.t.threading.renamed[w.t.threading.nrenamed];
        w.t.values.names[r.id as usize] = r;
    }
    while w.t.threading.nsaved > 0 {
        w.t.threading.nsaved -= 1;
        let Saved { nth, was } = w.t.threading.saved[w.t.threading.nsaved];
        w.t.phis.last[nth as usize] = was;
    }
}

/// Limits on what stays of a copy, on the blocks copied for one edge, and on the edges tried.
const MAX_COST: u32 = 8;

const MAX_BLOCKS: u32 = 4;

const MAX_EDGES: u32 = 16;

/// A copy pays where as many of its instructions fold away as it may add.
const MIN_FOLDED: u32 = MAX_COST;

/// In a loop, a copy of no more than this cost pays where the edge makes an operand a number. It
/// saves a move and a jump, so a longer one costs more than it saves.
const MAX_PICKING_COST: u32 = 2;

/// The longest copy of bytes that may fill a vector, and the most rows of a block that is copied
/// where the edge fills one.
const MAX_FILL_BYTES: u64 = 64;

const MAX_FILL_ROWS: u32 = 128;

/// Whether the line moves up to a vector's bytes, as a load of a slice's first lanes does. A load
/// of those bytes waits for the move, unless its length is known.
pub fn is_fill(inst: &Inst) -> bool {
    match *inst {
        Inst::Bulk {
            within: Lengths {
                work: Work::Move,
                most,
                ..
            },
            ..
        } => most <= MAX_FILL_BYTES,
        _ => false,
    }
}

fn may_fill(f: &Func, b: Label) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let insts = f.blocks[b.id as usize].insts;
    insts.len <= MAX_FILL_ROWS && !has_call(f, insts)
}

/// What a copy would do with one instruction.
#[derive(Drop, PartialEq, Eq)]
enum Fate {
    /// It is no code.
    Free,
    Folds,
    Stays,
    /// It stays, and an operand becomes a number.
    Picks,
    /// It copies bytes, and the edge makes their count the most that it can be.
    Fills,
    /// No copy may hold it.
    Forbids,
}

/// What the lines so far write to memory.
#[derive(Clone, Copy)]
enum Writes {
    None,
    One { w: Width, addr: Addr },
    More,
}

impl Writes {
    fn note(&mut self, inst: &Inst) {
        if !writes_memory(inst) {
            return;
        }
        *self = match (*self, *inst) {
            (Writes::None, Inst::Store { w, addr, .. }) => Writes::One { w, addr },
            _ => Writes::More,
        };
    }

    /// Whether these bytes were left alone.
    fn spares(&self, w: Width, addr: Addr) -> bool {
        match *self {
            Writes::None => true,
            Writes::One {
                w: stored,
                addr: at,
            } => are_apart(stored, at, w, addr),
            Writes::More => false,
        }
    }

    /// The register of a line whose value a block above may hold.
    fn sought(&self, inst: &Inst) -> Option<Reg>
        ensures { (f : Func) → WrittenBy f inst.now result }
    {
        match *inst {
            Inst::Bin { dst, .. }
            | Inst::Un { dst, .. }
            | Inst::Zext { dst, .. }
            | Inst::Lea { dst, .. } => Some(dst),
            Inst::Load { w, dst, addr } if self.spares(w, addr) => Some(dst),
            _ => None,
        }
    }
}

/// What the instructions of a copy come to. `cost` counts those that stay.
#[derive(Drop)]
struct Price {
    cost: u32,
    folded: u32,
    picks: bool,
    fills: bool,
    writes: Writes,
}

impl Price {
    fn add(&mut self, fate: Fate)
        requires { self.old.cost ≤ 8 }
    {
        match fate {
            Fate::Free => {}
            Fate::Folds => {
                if self.folded < MIN_FOLDED {
                    self.folded += 1;
                }
            }
            Fate::Stays => self.cost += 1,
            Fate::Picks => {
                self.cost += 1;
                self.picks = true;
            }
            Fate::Fills => self.fills = true,
            Fate::Forbids => self.cost = MAX_COST + 1,
        }
    }

    /// A return whose lines all fold away needs no jump to it.
    fn leaves_none(&self) -> bool {
        self.folded > 0 && self.cost == 0
    }

    /// Whether the copy pays though it decides no test.
    fn pays(&self, in_loop: bool) -> bool {
        self.folded == MIN_FOLDED || (in_loop && self.picks && self.cost <= MAX_PICKING_COST)
    }
}

/// Returns how many blocks to copy, starting at `first`: none where a copy would gain nothing.
fn worth_copying(w: &mut Walk, first: Label, looks_on: bool, known: Option<Outcome>) -> u32
    requires { WalkOk w.old × TrialOk w.old × Good w.old.f.now × (first.id < w.old.f.now.nblocks) }
    ensures {
        WalkOk w.new
        × SearchKeeps w.old w.new first
        × SameCount w.old w.new
        × TrialOk w.new
        × Framed w.old w.new
    }
{
    let mut at = first;
    let mut blocks = 1;
    let mut paid = 0;
    let mut price = Price {
        cost: 0,
        folded: 0,
        picks: false,
        fills: false,
        writes: Writes::None,
    };
    while blocks <= MAX_BLOCKS
        && !w.t.edges.walked[at.id as usize]
        && !w.analyses.loops.is_head[at.id as usize]
    {
        evaluate(w, at, &mut price);
        if price.fills && may_fill(w.f, at) {
            return blocks;
        }
        if price.fills || price.cost > MAX_COST {
            return paid;
        }
        if paid == 0 && price.pays(goes_round(w.f, w.analyses, at)) {
            paid = blocks;
        }
        match w.f.blocks[at.id as usize].term {
            Term::Jump { to } => at = to,
            Term::Branch { test, yes, no } => {
                if gains(
                    w.out,
                    w.t,
                    &w.analyses.dom,
                    w.block,
                    test,
                    price.cost,
                    known,
                ) {
                    return blocks;
                }
                let may_look = looks_on
                    && price.cost == 0
                    && goes_round(w.f, w.analyses, at)
                    && reads_phi(w.f, first);
                return if may_look && (decides(w, yes) || decides(w, no)) {
                    blocks
                } else {
                    short_of_order(w.f, at, paid, blocks)
                };
            }
            Term::Switch { on, .. } => {
                let named = w.t.values.names[on.id as usize];
                let k = w.t.values.known_of(reg(named));
                return if k.is_exact() { blocks } else { paid };
            }
            Term::Return { .. } => return if price.leaves_none() { blocks } else { paid },
            Term::Stuck => return paid,
        }
        blocks += 1;
    }
    paid
}

/// Whether the edge hands the block a value, which the block's first row then reads.
fn reads_phi(f: &Func, b: Label) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let insts = f.blocks[b.id as usize].insts;
    if insts.len == 0 {
        return false;
    }
    let first = f.insts[insts.first as usize];
    matches!(
        first,
        Inst::Move {
            src: Operand::Reg { .. },
            ..
        }
    )
}

/// Whether the block only tests the same pair again.
fn asks_again(f: &Func, test: Test, b: Label) -> bool {
    let block = f.blocks[b.id as usize % BLOCKS];
    let Term::Branch { test: next, .. } = block.term else {
        return false;
    };
    match (test, next) {
        (Test::Int { lhs, rhs, .. }, Test::Int { lhs: x, rhs: y, .. }) => {
            block.insts.len == 0 && same_pair(lhs, rhs, x, y)
        }
        _ => false,
    }
}

/// The blocks that pay, unless the last of them starts a three-way order. Copies would part its
/// two tests, which may yet be one or none.
fn short_of_order(f: &Func, last: Label, paid: u32, blocks: u32) -> u32 {
    let term = f.blocks[last.id as usize % BLOCKS].term;
    let Term::Branch { test, yes, no } = term else {
        return paid;
    };
    if paid == blocks && (asks_again(f, test, yes) || asks_again(f, test, no)) {
        return 0;
    }
    paid
}

/// Whether the block only makes a test that this copy decides, so that the next round can
/// thread that test from the copy. It is a guess, at worst a copy of no use: the second arm is
/// tried with the renames that the first left.
fn decides(w: &mut Walk, b: Label) -> bool
    requires { WalkOk w.old × TrialOk w.old × Good w.old.f.now × (b.id < w.old.f.now.nblocks) }
    ensures {
        WalkOk w.new
        × SearchKeeps w.old w.new b
        × SameCount w.old w.new
        × TrialOk w.new
        × Framed w.old w.new
    }
{
    if w.t.edges.walked[b.id as usize] || w.analyses.loops.is_head[b.id as usize] {
        return false;
    }
    let Term::Branch { test, .. } = w.f.blocks[b.id as usize].term else {
        return false;
    };
    let mut price = Price {
        cost: 0,
        folded: 0,
        picks: false,
        fills: false,
        writes: Writes::None,
    };
    evaluate(w, b, &mut price);
    let renamed = renamed_test(&w.t.values.names, test);
    let Test::Int { .. } = renamed else {
        return false;
    };
    let plain = simplest(w.out, &w.t.values, renamed).test;
    price.cost == 0 && decide(w.t, &w.analyses.dom, w.block, plain) != Truth::Unknown
}

/// Whether the block is in a loop, and does not jump into a loop inside it, which would then have
/// two ways in.
fn goes_round(f: &Func, analyses: &Analyses, b: Label) -> bool
    requires { b.id < BLOCKS }
{
    let depth = analyses.loops.depth[b.id as usize];
    match f.blocks[b.id as usize].term {
        Term::Jump { to } => depth > 0 && analyses.loops.depth[to.id as usize % BLOCKS] <= depth,
        _ => depth > 0,
    }
}

/// Whether a copy decides the branch, or the edge knows its test. A free copy also pays where it
/// brings the branch to the block that computes its flag, since a test of the flag against a number
/// then becomes the flag's own test.
fn gains(
    out: &Func,
    t: &Tables,
    dom: &Dom,
    at: Label,
    test: Test,
    cost: u32,
    known: Option<Outcome>,
) -> bool
    requires {
        Asked out.now t.now dom.now at
        × Below_ REGS (test_regs test)
        × LiveTest out.now (on_test (name_of t.now.values.names) test)
    }
{
    let renamed = renamed_test(&t.values.names, test);
    let plain = simplest(out, &t.values, renamed).test;
    if decide(t, dom, at, plain) != Truth::Unknown {
        return true;
    }
    if sums::decide(out, t, dom, at, plain) != Truth::Unknown {
        return true;
    }
    if let Some(own) = known {
        if same_test(own.test, plain) || puts_below(out, &t.values, own, plain) {
            return true;
        }
    }
    if let Test::Int {
        lhs: Operand::Reg { reg: flag },
        rhs: Operand::Imm { .. },
        ..
    } = renamed
    {
        return cost == 0
            && is_flag(out, &t.values, reg(flag))
            && t.values.home[flag.id as usize].id == at.id;
    }
    false
}

/// Whether the edge puts one side of the test below the other, as a test for room does.
fn puts_below(out: &Func, v: &Values, own: Outcome, test: Test) -> bool
    requires { Readable_ out.now v.now }
{
    let Test::Int {
        cond,
        lhs: Operand::Reg { reg: p },
        rhs: Operand::Reg { reg: q },
        ..
    } = own.test
    else {
        return false;
    };
    let (low, high) = match (cond, own.holds) {
        (Cond::Ult, true) | (Cond::Uge, false) => (p, q),
        (Cond::Ugt, true) | (Cond::Ule, false) => (q, p),
        _ => return false,
    };
    let Test::Int { lhs, rhs, .. } = test else {
        return false;
    };
    if high.id as usize >= out.nregs {
        return false;
    }
    same_pair(
        lhs,
        rhs,
        reg(low),
        reg(gaps::extremes::uncapped(out, v, high)),
    )
}

/// Whether the value is a flag less something, as the order of two words is.
fn is_order(out: &Func, v: &Values, x: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now x }
{
    match def(out, v, x) {
        Inst::Bin {
            op: BinOp::Sub,
            lhs,
            ..
        } => matches!(def(out, v, lhs), Inst::Set { .. }),
        _ => false,
    }
}

/// Whether a test wrote the value or picked it among numbers, it joins two values of one bit, or it
/// is an order.
fn is_flag(out: &Func, v: &Values, x: Operand) -> bool
    requires { Readable_ out.now v.now × Live out.now x }
{
    match def(out, v, x) {
        Inst::Set { .. } => true,
        Inst::Bin {
            op: BinOp::Or | BinOp::And,
            ..
        } => v.known_of(x).hi <= 1,
        Inst::Zext { src, .. } => is_order(out, v, reg(src)),
        Inst::Select { yes, no, .. } => {
            is_imm(resolved(out, v, yes)) && is_imm(resolved(out, v, no))
        }
        _ => is_order(out, v, x),
    }
}

/// Whether the line is a load of what the next line says it holds. The walk writes neither.
fn is_told(f: &Func, insts: Run, k: u32) -> bool
    requires { Sized f.now × (insts.first + insts.len ≤ f.now.ninsts) × (k < insts.len) }
{
    if k + 1 == insts.len {
        return false;
    }
    let Inst::Load { dst, .. } = f.insts[(insts.first + k) as usize] else {
        return false;
    };
    let Inst::AssumeIs { src, .. } = f.insts[(insts.first + k + 1) as usize] else {
        return false;
    };
    src.id == dst.id
}

/// How many rows below its addresses a copy that fills a vector stands.
const MAX_FILL_AHEAD: u32 = 3;

/// Whether the line is an address for such a copy, which folds into it once its length is known.
fn aims_fill(f: &Func, insts: Run, k: u32) -> bool
    requires { Sized f.now × (insts.first + insts.len ≤ f.now.ninsts) × (k < insts.len) }
{
    let Inst::Lea { dst: place, .. } = f.insts[(insts.first + k) as usize] else {
        return false;
    };
    for ahead in k + 1..insts.len.min(k + 1 + MAX_FILL_AHEAD) {
        let inst = f.insts[(insts.first + ahead) as usize];
        if let Inst::Bulk { dst, src, .. } = inst {
            return is_fill(&inst) && (dst.id == place.id || src.id == place.id);
        }
    }
    false
}
