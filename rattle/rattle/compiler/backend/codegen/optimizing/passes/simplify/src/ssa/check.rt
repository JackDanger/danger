// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks what the steps on SSA form rely on, so that `ssa` and the analyses need no proof:
//! - the blocks of `dom.preorder` form a tree, and `dominates` is its ancestor relation;
//! - an edge from one of them goes to another, starts at or below its target's parent, goes back
//!   in the preorder only to an ancestor, and is counted in the graph;
//! - a value register is written once, at or above all its reads;
//! - a phi register is read only by the moves that start its block, is written only by moves that
//!   end a block, and is written on every edge to its block.

ghost { from Rattle.ids.specs.Rows use rows };
ghost { from Rattle.mid.specs.Edges use edge_count };
ghost { from Rattle.mid.specs.Graph use graph, line_of, plain };
ghost { from Rattle.mid.specs.Grown use Sized, block_row };
ghost {
  from Rattle.mid.specs.Shape use
    Below as Below_, Within as Within_, addr_regs, base_regs, index_regs, line_reads, line_writes,
    operand_regs
};
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, REGS };
ghost { from Rattle.mid.types use Func, Inst };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_, ids_of };
ghost { from Rattle.mid_func.specs.Fits use InstFits };
ghost {
  from Rattle.simplify.specs.Checks.Forming use
    BlockOk, CanRead, Counts, EdgesOk, Fed, Fresh, Kind, Kinds, Leveled, Listed, Marks, OpeningIs,
    PartIs, Path as Path_, PhisNumbered, ReadsWell, RowAbove, Tree, Up, Wrote, entered_at, home_of,
    idom, is_phi_row, is_written, nth, place
};
ghost { from Rattle.simplify.specs.Kept use Good, SsaBy };
ghost { from Rattle.simplify.specs.View use phi_of };
ghost { from Rattle.simplify.types use ssa-check-Part as Part, ssa-roles-Roles as Roles };
ghost { from Rattle.walk_theory.specs.Formed use Ends };
ghost { from Rattle.walk_theory.specs.Walked use writes, ◌∈◌ };
ghost { from RattleLemmas.Tests use Passes as T };
ghost { from std.List use map };
ghost { from std.Option use none };

use crate::analyses::Analyses;
use crate::edit;
use crate::edit::Written;
use crate::ssa::roles::{PHIS, Role, Roles};
use ids::{ENTRY, Label, Run};
use mid::{Addr, BLOCKS, Base, Func, Index, Inst, Operand, REGS, Reg};
use mid_flow::dom::Dom;
use mid_func::regs::{Regs, edge, edges, reads, term_reads};

/// The home of a register that is not written yet. Homes go up to three times this, which `begin`
/// asks to fit their 32 bits.
const UNWRITTEN: u32 = BLOCKS as u32;

/// What is added to the home of a phi register.
const PHI: u32 = 2 * UNWRITTEN;

/// The row of a number or of an absent base or index, which can be read anywhere.
const NUMBER_ROW: usize = REGS;

#[derive(Drop)]
pub struct Tables {
    /// The block that wrote each register, and the entry for numbers.
    pub homes: [u32; REGS + 1],
    /// The ancestors of the current block, from the entry down.
    pub path: [Label; BLOCKS],
    pub depth: usize,
    /// The number of edges into each block seen so far.
    pub entered: [u32; BLOCKS],
}

impl Tables {
    fn is_phi(&self, reg: Reg) -> bool
        requires { reg.id < REGS }
        ensures { result ≡ is_phi_row self.now reg.id }
    {
        self.homes[reg.id as usize] >= PHI
    }
}

pub fn holds(f: &Func, analyses: &Analyses, roles: &Roles, t: &mut Tables) -> bool
    requires { Good f.now }
    ensures { T result → SsaBy f.now analyses.now roles.now }
{
    let n = analyses.graph.norder;
    if n == 0
        || n > f.nblocks
        || !is_tree(&analyses.dom, t, n, f.nblocks)
        || !begin(f, roles, t)
        || !write_all(f, roles, t, f.params, ENTRY)
    {
        return false;
    }
    let mut list = Regs::new();
    for i in 0..n {
        let b = analyses.dom.preorder[i];
        if !block_is_ssa(f, &analyses.dom, roles, t, &mut list, b)
            || !edges_fit(f, analyses, roles, t, b)
        {
            return false;
        }
    }
    true
}

/// Whether the first `n` blocks of the preorder are a tree from block 0, and `first` and `size`
/// give each block's subtree.
fn is_tree(d: &Dom, t: &mut Tables, n: usize, nblocks: usize) -> bool
    requires { (0 < n) × (n ≤ nblocks) × (nblocks ≤ BLOCKS) }
    ensures { result ≡ true → Leveled d.now n nblocks }
{
    if d.preorder[0].id != ENTRY.id {
        return false;
    }
    t.depth = 0;
    for i in 0..n {
        let b = d.preorder[i];
        if b.id as usize >= nblocks || !descend(d, t, b, i as u32) {
            return false;
        }
    }
    climb(d, t, 0, n as u32)
}

/// Shortens the path to this depth. The subtree of each block that it drops must end at `at`.
fn climb(d: &Dom, t: &mut Tables, depth: usize, at: u32) -> bool
    requires { Path_ d.now t.old at × (depth ≤ t.old.depth) }
    ensures { result ≡ true → Path_ d.now t.new at × (t.new.depth ≡ depth) }
{
    while t.depth > depth {
        t.depth -= 1;
        let b = t.path[t.depth];
        if d.size[b.id as usize] != at - d.first[b.id as usize] {
            return false;
        }
    }
    true
}

fn descend(d: &Dom, t: &mut Tables, b: Label, at: u32) -> bool
    requires {
        Path_ d.now t.old at
        × (at < BLOCKS)
        × (b.id < BLOCKS)
        × (b.id ≡ nth d.now at)
        × (nth d.now 0 ≡ 0)
        × (0 < at → 0 < t.old.depth)
    }
    ensures {
        result ≡ true
        → Path_ d.now t.new (at + 1)
          × (0 < t.new.depth)
          × (0 < at → Listed d.now at (idom d.now b.id))
    }
{
    let depth = d.depth[b.id as usize] as usize;
    if depth > t.depth || d.first[b.id as usize] != at {
        return false;
    }
    if at == 0 {
        t.path[0] = b;
        t.depth = 1;
        return true;
    }
    if depth == 0 || !climb(d, t, depth, at) || t.path[depth - 1].id != d.idom[b.id as usize].id {
        return false;
    }
    t.path[depth] = b;
    t.depth = depth + 1;
    true
}

/// Clears the tables, and returns whether each phi has a number in range.
fn begin(f: &Func, roles: &Roles, t: &mut Tables) -> bool
    requires { Good f.now × (3 * BLOCKS ≤ 2 ^ 32) }
    ensures {
        result ≡ true
        → ((x : ℕ) → x < f.now.nregs → is_written t.new x ≡ false)
          × ((l : ℕ) → l < f.now.nblocks → entered_at t.new l ≡ 0)
          × PhisNumbered f.now roles.now
          × Kinds roles.now t.new f.now.nregs
    }
{
    for b in 0..f.nblocks {
        t.entered[b] = 0;
    }
    for r in 0..f.nregs {
        t.homes[r] = match roles.of[r] {
            Role::Value => UNWRITTEN,
            Role::Phi { nth, .. } => {
                if nth as usize >= PHIS {
                    return false;
                }
                PHI + UNWRITTEN
            }
        };
    }
    t.homes[NUMBER_ROW] = ENTRY.id;
    true
}

/// What an instruction is among the phi moves that start a block.
#[derive(Drop)]
enum Prologue {
    Nop,
    Phi { reg: Reg },
    Past,
}

fn phi_read(t: &Tables, inst: &Inst) -> Prologue
    requires { (f : Func) × Below_ REGS (line_reads (line_of f inst.now)) }
    ensures {
        (f : Func) (roles : Roles) (n : ℕ)
        → Below_ n (line_reads (line_of f inst.now))
        → Kinds roles t.now n
        → OpeningIs f roles (line_of f inst.now) result
    }
{
    match *inst {
        Inst::Nop => Prologue::Nop,
        Inst::Move {
            src: Operand::Reg { reg },
            ..
        } if t.is_phi(reg) => Prologue::Phi { reg },
        _ => Prologue::Past,
    }
}

/// Whether `from` wrote every phi register that `to` reads.
fn writes_phis(f: &Func, roles: &Roles, t: &Tables, from: Label, to: Label) -> bool
    requires {
        Good f.now
        × (from.id < BLOCKS)
        × (to.id < f.now.nblocks)
        × Kinds roles.now t.now f.now.nregs
    }
    ensures {
        result ≡ true → Fed f.now roles.now t.now from.id to.id (block_row f.now to.id).insts.len
    }
{
    let insts = f.blocks[to.id as usize].insts;
    for k in 0..insts.len {
        match phi_read(t, &f.insts[(insts.first + k) as usize]) {
            Prologue::Nop => {}
            Prologue::Phi { reg } => {
                if t.homes[reg.id as usize] != PHI + from.id {
                    return false;
                }
            }
            Prologue::Past => return true,
        }
    }
    true
}

fn edge_fits(d: &Dom, n: usize, b: Label, to: Label) -> bool
    requires { ((m : ℕ) × Tree d.now n m) × Listed d.now n b.id × (0 < to.id) × (to.id < BLOCKS) }
    ensures {
        result ≡ true
        → Listed d.now n to.id
          × Up d.now (idom d.now to.id) b.id
          × ((place d.now b.id < place d.now to.id) ⊎ Up d.now to.id b.id)
    }
{
    let at = d.first[to.id as usize] as usize;
    at < n
        && d.preorder[at].id == to.id
        && d.dominates(d.idom[to.id as usize], b)
        && ((d.first[b.id as usize] as usize) < at || d.dominates(to, b))
}

fn edges_fit(f: &Func, analyses: &Analyses, roles: &Roles, t: &mut Tables, b: Label) -> bool
    requires {
        Good f.now
        × Tree analyses.now.dom analyses.now.graph.norder f.now.nblocks
        × Listed analyses.now.dom analyses.now.graph.norder b.id
        × Counts f.now analyses.now.dom analyses.now.graph t.old (place analyses.now.dom b.id)
        × Kinds roles.now t.old f.now.nregs
    }
    ensures unchanged { t.new.homes ≡ t.old.homes }
    ensures counts {
        result ≡ true
        → Counts f.now analyses.now.dom analyses.now.graph t.new (place analyses.now.dom b.id + 1)
    }
    ensures edges_ok {
        result ≡ true
        → EdgesOk f.now roles.now analyses.now.dom analyses.now.graph.norder t.old b.id
            (edge_count (block_row f.now b.id).term)
    }
{
    let term = &f.blocks[b.id as usize].term;
    for k in 0..edges(term) {
        let to = edge(f, term, k);
        if !edge_fits(&analyses.dom, analyses.graph.norder, b, to)
            || t.entered[to.id as usize] >= analyses.graph.npreds(to)
        {
            return false;
        }
        t.entered[to.id as usize] += 1;
        if !writes_phis(f, roles, t, b, to) {
            return false;
        }
    }
    true
}

/// Records the write, and returns whether it is the first write of a value register.
fn write(roles: &Roles, t: &mut Tables, reg: Reg, b: Label) -> bool
    requires { (reg.id < REGS) × (b.id < BLOCKS) × Kind roles.now t.old reg.id }
    ensures { Wrote t.old t.new (reg.id ∷ []) b.id (λ x. result ≡ true → Fresh roles.now t.old x) }
{
    let was = t.homes[reg.id as usize];
    let home = b.id;
    if was >= PHI {
        t.homes[reg.id as usize] = PHI + home;
        return false;
    }
    t.homes[reg.id as usize] = home;
    was == UNWRITTEN
}

fn write_all(f: &Func, roles: &Roles, t: &mut Tables, results: Run, b: Label) -> bool
    requires {
        Good f.now
        × Within_ results f.now.nresults
        × Below_ f.now.nregs (map (λ x. x.id) (rows f.now.results results))
        × (b.id < BLOCKS)
        × Kinds roles.now t.old f.now.nregs
    }
    ensures {
        result ≡ true
        → Wrote t.old t.new
            (map (λ x. x.id) (rows f.now.results results))
            b.id
            (Fresh roles.now t.old)
    }
{
    for k in 0..results.len {
        if !write(roles, t, f.results[(results.first + k) as usize], b) {
            return false;
        }
    }
    true
}

/// Whether the row is a number's, or that of a value register written at or above `b`.
fn can_read(d: &Dom, t: &Tables, row: usize, b: Label) -> bool
    requires { (row ≤ REGS) × (b.id < BLOCKS) }
    ensures { result ≡ true → RowAbove d.now t.now row b.id }
{
    let home = t.homes[row];
    if home >= UNWRITTEN {
        return false;
    }
    let first = d.first[home as usize];
    let at = d.first[b.id as usize];
    first <= at && at - first < d.size[home as usize]
}

/// Whether the register is a value register written at or above `b`.
fn is_written_above(d: &Dom, roles: &Roles, t: &Tables, reg: Reg, b: Label) -> bool
    requires { CanRead d.now roles.now t.now b.id (reg.id ∷ []) }
    ensures { result ≡ true → ReadsWell d.now roles.now t.now b.id (reg.id ∷ []) }
{
    can_read(d, t, reg.id as usize, b)
}

fn reads_operand(d: &Dom, roles: &Roles, t: &Tables, a: Operand, b: Label) -> bool
    requires { CanRead d.now roles.now t.now b.id (operand_regs a) }
    ensures { result ≡ true → ReadsWell d.now roles.now t.now b.id (operand_regs a) }
{
    let row = match a {
        Operand::Reg { reg } => reg.id as usize,
        Operand::Imm { .. } => NUMBER_ROW,
    };
    can_read(d, t, row, b)
}

fn reads_operands(d: &Dom, roles: &Roles, t: &Tables, lhs: Operand, rhs: Operand, b: Label) -> bool
    requires { CanRead d.now roles.now t.now b.id (operand_regs lhs ++ operand_regs rhs) }
    ensures {
        result ≡ true → ReadsWell d.now roles.now t.now b.id (operand_regs lhs ++ operand_regs rhs)
    }
{
    reads_operand(d, roles, t, lhs, b) & reads_operand(d, roles, t, rhs, b)
}

fn reads_base(d: &Dom, roles: &Roles, t: &Tables, a: Base, b: Label) -> bool
    requires { CanRead d.now roles.now t.now b.id (base_regs a) }
    ensures { result ≡ true → ReadsWell d.now roles.now t.now b.id (base_regs a) }
{
    let row = match a {
        Base::Reg { reg } => reg.id as usize,
        Base::Area => NUMBER_ROW,
    };
    can_read(d, t, row, b)
}

fn reads_index(d: &Dom, roles: &Roles, t: &Tables, a: Index, b: Label) -> bool
    requires { CanRead d.now roles.now t.now b.id (index_regs a) }
    ensures { result ≡ true → ReadsWell d.now roles.now t.now b.id (index_regs a) }
{
    let row = match a {
        Index::Scaled { reg, .. } => reg.id as usize,
        Index::None => NUMBER_ROW,
    };
    can_read(d, t, row, b)
}

fn reads_addr(d: &Dom, roles: &Roles, t: &Tables, a: Addr, b: Label) -> bool
    requires { CanRead d.now roles.now t.now b.id (addr_regs a) }
    ensures { result ≡ true → ReadsWell d.now roles.now t.now b.id (addr_regs a) }
{
    reads_base(d, roles, t, a.base, b) & reads_index(d, roles, t, a.index, b)
}

fn reads_store(d: &Dom, roles: &Roles, t: &Tables, addr: Addr, src: Operand, b: Label) -> bool
    requires { CanRead d.now roles.now t.now b.id (addr_regs addr ++ operand_regs src) }
    ensures {
        result ≡ true → ReadsWell d.now roles.now t.now b.id (addr_regs addr ++ operand_regs src)
    }
{
    reads_addr(d, roles, t, addr, b) & reads_operand(d, roles, t, src, b)
}

/// Whether each of `list` is a value register written at or above `b`.
fn are_written(d: &Dom, roles: &Roles, t: &Tables, list: &Regs, b: Label) -> bool
    requires { Room_ list.now × CanRead d.now roles.now t.now b.id (ids_of list.now) }
    ensures { result ≡ true → ReadsWell d.now roles.now t.now b.id (ids_of list.now) }
{
    for k in 0..list.len {
        if !is_written_above(d, roles, t, list.regs[k], b) {
            return false;
        }
    }
    true
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Part {
    Start,
    Middle,
    End,
}

fn part_of_move(roles: &Roles, t: &Tables, dst: Reg, src: Operand, b: Label) -> Part
    requires { (dst.id < REGS) × Below_ REGS (operand_regs src) × Kind roles.now t.now dst.id }
    ensures { (f : Func) → PartIs f roles.now b.id (plain (Inst.Move dst src)) result }
{
    if t.is_phi(dst) {
        return Part::End;
    }
    if let Operand::Reg { reg } = src {
        if t.is_phi(reg) {
            if let Role::Phi { block, result, .. } = roles.of[reg.id as usize] {
                if block.id == b.id && result.id == dst.id {
                    return Part::Start;
                }
            }
        }
    }
    Part::Middle
}

/// The part of block `b` that the instruction belongs in.
fn part_of(roles: &Roles, t: &Tables, inst: &Inst, b: Label) -> Part
    requires {
        (f : Func) × Sized f
        × Below_ f.nregs (line_reads (line_of f inst.now))
        × Below_ f.nregs (line_writes (line_of f inst.now))
        × Kinds roles.now t.now f.nregs
    }
    ensures { (f : Func) → PartIs f roles.now b.id (line_of f inst.now) result }
{
    match *inst {
        Inst::Move { dst, src } => part_of_move(roles, t, dst, src, b),
        _ => Part::Middle,
    }
}

/// Records what the instruction writes, and returns whether its part allows that.
fn writes_once(f: &Func, roles: &Roles, t: &mut Tables, inst: &Inst, part: Part, b: Label) -> bool
    requires {
        Good f.now
        × InstFits f.now inst.now
        × PartIs f.now roles.now b.id (line_of f.now inst.now) part
        × (b.id < BLOCKS)
        × Kinds roles.now t.old f.now.nregs
    }
    ensures {
        result ≡ true
        → Wrote t.old t.new (writes (line_of f.now inst.now)) b.id (λ x.
          Fresh roles.now t.old x
          ⊎ Ends (graph f.now) (phi_of roles.now) (line_of f.now inst.now) x)
    }
{
    match edit::written_by(inst) {
        Written::None => true,
        Written::One { dst } => write(roles, t, dst, b) || part == Part::End,
        Written::Many { results } => write_all(f, roles, t, results, b),
    }
}

/// Whether an instruction of this part reads and writes as SSA form asks.
fn any_line_is_ssa(
    f: &Func,
    d: &Dom,
    roles: &Roles,
    t: &mut Tables,
    list: &mut Regs,
    inst: &Inst,
    part: Part,
    b: Label,
) -> bool
    requires inst_fits {
        Good f.now
        × InstFits f.now inst.now
        × PartIs f.now roles.now b.id (line_of f.now inst.now) part
        × Room_ list.old
    }
    requires marks {
        (n : ℕ) × Tree d.now n f.now.nblocks
        × Listed d.now n b.id
        × ((k : ℕ) × Marks f.now roles.now d.now n t.old (place d.now b.id) k)
    }
    ensures room { Room_ list.new }
    ensures line_ok {
        result ≡ true
        → (¬ (part ≡ Part.Start)
            → (x : ℕ) → x ∈ line_reads (line_of f.now inst.now)
            → (phi_of roles.now x ≡ none)
              × (is_written t.old x ≡ true)
              × Up d.now (home_of t.old x) b.id)
          × Wrote t.old t.new (writes (line_of f.now inst.now)) b.id (λ x.
            Fresh roles.now t.old x
            ⊎ Ends (graph f.now) (phi_of roles.now) (line_of f.now inst.now) x)
    }
{
    if part != Part::Start {
        reads(f, inst, list);
        if !are_written(d, roles, t, list, b) {
            return false;
        }
    }
    writes_once(f, roles, t, inst, part, b)
}

/// The same, with no list for the commonest lines.
fn line_is_ssa(
    f: &Func,
    d: &Dom,
    roles: &Roles,
    t: &mut Tables,
    list: &mut Regs,
    inst: &Inst,
    part: Part,
    b: Label,
) -> bool
    requires inst_fits {
        Good f.now
        × InstFits f.now inst.now
        × PartIs f.now roles.now b.id (line_of f.now inst.now) part
        × Room_ list.old
    }
    requires marks {
        (n : ℕ) × Tree d.now n f.now.nblocks
        × Listed d.now n b.id
        × ((k : ℕ) × Marks f.now roles.now d.now n t.old (place d.now b.id) k)
    }
    ensures room { Room_ list.new }
    ensures line_ok {
        result ≡ true
        → (¬ (part ≡ Part.Start)
            → (x : ℕ) → x ∈ line_reads (line_of f.now inst.now)
            → (phi_of roles.now x ≡ none)
              × (is_written t.old x ≡ true)
              × Up d.now (home_of t.old x) b.id)
          × Wrote t.old t.new (writes (line_of f.now inst.now)) b.id (λ x.
            Fresh roles.now t.old x
            ⊎ Ends (graph f.now) (phi_of roles.now) (line_of f.now inst.now) x)
    }
{
    match *inst {
        Inst::Move { dst, src } => {
            if part != Part::Start && !reads_operand(d, roles, t, src, b) {
                return false;
            }
            write(roles, t, dst, b) || part == Part::End
        }
        Inst::Bin { dst, lhs, rhs, .. } | Inst::Lanes { dst, lhs, rhs, .. } => {
            if !reads_operands(d, roles, t, lhs, rhs, b) {
                return false;
            }
            write(roles, t, dst, b)
        }
        Inst::Zext { dst, src, .. } => {
            if !is_written_above(d, roles, t, src, b) {
                return false;
            }
            write(roles, t, dst, b)
        }
        Inst::Load { dst, addr, .. } | Inst::Lea { dst, addr } => {
            if !reads_addr(d, roles, t, addr, b) {
                return false;
            }
            write(roles, t, dst, b)
        }
        Inst::Havoc { dst } => write(roles, t, dst, b),
        Inst::Store { addr, src, .. } => reads_store(d, roles, t, addr, src, b),
        _ => any_line_is_ssa(f, d, roles, t, list, inst, part, b),
    }
}

fn block_is_ssa(f: &Func, d: &Dom, roles: &Roles, t: &mut Tables, list: &mut Regs, b: Label) -> bool
    requires well_formed { Good f.now × Room_ list.old }
    requires marks {
        (n : ℕ) × Tree d.now n f.now.nblocks
        × Listed d.now n b.id
        × Marks f.now roles.now d.now n t.old (place d.now b.id) 0
    }
    ensures room { Room_ list.new }
    ensures block_ok {
        result ≡ true
        → (n : ℕ) → Tree d.now n f.now.nblocks
        → Listed d.now n b.id
        → Marks f.now roles.now d.now n t.old (place d.now b.id) 0
        → BlockOk f.now roles.now d.now n b.id
          × Marks f.now roles.now d.now n t.new (place d.now b.id) (block_row f.now b.id).insts.len
    }
    ensures entered_unchanged { result ≡ true → (l : ℕ) → entered_at t.new l ≡ entered_at t.old l }
{
    let block = &f.blocks[b.id as usize];
    let mut reached = Part::Start;
    let insts = block.insts;
    for k in 0..insts.len {
        let inst = &f.insts[(insts.first + k) as usize];
        if let Inst::Nop = *inst {
            continue;
        }
        let part = part_of(roles, t, inst, b);
        if (part as u32) < (reached as u32) || !line_is_ssa(f, d, roles, t, list, inst, part, b) {
            return false;
        }
        reached = part;
    }
    term_reads(f, &block.term, list);
    are_written(d, roles, t, list, b)
}
