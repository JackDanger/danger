// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Chooses where the frame stands and where the stack is checked. It is a search, whose plan is
//! checked.

ghost { from Rattle.o3_emission.specs.Rewritten use SparesReserved };
ghost {
  from Rattle.o3_emit.specs.Pieces use AreBelow, AreHomes, AreLinked, AreTrees, EndBy, JoinBelow
};
ghost { from Rattle.o3_emit.specs.Planned use IsPlanned };
ghost { from Rattle.o3_emit.specs.TheConstants use delay-MOST as MOST };
ghost { from Rattle.x64_layout_theory.specs.Laid use Each };
ghost { from native.List use length as vec_len };

use crate::Refused;
use crate::pieces::{ALL, Cut, End, Jump, Piece, cut};
use crate::plan::{Frame, Mark, Marks, Need, Plan, Stance, is_right, may_wait, prompt};
use crate::shift::RED_ZONE;
use crate::stack;
use low_func::regs::Locs;
use o3_graph::Graph;
use x64_asm::Item;

/// How often the entry runs.
const ONCE: u64 = 1 << 16;

const PROMPT: u64 = 4 * ONCE;

const MOST: u64 = 1 << 40;

/// What a check and a move of the stack pointer cost for their size.
const CHECK_SIZE: u64 = ONCE / 32;

const MOVE_SIZE: u64 = ONCE / 64;

/// The searches give up, or stop improving, after this many sweeps.
const SWEEPS: u32 = 8;

/// Each sweep counts one more level of loops that are entered from their ends.
const COUNTS: u32 = 3;

/// The lowest rank of a block in a loop that isn't rare.
const IN_LOOP: u32 = 5;

/// A place between two groups of pieces, where the stack pointer may move.
#[derive(Clone, Copy)]
pub struct Link {
    pub from: u32,
    pub to: u32,
    pub runs: u64,
}

fn part(runs: u64, share: u32) -> u64
    ensures { result ≤ MOST }
{
    (runs.min(MOST) / ALL as u64 * share.min(ALL) as u64).min(MOST)
}

/// A guess for a block of which nothing else is known.
fn runs_by_rank(rank: u32) -> u64
    ensures { result ≤ MOST }
{
    if rank == 0 {
        return 0;
    }
    ((ONCE / 8) << (3 * ((rank - 1) / 2).min(8))).min(MOST)
}

/// What the jumps bring to each piece, from earlier pieces and from later ones.
#[derive(Clone, Copy)]
struct Arrivals {
    forward: u64,
    backward: u64,
    is_ahead: bool,
    heads_loop: bool,
}

fn arrive(pieces: &[Piece], arrivals: &mut [Arrivals], from: usize, by: Piece, runs: u64)
    requires {
        (from < length pieces.now)
        × (by.to < length pieces.now)
        × (length arrivals.old ≡ length pieces.now)
    }
    ensures { length arrivals.new ≡ length arrivals.old }
{
    let to = by.to as usize;
    let heads_loop = IN_LOOP <= pieces[to].rank && pieces[to].rank <= pieces[from].rank;
    let arrival = &mut arrivals[to];
    if to > from {
        arrival.forward = arrival.forward.saturating_add(runs);
        arrival.is_ahead = true;
    } else {
        arrival.backward = arrival.backward.saturating_add(runs);
        arrival.heads_loop = arrival.heads_loop || heads_loop;
    }
}

/// A table's rows share what comes to its dispatch.
fn dispatch(pieces: &[Piece], arrivals: &mut [Arrivals], from: usize, runs: u64)
    requires {
        AreLinked pieces.now
        × (from < length pieces.now)
        × (length arrivals.old ≡ length pieces.now)
    }
    ensures { length arrivals.new ≡ length arrivals.old }
{
    for index in pieces[from].to as usize + 1..pieces.len() {
        let row = pieces[index];
        if !matches!(row.jump, Jump::Row) {
            return;
        }
        arrive(pieces, arrivals, from, row, part(runs, row.share));
    }
}

/// How often each piece runs. A loop goes round eight times. A piece that only later ones lead to
/// takes what they first brought.
fn count_runs(pieces: &[Piece]) -> Vec<u64>
    requires { AreLinked pieces.now }
    ensures { vec_len result ≡ length pieces.now }
{
    let nothing = Arrivals {
        forward: 0,
        backward: 0,
        is_ahead: false,
        heads_loop: false,
    };
    let mut runs: Vec<u64> = vec![0; pieces.len()];
    let mut first = vec![nothing; pieces.len()];
    for sweep in 0..COUNTS {
        let mut arrivals = vec![nothing; pieces.len()];
        let mut falling = ONCE;
        let mut falls = true;
        for index in 0..pieces.len() {
            let piece = pieces[index];
            let mut own = arrivals[index].forward.saturating_add(falling).min(MOST);
            if !falls && !arrivals[index].is_ahead {
                own = first[index].backward.min(MOST);
            }
            if first[index].heads_loop {
                own = (own * 8).min(MOST);
                if own == 0 && sweep + 1 == COUNTS {
                    own = runs_by_rank(piece.rank);
                }
            }
            runs[index] = own;

            let mut jumping = 0;
            match piece.jump {
                Jump::Direct => {
                    jumping = part(own, piece.share);
                    arrive(pieces, &mut arrivals, index, piece, jumping);
                }
                Jump::Table => dispatch(pieces, &mut arrivals, index, own),
                Jump::Row | Jump::None => {}
            }
            falls = !matches!(piece.end, End::Stops);
            falling = if falls {
                own.saturating_sub(jumping)
            } else {
                0
            };
        }

        let mut has_settled = true;
        for index in 0..pieces.len() {
            let now = arrivals[index];
            if first[index].backward == 0 && (now.backward > 0 || now.heads_loop) {
                first[index] = now;
                has_settled = false;
            }
        }
        if has_settled {
            break;
        }
    }
    runs
}

/// Marks the pieces that some way reaches without a check. Returns whether the marks settled.
fn mark_unchecked(pieces: &[Piece], unchecked: &mut [bool]) -> bool
    requires { AreLinked pieces.now × (length unchecked.old ≡ length pieces.now) }
    ensures { length unchecked.new ≡ length unchecked.old }
{
    for _ in 0..SWEEPS {
        let mut has_settled = true;
        let mut falling = true;
        for index in 0..pieces.len() {
            let piece = pieces[index];
            let own = unchecked[index] || falling;
            unchecked[index] = own;

            let to = piece.to as usize;
            if own && piece.jumps() && !unchecked[to] {
                unchecked[to] = true;
                has_settled = has_settled && to > index;
            }
            falling = own && !piece.calls() && !matches!(piece.end, End::Stops);
        }
        if has_settled {
            return true;
        }
    }
    false
}

/// How often the late checks would run, if each is allowed.
fn count_checks(pieces: &[Piece], runs: &[u64], unchecked: &[bool]) -> Option<u64>
    requires { (length runs.now ≡ length pieces.now) × (length unchecked.now ≡ length pieces.now) }
{
    let mut checks: u64 = 0;
    for index in 0..pieces.len() {
        if unchecked[index] {
            match pieces[index].call {
                Need::Routine => return None,
                Need::Function => {
                    checks = checks
                        .saturating_add(runs[index])
                        .saturating_add(CHECK_SIZE)
                }
                _ => {}
            }
        }
    }
    Some(checks)
}

fn root(parents: &mut [u32], piece: u32) -> u32
    requires { AreTrees parents.old × (piece < length parents.old) }
    ensures trees { AreTrees parents.new × (length parents.new ≡ length parents.old) }
    ensures below { result ≤ piece }
{
    let mut at = piece;
    while parents[at as usize] != at {
        let parent = parents[at as usize];
        parents[at as usize] = parents[parent as usize];
        at = parent;
    }
    at
}

fn unite(parents: &mut [u32], first: u32, second: u32)
    requires { AreTrees parents.old × (first < length parents.old) × (second < length parents.old) }
    ensures { AreTrees parents.new × (length parents.new ≡ length parents.old) }
{
    let first = root(parents, first);
    let second = root(parents, second);
    parents[first.max(second) as usize] = first.min(second);
}

/// A label before code that only traps takes the stack pointer as it comes.
fn takes_either(pieces: &[Piece], index: usize) -> bool
    requires { index < length pieces.now }
{
    let piece = pieces[index];
    let is_label = matches!(piece.end, End::Moves) && matches!(piece.call, Need::Nothing);
    piece.only_traps || (is_label && index + 1 < pieces.len() && pieces[index + 1].only_traps)
}

/// Each piece's group: those that have to stand alike.
fn group(pieces: &[Piece]) -> Vec<u32>
    requires { AreLinked pieces.now }
    ensures { (vec_len result ≡ length pieces.now) × AreBelow (length pieces.now) result }
{
    let mut parents = Vec::with_capacity(pieces.len());
    for index in 0..pieces.len() {
        parents.push(index as u32);
    }
    for index in 0..pieces.len() {
        let piece = pieces[index];
        if piece.jumps() && !takes_either(pieces, piece.to as usize) {
            unite(&mut parents, index as u32, piece.to);
        }
        let next = index + 1;
        if matches!(piece.end, End::Falls) && next < pieces.len() && !takes_either(pieces, next) {
            unite(&mut parents, index as u32, next as u32);
        }
    }

    let mut groups = Vec::with_capacity(pieces.len());
    for index in 0..pieces.len() {
        groups.push(root(&mut parents, index as u32));
    }
    groups
}

fn link(pieces: &[Piece], runs: &[u64], groups: &[u32]) -> Vec<Link>
    requires {
        (length runs.now ≡ length pieces.now)
        × (length groups.now ≡ length pieces.now)
        × AreBelow (length pieces.now) groups.now
    }
    ensures { JoinBelow (length pieces.now) result }
{
    let mut links = Vec::new();
    for next in 1..pieces.len() {
        let (from, to) = (groups[next - 1], groups[next]);
        if matches!(pieces[next - 1].end, End::Moves) && from != to {
            let runs = runs[next - 1].saturating_add(MOVE_SIZE);
            links.push(Link { from, to, runs });
        }
    }
    links
}

/// What making and unmaking the frame at the function's ends costs each group.
fn count_ends(pieces: &[Piece], runs: &[u64], groups: &[u32]) -> Vec<u64>
    requires {
        (length runs.now ≡ length pieces.now)
        × (length groups.now ≡ length pieces.now)
        × AreBelow (length pieces.now) groups.now
    }
    ensures { vec_len result ≡ length pieces.now }
{
    let mut ends: Vec<u64> = vec![0; pieces.len()];
    for index in 0..pieces.len() {
        let group = groups[index] as usize;
        if index == 0 || pieces[index].leaves {
            ends[group] = ends[group].saturating_add(runs[index]);
        }
    }
    ends
}

fn needs(items: &[Item], top: u32, pieces: &[Piece], groups: &[u32]) -> Vec<bool>
    requires {
        top < 2 ^ 31
        × EndBy (length items.now) pieces.now
        × (length groups.now ≡ length pieces.now)
        × AreBelow (length pieces.now) groups.now
    }
    ensures { vec_len result ≡ length pieces.now }
{
    let mut framed = vec![false; pieces.len()];
    for index in 0..pieces.len() {
        if pieces[index].calls() {
            framed[groups[index] as usize] = true;
        }
    }

    let mut named = Locs::new();
    for index in 0..pieces.len() {
        let group = groups[index] as usize;
        if !framed[group] && pieces[index].needs_frame(items, top, &mut named) {
            framed[group] = true;
        }
    }
    framed
}

/// Frames each group that a framed one leads to.
fn keep_frame(links: &[Link], framed: &mut [bool])
    requires { JoinBelow (length framed.old) links.now }
    ensures { length framed.new ≡ length framed.old }
{
    for _ in 0..SWEEPS {
        let mut has_settled = true;
        for link in links {
            if framed[link.from as usize] && !framed[link.to as usize] {
                framed[link.to as usize] = true;
                has_settled = false;
            }
        }
        if has_settled {
            return;
        }
    }
}

/// Frames each group where that saves as much as it costs.
fn spread_frame(links: &[Link], ends: &[u64], framed: &mut [bool])
    requires { JoinBelow (length framed.old) links.now × (length ends.now ≡ length framed.old) }
    ensures { length framed.new ≡ length framed.old }
{
    for _ in 0..SWEEPS {
        let mut saves: Vec<u64> = vec![0; framed.len()];
        let mut costs = ends.to_vec();
        for link in links {
            let (from, to) = (link.from as usize, link.to as usize);
            if framed[from] {
                saves[to] = saves[to].saturating_add(link.runs);
            } else {
                costs[to] = costs[to].saturating_add(link.runs);
            }
            if framed[to] {
                saves[from] = saves[from].saturating_add(link.runs);
            } else {
                costs[from] = costs[from].saturating_add(link.runs);
            }
        }

        let mut has_settled = true;
        for group in 0..framed.len() {
            if !framed[group] && saves[group] > 0 && saves[group] >= costs[group] {
                framed[group] = true;
                has_settled = false;
            }
        }
        if has_settled {
            return;
        }
    }
}

/// How often the stack pointer moves.
fn count_moves(links: &[Link], ends: &[u64], framed: &[bool]) -> u64
    requires { JoinBelow (length framed.now) links.now × (length ends.now ≡ length framed.now) }
{
    let mut moves: u64 = 0;
    for link in links {
        if framed[link.from as usize] != framed[link.to as usize] {
            moves = moves.saturating_add(link.runs);
        }
    }
    for group in 0..framed.len() {
        if framed[group] {
            moves = moves.saturating_add(ends[group]);
        }
    }
    moves
}

fn write(cut: &Cut, groups: &[u32], framed: &[bool], unchecked: &[bool]) -> Plan
    requires {
        AreHomes cut.now
        × (length groups.now ≡ vec_len cut.now.pieces)
        × (length unchecked.now ≡ vec_len cut.now.pieces)
        × AreBelow (length framed.now) groups.now
    }
{
    let mut by_piece = Vec::with_capacity(cut.pieces.len());
    // The first item makes the frame, or is left out.
    let mut marks = vec![Mark {
        stance: Stance::Framed,
        is_checked: false,
    }];
    for index in 0..cut.pieces.len() {
        let stance = if takes_either(&cut.pieces, index) {
            Stance::Either
        } else if framed[groups[index] as usize] {
            Stance::Framed
        } else {
            Stance::Bare
        };
        let mark = Mark {
            stance,
            is_checked: !unchecked[index],
        };
        by_piece.push(mark);
        for _ in 0..cut.pieces[index].items {
            marks.push(mark);
        }
    }

    let mut labels = Vec::with_capacity(cut.homes.len());
    for &home in &cut.homes {
        labels.push(Marks {
            here: by_piece[home as usize],
            next: by_piece[home as usize + 1],
        });
    }
    Plan {
        is_checked: false,
        marks,
        labels,
    }
}

fn search(graph: &Graph, items: &[Item], labels: usize, ranks: &[u32], top: u32) -> Option<Plan>
    requires { top < 2 ^ 31 × 0 < length items.now × length items.now < 2 ^ 30 }
{
    let cut = cut(graph, items, labels, ranks)?;
    let pieces = cut.pieces.as_slice();
    let mut unchecked = vec![false; pieces.len()];
    if !mark_unchecked(pieces, &mut unchecked) {
        return None;
    }
    let runs = count_runs(pieces);
    // A check is two instructions. The prompt plan has one, and two moves.
    let checks = count_checks(pieces, &runs, &unchecked)?.saturating_mul(2);
    if checks >= PROMPT {
        return None;
    }

    let groups = group(pieces);
    let links = link(pieces, &runs, &groups);
    let ends = count_ends(pieces, &runs, &groups);
    let mut framed = needs(items, top, pieces, &groups);
    let mut spread = framed.clone();
    keep_frame(&links, &mut framed);
    let mut moves = count_moves(&links, &ends, &framed);

    let mut from_entry = framed.clone();
    from_entry[groups[0] as usize] = true;
    keep_frame(&links, &mut from_entry);
    let fewer = count_moves(&links, &ends, &from_entry);
    if fewer < moves {
        moves = fewer;
        framed = from_entry;
    }

    if top <= RED_ZONE {
        spread_frame(&links, &ends, &mut spread);
        let fewer = count_moves(&links, &ends, &spread);
        if fewer < moves {
            moves = fewer;
            framed = spread;
        }
    }

    if moves.saturating_add(checks) >= PROMPT {
        return None;
    }
    Some(write(&cut, &groups, &framed, &unchecked))
}

fn place(
    graph: &Graph,
    items: &[Item],
    labels: usize,
    ranks: &[u32],
    frame: Frame,
    refused: &mut Refused,
) -> Plan
    requires { length items.now < 2 ^ 30 × Each SparesReserved items.now }
    ensures { IsPlanned graph.now items.now frame result }
{
    if may_wait(items, frame) {
        if let Some(plan) = search(graph, items, labels, ranks, frame.size - 8) {
            if is_right(graph, items, frame, &plan) {
                return plan;
            }
            refused.late_frame = true;
        }
    }
    prompt(graph, items, frame)
}

pub fn choose(
    graph: &Graph,
    items: &[Item],
    labels: usize,
    ranks: &[u32],
    frame: Frame,
    refused: &mut Refused,
) -> Plan
    requires { length items.now < 2 ^ 30 × Each SparesReserved items.now }
    ensures { IsPlanned graph.now items.now frame result }
{
    let plan = place(graph, items, labels, ranks, frame, refused);
    if may_wait(items, frame) {
        if let Some(stacked) = stack::search(items, labels, &plan, frame.size - 8) {
            if is_right(graph, items, frame, &stacked) {
                return stacked;
            }
            refused.pushes = true;
        }
    }
    plan
}
