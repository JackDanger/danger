// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is live at each block's entry, for functions of any size: a block has a row only for each
//! word of 64 numbers in which something is live. One word at a time flows back along the edges,
//! through the blocks that it reaches. What depends on the rows is checked (`check_rename`).

ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_flow.specs.Crossing use NextBelow };
ghost {
  from Rattle.mid_flow.specs.Entries use RowsOk, RowsStay, SpanIn, UsesOk, UsesStay, row_at, use_at
};
ghost { from Rattle.mid_flow.specs.Flow use Linked, len_at };
ghost { from Rattle.mid_flow.specs.TheConstants use live_check-SET_WORDS as SET_WORDS };
ghost { from Rattle.mid_flow.specs.Walk use id_at };

use crate::graph::Graph;
use crate::live::WORDS;
use crate::live_check::SET_WORDS;
use mid::BLOCKS;
use support::bitset::Next;

/// The room in each table of rows. Row 0 isn't used, so that a link of 0 ends a list.
pub const ROWS: usize = WORDS + 1;

/// The numbers from `64 * word` on. A block's rows go up by `word`.
#[derive(Clone, Copy)]
pub struct Row {
    pub next: u32,
    pub word: u32,
    pub bits: u64,
}

impl Row {
    /// The least number that is `from` or above.
    pub fn next_from(self, from: u32) -> Next
        requires { self.word < SET_WORDS }
        ensures { NextBelow result from (2 ^ 32) }
    {
        if self.word < from / 64 {
            return Next::End;
        }
        let passed = if self.word == from / 64 { from % 64 } else { 0 };
        let left = self.bits >> passed;
        if left == 0 {
            return Next::End;
        }
        Next::Member {
            x: self.word * 64 + passed + u64::trailing_zeros(left),
        }
    }
}

/// What one block reads before it writes it, and what it writes, of one word.
#[derive(Clone, Copy)]
pub struct Use {
    pub next: u32,
    pub rank: u32,
    pub reads: u64,
    pub writes: u64,
}

/// What is known of the word in hand at one block.
#[derive(Clone, Copy)]
pub struct Cell {
    pub live: u64,
    /// The part of `live` that the predecessors haven't been passed yet.
    pub fresh: u64,
    pub written: u64,
}

const EMPTY: Cell = Cell {
    live: 0,
    fresh: 0,
    written: 0,
};

impl Cell {
    /// Takes what is live at a successor's entry. Returns whether any of it is new.
    fn receive(&mut self, passed: u64) -> bool {
        let added = passed & !self.written & !self.live;
        self.live |= added;
        self.fresh |= added;
        added != 0
    }
}

fn rank_of_pred(g: &Graph, rank: usize, nth: u32) -> usize
    requires {
        Linked g.now × (rank < g.now.norder) × (nth < len_at g.now (id_at g.now.order rank))
    }
    ensures { result < g.now.norder }
{
    g.rank[g.pred(g.order[rank], nth).id as usize] as usize
}

/// The ranks from `low` up to `end`, which isn't one of them.
#[derive(Clone, Copy)]
struct Span {
    low: usize,
    end: usize,
}

const NOWHERE: Span = Span {
    low: BLOCKS,
    end: 0,
};

impl Span {
    fn with(self, rank: usize) -> Span
        requires { rank < BLOCKS }
        ensures { (n : ℕ) → SpanIn self n → rank < n → SpanIn result n }
    {
        Span {
            low: self.low.min(rank),
            end: self.end.max(rank + 1),
        }
    }
}

/// Blocks are given by their rank in the graph's order.
#[derive(Drop)]
pub struct Entries {
    pub rows: [Row; ROWS],
    pub nrows: usize,
    pub first_row: [u32; BLOCKS],
    pub uses: [Use; ROWS],
    pub nuses: usize,
    pub first_use: [u32; SET_WORDS],
    pub cells: [Cell; BLOCKS],
    /// The numbers that get no row, since the caller needn't know where they are live.
    pub left_out: [u64; SET_WORDS],
    /// A table had no room, so something live may be missing.
    pub full: bool,
}

impl Entries {
    pub fn clear(&mut self, blocks: usize, words: usize, lacks_uses: bool)
        requires { (blocks ≤ BLOCKS) × (words ≤ SET_WORDS) }
        ensures { RowsOk self.new blocks words × UsesOk self.new blocks words }
    {
        self.nrows = 1;
        self.nuses = 1;
        self.full = lacks_uses;
        for rank in 0..blocks {
            self.first_row[rank] = 0;
            self.cells[rank] = EMPTY;
        }
        for word in 0..words {
            self.first_use[word] = 0;
            self.left_out[word] = 0;
        }
    }

    /// Adds to what the block reads and writes. One block's lines come together and in their order.
    pub fn note(&mut self, rank: usize, word: usize, reads: u64, writes: u64)
        requires { ((nb : ℕ) × (nw : ℕ) × UsesOk self.old nb nw × (rank < nb) × (word < nw)) }
        ensures {
            RowsStay self.old self.new
            × ((nb nw : ℕ) → UsesOk self.old nb nw → rank < nb → word < nw → UsesOk self.new nb nw)
        }
    {
        let first = self.first_use[word];
        if first != 0 && self.uses[first as usize].rank as usize == rank {
            let it = &mut self.uses[first as usize];
            it.reads |= reads & !it.writes;
            it.writes |= writes;
            return;
        }
        if self.nuses == ROWS {
            self.full = true;
            return;
        }
        self.uses[self.nuses] = Use {
            next: first,
            rank: rank as u32,
            reads,
            writes,
        };
        self.first_use[word] = self.nuses as u32;
        self.nuses += 1;
    }

    /// Forgets the rows, and keeps what was noted.
    pub fn clear_rows(&mut self, blocks: usize, words: usize, lacks_uses: bool)
        requires { (blocks ≤ BLOCKS) × (words ≤ SET_WORDS) }
        ensures { RowsOk self.new blocks words × UsesStay self.old self.new }
    {
        self.nrows = 1;
        self.full = lacks_uses | (self.nuses == ROWS);
        for rank in 0..blocks {
            self.first_row[rank] = 0;
        }
    }

    /// Fills the rows from what was noted. The last word comes first, so that each list goes up.
    /// Nothing reads the rows once they are full.
    pub fn settle(&mut self, g: &Graph, words: usize)
        requires {
            Linked g.now × RowsOk self.old g.now.norder words × UsesOk self.old g.now.norder words
        }
        ensures { RowsOk self.new g.now.norder words × UsesOk self.new g.now.norder words }
    {
        let mut word = words;
        while word > 0 {
            if self.full {
                return;
            }
            word -= 1;
            let used = self.load(word);
            let touched = self.flow(g, used);
            self.keep(word, touched);
        }
    }

    /// The first row of the block's list.
    pub fn first(&self, rank: usize) -> u32
        requires { (nb : ℕ) × (nw : ℕ) × RowsOk self.now nb nw × (rank < nb) }
        ensures { result < self.now.nrows }
    {
        self.first_row[rank]
    }

    pub fn row(&self, link: u32) -> Row
        requires {
            (nb : ℕ) × (nw : ℕ) × RowsOk self.now nb nw × (0 < link) × (link < self.now.nrows)
        }
        ensures { result ≡ row_at self.now link }
    {
        self.rows[link as usize]
    }

    /// The first of the word's uses.
    pub fn first_use(&self, word: usize) -> u32
        requires { (nb : ℕ) × (nw : ℕ) × UsesOk self.now nb nw × (word < nw) }
        ensures { result < self.now.nuses }
    {
        self.first_use[word]
    }

    pub fn use_at(&self, link: u32) -> Use
        requires {
            (nb : ℕ) × (nw : ℕ) × UsesOk self.now nb nw × (0 < link) × (link < self.now.nuses)
        }
        ensures { result ≡ use_at self.now link }
    {
        self.uses[link as usize]
    }

    /// Starts the cells from the word's uses, and gives the ranks of those.
    fn load(&mut self, word: usize) -> Span
        requires { ((nb : ℕ) × (nw : ℕ) × UsesOk self.old nb nw × (word < nw)) }
        ensures {
            RowsStay self.old self.new
            × UsesStay self.old self.new
            × ((nb nw : ℕ) → UsesOk self.old nb nw → word < nw → SpanIn result nb)
        }
    {
        let mut used = NOWHERE;
        let wanted = !self.left_out[word];
        let mut link = self.first_use[word];
        while link != 0 {
            let it = self.uses[link as usize];
            self.cells[it.rank as usize] = Cell {
                live: it.reads & wanted,
                fresh: it.reads & wanted,
                written: it.writes,
            };
            used = used.with(it.rank as usize);
            link = it.next;
        }
        used
    }

    /// Gives the ranks whose cells may have been written. The bound makes the loop end, and is
    /// above what a walk in postorder needs.
    fn flow(&mut self, g: &Graph, used: Span) -> Span
        requires { Linked g.now × SpanIn used g.now.norder }
        ensures {
            RowsStay self.old self.new × UsesStay self.old self.new × SpanIn result g.now.norder
        }
    {
        let (mut touched, mut due) = (used, used);
        let mut passes = 0;
        while passes < g.norder + 3 && due.low < due.end {
            due = self.sweep(g, due, &mut touched);
            passes += 1;
        }
        touched
    }

    /// Goes down from the end of `due` for as long as a cell below may have something fresh. Gives
    /// the ranks that edges back to a loop's head have left for another sweep.
    fn sweep(&mut self, g: &Graph, due: Span, touched: &mut Span) -> Span
        requires { Linked g.now × SpanIn due g.now.norder × SpanIn touched.old g.now.norder }
        ensures {
            RowsStay self.old self.new
            × UsesStay self.old self.new
            × SpanIn result g.now.norder
            × SpanIn touched.new g.now.norder
        }
    {
        let mut reached = Reached {
            low: due.low,
            later: NOWHERE,
        };
        let mut rank = due.end;
        while rank > reached.low {
            rank -= 1;
            if self.cells[rank].fresh != 0 {
                self.pass_back(g, rank, &mut reached);
            }
        }
        touched.low = touched.low.min(reached.low);
        touched.end = touched.end.max(reached.later.end);
        reached.later
    }

    /// Passes what is fresh at the block to its predecessors.
    fn pass_back(&mut self, g: &Graph, rank: usize, reached: &mut Reached)
        requires { Linked g.now × (rank < g.now.norder) × SpanIn reached.old.later g.now.norder }
        ensures {
            RowsStay self.old self.new
            × UsesStay self.old self.new
            × SpanIn reached.new.later g.now.norder
        }
    {
        let fresh = self.cells[rank].fresh;
        self.cells[rank].fresh = 0;
        for k in 0..g.npreds(g.order[rank]) {
            let from = rank_of_pred(g, rank, k);
            if self.cells[from].receive(fresh) {
                reached.add(from, rank);
            }
        }
    }

    /// Lists what is live, and empties the cells for the next word.
    fn keep(&mut self, word: usize, touched: Span)
        requires { ((nb : ℕ) × (nw : ℕ) × RowsOk self.old nb nw × (word < nw) × SpanIn touched nb) }
        ensures {
            UsesStay self.old self.new
            × ((nb nw : ℕ)
                → RowsOk self.old nb nw
                → word < nw
                → SpanIn touched nb
                → RowsOk self.new nb nw)
        }
    {
        for rank in touched.low..touched.end {
            let bits = self.cells[rank].live;
            self.cells[rank] = EMPTY;
            self.push_row(rank, word, bits);
        }
    }

    fn push_row(&mut self, rank: usize, word: usize, bits: u64)
        requires { ((nb : ℕ) × (nw : ℕ) × RowsOk self.old nb nw × (rank < nb) × (word < nw)) }
        ensures {
            UsesStay self.old self.new
            × ((nb nw : ℕ) → RowsOk self.old nb nw → rank < nb → word < nw → RowsOk self.new nb nw)
        }
    {
        if bits == 0 {
            return;
        }
        if self.nrows == ROWS {
            self.full = true;
            return;
        }
        self.rows[self.nrows] = Row {
            next: self.first_row[rank],
            word: word as u32,
            bits,
        };
        self.first_row[rank] = self.nrows as u32;
        self.nrows += 1;
    }
}

/// Where a sweep has left something fresh.
#[derive(Clone, Copy)]
struct Reached {
    /// The lowest rank that this sweep has yet to visit.
    low: usize,
    /// The ranks that it has passed.
    later: Span,
}

impl Reached {
    fn add(&mut self, rank: usize, from: usize)
        requires { rank < BLOCKS }
        ensures { (n : ℕ) → SpanIn self.old.later n → rank < n → SpanIn self.new.later n }
    {
        if rank < from {
            self.low = self.low.min(rank);
        } else {
            self.later = self.later.with(rank);
        }
    }
}
