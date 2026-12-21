// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Follows a function from MIR to its bytes.

use crate::listing::{FrameId, Line, NONE, OUTERMOST, hash_of};
use crate::matching::{Kept, carry, carry_past_moves};
use crate::optimizing::{self, Optimized};
use crate::read;
use crate::read::mid::{Spot, Tables};
use base::ItemId;
use frame_records::{Fingerprint, Frame, Record, Run};
use ids::Label;
use mir::{Body, Statement};
use o3_graph::Graph;
use std::collections::BTreeMap;
use std::sync::Arc;
use wide_low::Term;
use x64_asm::Item;
use x64_assemble::places::Places;

/// How many jumps in a row are followed, since they may form a cycle.
const MAX_COPIES: usize = 8;

pub struct Generating {
    function: Arc<Optimized>,
    lowering: Lowering,
    /// As it was last shown.
    lines: Vec<Line>,
    /// The frames of each version in Mid, by its hash, since a stage may go back to an earlier one.
    versions: BTreeMap<u64, Vec<FrameId>>,
}

/// Lowering needs no matching: what it writes during a statement has that statement's frame.
struct Lowering {
    statements: Vec<Line>,
    next: usize,
    frame: FrameId,
    /// For each instruction.
    rows: Vec<FrameId>,
    /// For each block's terminator.
    ends: Vec<FrameId>,
}

impl Lowering {
    fn catch_up(&mut self, graph: &Graph, pending: usize) {
        self.rows
            .resize(graph.instructions.len() + pending, self.frame);
        self.ends.resize(graph.blocks.len(), self.frame);
    }

    /// Lowering may skip statements, so this searches.
    fn go_to(&mut self, line: &Line) {
        let mut places = (self.next..self.statements.len()).chain(0..self.next);
        if let Some(at) = places.find(|at| self.statements[*at].hash() == line.hash()) {
            (self.frame, self.next) = (self.statements[at].frame, at + 1);
        }
    }
}

impl Generating {
    pub fn new(id: ItemId, body: Body<'_>) -> Option<Generating> {
        let mut statements = read::mir::lines(body);
        let function = optimizing::finished(id, &statements)?;
        carry(&function.lines, &mut statements, None);

        let lowering = Lowering {
            statements,
            next: 0,
            frame: OUTERMOST,
            rows: Vec::new(),
            ends: Vec::new(),
        };
        Some(Generating {
            function,
            lowering,
            lines: Vec::new(),
            versions: BTreeMap::new(),
        })
    }

    pub fn lower(
        &mut self,
        statement: &Statement<'_>,
        graph: &Graph,
        open: Option<Label>,
        pending: usize,
    ) {
        let lowering = &mut self.lowering;
        lowering.catch_up(graph, pending);
        if let Some(line) = read::mir::line(statement) {
            lowering.go_to(&line);
        }
        if let Some(label) = open {
            lowering.ends[label.id as usize] = lowering.frame;
        }
    }

    pub fn start_mid(&mut self, graph: &Graph) {
        self.lowering.catch_up(graph, 0);
        let tables = Tables {
            blocks: &graph.blocks,
            instructions: &graph.instructions,
            operands: &graph.operands,
        };

        let (lowering, mut lines) = (&self.lowering, Vec::new());
        tables.for_each_line(|line, spot| {
            lines.push(line.in_frame(match spot {
                Spot::Row(row) => lowering.rows[row],
                Spot::EndOf(block) => lowering.ends[block],
            }))
        });
        self.lines = lines;
    }

    pub fn follow_mid(&mut self, function: &mid::Func) {
        let tables = Tables {
            blocks: &function.blocks[..function.nblocks],
            instructions: &function.insts,
            operands: &function.operands,
        };
        let mut lines = Vec::with_capacity(self.lines.len());
        tables.for_each_line(|line, _| lines.push(line));

        let hash = hash_of(&lines);
        if let Some(frames) = self.versions.get(&hash) {
            for (line, frame) in lines.iter_mut().zip(frames) {
                line.frame = *frame;
            }
        } else {
            carry(&self.lines, &mut lines, None);
            self.versions
                .insert(hash, lines.iter().map(|line| line.frame).collect());
        }
        self.lines = lines;
    }

    pub fn follow_selection(&mut self, function: &wide_x64_low::Func) {
        self.follow_low(function, Kept::ALL);
    }

    fn follow_low(&mut self, function: &wide_x64_low::Func, kept: Kept) {
        let mut lines = read::x86::lines(function);
        carry_past_moves(&self.lines, &mut lines, kept, &self.function.frames);
        self.lines = lines;
    }

    pub fn finish(
        mut self,
        allocated: &wide_x64_low::Func,
        items: &[Item],
        places: &Places,
        code: &object::Code,
    ) -> Record {
        self.follow_low(allocated, Kept::BLOCKS);

        let mut runs: Vec<Run> = Vec::new();
        for (at, frame) in self.frames_of(allocated, items).into_iter().enumerate() {
            let length = places.sizes[at].len as u32;
            match runs.last_mut() {
                Some(last) if last.frame == frame || length == 0 => last.length += length,
                _ => runs.push(Run { length, frame }),
            }
        }

        let frames = self.frames_used_by(&mut runs);
        Record {
            code: Fingerprint::of(code),
            frames,
            runs,
        }
    }

    fn frames_of(&self, allocated: &wide_x64_low::Func, items: &[Item]) -> Vec<FrameId> {
        let (mut lines, mut counts, mut block) = (Vec::new(), Vec::new(), NONE);
        for item in items {
            if let Item::Here { label } = item {
                block = label.id;
            } else if block != NONE && !read::x86::is_bookkeeping(*item) {
                lines.extend(read::x86::item(*item).map(|line| line.in_block(block)));
            }
            counts.push(lines.len());
        }

        // The processor's registers are reused too often to tell lines apart.
        carry(
            &with_copied_blocks(allocated, &self.lines, &lines),
            &mut lines,
            Some(Kept::BLOCKS),
        );

        // An item with no line goes with the line before it.
        let frame_of = |(item, count): (&Item, usize)| {
            if count == 0 || read::x86::is_bookkeeping(*item) {
                OUTERMOST
            } else {
                lines[count - 1].frame
            }
        };
        items.iter().zip(counts).map(frame_of).collect()
    }

    /// Drops the frames that have no code left, and renumbers the runs.
    fn frames_used_by(&self, runs: &mut [Run]) -> Vec<Frame> {
        let all = &self.function.frames;
        let mut is_used = vec![false; all.len()];
        for run in runs.iter() {
            is_used[run.frame as usize] = true;
        }
        for at in (1..all.len()).rev() {
            is_used[all[at].caller as usize] |= is_used[at];
        }

        let (mut used, mut numbers) = (Vec::new(), Vec::new());
        for (at, frame) in all.iter().enumerate() {
            numbers.push(used.len() as FrameId);
            if is_used[at] {
                used.push(Frame {
                    function: base::Name::new(frame.function),
                    caller: numbers[frame.caller as usize],
                });
            }
        }
        for run in runs.iter_mut() {
            run.frame = numbers[run.frame as usize];
        }
        used
    }
}

/// Layout may write a copy of a block in place of a jump to it. So this follows the jumps of each block that grew.
fn with_copied_blocks(function: &wide_x64_low::Func, old: &[Line], new: &[Line]) -> Vec<Line> {
    let mut lengths = vec![0; function.nblocks];
    for line in new {
        if let Some(length) = lengths.get_mut(line.block as usize) {
            *length += 1;
        }
    }

    let mut lines = Vec::new();
    for label in 0..function.nblocks as u32 {
        let (mut source, end) = (label, lines.len() + lengths[label as usize]);
        for _ in 0..MAX_COPIES {
            let own = old[old.partition_point(|line| line.block < source)..].iter();
            lines.extend(
                own.take_while(|line| line.block == source)
                    .map(|line| read::x86::as_item(line.in_block(label))),
            );

            match function.blocks[source as usize].term {
                Term::Jmp { to } if lines.len() < end => source = to.id,
                _ => break,
            }
        }
    }
    lines
}
