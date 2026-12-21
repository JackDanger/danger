// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives each line that a pass wrote the frame of the line that it most likely came from.
//!
//! Lines that can be told from all others are matched first, and each match spreads to its
//! neighbors. A pass may copy a line, so several new lines may have one source.

use crate::index::{Found, Index, Likeness};
use crate::listing::{Frame, FrameId, Kind, Line, NONE, OUTERMOST, common_caller};

/// How many old lines are tried on either side of a line that has no match.
const REACH: usize = 24;

/// Which numbers mean the same after a pass as before it.
#[derive(Clone, Copy)]
pub struct Kept {
    pub variables: bool,
    pub blocks: bool,
}

impl Kept {
    pub const ALL: Kept = Kept {
        variables: true,
        blocks: true,
    };
    pub const BLOCKS: Kept = Kept {
        variables: false,
        blocks: true,
    };

    /// These shares, like the weights in `score`, are only rules of thumb.
    fn guess(old: &[Line], new: &[Line]) -> Kept {
        Kept {
            variables: percent_found(old, new, Likeness::KeyAndResult) >= 25,
            blocks: percent_found(old, new, Likeness::BlockAndKey) >= 80,
        }
    }
}

fn percent_found(old: &[Line], new: &[Line], likeness: Likeness) -> usize {
    let index = Index::new(old, likeness);
    let (mut found, mut all) = (0, 0);
    for at in 0..new.len() {
        if let Some(hash) = likeness.hash(new, at) {
            all += 1;
            found += !matches!(index.find(hash), Found::Nothing) as usize;
        }
    }
    100 * found / all.max(1)
}

/// With no `kept`, it guesses.
pub fn carry(old: &[Line], new: &mut [Line], kept: Option<Kept>) {
    if have_same_keys(old, new) {
        for at in 0..new.len() {
            new[at].frame = old[at].frame;
        }
        return;
    }

    let kept = kept.unwrap_or_else(|| Kept::guess(old, new));
    let sources = Matcher::new(old, new, kept).sources();
    let frames: Vec<Option<FrameId>> = sources
        .iter()
        .map(|source| source.map(|it| old[it].frame))
        .collect();
    fill(new, frames);
}

/// `carry`, for a pass that adds and drops moves. One that doesn't serve the next line, such as a
/// spill, goes to the innermost frame around both its neighbors, so that small functions don't pay.
pub fn carry_past_moves(old: &[Line], new: &mut [Line], kept: Kept, frames: &[Frame]) {
    let mut others = without_moves(new);
    carry(&without_moves(old), &mut others, Some(kept));

    let mut passed: usize = 0;
    for line in new.iter_mut() {
        if line.kind != Kind::Move {
            line.frame = others[passed].frame;
            passed += 1;
            continue;
        }

        line.frame = match (others.get(passed.wrapping_sub(1)), others.get(passed)) {
            (_, Some(next)) if serves(line, next) => next.frame,
            (Some(last), Some(next)) => common_caller(frames, last.frame, next.frame),
            _ => OUTERMOST,
        };
    }
}

fn serves(line: &Line, next: &Line) -> bool {
    line.block == next.block && (next.kind == Kind::Call || next.uses(line.writes))
}

fn without_moves(lines: &[Line]) -> Vec<Line> {
    lines
        .iter()
        .filter(|line| line.kind != Kind::Move)
        .copied()
        .collect()
}

fn have_same_keys(old: &[Line], new: &[Line]) -> bool {
    old.len() == new.len() && (0..old.len()).all(|at| old[at].key == new[at].key)
}

/// A line with no source most likely serves a later one in its block, and else goes with the one before.
fn fill(lines: &mut [Line], mut frames: Vec<Option<FrameId>>) {
    for at in (0..lines.len()).rev() {
        if frames[at].is_none() {
            frames[at] = served_by(lines, at).and_then(|later| frames[later]);
        }
    }

    let mut last = OUTERMOST;
    for at in 0..lines.len() {
        last = frames[at].unwrap_or(last);
        lines[at].frame = last;
    }
}

/// The first line nearby in its block that reads its result, or else the next.
fn served_by(lines: &[Line], at: usize) -> Option<usize> {
    let line = &lines[at];
    let mut next = None;
    for later in at + 1..lines.len().min(at + REACH) {
        if lines[later].block != line.block {
            break;
        } else if lines[later].uses(line.writes) {
            return Some(later);
        }
        next = Some(at + 1);
    }
    next
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Claim {
    Free,
    Guessed,
    Matched,
}

/// Which old lines may be sources.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Among {
    All,
    Free,
}

struct Matcher<'a> {
    old: &'a [Line],
    new: &'a [Line],
    kept: Kept,
    /// For each new line.
    sources: Vec<Option<usize>>,
    /// For each old line.
    claims: Vec<Claim>,
    unmatched: usize,
}

impl<'a> Matcher<'a> {
    fn new(old: &'a [Line], new: &'a [Line], kept: Kept) -> Matcher<'a> {
        Matcher {
            old,
            new,
            kept,
            sources: vec![None; new.len()],
            claims: vec![Claim::Free; old.len()],
            unmatched: new.len(),
        }
    }

    /// The surest evidence comes first.
    fn sources(mut self) -> Vec<Option<usize>> {
        if self.kept.variables {
            self.anchor(Likeness::Whole, Among::All);
            self.anchor(Likeness::KeyAndResult, Among::All);
            self.anchor(Likeness::KeyAndOperands, Among::Free);
            self.anchor(Likeness::Result, Among::All);
            self.spread();
        }
        if self.kept.blocks {
            self.anchor(Likeness::BlockAndKey, Among::Free);
            self.anchor(Likeness::BlockAndKind, Among::Free);
            self.anchor(Likeness::StartOfBlock, Among::Free);
            self.spread();
        }
        if self.kept.variables {
            self.anchor(Likeness::KindAndOperands, Among::Free);
            self.spread();
        } else if !self.kept.blocks {
            for likeness in [Likeness::Neighborhood, Likeness::Key] {
                self.anchor(likeness, Among::Free);
                self.spread();
            }
        }

        // What is left may be a copy under new names.
        self.anchor(Likeness::Neighborhood, Among::All);
        self.spread();

        self.guess_the_rest();
        self.pick_for_merged_calls();
        self.spread();
        self.sources
    }

    fn pair(&mut self, at: usize, source: usize) {
        self.sources[at] = Some(source);
        self.claims[source] = Claim::Matched;
        self.unmatched -= 1;
    }

    /// Matches each line whose likeness is found in only one frame.
    fn anchor(&mut self, likeness: Likeness, among: Among) {
        if self.unmatched == 0 {
            return;
        }
        let index = Index::new(self.old, likeness);
        let claims = self.claims.clone();

        for at in 0..self.new.len() {
            if self.sources[at].is_some() {
                continue;
            }
            if let Some(Found::Line(source)) = likeness
                .hash(self.new, at)
                .map(|hash| index.find(hash))
            {
                if among == Among::All || claims[source as usize] == Claim::Free {
                    self.pair(at, source as usize);
                }
            }
        }
    }

    fn spread(&mut self) {
        for at in 1..self.new.len() {
            if let Some(source) = self.sources[at - 1] {
                self.pair_if_alike(at, source + 1);
            }
        }
        for at in (1..self.new.len()).rev() {
            if let Some(source) = self.sources[at] {
                self.pair_if_alike(at - 1, source.wrapping_sub(1));
            }
        }
    }

    fn pair_if_alike(&mut self, at: usize, source: usize) {
        if self.sources[at].is_none()
            && source < self.old.len()
            && self.old[source].key == self.new[at].key
        {
            self.pair(at, source);
        }
    }

    /// A line that was rewritten in place came from near the sources of the lines around it.
    fn guess_the_rest(&mut self) {
        let (mut before, mut next_match) = (0, 0);

        for at in 0..self.new.len() {
            if self.sources[at].is_none() {
                while next_match <= at
                    || self.sources.get(next_match).is_some_and(|it| it.is_none())
                {
                    next_match += 1;
                }
                let after = self
                    .sources
                    .get(next_match)
                    .and_then(|it| *it)
                    .unwrap_or(self.old.len());
                self.guess(at, before, after);
            }
            before = self.sources[at].unwrap_or(before);
        }
    }

    fn guess(&mut self, at: usize, before: usize, after: usize) {
        let is_gap = before <= after && after - before <= 2 * REACH;
        let (mut best, mut best_score) = (None, 0);

        for source in (before..before + REACH).chain(after.saturating_sub(REACH)..after + 1) {
            if source < self.old.len() {
                let score = self.score(at, source, is_gap && before <= source && source <= after);
                if score > best_score {
                    (best, best_score) = (Some(source), score);
                }
            }
        }

        self.sources[at] = best;
        if let Some(source) = best {
            if self.claims[source] == Claim::Free {
                self.claims[source] = Claim::Guessed;
            }
        }
    }

    /// A call that stands for several takes the first of them.
    fn pick_for_merged_calls(&mut self) {
        if self.unmatched == 0 {
            return;
        }
        let index = Index::new(self.old, Likeness::Key);

        for at in 0..self.new.len() {
            if self.sources[at].is_none() && self.new[at].kind == Kind::Call {
                if let Found::Line(first) | Found::Ambiguous(first) = index.find(self.new[at].key) {
                    self.pair(at, first as usize);
                }
            }
        }
    }

    /// Zero rules it out.
    fn score(&self, at: usize, source: usize, is_in_place: bool) -> u32 {
        let (line, old) = (&self.new[at], &self.old[source]);
        let same_key = line.key == old.key;
        let same_kind = line.kind == old.kind && line.kind != Kind::Value;
        let shares = self.kept.variables && line.shares_a_variable(old);
        let is_near = if self.kept.blocks {
            line.block == old.block
        } else {
            is_in_place
        };

        if self.kept.blocks
            && !is_near
            && self.old.last().is_some_and(|last| line.block <= last.block)
        {
            return 0;
        }

        let (is_possible, freedom) = match self.claims[source] {
            Claim::Matched => (shares && same_kind && is_near, 0),
            // In MIR a store may become an assignment that has only its place in common with it.
            claim => (
                shares || same_key || (is_near && (same_kind || line.block == NONE)),
                if claim == Claim::Free { 5 } else { 3 },
            ),
        };
        let evidence = 3 * same_key as u32
            + 3 * same_kind as u32
            + 4 * shares as u32
            + 6 * is_near as u32;
        is_possible as u32 * (freedom + evidence)
    }
}
