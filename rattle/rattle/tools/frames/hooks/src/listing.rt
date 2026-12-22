// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function in any IR, cut down to what it takes to recognize its lines after a pass.

/// No variable, or no block.
pub const NONE: u32 = u32::MAX;

/// A local or a register.
pub type Variable = u32;

/// A place among a function's frames.
pub type FrameId = u32;

/// The frame of the function itself.
pub const OUTERMOST: FrameId = 0;

/// One inlined call.
#[derive(Clone, Copy)]
pub struct Frame {
    pub function: &'static str,
    /// An earlier frame.
    pub caller: FrameId,
}

/// The innermost frame that has both in it.
pub fn common_caller(frames: &[Frame], mut first: FrameId, mut second: FrameId) -> FrameId {
    while first != second {
        (first, second) = (first.min(second), frames[first.max(second) as usize].caller);
    }
    first
}

/// What a line does, in terms that all the IRs share.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// From register to register. Passes add and drop these freely.
    Move,
    Value,
    Load,
    Store,
    Call,
    Branch,
    Return,
}

impl Kind {
    /// Whether passes seldom make up lines of this kind.
    pub fn is_distinctive(self) -> bool {
        matches!(self, Kind::Call | Kind::Branch | Kind::Return)
    }
}

#[derive(Clone, Copy)]
pub struct Line {
    pub kind: Kind,
    /// A hash of its kind, its operator and its constants, which no renaming changes.
    pub key: u64,
    pub writes: Variable,
    /// The first few.
    pub reads: [Variable; 3],
    pub block: u32,
    pub frame: FrameId,
}

impl Line {
    pub fn new(kind: Kind) -> Line {
        Line {
            kind,
            key: mix(1, kind as u64),
            writes: NONE,
            reads: [NONE; 3],
            block: NONE,
            frame: OUTERMOST,
        }
    }

    /// A value, with a short name for its operator.
    pub fn value(operator: &str) -> Line {
        Line::new(Kind::Value).tagged(operator)
    }

    pub fn tagged(mut self, tag: &str) -> Line {
        for byte in tag.as_bytes() {
            self = self.with(*byte as u64);
        }
        self
    }

    pub fn with(mut self, detail: u64) -> Line {
        self.key = mix(self.key, detail);
        self
    }

    pub fn writing(mut self, variable: Variable) -> Line {
        self.writes = variable;
        self
    }

    pub fn reading(mut self, variable: Variable) -> Line {
        for place in 0..self.reads.len() {
            if self.reads[place] == NONE {
                self.reads[place] = variable;
                break;
            }
        }
        self
    }

    pub fn in_block(mut self, block: u32) -> Line {
        self.block = block;
        self
    }

    pub fn in_frame(mut self, frame: FrameId) -> Line {
        self.frame = frame;
        self
    }

    pub fn without_variables(mut self) -> Line {
        self.writes = NONE;
        self.reads = [NONE; 3];
        self
    }

    pub fn hash_of_reads(&self) -> u64 {
        let [first, second, third] = self.reads;
        mix(mix(first as u64, second as u64), third as u64)
    }

    /// Of all but its block and its frame.
    pub fn hash(&self) -> u64 {
        mix(mix(self.key, self.writes as u64), self.hash_of_reads())
    }

    pub fn shares_a_variable(&self, other: &Line) -> bool {
        self.reads.iter().any(|read| other.uses(*read))
            || (self.writes != NONE && self.writes == other.writes)
    }

    pub fn uses(&self, variable: Variable) -> bool {
        variable != NONE && self.reads.contains(&variable)
    }
}

pub fn mix(hash: u64, word: u64) -> u64 {
    (hash.rotate_left(29) ^ word)
        .wrapping_add(1)
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

/// Of all but their frames.
pub fn hash_of(lines: &[Line]) -> u64 {
    let mut hash = 0;
    for line in lines {
        hash = mix(mix(hash, line.hash()), line.block as u64);
    }
    hash
}
