// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The variables that an `await` needn't keep, since only other branches mention them again.
//!
//! It reads the draft backward, once. A loop's next turn counts as mentioning each older variable that the
//! loop has.

ghost { from Rattle.elaborate.specs.Internal.Drafting use HasOp };

use crate::draft::Draft;
use crate::frame::Liveness;
use crate::frame::liveness::mentioned_at;
use crate::op::{Op, Value};
use crate::place::Place;
use std::collections::{HashMap, HashSet};
use std::mem::replace;

const WORD_BITS: usize = 64;

/// The variables that may be mentioned from some position on.
#[derive(Clone, Drop)]
struct Ahead {
    /// With the index of each word that has a bit set, in order.
    words: Vec<(usize, u64)>,
    turns: Turns,
}

/// The loops that may run again.
#[derive(Clone, Copy)]
struct Turns {
    /// Their variables from outside are first mentioned before this position.
    older_than: usize,
    /// A range that covers them.
    start: usize,
    end: usize,
}

impl Turns {
    const NONE: Turns = Turns {
        older_than: 0,
        start: usize::MAX,
        end: 0,
    };

    const ANY: Turns = Turns {
        older_than: usize::MAX,
        start: 0,
        end: usize::MAX,
    };

    fn join(self, other: Turns) -> Turns {
        Turns {
            older_than: self.older_than.max(other.older_than),
            start: self.start.min(other.start),
            end: self.end.max(other.end),
        }
    }

    fn may_mention(self, liveness: &Liveness, variable: Place) -> bool {
        liveness.has_begun(variable, self.older_than)
            && liveness.may_be_named_in(variable, self.start, self.end)
    }
}

impl Ahead {
    fn only(turns: Turns) -> Self {
        Ahead {
            words: Vec::new(),
            turns,
        }
    }

    fn add_word(&mut self, index: usize, bits: u64) {
        let at = self.words.partition_point(|it| it.0 < index);
        match self.words.get_mut(at) {
            Some(word) if word.0 == index => word.1 |= bits,
            _ => self.words.insert(at, (index, bits)),
        }
    }

    fn add(&mut self, variable: Place) {
        self.add_word(variable.index() / WORD_BITS, bit_of(variable));
    }

    fn remove(&mut self, variable: Place) {
        let index = variable.index() / WORD_BITS;
        let at = self.words.partition_point(|it| it.0 < index);
        if at < self.words.len() && self.words[at].0 == index {
            let bits = self.words[at].1 & !bit_of(variable);
            if bits == 0 {
                self.words.remove(at);
            } else {
                self.words[at] = (index, bits);
            }
        }
    }

    fn has(&self, variable: Place) -> bool {
        let index = variable.index() / WORD_BITS;
        let at = self.words.partition_point(|it| it.0 < index);
        matches!(self.words.get(at), Some(word) if word.0 == index && word.1 & bit_of(variable) != 0)
    }

    /// Forgets those that are first mentioned from this position on.
    fn keep_older(&mut self, liveness: &Liveness, position: usize) {
        for word in &mut self.words {
            word.1 = older_bits(*word, liveness, position);
        }
        self.words.retain(|it| it.1 != 0);
        self.turns.older_than = position;
    }

    fn join(&mut self, other: &Ahead) {
        for &(index, bits) in &other.words {
            self.add_word(index, bits);
        }
        self.turns = self.turns.join(other.turns);
    }
}

fn older_bits(word: (usize, u64), liveness: &Liveness, position: usize) -> u64 {
    let (first, mut older) = (word.0.saturating_mul(WORD_BITS), word.1);
    for bit in 0..WORD_BITS {
        if !liveness.has_begun_at_index(first.saturating_add(bit), position) {
            older &= !1u64.wrapping_shl(bit as u32);
        }
    }
    older
}

fn bit_of(variable: Place) -> u64 {
    1u64.wrapping_shl((variable.index() % WORD_BITS) as u32)
}

/// A statement whose end has been read.
#[derive(Drop)]
struct Open {
    after: Ahead,
    /// At the starts of the arms that have been read.
    arms: Option<Ahead>,
}

#[derive(Drop)]
struct Reader {
    ahead: Ahead,
    open: Vec<Open>,
    /// Where an exit to each level leads.
    targets: HashMap<usize, Ahead>,
}

/// Each is an `await`'s position, and a variable's index.
pub(super) fn unreached(draft: &Draft, liveness: &Liveness, end: usize) -> HashSet<(usize, usize)> {
    let mut found = HashSet::new();
    let mut reader = Reader {
        ahead: Ahead::only(Turns::NONE),
        open: Vec::new(),
        targets: HashMap::new(),
    };
    for position in (0..end).rev() {
        if let Some((op, _, _)) = draft.op(position) {
            reader.pass(op, liveness, position);
            reader.mention_all(&mentioned_at(draft, position), liveness, position);
            reader.note_await(draft, liveness, op, position, &mut found);
        }
    }
    found
}

impl Reader {
    fn pass(&mut self, op: Op, liveness: &Liveness, position: usize) {
        match op {
            Op::Close(level) => self.pass_end(level.index(), liveness, position),
            Op::Arm(_) => self.pass_arm(),
            Op::Branch(_) | Op::Switch(_) | Op::Await { .. } => self.pass_choice(),
            Op::Scope(_) | Op::Block => {
                self.open.pop();
            }
            Op::Loop => self.pass_loop(),
            Op::Exit(level, _) => self.pass_exit(level.index()),
            Op::Return(_) | Op::Unreachable => self.ahead = Ahead::only(Turns::NONE),
            Op::Prove(_) => self.ahead.turns = Turns::ANY,
            _ => {}
        }
    }

    fn pass_end(&mut self, level: usize, liveness: &Liveness, end: usize) {
        if let Some(start) = liveness.start_of_loop(end) {
            self.ahead = Ahead::only(Turns {
                older_than: start.saturating_add(1),
                start,
                end,
            });
            // A later turn may leave any statement around the loop.
            for outer in &self.open {
                self.ahead.join(&outer.after);
            }
            // It gives a value afresh to each variable that the loop is the first to mention.
            self.ahead.keep_older(liveness, start.saturating_add(1));
        }
        self.targets.insert(level, self.ahead.clone());
        self.open.push(Open {
            after: self.ahead.clone(),
            arms: None,
        });
    }

    /// All that its turns mention has been read by now, unless a proof may name more.
    fn pass_loop(&mut self) {
        self.open.pop();
        if self.ahead.turns.end != Turns::ANY.end {
            self.ahead.turns = Turns::NONE;
            for outer in &self.open {
                self.ahead.turns = self.ahead.turns.join(outer.after.turns);
            }
        }
    }

    fn pass_arm(&mut self) {
        if let Some(choice) = self.open.last_mut() {
            let mut start = replace(&mut self.ahead, choice.after.clone());
            if let Some(later) = &choice.arms {
                start.join(later);
            }
            choice.arms = Some(start);
        }
    }

    /// Control can skip a statement that has no other arm.
    fn pass_choice(&mut self) {
        if let Some(choice) = self.open.pop() {
            self.ahead
                .join(choice.arms.as_ref().unwrap_or(&choice.after));
        }
    }

    fn pass_exit(&mut self, level: usize) {
        self.ahead = match self.targets.get(&level) {
            Some(target) => target.clone(),
            None => Ahead::only(Turns::ANY),
        };
    }

    /// Nothing asks about a variable before its first mention, so it goes there.
    fn mention_all(&mut self, variables: &[Place], liveness: &Liveness, position: usize) {
        for &variable in variables {
            if !liveness.has_begun(variable, position) {
                self.ahead.remove(variable);
            } else if liveness.crosses_an_await(variable) {
                self.ahead.add(variable);
            }
        }
    }

    /// Keeping a variable counts as mentioning it, so that each earlier `await` keeps it too.
    fn note_await(
        &mut self,
        draft: &Draft,
        liveness: &Liveness,
        op: Op,
        position: usize,
        found: &mut HashSet<(usize, usize)>,
    )
        requires { HasOp draft.now op }
    {
        let Op::Await { live, .. } = op else {
            return;
        };
        for &value in draft.values(live) {
            if let Value::Copy(variable) = value
                && liveness.is_live(variable, position)
                && !self.ahead.has(variable)
            {
                if self.ahead.turns.may_mention(liveness, variable) {
                    self.ahead.add(variable);
                } else {
                    found.insert((position, variable.index()));
                }
            }
        }
    }
}
