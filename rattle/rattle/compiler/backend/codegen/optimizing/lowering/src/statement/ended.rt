// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Storage that has ended holds nothing. The code says so by storing words that may hold anything,
//! which lets the optimizer drop the stores before them.

ghost { from Rattle.to_mid.specs.Internal.Control.Following use Forgets };
ghost {
  from Rattle.to_mid.specs.Internal.Control.Scopes use entered_by, storage_scopes, target_scopes
};
ghost { from Rattle.to_mid.specs.Internal.Existing use Grows, IsSound };
ghost { from Rattle.to_mid.specs.Internal.Moves use Scribbles };

use super::free_temporaries;
use super::scope::{Next, Scope};
use crate::builder::{Builder, word};
use crate::function::Lowering;
use crate::place::storage;
use crate::shared::spots::laid;
use ids::Class;
use machine::Width;
use mid::Inst;
use mir::Statement;

/// In bytes. Larger storage is seldom read only at known places.
const LARGEST: u32 = 256;

/// Bytes of the area.
#[derive(Clone, Copy)]
pub(super) struct Part {
    start: u32,
    end: u32,
}

const NONE: Part = Part {
    start: u32::MAX,
    end: 0,
};

/// A statement that may be exited to.
#[derive(Clone, Copy)]
struct Target {
    /// How many parts are open around it.
    outside: usize,
    /// The storage that exits to it have left.
    left: Part,
}

/// Nothing rests on what this finds.
#[derive(Drop)]
pub(super) struct Ended {
    /// How many parts are open around each open storage.
    outside: Vec<usize>,
    /// The parts of those that have one, from the lowest up.
    open: Vec<Part>,
    targets: Vec<Target>,
}

impl Ended {
    pub(super) fn new() -> Ended
        ensures { (result.outside ≡ []) × (result.targets ≡ []) }
    {
        Ended {
            outside: Vec::new(),
            open: Vec::new(),
            targets: Vec::new(),
        }
    }

    /// Notes what an exit leaves.
    pub(super) fn pass(&mut self, statement: &Statement<'_>)
        ensures {
            (self.new.outside ≡ self.old.outside)
            × (length self.new.targets ≡ length self.old.targets)
        }
    {
        let Statement::Exit(count) = *statement else {
            return;
        };
        if count as usize >= self.targets.len() {
            return;
        }
        let nth = self.targets.len() - 1 - count as usize;
        let Target { outside, left } = self.targets[nth];
        if outside < self.open.len() {
            self.targets[nth].left = Part {
                start: left.start.min(self.open[outside].start),
                end: left.end.max(self.open[self.open.len() - 1].end),
            };
        }
    }

    /// `depth` is that of the area before the statement.
    pub(super) fn enter(&mut self, pass: &Lowering<'_>, depth: u32, next: &Next<'_>)
        ensures {
            (length self.new.outside ≡ entered_by storage_scopes next.now + length self.old.outside)
            × (length self.new.targets
              ≡ entered_by target_scopes next.now + length self.old.targets)
        }
    {
        match next {
            Some((Scope::Storage { .. }, _)) => {
                self.outside.push(self.open.len());
                if let Some(part) = taken(pass, depth) {
                    self.open.push(part);
                }
            }
            Some((Scope::Block { .. } | Scope::Loop { .. }, _)) => self.targets.push(Target {
                outside: self.open.len(),
                left: NONE,
            }),
            _ => {}
        }
    }

    /// What has ended where the statement does.
    pub(super) fn leave(&mut self, scope: &Scope<'_>) -> Part
        requires {
            (storage_scopes scope.now ≤ length self.old.outside)
            × (target_scopes scope.now ≤ length self.old.targets)
        }
        ensures {
            (length self.old.outside ≡ storage_scopes scope.now + length self.new.outside)
            × (length self.old.targets ≡ target_scopes scope.now + length self.new.targets)
        }
    {
        match scope {
            Scope::Storage { .. } => {
                let outside = self.outside.pop().unwrap();
                if outside < self.open.len() {
                    self.open.pop().unwrap()
                } else {
                    NONE
                }
            }
            Scope::Block { .. } => self.targets.pop().unwrap().left,
            Scope::Loop { .. } => {
                self.targets.pop();
                NONE
            }
            _ => NONE,
        }
    }
}

/// What the innermost storage takes, if it is read and small.
fn taken(pass: &Lowering<'_>, depth: u32) -> Option<Part> {
    let &(pointer, _) = pass.owned.last()?;
    let end = pass.out.depth;
    let is_read = (pointer as usize) < pass.unread.len() && !storage::is_unread(pass, pointer);
    if is_read && !laid::is_rooted(pass, pointer) && depth < end && end - depth <= LARGEST {
        Some(Part { start: depth, end })
    } else {
        None
    }
}

/// Writes over the part, as far as it is free.
pub(super) fn forget(out: &mut Builder, part: Part)
    requires { IsSound out.old }
    ensures value { Forgets out.old out.new }
    ensures exists { Grows out.old out.new }
{
    let depth = out.depth;
    write_over(out, part);
    free_temporaries(out, depth);
}

fn write_over(out: &mut Builder, part: Part)
    requires { IsSound out.old }
    ensures value { Scribbles out.old out.new }
    ensures exists { Grows out.old out.new }
{
    if part.start < out.depth || part.end <= part.start {
        return;
    }
    pass_over(out, part.start);
    for _ in 0..(part.end - part.start).min(2 * LARGEST) / 8 {
        write_word(out);
    }
}

/// Takes the area up to `start`. A larger part is aligned to 16 bytes.
fn pass_over(out: &mut Builder, start: u32)
    requires { IsSound out.old }
    ensures value { Scribbles out.old out.new }
    ensures exists { Grows out.old out.new }
{
    for _ in 0..2 {
        if out.depth < start {
            let gap = if out.depth % 16 == 0 {
                start - out.depth
            } else {
                8
            };
            out.allocate(gap as u64);
        }
    }
}

fn write_word(out: &mut Builder)
    requires { IsSound out.old }
    ensures value { Scribbles out.old out.new }
    ensures exists { Grows out.old out.new }
{
    let room = out.allocate(8);
    let any = out.fresh(Class::Int);
    out.push(Inst::Havoc { dst: any });
    out.store(Width::W64, room, word(any));
}
