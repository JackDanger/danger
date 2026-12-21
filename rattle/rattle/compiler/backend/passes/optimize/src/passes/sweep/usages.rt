// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Collects what the statements ask of each local's fate, and then decides the fates.

ghost {
  from Rattle.mir_optimizer.specs.Locals.Census use
    AreOrderly, AssignedAs, JoinBelow, Meets, as_list, assigned_again, fate_in, fate_of, is_needed,
    read_again
};
ghost { from Rattle.mir_optimizer.specs.Propagating.Facts use Every };
ghost { from Rattle.mir_optimizer.types use passes-sweep-usages-Assigned as Assigned };

use crate::table::Table;
use mir::Local;

#[derive(Clone, Copy)]
pub enum Fate {
    /// No statement that stays reads the local.
    Dead,
    Live,
    /// Its only use is to be copied to this local at once, which is assigned in its place.
    Joined(Local),
}

/// By the statements that are known to stay.
#[derive(Clone, Copy)]
pub enum Read {
    Never,
    /// Only by a copy, just after it is assigned.
    ByCopy,
    Otherwise,
}

#[derive(Clone, Copy)]
pub enum Assigned {
    Never,
    /// Once, and the next statement copies it to this local.
    ThenCopied(Local),
    Otherwise,
}

#[derive(Clone, Copy)]
pub struct Usage {
    read: Read,
    assigned: Assigned,
    /// The start of a list of what is read to assign it, until something reads it.
    sources: Option<u32>,
}

#[derive(Clone, Copy)]
pub struct Source {
    local: Local,
    is_copied: bool,
    rest: Option<u32>,
}

#[derive(Drop)]
pub struct Usages {
    locals: Table<Usage>,
    sources: Table<Source>,
    /// The lists of sources that have turned out to be read.
    waiting: Table<u32>,
    ghost orderly: { AreOrderly locals sources waiting },
}

impl Usages {
    ghost { from Rattle.mir_optimizer.specs.Locals.Sweeping use Narrows, Solves };

    pub fn new(count: u32) -> Self
        ensures { length result.locals ≡ count }
    {
        let unused = Usage {
            read: Read::Never,
            assigned: Assigned::Never,
            sources: None,
        };
        Usages {
            locals: Table::filled(count, unused),
            sources: Table::with_room(count),
            waiting: Table::with_room(16),
        }
    }

    /// A statement that stays reads the local.
    #[inline]
    pub fn need(&mut self, local: Local, is_copied: bool)
        requires { local < length self.old.locals }
        ensures narrows { Narrows self.old self.new λ fate. Meets fate local is_copied }
        ensures count { length self.new.locals ≡ length self.old.locals }
    {
        let usage = self.locals.item(local);
        wait_for(usage.sources, &mut self.waiting);
        let needed = Usage {
            read: read_again(usage.read, is_copied),
            assigned: usage.assigned,
            sources: None,
        };
        self.locals.put(local, needed);
    }

    /// The statement that reads the local stays if its target is read.
    #[inline]
    pub fn need_for(&mut self, target: Local, local: Local, is_copied: bool)
        requires target { target < length self.old.locals }
        requires local { local < length self.old.locals }
        ensures narrows {
            Narrows self.old self.new
              λ fate. is_needed (fate target) ≡ true → Meets fate local is_copied
        }
        ensures count { length self.new.locals ≡ length self.old.locals }
    {
        let usage = self.locals.item(target);
        let Read::Never = usage.read else {
            return self.need(local, is_copied);
        };
        let first = self.sources.push(Source {
            local,
            is_copied,
            rest: usage.sources,
        });
        let longer = Usage {
            read: Read::Never,
            assigned: usage.assigned,
            sources: Some(first),
        };
        self.locals.put(target, longer);
    }

    #[inline]
    pub fn assign(&mut self, local: Local, how: Assigned)
        requires local { local < length self.old.locals }
        requires copy {
            (copy : ℕ) → how ≡ Assigned.ThenCopied copy → copy < length self.old.locals
        }
        ensures narrows { Narrows self.old self.new λ fate. AssignedAs how (fate local) }
        ensures count { length self.new.locals ≡ length self.old.locals }
    {
        let usage = self.locals.item(local);
        let assigned = Usage {
            read: usage.read,
            assigned: assigned_again(usage.assigned, how),
            sources: usage.sources,
        };
        self.locals.put(local, assigned);
    }

    /// The fewest locals live that the statements allow.
    pub fn fates(mut self) -> Table<Fate>
        ensures solves { Solves (fate_in result) self }
        ensures count { length result ≡ length self.locals }
        ensures below { Every (JoinBelow (length result)) result }
    {
        self.settle();
        let mut fates = Table::with_room(self.locals.len());
        for local in 0..self.locals.len() {
            fates.push(decide(self.locals.item(local)));
        }
        fates
    }

    fn settle(&mut self)
        ensures narrows { Narrows self.old self.new λ _. ⊤ }
        ensures count { length self.new.locals ≡ length self.old.locals }
        ensures done { self.new.waiting ≡ [] }
    {
        while let Some(first) = self.waiting.pop() {
            let source = self.sources.item(first);
            wait_for(source.rest, &mut self.waiting);
            self.need(source.local, source.is_copied);
        }
    }
}

#[inline]
fn wait_for(list: Option<u32>, waiting: &mut Table<u32>)
    ensures { waiting.new ≡ waiting.old ++ as_list list }
{
    if let Some(first) = list {
        waiting.push(first);
    }
}

#[inline]
fn read_again(before: Read, is_copied: bool) -> Read
    ensures { result ≡ read_again before is_copied }
{
    match before {
        Read::Otherwise => Read::Otherwise,
        _ if is_copied => Read::ByCopy,
        _ => Read::Otherwise,
    }
}

#[inline]
fn assigned_again(before: Assigned, how: Assigned) -> Assigned
    ensures { result ≡ assigned_again before how }
{
    match before {
        Assigned::Never => how,
        _ => Assigned::Otherwise,
    }
}

#[inline]
fn decide(usage: Usage) -> Fate
    ensures { result ≡ fate_of usage.read usage.assigned }
{
    match (usage.read, usage.assigned) {
        (Read::Never, _) => Fate::Dead,
        (Read::ByCopy, Assigned::ThenCopied(copy)) => Fate::Joined(copy),
        _ => Fate::Live,
    }
}
