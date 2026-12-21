// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Numbers that all the ends of a turn agree on, such as a counter that steps before a `continue`.

ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Propagating use FactsIn, IfFactsIn };
ghost { from Rattle.mir_optimizer.specs.Propagating.Facts use facts_of };
ghost { from Rattle.mir_optimizer.specs.Propagating.Knowledge use IsSized, room };
ghost {
  from Rattle.mir_optimizer.specs.Propagating.Propagation use
    AreCounters, HoldsOwn, KeepsOwn, Regains, held_by, kept_at, with_number
};
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleMirOptimizer.Propagate use Implies };

use super::facts::{Fact, Facts};
use super::rvalues::Knowledge;
use mir::{Local, Operand, Ty};

/// A local, and the `usize` that it holds.
type Held = (Local, Option<u64>);

const NOTHING: Held = (0, None);

/// What each exit so far to the block at this level has known.
#[derive(Clone, Copy)]
pub struct Kept {
    level: u32,
    first: Held,
    second: Held,
}

impl Kept {
    pub fn nothing(level: u32) -> Self
        ensures empty { (held_by result ≡ []) × (result.level ≡ level) }
        ensures names { (count : ℕ) → KeepsOwn count result }
    {
        Kept {
            level,
            first: NOTHING,
            second: NOTHING,
        }
    }

    /// After an exit to that level. The first one looks at the locals that are asked for.
    pub fn after_exit(
        self,
        knowledge: &Knowledge,
        level: u32,
        was_exited: bool,
        asked: Option<(Local, Local)>,
    ) -> Self
        requires sized { IsSized knowledge.now }
        requires names { KeepsOwn (room knowledge.now) self }
        requires asked { AreCounters (room knowledge.now) asked }
        ensures names { KeepsOwn (room knowledge.now) result }
        ensures holds { Implies (facts_of knowledge.now.facts.events) (kept_at result level) }
        ensures less {
            (other : ℕ)
            → (other ≡ level → IsTrue was_exited)
            → Implies (kept_at self other) (kept_at result other)
        }
    {
        if was_exited {
            return if self.level == level {
                self.still(knowledge)
            } else {
                self
            };
        }
        match asked {
            Some((first, second)) => Kept {
                level,
                first: held(knowledge, first),
                second: held(knowledge, second),
            },
            None if self.level == level => Kept::nothing(level),
            None => self,
        }
    }

    /// What holds after the block at that level, which has an exit.
    pub fn at_end(self, knowledge: &Knowledge, level: u32, goes_on: bool) -> Self
        requires sized { IsSized knowledge.now }
        requires names { KeepsOwn (room knowledge.now) self }
        ensures names { KeepsOwn (room knowledge.now) result }
        ensures less { Implies (kept_at self level) (held_by result) }
        ensures holds {
            IsTrue goes_on → Implies (facts_of knowledge.now.facts.events) (held_by result)
        }
    {
        if self.level != level {
            Kept::nothing(level)
        } else if goes_on {
            self.still(knowledge)
        } else {
            self
        }
    }

    pub fn regain(self, facts: &mut Facts)
        requires { KeepsOwn facts.old.count self }
        ensures learns { Regains facts.old.events facts.new.events (held_by self) }
        ensures count { facts.new.count ≡ facts.old.count }
        ensures typed { IfFactsIn facts.old λ terms. FactsIn terms facts.new }
    {
        regain(facts, self.second);
        regain(facts, self.first);
    }

    fn still(self, knowledge: &Knowledge) -> Self
        requires sized { IsSized knowledge.now }
        requires names { KeepsOwn (room knowledge.now) self }
        ensures names { KeepsOwn (room knowledge.now) result }
        ensures level { result.level ≡ self.level }
        ensures less { Implies (held_by self) (held_by result) }
        ensures holds { Implies (facts_of knowledge.now.facts.events) (held_by result) }
    {
        Kept {
            level: self.level,
            first: still(knowledge, self.first),
            second: still(knowledge, self.second),
        }
    }
}

fn held(knowledge: &Knowledge, local: Local) -> Held
    requires sized { IsSized knowledge.now }
    requires names { local < room knowledge.now }
    ensures names { HoldsOwn (room knowledge.now) result }
    ensures local { result.0 ≡ local }
    ensures holds { Implies (facts_of knowledge.now.facts.events) (with_number result []) }
{
    match knowledge.facts.equal(Operand::Copy(local)) {
        Some(Operand::Constant(Ty::Usize, bits)) => (local, Some(bits)),
        _ => (local, None),
    }
}

fn still(knowledge: &Knowledge, earlier: Held) -> Held
    requires sized { IsSized knowledge.now }
    requires names { HoldsOwn (room knowledge.now) earlier }
    ensures names { HoldsOwn (room knowledge.now) result }
    ensures less { Implies (with_number earlier []) (with_number result []) }
    ensures holds { Implies (facts_of knowledge.now.facts.events) (with_number result []) }
{
    let (local, Some(old)) = earlier else {
        return NOTHING;
    };
    let now = held(knowledge, local);
    match now.1 {
        Some(new) if old == new => now,
        _ => NOTHING,
    }
}

fn regain(facts: &mut Facts, held: Held)
    requires { HoldsOwn facts.old.count held }
    ensures learns { Regains facts.old.events facts.new.events (with_number held []) }
    ensures count { facts.new.count ≡ facts.old.count }
    ensures typed { IfFactsIn facts.old λ terms. FactsIn terms facts.new }
{
    if let (local, Some(bits)) = held {
        let value = Operand::Constant(Ty::Usize, bits);
        facts.push(local, false, Fact::Value(value));
    }
}
