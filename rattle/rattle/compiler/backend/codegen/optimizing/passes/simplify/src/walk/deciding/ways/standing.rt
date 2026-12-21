// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What holds by how two floats compare. A NaN leaves them unordered, so an order has no opposite
//! among the conditions, and the outcomes are kept as a set.

ghost { from Rattle.mid.types use Test-Type as Test };
ghost { from Rattle.simplify.specs.Rules.Ways use Aligned, Met, Same as Same_, Turned };
ghost { from Rattle.simplify.types use walk-deciding-ways-Way as Way };

use crate::walk::deciding::ways::Way;
use machine::Float;
use mid::{FloatCond, Reg, Test};

/// It holds where `lhs` and `rhs` compare in one of the ways that are set.
#[derive(Clone, Copy)]
pub struct Standing {
    pub f: Float,
    pub lhs: Reg,
    pub rhs: Reg,
    pub less: bool,
    pub equal: bool,
    pub greater: bool,
    pub unordered: bool,
}

fn when(cond: FloatCond, f: Float, lhs: Reg, rhs: Reg) -> Way
    ensures { result ≡ Way.When (Test.Float cond f lhs rhs) }
{
    Way::When {
        test: Test::Float { cond, f, lhs, rhs },
    }
}

impl Standing {
    fn new(cond: FloatCond, f: Float, lhs: Reg, rhs: Reg) -> Standing
        ensures { Same_ (Way.When (Test.Float cond f lhs rhs)) (Way.Floats result) }
    {
        let (less, equal, other) = match cond {
            FloatCond::Eq => (false, true, false),
            FloatCond::Ne => (true, false, true),
            FloatCond::Lt => (true, false, false),
            FloatCond::Le => (true, true, false),
        };
        Standing {
            f,
            lhs,
            rhs,
            less,
            equal,
            greater: other,
            unordered: other,
        }
    }

    /// The way, by one test where there is one.
    fn named(self) -> Way
        ensures { Same_ (Way.Floats self) result }
    {
        let Standing { f, lhs, rhs, .. } = self;
        match (self.less, self.equal, self.greater, self.unordered) {
            (false, false, false, false) => Way::Never,
            (true, true, true, true) => Way::Always,
            (false, true, false, false) => when(FloatCond::Eq, f, lhs, rhs),
            (true, false, true, true) => when(FloatCond::Ne, f, lhs, rhs),
            (true, false, false, false) => when(FloatCond::Lt, f, lhs, rhs),
            (true, true, false, false) => when(FloatCond::Le, f, lhs, rhs),
            (false, false, true, false) => when(FloatCond::Lt, f, rhs, lhs),
            (false, true, true, false) => when(FloatCond::Le, f, rhs, lhs),
            _ => Way::Floats { at: self },
        }
    }

    fn not(self) -> Way
        ensures { Turned (Way.Floats self) result }
    {
        let rest = Standing {
            less: !self.less,
            equal: !self.equal,
            greater: !self.greater,
            unordered: !self.unordered,
            ..self
        };
        rest.named()
    }

    /// The same, said of the operands in the order of `like`'s.
    fn aligned(self, like: Standing) -> Option<Standing>
        ensures { Aligned self like result }
    {
        if self.f != like.f {
            None
        } else if self.lhs.id == like.lhs.id && self.rhs.id == like.rhs.id {
            Some(self)
        } else if self.lhs.id == like.rhs.id && self.rhs.id == like.lhs.id {
            Some(Standing {
                lhs: self.rhs,
                rhs: self.lhs,
                less: self.greater,
                greater: self.less,
                ..self
            })
        } else {
            None
        }
    }

    fn and(self, other: Standing) -> Way
        ensures { Met (Way.Floats self) (Way.Floats other) result }
    {
        let Some(too) = other.aligned(self) else {
            return Way::Unknown;
        };
        let both = Standing {
            less: self.less & too.less,
            equal: self.equal & too.equal,
            greater: self.greater & too.greater,
            unordered: self.unordered & too.unordered,
            ..self
        };
        both.named()
    }
}

/// The way as a set, if it is of floats.
fn as_set(way: Way) -> Way
    ensures { Same_ way result }
{
    match way {
        Way::When {
            test: Test::Float { cond, f, lhs, rhs },
        } => Way::Floats {
            at: Standing::new(cond, f, lhs, rhs),
        },
        _ => way,
    }
}

pub fn is_of_floats(way: Way) -> bool {
    match as_set(way) {
        Way::Floats { .. } => true,
        _ => false,
    }
}

pub fn not(way: Way) -> Way
    ensures { Turned way result }
{
    match as_set(way) {
        Way::Floats { at } => at.not(),
        _ => Way::Unknown,
    }
}

pub fn both(a: Way, b: Way) -> Way
    ensures { Met a b result }
{
    match (as_set(a), as_set(b)) {
        (Way::Floats { at }, Way::Floats { at: other }) => at.and(other),
        _ => Way::Unknown,
    }
}
