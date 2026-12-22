// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A packet of eight rays.

use lanes::{Flags, Floats, Indices, Vectors};

ghost { from Rattle.fast.specs.Refines use IsAimed, IsModest, IsNudged, IsUnitOf };
ghost { from Rattle.fast.specs.Refines use IsSighted, IsTurned };
ghost { from Rattle.fast.specs.Refines use far, started, triple };
ghost { from Rattle.fast.specs.Walks use IsSpread, stopped };
ghost { from Rattle.lanes.specs.Lanes use lt };
ghost { from std.Bool use not };

/// No two places in a scene are this far apart.
pub const FAR: f32 = 16.0;
const NUDGE: f32 = 2.0 * f32::EPSILON;
const LIMIT: f32 = -f32::EPSILON;

/// A ray meets `thing` at `t`. `t` is `FAR` if it meets nothing, and 0 in an idle lane.
/// `inverse` is 1 / `toward`.
#[derive(Clone, Copy)]
pub struct Rays {
    pub from: Vectors,
    pub toward: Vectors,
    pub inverse: Vectors,
    pub t: Floats,
    pub thing: Indices,
}

/// For a shadow, the spec takes any thing that a ray touches.
#[derive(Clone, Copy)]
pub enum Wanted {
    First,
    Any,
}

/// Which rays meet something before their ends, and when.
#[derive(Clone, Copy)]
pub struct Meeting {
    pub met: Flags,
    pub t: Floats,
}

#[derive(Clone, Copy)]
pub struct Landing {
    pub point: Vectors,
    pub normal: Vectors,
}

impl<level l> Rays
where
    l >= 1,
    logic l
{
    /// The spec lets us aim a little off, which we spend on never dividing by zero.
    #[inline(always)]
    pub fn aim(&mut self, v: Vectors)
        ensures { IsAimed v self.new × IsTurned self.old self.new }
        ensures sighted { IsSighted v self.new }
    {
        let toward = Rays::unit(Vectors {
            x: nonzero(v.x),
            y: nonzero(v.y),
            z: nonzero(v.z),
        });
        self.toward = toward;
        self.inverse = Vectors::all(1.0) / toward;
    }

    #[inline(always)]
    pub fn unit(v: Vectors) -> Vectors
        ensures { (i : ℕ) → IsModest (triple v i) → IsUnitOf (triple v i) (triple result i) }
    {
        v * (Floats::all(1.0) / v.dot(v).sqrt())
    }

    #[inline(always)]
    pub fn start(&mut self, from: Vectors, wanted: Flags)
        ensures { self.new ≡ started self.old from wanted }
    {
        self.from = from;
        self.t = Floats::all(FAR).only(wanted);
    }

    #[inline(always)]
    pub fn stop(&mut self, meeting: Meeting, thing: usize, wanted: Wanted)
        ensures { self.new ≡ stopped wanted self.old meeting thing }
    {
        match wanted {
            Wanted::First => {
                self.t = Floats::select(meeting.met, meeting.t, self.t);
                self.thing = Indices::select(meeting.met, Indices::all(thing), self.thing);
            }
            Wanted::Any => self.t = Floats::select(meeting.met, Floats::all(0.0), self.t),
        }
    }

    #[inline(always)]
    pub fn escaped(&self) -> Flags
        ensures { result ≡ λ i. not (lt (self.now.t i) far) }
    {
        !self.t.below(Floats::all(FAR))
    }

    #[inline(always)]
    pub fn spread(&self, lane: usize) -> Rays
        requires { lane < 8 }
        ensures { IsSpread self.now lane result }
    {
        let (from, toward) = (self.from.spread(lane), self.toward.spread(lane));
        Rays {
            from,
            toward,
            inverse: self.inverse.spread(lane),
            t: self.t.spread(lane),
            ..*self
        }
    }
}

/// Adds `NUDGE` to every number above `LIMIT`, so that no result is near zero.
#[inline(always)]
fn nonzero(x: Floats) -> Floats
    ensures { (i : ℕ) → IsNudged (x i) (result i) }
{
    x + Floats::all(NUDGE).only(Floats::all(LIMIT).below(x))
}
