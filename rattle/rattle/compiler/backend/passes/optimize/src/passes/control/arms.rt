// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The arms of a branch in the output.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Bodies use body_of };
ghost {
  from Rattle.mir_optimizer.specs.Control.Arms use
    ClosesArm, IsAlsoOpen, IsWithin, has_open, written_branch
};
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Writing use
    IsWhole, Writes, arm_bodies, text as text_, texts
};
ghost { from RattleLanguage.Syntax use skip };
ghost { from native.List use get_or, set };

use crate::walk::Branch;
use crate::writer::Writer;
use base::checked;
use mir::BodyBuf;

/// Which arms can run off their ends.
#[derive(Clone, Copy)]
enum Open {
    Never,
    Only(usize),
    Several,
}

#[derive(Drop)]
pub struct Arms {
    bodies: Vec<BodyBuf>,
    open_arms: Open,
}

impl Arms {
    pub fn new(out: &mut Writer) -> Self
        ensures empty { length result.bodies ≡ 0 }
        ensures within { IsWithin result.open_arms 0 }
        ensures same { out.new.body ≡ out.old.body }
    {
        Arms {
            bodies: out.no_arms(),
            open_arms: Open::Never,
        }
    }

    pub fn take(&mut self) -> Self
        ensures { result ≡ self.old }
    {
        Arms {
            bodies: std::mem::take(&mut self.bodies),
            open_arms: self.open_arms,
        }
    }

    pub fn len(&self) -> u32
        ensures { result ≡ length self.now.bodies }
    {
        checked::to_u32(self.bodies.len())
    }

    /// Makes the open body the next arm.
    pub fn close(&mut self, goes_on: bool, outer: BodyBuf, out: &mut Writer)
        ensures arm { ClosesArm self.old self.new goes_on (text_ out.old) }
        ensures outer { out.new.body ≡ outer }
    {
        self.open_arms = also_open(self.open_arms, self.bodies.len(), goes_on);
        out.close_arm(outer, &mut self.bodies);
    }

    /// Writes the branch, and says whether it can run off its end. If only one arm can, its statements
    /// go after the branch, where their facts last.
    pub fn write(self, original: &Branch<'_>, out: &mut Writer) -> bool
        requires whole { IsWhole original.now }
        requires count { length self.bodies ≡ length (arm_bodies original.now) }
        requires within { IsWithin self.open_arms (length self.bodies) }
        ensures goes_on { result ≡ has_open self.open_arms }
        ensures writes {
            Writes out.old out.new
              (written_branch original.now (texts self.bodies) self.open_arms)
        }
    {
        let Arms {
            bodies: mut arms,
            open_arms,
        } = self;
        match open_arms {
            Open::Only(index) => {
                let hoisted = take(&mut arms, index, out);
                out.write_branch(original.test(), original, arms);
                out.append(hoisted);
                true
            }
            Open::Several => {
                out.write_branch(original.test(), original, arms);
                true
            }
            Open::Never => {
                out.write_branch(original.test(), original, arms);
                false
            }
        }
    }
}

fn also_open(before: Open, index: usize, goes_on: bool) -> Open
    ensures also { IsAlsoOpen before index goes_on result }
    ensures within { IsWithin before index → IsWithin result (suc index) }
{
    if !goes_on {
        return before;
    }
    match before {
        Open::Never => Open::Only(index),
        _ => Open::Several,
    }
}

/// Leaves one of the writer's spare buffers in its place.
fn take(arms: &mut Vec<BodyBuf>, index: usize, out: &mut Writer) -> BodyBuf
    requires { index < length arms.old }
    ensures taken { body_of result ≡ get_or (texts arms.old) index skip }
    ensures left { texts arms.new ≡ set (texts arms.old) index skip }
    ensures out { out.new.body ≡ out.old.body }
{
    let outer = out.open();
    let empty = out.close(outer);
    std::mem::replace(&mut arms[index], empty)
}
