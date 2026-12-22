// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An associated type outlives the meet of its trait's arguments' lifetimes.
//!
//! The checker knows only pairs, so it gets one for each lifetime that ends with all of those.

use super::Part;
use crate::Unsupported;
use crate::builder::Builder;
use crate::certificate::bounds::has_bound;
use crate::certificate::entry::Bound;
use crate::terms::expr::{Expr, count};
use statements::{Constraint, Region, constraints_of};

/// One of the function's own constraints, that a lifetime outlives the meet of several.
#[derive(Drop)]
pub(crate) struct Joint<'a> {
    shorter: Vec<Part<'a>>,
    longer: Part<'a>,
    proof: Expr<'a>,
}

/// A lifetime that outlives some meet, with a proof unless it is that meet.
pub(super) type Above<'a> = (Expr<'a>, Option<Expr<'a>>);

impl<'a> Builder<'a> {
    /// Each comes after those that give a part of its meet.
    pub(crate) fn own_joints(&self) -> Result<Vec<Joint<'a>>, Unsupported> {
        let (x, mut joints) = (self.exprs, Vec::new());
        if self.own_scope.scope.joint_lives().is_empty() {
            return Ok(joints);
        }

        let constraints = self.stated(constraints_of(&mut self.own_scope.clone()))?;
        for (position, constraint) in constraints.iter().enumerate() {
            if let Constraint::MeetOutlivedBy(shorter, longer) = constraint
                && !self.ignores_any(shorter)
            {
                joints.push(Joint {
                    shorter: self.parts_of_joint(shorter),
                    longer: self.part_of_joint(*longer, 0),
                    proof: x.call(
                        "outlives_by",
                        &[x.the("entry"), x.number(count(position)), x.refl()],
                    ),
                });
            }
        }
        Ok(joints)
    }

    /// Adds what follows from the bounds so far, for the lifetime with this key.
    pub(crate) fn add_joint_bounds(
        &self,
        joints: &[Joint<'a>],
        key: u32,
        bounds: &mut Vec<Bound<'a>>,
    ) {
        for joint in joints {
            if let Some(it) = self.bound_by_joint(joint, key, bounds)
                && !has_bound(bounds, it.keys.0, it.keys.1)
            {
                bounds.push(it);
            }
        }
    }

    fn bound_by_joint(
        &self,
        joint: &Joint<'a>,
        key: u32,
        bounds: &[Bound<'a>],
    ) -> Option<Bound<'a>> {
        let mut proofs = Vec::new();
        for part in &joint.shorter {
            let longer = self.key_of(&self.own_scope, part.region);
            proofs.push(if longer == key {
                self.exprs.call("within_itself", &[part.term])
            } else {
                bounds.iter().find(|it| it.keys == (key, longer))?.proof
            });
        }
        Some(Bound {
            keys: (key, self.key_of(&self.own_scope, joint.longer.region)),
            proof: self.through_joint(joint, proofs),
        })
    }

    /// Adds each lifetime that outlives the same meet by a joint.
    pub(super) fn add_by_joints(&mut self, above: &mut Vec<Above<'a>>) -> Result<(), Unsupported> {
        for joint in &self.own_joints()? {
            let mut proofs = Vec::new();
            for part in &joint.shorter {
                if let Some(proof) = self.bound_from(above, part.term)? {
                    proofs.push(proof);
                }
            }
            if proofs.len() == joint.shorter.len() {
                above.push((joint.longer.term, Some(self.through_joint(joint, proofs))));
            }
        }
        Ok(())
    }

    /// From proofs that some lifetime ends with each part of the joint's meet.
    fn through_joint(&self, joint: &Joint<'a>, proofs: Vec<Expr<'a>>) -> Expr<'a> {
        let within = self.by_parts(&joint.shorter, proofs, "within_both", &[]).1;
        self.exprs.call("within_in_turn", &[within, joint.proof])
    }

    fn parts_of_joint(&self, meet: &[Region]) -> Vec<Part<'a>> {
        let mut parts = Vec::new();
        if let [earlier @ .., last] = meet {
            for region in earlier {
                parts.push(self.part_of_joint(*region, 1));
            }
            parts.push(self.part_of_joint(*last, 0));
        }
        parts
    }

    fn part_of_joint(&self, region: Region, opens: usize) -> Part<'a> {
        let term = self.own_region(&self.terms(), region, &self.first_variables());
        Part {
            term,
            region,
            opens,
        }
    }
}
