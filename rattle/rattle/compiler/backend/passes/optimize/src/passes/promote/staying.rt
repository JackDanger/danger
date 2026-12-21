// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Chooses the arrays that stay in their storage, since a variable indexes them.

ghost { from Rattle.mir_optimizer.specs.Promote.Growing use Narrows, StaysRight };
ghost {
  from Rattle.mir_optimizer.specs.Promote.Plans use
    ArePartsIn, Below, Has, IfPartsIn, IsRight, plan_of
};
ghost { from Rattle.mir_optimizer.specs.Promote.Proposing use StartsBelow };
ghost { from Rattle.mir_optimizer.specs.Terms use KeepsItems, count_of };
ghost { from RattleDenotation.Context use Context };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattlePlans.Plan use IsOrderly };
ghost { from native.List use length };
ghost { from std.Path use ◌≡◌ };

use super::plan::{PartId, Plan};
use super::propose::{Step, follow, is_in_enum, refuse, split};
use crate::table::Table;
use crate::terms::{Terms, array_length};
use mir::Projection;

/// An array of up to this many elements is left for `pick`, which needs no store.
const SHORT: u32 = 4;

const SMALL: u64 = 8;

/// It splits only the structs on the way.
pub fn find(plan: &mut Plan, steps: &Table<Step>, terms: &mut Terms<'_>, may_pick: bool)
    requires steps { All (StartsBelow (length plan.old.roots)) steps.now }
    requires typed { ArePartsIn (count_of terms.old) plan.old }
    ensures right { StaysRight terms.old terms.new plan.old plan.new }
    ensures roots { length plan.new.roots ≡ length plan.old.roots }
    ensures items { KeepsItems terms.old terms.new }
    ensures typed { ArePartsIn (count_of terms.new) plan.new }
{
    let fewest = if may_pick { SHORT + 1 } else { 2 };
    let mut reached = None;
    for index in 0..steps.len() {
        reached = advance(plan, reached, steps.item(index), terms, fewest);
    }
}

fn advance(
    plan: &mut Plan,
    reached: Option<PartId>,
    step: Step,
    terms: &mut Terms<'_>,
    fewest: u32,
) -> Option<PartId>
    requires reached { IfSome reached (Has plan.old) }
    requires step { StartsBelow (length plan.old.roots) step }
    requires typed { ArePartsIn (count_of terms.old) plan.old }
    ensures right { StaysRight terms.old terms.new plan.old plan.new }
    ensures roots { length plan.new.roots ≡ length plan.old.roots }
    ensures items { KeepsItems terms.old terms.new }
    ensures inside { IfSome result (Has plan.new) }
    ensures typed { ArePartsIn (count_of terms.new) plan.new }
{
    match step {
        Step::From(pointer) => uncovered(plan, plan.root(pointer)),
        Step::Into(Projection::Element(_)) => {
            let id = reached?;
            if !pays(plan, id, terms, fewest) {
                return None;
            }
            keep(plan, id);
            None
        }
        Step::Into(projection) => {
            let id = reached?;
            if plan.part(id).is_array {
                return None;
            }
            split(plan, id, terms);
            plan.step(id, projection)
        }
        _ => None,
    }
}

/// An array of fewer elements pays for the store that stays only if that is one word.
fn pays(plan: &Plan, id: PartId, terms: &mut Terms<'_>, fewest: u32) -> bool
    requires part { Has plan.now id }
    requires typed { ArePartsIn (count_of terms.old) plan.now }
    ensures right { StaysRight terms.old terms.new plan.now plan.now }
    ensures items { KeepsItems terms.old terms.new }
    ensures typed { ArePartsIn (count_of terms.new) plan.now }
{
    let ty = plan.part(id).ty;
    let Some(count) = array_length(terms, ty) else {
        return false;
    };
    let Some(size) = terms.size(ty) else {
        return count >= fewest;
    };
    (count >= fewest) | (size.bytes <= SMALL)
}

/// Clearing would have to reach what stays.
fn uncovered(plan: &Plan, root: Option<PartId>) -> Option<PartId>
    requires { IfSome root (Has plan.now) }
    ensures { IfSome result (Has plan.now) }
{
    let id = root?;
    let None = plan.part(id).cover else {
        return None;
    };
    Some(id)
}

fn keep(plan: &mut Plan, mut id: PartId)
    requires { Has plan.old id }
    ensures roots { plan.new.roots ≡ plan.old.roots }
    ensures right { (c : Context) → IsRight plan.old c → IsRight plan.new c }
    ensures typed { IfPartsIn plan.old λ count. ArePartsIn count plan.new }
{
    let part = plan.part(id);
    if !part.is_array || part.stays || part.parent >= id || is_in_enum(plan, id) {
        return;
    }
    plan.set_holds(id, true);
    'parents: loop {
        let parent = plan.part(id).parent;
        if parent >= id {
            return;
        }
        plan.set_holds(parent, false);
        id = parent;
    }
}

/// Storage with a part that stays gains only if the body names another. What holds such a part has
/// no value in locals to load.
pub fn refuse_idle(plan: &mut Plan, steps: &Table<Step>)
    requires { All (StartsBelow (length plan.old.roots)) steps.now }
    ensures { Narrows plan.old plan.new }
{
    let gains = gains(plan, steps);
    for id in 0..plan.parts.len() {
        let part = plan.part(id);
        if part.holds & (part.parent >= id) & !gains.item(id).is_worth() {
            refuse(plan, id);
        }
    }
}

#[derive(Clone, Copy)]
struct Gain {
    names_another: bool,
    loads_holder: bool,
}

impl Gain {
    fn is_worth(self) -> bool {
        self.names_another & !self.loads_holder
    }
}

/// By the root.
fn gains(plan: &Plan, steps: &Table<Step>) -> Table<Gain>
    requires { All (StartsBelow (length plan.now.roots)) steps.now }
    ensures { length result ≡ length plan.now.parts }
{
    let none = Gain {
        names_another: false,
        loads_holder: false,
    };
    let mut gains = Table::filled(plan.parts.len(), none);
    let (mut root, mut reached) = (None, None);
    for index in 0..steps.len() {
        let step = steps.item(index);
        reached = follow(plan, reached, step);
        if let Step::From(_) = step {
            root = reached;
        }
        note(plan, &mut gains, root, reached, step);
    }
    gains
}

fn note(
    plan: &Plan,
    gains: &mut Table<Gain>,
    root: Option<PartId>,
    reached: Option<PartId>,
    step: Step,
)
    requires parts { IfSome root (Has plan.now) × IfSome reached (Has plan.now) }
    requires count { length gains.old ≡ length plan.now.parts }
    ensures { length gains.new ≡ length gains.old }
{
    let Some(whole) = root else {
        return;
    };
    let Some(id) = reached else {
        return;
    };
    let (old, part) = (gains.item(whole), plan.part(id));
    let is_other = (plan.variant_count(id) == 0) & !part.stays;
    let is_holder = part.holds & !part.stays;
    let gain = Gain {
        names_another: old.names_another | is_other,
        loads_holder: old.loads_holder | (is_holder & matches!(step, Step::Loaded)),
    };
    gains.put(whole, gain);
}

pub fn are_orderly(plan: &Plan) -> bool
    ensures { IsTrue result → Below (length plan.now.parts) (IsOrderly (plan_of plan.now)) }
{
    for id in 0..plan.parts.len() {
        if !is_orderly(plan, id) {
            return false;
        }
    }
    true
}

fn is_orderly(plan: &Plan, id: PartId) -> bool
    requires { Has plan.now id }
    ensures { IsTrue result → IsOrderly (plan_of plan.now) id }
{
    let (part, count) = (plan.part(id), plan.variant_count(id));
    let is_plain = part.is_array & (count == 0) & !part.view.is_viewed & part.holds;
    if (part.stays & !is_plain) | (part.holds & (count > 1)) {
        return false;
    }
    if part.parent >= id {
        return true;
    }
    !part.holds | plan.part(part.parent).holds
}
