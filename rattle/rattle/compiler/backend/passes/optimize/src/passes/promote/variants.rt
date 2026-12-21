// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small sets of variants.

ghost { from Rattle.mir.specs.Bodies use arms_with, body_of };
ghost {
  from Rattle.mir_optimizer.specs.Promote.Checking use
    Filters, IsSole, IsVariant, has, is_key, tests_of
};
ghost { from Rattle.mir_optimizer.specs.Promote.Plans use Has, plan_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { use RattleMirOptimizer.Promote.Parts };

use super::plan::{PartId, Plan};
use super::tested::{Test, has_test, push_if};
use crate::passes::propagate::has_key;
use crate::table::Table;
use mir::{Arm, Body, List};

pub fn all_variants(plan: &Plan, tested: Option<PartId>) -> Table<u32>
    requires { IfSome tested (Has plan.now) }
    ensures { (bits : ℕ) → IsVariant (plan_of plan.now) tested bits → has bits result ≡ true }
{
    let mut all = Table::new();
    let Some(id) = tested else {
        return all;
    };
    let count = plan.variant_count(id);
    for variant in 0..count {
        all.push(variant);
    }
    all
}

/// Those that are among the keys, or those that aren't.
pub fn filter(variants: &Table<u32>, keys: &List<'_, u128>, wanted: bool) -> Table<u32>
    ensures { Filters variants.now keys.now wanted result }
{
    let mut kept = Table::new();
    let count = variants.len();
    for index in 0..count {
        let variant = variants.item(index);
        push_if(is_listed(variant, keys.clone(), wanted), variant, &mut kept);
    }
    kept
}

fn is_listed(variant: u32, mut keys: List<'_, u128>, wanted: bool) -> bool
    ensures { is_key variant keys ≡ wanted → result ≡ true }
{
    while let Some(key) = keys.next() {
        if variant as u128 == key {
            return wanted;
        }
    }
    !wanted
}

pub fn sole_test(tested: Option<PartId>, variants: &Table<u32>) -> Option<Test>
    ensures { IsSole tested variants.now result }
{
    let part = tested?;
    if variants.len() != 1 {
        return None;
    }
    Some(Test {
        part,
        variant: variants.item(0),
    })
}

/// The variant that an earlier test has found.
pub fn found_before(plan: &Plan, tested: Option<PartId>, tests: &Table<Test>) -> Option<u32>
    requires { IfSome tested (Has plan.now) }
    ensures {
        IfSome result λ found.
          (id : ℕ) × (tested ≡ Some id)
          × (1 < (plan_of plan.now).variants id)
          × (tests_of tests.now id found ≡ true)
    }
{
    let part = tested?;
    let count = plan.variant_count(part);
    if count <= 1 {
        return None;
    }
    for variant in 0..count {
        if has_test(tests, part, variant) {
            return Some(variant);
        }
    }
    None
}

pub fn arm_for<'b>(mut arms: List<'b, Arm<'b>>, last: Body<'b>, variant: u32) -> Body<'b>
    ensures { body_of result ≡ Parts.arm_for (arms_with body_of arms last) variant }
{
    'arms: while let Some(arm) = arms.next() {
        if has_key(arm.keys, variant as u128) {
            return arm.body;
        }
    }
    last
}
