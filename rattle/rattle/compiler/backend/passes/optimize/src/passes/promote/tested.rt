// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The variants that parts are known to have, and the stores that put an end to that.

ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost {
  from Rattle.mir_optimizer.specs.Promote.Checking use
    AreLasting, AreOfParts, IsClearOf, SparesAll, and_test, pushed_if, tests_of, written_by
};
ghost { from Rattle.mir_optimizer.specs.Promote.Plans use Has, HasLocal, IsOutside, plan_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use NamesOnly, WholeNames };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattlePlans.Checks use Spares };

use super::plan::{Access, PartId, Plan};
use crate::table::Table;
use limits::MAX_KNOWN_VARIANTS;
use mir::{Body, Local, Preorder, Statement};

#[derive(Clone, Copy)]
pub struct Test {
    pub part: PartId,
    pub variant: u32,
}

#[inline]
pub fn with_test(tests: &Table<Test>, passed: Option<Test>) -> Table<Test>
    ensures { result ≡ and_test tests.now passed }
{
    let mut more = Table::new();
    extend(&mut more, tests);
    if let Some(test) = passed {
        more.push(test);
    }
    more
}

pub fn has_test(tests: &Table<Test>, part: PartId, variant: u32) -> bool
    ensures { IsTrue result → tests_of tests.now part variant ≡ true }
{
    for index in 0..tests.len() {
        let test = tests.item(index);
        if (test.part == part) & (test.variant == variant) {
            return true;
        }
    }
    false
}

/// The latest tests that nothing in the statement overwrites.
pub fn lasting(
    plan: &Plan,
    tests: &Table<Test>,
    passed: Option<Test>,
    statement: &Statement<'_>,
) -> Table<Test>
    requires tests { AreOfParts plan.now (and_test tests.now passed) }
    requires names { WholeNames (HasLocal plan.now) (statement_of statement.now) }
    ensures { AreLasting plan.now (and_test tests.now passed) (statement_of statement.now) result }
{
    let all = with_test(tests, passed);
    let mut kept = Table::new();
    let count = all.len();
    if count == 0 {
        return kept;
    }
    let written = written_in(plan, statement);
    for index in count.saturating_sub(MAX_KNOWN_VARIANTS)..count {
        let test = all.item(index);
        push_if(is_spared(plan, test.part, &written), test, &mut kept);
    }
    kept
}

/// The tests that aren't of this pointer's storage.
pub fn after_begin(plan: &Plan, pointer: Local, tests: &Table<Test>) -> Table<Test>
    requires tests { AreOfParts plan.now tests.now }
    requires names { HasLocal plan.now pointer }
    ensures {
        (ty : Syntax.Ty)
        → AreLasting plan.now tests.now (Syntax.with_storage pointer ty Syntax.skip) result
    }
{
    let root = plan.root(pointer);
    let mut kept = Table::new();
    for index in 0..tests.len() {
        let test = tests.item(index);
        push_if(is_outside(plan, test.part, root), test, &mut kept);
    }
    kept
}

#[inline]
pub fn push_if<T: Copy>(wanted: bool, item: T, table: &mut Table<T>)
    ensures { table.new ≡ pushed_if wanted item table.old }
{
    if wanted {
        table.push(item);
    }
}

#[inline]
pub fn extend<T: Copy>(table: &mut Table<T>, more: &Table<T>)
    ensures { table.new ≡ table.old ++ more.now }
{
    let count = more.len();
    for index in 0..count {
        table.push(more.item(index));
    }
}

fn is_outside(plan: &Plan, tested: PartId, written: Option<PartId>) -> bool
    requires { Has plan.now tested }
    ensures { IsTrue result → IfSome written λ id. IsOutside plan.now id tested }
{
    match written {
        Some(id) => !plan.is_under(tested, id),
        None => true,
    }
}

#[inline]
fn written_part(access: Option<Access>) -> Option<PartId>
    ensures { result ≡ written_by access }
{
    match access? {
        Access::Store(id, _) => Some(id),
        Access::Clear(id) => Some(id),
        Access::Begin(id) => Some(id),
        _ => None,
    }
}

/// The parts that the statement and those inside it write.
fn written_in(plan: &Plan, statement: &Statement<'_>) -> Table<PartId>
    requires { WholeNames (HasLocal plan.now) (statement_of statement.now) }
    ensures {
        (id : ℕ) → IsClearOf plan.now result id → SparesAll plan.now id (statement_of statement.now)
    }
{
    let mut written = Table::new();
    note_write(plan, statement, &mut written);
    let mut inside = Preorder::new(Body::empty(), ());
    inside.enter(statement, ());
    while let Some(inner) = &inside.next_untagged() {
        note_write(plan, inner, &mut written);
        inside.enter(inner, ());
    }
    written
}

/// Looks only at the statement itself, and not at those inside it.
fn note_write(plan: &Plan, statement: &Statement<'_>, written: &mut Table<PartId>)
    requires { NamesOnly (HasLocal plan.now) (statement_of statement.now) }
    ensures {
        (id : ℕ)
        → IsClearOf plan.now written.new id
        → IsClearOf plan.now written.old id
          × Spares (plan_of plan.now) id (statement_of statement.now)
    }
{
    let Some(id) = written_part(plan.access(statement)) else {
        return;
    };
    written.push(id);
}

fn is_spared(plan: &Plan, tested: PartId, written: &Table<PartId>) -> bool
    requires { Has plan.now tested }
    ensures { IsTrue result → IsClearOf plan.now written.now tested }
{
    let count = written.len();
    for index in 0..count {
        if plan.is_under(tested, written.item(index)) {
            return false;
        }
    }
    true
}
