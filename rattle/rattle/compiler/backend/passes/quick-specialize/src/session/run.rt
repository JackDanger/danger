// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes many functions, a stage at a time. Their code lasts until something else is written.

ghost { from Rattle.specializer.specs.Internal.Aside use AreAside };
ghost { from Rattle.specializer.specs.Internal.Core use core_of };
ghost { from Rattle.specializer.specs.Internal.Graph use Goes };
ghost { from Rattle.specializer.specs.Internal.Ready use Serves, ServesOpen };
ghost {
  from Rattle.specializer.specs.Internal.Results use
    AreFinishable, ArePrepared, Borrows, IsFor, IsHeld, WritesAll, WritesRun
};
ghost { from Rattle.specializer.specs.Lending use LendsMore };
ghost { from Rattle.specializer.specs.Valid.Lender use IsValidLender };
ghost { from Rattle.specializer.types use code-Code as Code, session-run-Entry as Entry };
ghost { from Rattle.std_lemmas.specs.Maps use get };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleTables.Table use IsIn };
ghost { from native.Bool use eqb as nat_eq };

use crate::code::Code;
use crate::graph::RecordId;
use crate::instances::decode_function;
use crate::lender::Lender;
use crate::policy::exposed::Exposed;
use crate::table::Table;
use crate::{Specializer, finish, targets};
use base::ItemId;
use std::collections::HashMap;

#[derive(Clone, Copy)]
pub(super) struct Entry {
    pub(super) id: ItemId,
    record: RecordId,
    is_instance: bool,
}

type Run = Table<Entry>;

/// The first of the run comes last.
pub(super) type Kept = Table<(Entry, Code)>;

#[never_panics]
pub(super) fn write<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    aside: &HashMap<ItemId, Exposed>,
    instances: &[ItemId],
    functions: &[ItemId],
) -> Kept
where
    l >= 1,
    logic l
    requires serves { Serves lender.old (core_of s.old) }
    requires aside { AreAside (core_of s.old) (get nat_eq aside.now) }
    ensures writes { WritesRun lender.new (core_of s.old) (core_of s.new) result }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
{
    let mut run = look_up(s, aside, instances);
    explore_all(s, lender, functions, &mut run);
    finish::drop_latest(s);
    let prepared = prepare_all(s, lender, &run);
    write_all(s, prepared)
}

#[never_panics]
fn look_up<level l>(
    s: &Specializer<'_>,
    aside: &HashMap<ItemId, Exposed>,
    instances: &[ItemId],
) -> Run
where
    l >= 1,
    logic l
    requires held { IsHeld (core_of s.now) }
    requires aside { AreAside (core_of s.now) (get nat_eq aside.now) }
    ensures { AreFinishable (core_of s.now) result }
{
    let mut run = Table::new();
    for &id in instances {
        if let Some(&copy) = aside.get(&id) {
            run.push(Entry {
                id,
                record: copy.record,
                is_instance: true,
            });
        }
    }
    run
}

#[never_panics]
fn explore_all<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    functions: &[ItemId],
    run: &mut Run,
)
where
    l >= 1,
    logic l
    requires serves { Serves lender.old (core_of s.old) }
    requires run { AreFinishable (core_of s.old) run.old }
    ensures borrows { Borrows lender.new (core_of s.old) (core_of s.new) }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures run { AreFinishable (core_of s.new) run.new }
{
    for &id in functions {
        explore(s, lender, id, run);
    }
}

#[never_panics]
fn explore<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: ItemId,
    run: &mut Run,
)
where
    l >= 1,
    logic l
    requires serves { Serves lender.old (core_of s.old) }
    requires run { AreFinishable (core_of s.old) run.old }
    ensures borrows { Borrows lender.new (core_of s.old) (core_of s.new) }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures run { AreFinishable (core_of s.new) run.new }
{
    if let Some(record) = decode_function(s, lender, id) {
        targets::choose_targets(s, lender, record);
        run.push(Entry {
            id,
            record,
            is_instance: false,
        });
    }
}

#[never_panics]
fn prepare_all<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    run: &Run,
) -> Run
where
    l >= 1,
    logic l
    requires serves { ServesOpen lender.old (core_of s.old) }
    requires run { AreFinishable (core_of s.old) run.now }
    ensures goes { Goes lender.new s.old s.new λ _. ⊤ }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
    ensures prepared { ArePrepared (core_of s.new) result }
{
    let mut prepared = Table::new();
    for index in 0..run.len() {
        let it = run.item(index);
        finish::prepare(s, lender, it.record);
        prepared.push(it);
    }
    prepared
}

#[never_panics]
fn write_all<level l>(s: &mut Specializer<'_>, mut prepared: Run) -> Kept
where
    l >= 1,
    logic l
    requires held { IsHeld (core_of s.old) × (s.old.lasting ≡ None) }
    requires prepared { ArePrepared (core_of s.old) prepared }
    ensures { WritesAll (core_of s.old) (core_of s.new) result }
{
    s.lasting = Some((s.b.store.instructions.len(), s.b.store.lists.len()));
    let mut kept = Table::new();
    while let Some(it) = prepared.pop() {
        if let Some(code) = finish::write_prepared(s, it.record) {
            kept.push((it, code));
        }
    }
    kept
}

/// The code that comes next, if it is this function's, or the instance's that has this record.
#[never_panics]
pub(super) fn take<level l>(kept: &mut Kept, id: ItemId, instance: Option<RecordId>) -> Option<Code>
where
    l >= 1,
    logic l
    ensures found {
        IfSome result λ code. (it : Entry) × IsIn (it, code) kept.old × IsFor it id instance
    }
    ensures left { (it : Entry × Code) → IsIn it kept.new → IsIn it kept.old }
{
    let next = kept.pop()?;
    if !is_for(next.0, id, instance) {
        kept.push(next);
        return None;
    }
    Some(next.1)
}

#[never_panics]
fn is_for<level l>(it: Entry, id: ItemId, instance: Option<RecordId>) -> bool
where
    l >= 1,
    logic l
    ensures { IsTrue result → IsFor it id instance }
{
    match instance {
        Some(record) => it.record == record,
        None => !it.is_instance & (it.id == id),
    }
}
