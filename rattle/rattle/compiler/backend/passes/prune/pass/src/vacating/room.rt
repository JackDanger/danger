// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How much room the hidden statics take.

ghost { from Rattle.layout.specs.Internal.Memos use Includes };
ghost { from Rattle.mir.specs.Items use static_of };
ghost { from Rattle.pruning.specs.Shown use AreDeclared, HasRoom, Measures, declarations_in };
ghost { from Rattle.pruning.specs.Walk use is_gone };
ghost { from RattleLanguage.Types use Declarations };
ghost { from RattleLemmas.Options use IfSome };

use crate::emptying::is_used;
use crate::walk::Waiting;
use codegen::{Named, Unit};
use layout::{ItemMap, Layouts};
use limits::CompilationConfig;
use mir::{Declaration, Generics, PackedDeclaration, Static};

#[derive(Clone, Copy)]
pub(crate) struct Hidden {
    pub count: u64,
    pub room: u64,
}

pub(crate) fn items_of(units: &[Unit], limits: CompilationConfig) -> ItemMap
    ensures {
        (program : Declarations)
        → program.limits ≡ limits
        → AreDeclared program (declarations_in units.now)
        → Includes program result
    }
{
    let mut items = ItemMap::new(limits);
    for unit in units {
        add_items(&mut items, unit.declarations());
    }
    items
}

fn add_items(items: &mut ItemMap, declarations: &[Named<PackedDeclaration>])
    ensures {
        (program : Declarations)
        → AreDeclared program declarations.now
        → Includes program items.old
        → Includes program items.new
    }
{
    for named in declarations {
        add_item(items, named);
    }
}

fn add_item(items: &mut ItemMap, named: &Named<PackedDeclaration>)
    ensures {
        (program : Declarations)
        → AreDeclared program [ named.now ]
        → Includes program items.old
        → Includes program items.new
    }
{
    let declaration = named.item().get();
    if !matches!(declaration, Declaration::Static(_)) {
        items.insert(named.id(), &declaration);
    }
}

#[partial]
#[never_panics]
pub(crate) fn measure(units: &[Unit], waiting: &Waiting<'_>, items: &ItemMap) -> Option<Hidden>
    ensures {
        IfSome result λ it.
          Measures items.now (is_gone waiting.now) 0 0 (declarations_in units.now) it.count it.room
    }
{
    let mut hidden = Hidden { count: 0, room: 0 };
    for unit in units {
        hidden = measure_all(unit.declarations(), waiting, items, hidden)?;
    }
    Some(hidden)
}

#[partial]
#[never_panics]
fn measure_all(
    declarations: &[Named<PackedDeclaration>],
    waiting: &Waiting<'_>,
    items: &ItemMap,
    before: Hidden,
) -> Option<Hidden>
    ensures {
        IfSome result λ it.
          Measures items.now
            (is_gone waiting.now)
            before.count before.room declarations.now it.count it.room
    }
{
    let mut hidden = before;
    for named in declarations {
        hidden = measure_one(named, waiting, items, hidden)?;
    }
    Some(hidden)
}

#[partial]
#[never_panics]
fn measure_one(
    named: &Named<PackedDeclaration>,
    waiting: &Waiting<'_>,
    items: &ItemMap,
    before: Hidden,
) -> Option<Hidden>
    ensures {
        IfSome result λ it.
          Measures items.now
            (is_gone waiting.now)
            before.count before.room
            [ named.now ]
            it.count it.room
    }
{
    let Declaration::Static(it) = named.item().get() else {
        return Some(before);
    };
    if is_used(waiting, it.id) {
        return Some(before);
    }
    let own = room_of(&it, items)?;
    Some(Hidden {
        count: before.count.checked_add(1)?,
        room: before.room.checked_add(own)?,
    })
}

/// Its size, and room to align it.
#[partial]
#[never_panics]
fn room_of(item: &Static<'_>, items: &ItemMap) -> Option<u64>
    ensures { IfSome result (HasRoom items.now (static_of item.now)) }
{
    let generics = Generics {
        parameter_count: 0,
        terms: item.terms.clone(),
    };
    let mut source = items;
    let layouts = Layouts::new(&generics, &mut source).ok()?;
    if !layouts.terms_have_values() {
        return None;
    }
    let layout = layouts.layout(layouts.shape(item.ty)?);
    if layout.align() == 0 {
        return None;
    }
    layout.size().checked_add(layout.align())
}
