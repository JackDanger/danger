// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which types a thread local may have.

ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Known use IsIn };
ghost { from Rattle.types.specs.Table use Has };

use crate::Error;
use crate::proved::Solver;
use types::proved::Inference;
use types::{DropUse, Head, Item, ItemKind, Items, LangItem, Table, Ty};
use walk::Preorder;

pub(crate) fn check_thread_local(
    solver: &Solver<'_>,
    inference: &mut Inference,
    item: &Item,
    declared: Ty,
) -> Result<(), Error>
    requires ready { IsReady solver.now inference.old }
    requires item { IsIn solver.now.items.now item.now }
    requires has { Has item.now.table declared }
    ensures { Continues solver.now inference.old inference.new }
{
    let items = solver.items();
    let ty = inference.instantiate_counting(item, declared, &[], &mut Vec::new());
    let Some(drop) = items.known_lang(LangItem::Drop) else {
        return Ok(());
    };

    // A `ThreadLocal` drops its own value. Its crate keeps the list of them, which has no `Drop`.
    let mut may_be_linear = false;
    if let Some(local) = items.lang(LangItem::Local)
        && let Some(declaration) = items.find_known(local)
    {
        if inference.head(ty) == Head::Named(local) {
            return match inference.children(ty).first().copied() {
                Some(value) if solver.witness(inference, drop, value).is_some() => Ok(()),
                _ => Err(Error::LinearThreadLocal),
            };
        }
        may_be_linear = declaration.krate() == item.krate();
    }

    if !may_be_linear && solver.witness(inference, drop, ty).is_none() {
        Err(Error::LinearThreadLocal)
    } else if !is_plain(items, item.table(), declared) {
        Err(Error::ThreadLocalNotPlain)
    } else {
        Ok(())
    }
}

/// See `Contents::is_plain`. All zeros are a value of such a type, and it needs no drop.
fn is_plain(items: &Items, table: &Table, ty: Ty) -> bool
    requires { Has table.now ty }
{
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        let uses: &[DropUse] = match table.head_at(part) {
            Head::Scalar(_) | Head::Pointer { .. } | Head::Number(_) => continue,
            Head::Array | Head::Tuple => &[],
            Head::Named(id) => match items.find_known(id).map(|item| item.kind()) {
                Some(ItemKind::Type(definition)) if definition.contents().is_plain =>
                    definition.drop_uses(),
                _ => return false,
            },
            _ => return false,
        };

        let (children, lifetime_count) = (table.children_at(part), table.lifetimes_at(part).len());
        for index in 0..children.len() {
            if uses.get(lifetime_count.saturating_add(index)) != Some(&DropUse::Ignores) {
                walk.push(children[index]);
            }
        }
    }
    true
}
