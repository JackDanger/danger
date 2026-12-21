// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type has one way to compare itself, whether code asks for a lawful trait or a loose one.

ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Closure.Closed use IsClosed };
ghost { from Rattle.types.specs.Known use IsIn, IsTrait };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };

use crate::check::any_instance;
use crate::impls::of_trait;
use crate::proved::Solver;
use crate::{Error, Implements};
use base::ItemId;
use types::proved::Inference;
use types::{Item, ItemKind, Items, LangItem, Origin, Ty};

/// Code with only the lawful bound takes the fallback, and would pass over a loose impl.
pub(crate) fn check_not_lawful(
    solver: &Solver<'_>,
    inference: &mut Inference,
    item: &Item,
    trait_id: ItemId,
    header: Ty,
) -> Result<(), Error>
    requires ready { IsReady solver.now inference.old }
    requires item { IsIn solver.now.items.now item.now }
    requires has { Has item.now.table header }
    ensures { Continues solver.now inference.old inference.new }
{
    let items = solver.items();
    let Some((lawful, fallback)) = lawful_and_fallback(items, trait_id) else {
        return Ok(());
    };
    // The library's two impls agree.
    if item.is_in_library() {
        return Ok(());
    }

    let instance = any_instance(inference, item, header);
    let ty = inference.child(instance, 0);
    if let Some(&other) = inference.children(instance).get(1)
        && !inference.unify(ty, other)
    {
        return Ok(());
    }

    let listed = solver.impls().for_head(lawful, inference.head(ty));
    let found = of_trait(items, listed, lawful, usize::MAX);
    let others = found.as_slice();
    let are_both_derived = !others.is_empty()
        && are_derived(items, &[item.id()])
        && are_derived(items, others);
    if !are_both_derived && solver.probe(inference, lawful, ty) != Implements::No {
        return Err(Error::Overlap(fallback));
    }
    Ok(())
}

fn lawful_and_fallback(items: &Items, loose: ItemId) -> Option<(ItemId, ItemId)>
    requires { IsClosed items.now }
    ensures { IfSome result (λ it. IsTrait items.now it.0) }
{
    let (lawful, fallback) = match items.find(loose)?.lang()? {
        LangItem::LoosePartialEq => (
            items.known_lang(LangItem::PartialEq),
            LangItem::LooseByPartialEq,
        ),
        LangItem::LooseEq => (items.known_lang(LangItem::Eq), LangItem::LooseByEq),
        LangItem::LoosePartialOrd => (
            items.known_lang(LangItem::PartialOrd),
            LangItem::LooseByPartialOrd,
        ),
        LangItem::LooseOrd => (items.known_lang(LangItem::Ord), LangItem::LooseByOrd),
        LangItem::LooseHash => (items.known_lang(LangItem::Hash), LangItem::LooseByHash),
        _ => return None,
    };
    Some((lawful?, items.lang(fallback)?))
}

fn are_derived(items: &Items, impls: &[ItemId]) -> bool {
    for &id in impls {
        if let Some(item) = items.find(id)
            && !matches!(item.kind(), ItemKind::Impl(it) if it.origin() == Origin::Derived)
        {
            return false;
        }
    }
    true
}
