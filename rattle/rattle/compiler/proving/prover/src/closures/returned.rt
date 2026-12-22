// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Makes each returned `impl Trait` an ordinary type, as if its function's header had written it.
//!
//! The front end gives each an alias with no levels. This infers them, and makes public whatever the real
//! type shows: its closures, which are then stated with the headers, and the private types and
//! functions that those name.

use super::with_assumed_bounds;
use crate::closures::inferring::{self, BodyLevels};
use crate::generated::SolvedItem;
use crate::headers::{close, close_first, closed_items};
use crate::{Contracts, Crate, Error, error};
use base::ItemId;
use body::Callee;
use levels::OwnItems;
use resolve::Definitions;
use types::{
    ClosedItems, Earlier, Head, Item, ItemKind, Items, Origin, REAL, Rewritten, Ty, Visibility,
};

/// What the front end had of the returned types.
#[derive(Drop)]
pub struct Hidden {
    /// The crate's own, and their impls.
    items: Vec<ItemId>,
    /// Its headers that mention any crate's.
    headers: Vec<Item>,
}

/// A function that returns an `impl Trait`, by its position among the solved ones.
#[derive(Drop)]
pub struct Returning {
    pub position: usize,
    pub levels: BodyLevels,
}

/// One whose levels are being inferred.
#[derive(Drop)]
struct Open<'s, 'a> {
    position: usize,
    solved: &'s SolvedItem<'a>,
    /// Its closures' items and its aliases.
    own: Vec<Item>,
    /// Those of them that only its body shows.
    private: Vec<ItemId>,
    unknown: OwnItems,
}

impl Hidden {
    /// Puts the real types into every header. The crate's own have no levels yet.
    #[never_panics]
    pub fn reveal(definitions: &mut Definitions, below: &[Contracts]) -> Result<Self, Vec<Error>> {
        for contracts in below {
            if contracts.krate() != definitions.krate() {
                replace_known(definitions.items_mut(), contracts.returned());
            }
        }

        let (mut hidden, mut headers) = (Vec::new(), Vec::new());
        for item in definitions.items().all() {
            if is_about_hidden(definitions.items(), item) {
                if item.krate() == definitions.krate() {
                    hidden.push(item.id());
                }
            } else if definitions.items().hides_in(item.table()) {
                headers.push(item.clone());
            }
        }
        if !headers.is_empty() {
            reveal_all(definitions.items_mut(), &headers)?;
            close(definitions)?;
        }

        headers.retain(|it| it.krate() == definitions.krate());
        Ok(Hidden {
            items: hidden,
            headers,
        })
    }

    /// Gives the crate's own their levels, and removes its hidden items.
    #[never_panics]
    pub fn settle(
        &self,
        source: &Crate<'_>,
        solved: &[SolvedItem<'_>],
        definitions: &mut Definitions,
    ) -> Result<Vec<Returning>, Vec<Error>> {
        let (mut waiting, mut settled) = (returning(definitions.items(), solved), Vec::new());
        if !waiting.is_empty() {
            let (_, earlier) = close_first(definitions)?;
            while !waiting.is_empty() {
                let ready = take_ready(&mut waiting);
                settled.append(&mut self.settle_round(source, &ready, &earlier, definitions)?);
            }
        }

        for &id in &self.items {
            definitions.items_mut().remove(id);
        }
        settled.sort_by_key(|it| it.position);
        Ok(settled)
    }

    #[never_panics]
    pub fn has(&self, id: ItemId) -> bool {
        self.items.contains(&id)
    }

    /// None of these calls another, since each numbers its unknown levels from 0.
    #[never_panics]
    fn settle_round(
        &self,
        source: &Crate<'_>,
        ready: &[(usize, &SolvedItem<'_>)],
        earlier: &Earlier,
        definitions: &mut Definitions,
    ) -> Result<Vec<Returning>, Vec<Error>> {
        let mut all = Vec::new();
        for &(position, solved) in ready {
            all.push(self.open(position, solved, definitions.items_mut())?);
        }

        let (items, mut settled) = (closed_items(definitions, earlier)?, Vec::new());
        for it in &all {
            settled.push(it.infer(source, items)?);
        }
        for (it, found) in all.iter().zip(settled.iter()) {
            it.finish(&found.levels.own.items, definitions.items_mut());
        }
        reveal_all(definitions.items_mut(), &self.headers)?;
        Ok(settled)
    }

    #[never_panics]
    fn open<'s, 'a>(
        &self,
        position: usize,
        solved: &'s SolvedItem<'a>,
        items: &mut Items,
    ) -> Result<Open<'s, 'a>, Vec<Error>> {
        let function = function_of(solved).and_then(|id| items.find(id).cloned());
        let function = function.ok_or_else(error::ill_formed)?;

        let (mut own, mut private) = (solved.item.items().to_vec(), Vec::new());
        for item in &own {
            if items.find(item.id()).is_none() {
                private.push(item.id());
            }
        }
        own.append(&mut aliases_of(items, function.id()));
        let unknown = inferring::with_unknowns(items, &own)?;
        for item in with_assumed_bounds(solved, &unknown.items) {
            items.insert(item);
        }

        // An `async fn`'s result is in its future's items.
        let (inside, mut headers) = (format!("{}::", function.path().as_str()), Vec::new());
        for it in &self.headers {
            if it.id() == function.id() || it.path().as_str().starts_with(&inside) {
                headers.push(it.clone());
            }
        }
        reveal_all(items, &headers)?;
        Ok(Open {
            position,
            solved,
            own,
            private,
            unknown,
        })
    }
}

impl Open<'_, '_> {
    /// Any error comes again when the function is proved.
    #[never_panics]
    fn infer(&self, source: &Crate<'_>, items: ClosedItems<'_>) -> Result<Returning, Vec<Error>> {
        let (function, mut promised) = (function_of(self.solved), Vec::new());
        for id in items
            .get()
            .returned_impls(function.ok_or_else(error::ill_formed)?)
        {
            let hidden = items.get().find(id).ok_or_else(error::ill_formed)?;
            promised.push(revealed(items.get(), hidden)?);
        }

        let own = levels::Own {
            unchanged: &self.own,
            unknown: &self.unknown,
            promised: &promised,
        };
        Ok(Returning {
            position: self.position,
            levels: inferring::infer(source, items, self.solved.item, own, None),
        })
    }

    #[never_panics]
    fn finish(&self, leveled: &[Item], items: &mut Items) {
        let mut shown = Vec::new();
        for item in with_assumed_bounds(self.solved, leveled) {
            if self.private.contains(&item.id()) {
                items.remove(item.id());
            } else {
                shown.push(item.id());
                items.insert(item);
            }
        }

        add_reached(items, &mut shown);

        // A function's path, as a closure, has that function's clauses.
        for ((id, _), body) in self
            .solved
            .item
            .bodies()
            .iter()
            .zip(self.solved.ranged.iter())
        {
            if shown.contains(id)
                && let &[Callee::Function(callee, _)] = body.callees()
            {
                shown.push(callee);
            }
        }
        for &id in &shown {
            publish(items, id);
        }
    }
}

/// The crate's aliases and its returned closures' items, which other crates' proofs take from its contracts.
#[never_panics]
pub fn own_items(definitions: &Definitions) -> Vec<Item> {
    let mut all = Vec::new();
    for item in definitions.items().added() {
        if item.krate() == definitions.krate()
            && (item.name() == REAL || statements::is_of_closure(item.path()))
        {
            all.push(item.clone());
        }
    }
    all.sort_by_key(|it| it.id());
    all
}

/// Whether a closure's item has been stated with the headers.
#[never_panics]
pub fn is_returned(items: &Items, id: ItemId) -> bool {
    items.find(id).is_some_and(|it| it.is_public())
}

/// An interface has only those that its crate's public names reach.
#[never_panics]
fn replace_known(items: &mut Items, new: &[Item]) {
    let mut shown = Vec::new();
    for item in new {
        if items.find(item.id()).is_some() {
            shown.push(item.id());
            items.insert(item.clone());
        }
    }

    add_reached(items, &mut shown);
    for &id in &shown {
        publish(items, id);
    }
}

#[never_panics]
fn is_about_hidden(items: &Items, item: &Item) -> bool {
    item.is_hidden() || matches!(item.self_head(), Some(Head::Named(ty)) if items.is_returned(ty))
}

#[never_panics]
fn reveal_all(items: &mut Items, headers: &[Item]) -> Result<(), Vec<Error>> {
    for header in headers {
        let new = revealed(items, header)?;
        let was_published = is_returned(items, new.id());
        items.insert(new);
        if was_published {
            publish(items, header.id());
        }
    }
    Ok(())
}

#[never_panics]
fn revealed(items: &Items, header: &Item) -> Result<Item, Vec<Error>> {
    let Ok(table) = Rewritten::revealing(items, header.table(), header.blank_lifetime()) else {
        return Err(error::ill_formed());
    };
    header.rewritten(&table).ok_or_else(error::ill_formed)
}

#[never_panics]
fn publish(items: &mut Items, id: ItemId) {
    if let Some(item) = items.find(id)
        && !item.is_public()
        && item.constant().is_none()
    {
        let mut copy = item.clone();
        copy.set_visibility(Visibility::Public);
        items.insert(copy);
    }
}

#[never_panics]
fn function_of(solved: &SolvedItem<'_>) -> Option<ItemId> {
    Some(solved.item.bodies().first()?.0)
}

#[never_panics]
fn returning<'s, 'a>(
    items: &Items,
    solved: &'s [SolvedItem<'a>],
) -> Vec<(usize, &'s SolvedItem<'a>)> {
    let mut all = Vec::new();
    for (position, it) in solved.iter().enumerate() {
        if function_of(it).is_some_and(|id| !items.returned_types(id).is_empty()) {
            all.push((position, it));
        }
    }
    all
}

/// Those that call none of the others, or else the last one.
#[never_panics]
fn take_ready<'s, 'a>(
    waiting: &mut Vec<(usize, &'s SolvedItem<'a>)>,
) -> Vec<(usize, &'s SolvedItem<'a>)> {
    let (mut unsettled, mut ready) = (std::collections::BTreeSet::new(), Vec::new());
    for it in waiting.as_slice() {
        unsettled.extend(function_of(it.1));
    }

    for it in std::mem::replace(waiting, Vec::new()) {
        if callees_of(it.1).iter().any(|id| unsettled.contains(id)) {
            waiting.push(it);
        } else {
            ready.push(it);
        }
    }
    if ready.is_empty() {
        ready.extend(waiting.pop());
    }
    ready
}

/// Apart from itself.
#[never_panics]
fn callees_of(solved: &SolvedItem<'_>) -> Vec<ItemId> {
    let mut all = Vec::new();
    for body in &solved.ranged {
        for callee in body.callees() {
            if let Callee::Function(id, _) = *callee
                && function_of(solved) != Some(id)
            {
                all.push(id);
            }
        }
    }
    all
}

/// Adds the crate's types that these lead a caller to, and the function of each future among those.
#[never_panics]
fn add_reached(items: &Items, shown: &mut Vec<ItemId>) {
    let (mut seen, mut pending) = (shown.clone(), shown.clone());
    while let Some(item) = pending.pop().and_then(|id| items.find(id)) {
        let table = item.table();
        for index in 0..table.len() {
            if let Head::Named(id) | Head::Impl(id) = table.head_at(Ty::from_index(index))
                && !seen.contains(&id)
                && let Some(other) = items.find(id).filter(|it| it.krate() == item.krate())
            {
                seen.push(id);
                reach(other, shown, &mut pending);
            }
        }
    }
}

#[never_panics]
fn reach(item: &Item, shown: &mut Vec<ItemId>, pending: &mut Vec<ItemId>) {
    let ItemKind::Type(it) = item.kind() else {
        return pending.push(item.id());
    };
    shown.push(item.id());
    if let Origin::Coroutine(function) = it.origin() {
        shown.push(function);
    } else if it.variants().iter().any(|it| it.shown_count() > 0) {
        pending.push(item.id());
    }
}

#[never_panics]
fn aliases_of(items: &Items, function: ItemId) -> Vec<Item> {
    let (mut hidden, mut aliases) = (items.returned_types(function), Vec::new());
    hidden.append(&mut items.returned_impls(function));
    for &id in &hidden {
        aliases.extend(items.find_child(id, REAL).cloned());
    }
    aliases
}
