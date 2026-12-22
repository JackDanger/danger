// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Decides how much of a closure's contract may be read off its body, by how the closure is used.

use super::unused::{closure_of, closures_of_items};
use crate::Error;
use crate::generated::SolvedItem;
use crate::headers::listed;
use base::ItemId;
use body::{Note, Point, Ranged, Rvalue, Statement};
use statements::{Closure, Inferred, Summaries};
use types::{Head, ItemRef, KindRef, LangItem, Table, Ty};

/// A closure that may leave its function has only what is written.
#[never_panics]
pub(super) fn note(
    function: ItemRef<'_>,
    closures: &[Closure<'_>],
    solved: &SolvedItem<'_>,
    summaries: &mut Summaries,
) -> Result<(), Vec<Error>> {
    if !matches!(function.kind(), KindRef::Function(_)) || function.get().constant().is_some() {
        return Ok(());
    }

    let uses = Uses::of(function, solved);
    for closure in closures {
        if !closure.ty.item().is_public()
            && let Some(body) = closure.ty.get().body()
            && let Some(most) = uses.allow(closure.ty.id())
        {
            let method = listed(function.items(), body)?;
            statements::note_inferred(*closure, method, most, summaries);
        }
    }
    Ok(())
}

#[derive(Drop)]
struct Uses {
    /// Each impl and function of a closure, with that closure.
    owners: Vec<(ItemId, ItemId)>,
    /// The closures that become a pointer or a `dyn`.
    leaving: Vec<ItemId>,
    /// Those that are passed as `Unconditional`. Also those with a `prove!`, which a false `pre` would prove.
    unconditional: Vec<ItemId>,
}

impl Uses {
    #[never_panics]
    fn of(function: ItemRef<'_>, solved: &SolvedItem<'_>) -> Self {
        let items = function.items().get();
        let mut uses = Uses {
            owners: closures_of_items(solved.item),
            leaving: Vec::new(),
            unconditional: Vec::new(),
        };

        let marker = items.lang(LangItem::Unconditional);
        for ((id, _), &body) in solved.item.bodies().iter().zip(solved.ranged.iter()) {
            uses.add_statements(*id, body);
            if let Some(marker) = marker {
                uses.add_witnesses(marker, body.table());
            }
        }
        uses
    }

    #[never_panics]
    fn allow(&self, closure: ItemId) -> Option<Inferred> {
        let pointee = closure.child(body::CLOSURE_AS_FUNCTION);
        if self.leaving.contains(&closure) || closure_of(&self.owners, pointee).is_some() {
            None
        } else if self.unconditional.contains(&closure) {
            Some(Inferred::Post)
        } else {
            Some(Inferred::PreAndPost)
        }
    }

    #[never_panics]
    fn add_statements(&mut self, function: ItemId, body: Ranged<'_>) {
        for index in 0..body.on_cancel().end().index() {
            match *body.statement(Point::from_index(index)) {
                Statement::Assign(_, Rvalue::ToTable(witness, _)) => {
                    let mut found = self.outermost_in(body.table(), witness);
                    self.leaving.append(&mut found);
                }
                Statement::Note(Note::Prove(_)) => {
                    if let Some(closure) = closure_of(&self.owners, function) {
                        self.unconditional.push(closure);
                    }
                }
                _ => {}
            }
        }
    }

    #[never_panics]
    fn add_witnesses(&mut self, unconditional: ItemId, table: &Table) {
        for position in 0..table.len() {
            let ty = Ty::from_index(position);
            if table.head_at(ty) == Head::BuiltIn(unconditional) {
                let mut found = self.outermost_in(table, ty);
                self.unconditional.append(&mut found);
            }
        }
    }

    /// The closures that a type or a witness mentions, but not those that they capture.
    #[never_panics]
    fn outermost_in(&self, table: &Table, whole: Ty) -> Vec<ItemId> {
        let (mut found, mut pending) = (Vec::new(), vec![whole]);
        let mut seen = vec![false; table.len() as usize];
        while let Some(ty) = pending.pop() {
            match seen.get_mut(ty.index() as usize) {
                Some(is_seen) if !*is_seen && table.has(ty) => *is_seen = true,
                _ => continue,
            }
            match self.closure_at(table.head_at(ty)) {
                Some(closure) => found.push(closure),
                None => pending.extend_from_slice(table.children_at(ty)),
            }
        }
        found
    }

    #[never_panics]
    fn closure_at(&self, head: Head) -> Option<ItemId> {
        match head {
            Head::Impl(id) => closure_of(&self.owners, id),
            Head::Named(id) if self.owners.iter().any(|it| it.1 == id) => Some(id),
            _ => None,
        }
    }
}
