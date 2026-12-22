// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reveals a table's returned types. One that is used as `Any` gets its real type's spelling.

ghost { from Rattle.traits.specs.Solving use IsReady };
ghost { from Rattle.types.specs.Closure.Closed use Knows };
ghost { from Rattle.types.specs.Known use IsTrait };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Results use IfOk };

use crate::Impls;
use crate::bounds::own_parameters;
use crate::entry::find;
use crate::proved::Solver;
use crate::solver::HIDDEN_HASH;
use base::ItemId;
use types::proved::Inference;
use types::{Head, Item, Items, LangItem, Lifetime, Rewritten, Table, Ty, Unrevealed};

/// For the tables of one item, and of what is made from it.
#[derive(Drop)]
pub struct Revealer<'a> {
    items: &'a Items,
    impls: &'a Impls,
    owner: ItemId,
}

impl<'a> Revealer<'a> {
    pub fn new(items: &'a Items, impls: &'a Impls, owner: ItemId) -> Self {
        Revealer {
            items,
            impls,
            owner,
        }
    }

    pub fn items(&self) -> &'a Items {
        self.items
    }

    /// `blank` stands for each lifetime that a witness leaves out.
    pub fn item(&self, item: &Item, blank: Lifetime) -> Result<Item, Unrevealed> {
        if !self.items.hides_in(item.table()) {
            return Ok(item.clone());
        }
        let table = self.table(item.table(), blank)?;
        item.rewritten(&table).ok_or(Unrevealed::IllFormed)
    }

    pub fn table(&self, from: &Table, blank: Lifetime) -> Result<Rewritten, Unrevealed> {
        let revealed = Rewritten::revealing(self.items, from, blank)?;
        let stale = stale_spellings(self.items, revealed.table());
        if stale.is_empty() {
            return Ok(revealed);
        }

        let (mut spellings, mut pairs) = (revealed.table().clone(), Vec::new());
        for &(witness, ty) in &stale {
            let (alone, subject) = revealed.table().alone(ty).ok_or(Unrevealed::IllFormed)?;
            let real = self.spell(&alone, subject, &mut spellings)?;
            pairs.push((witness, real));
        }
        revealed
            .replacing(&spellings, &pairs)
            .ok_or(Unrevealed::IllFormed)
    }

    fn spell(&self, from: &Table, ty: Ty, to: &mut Table) -> Result<Ty, Unrevealed> {
        let Ok(owner) = find(self.items, self.owner) else {
            return Err(Unrevealed::IllFormed);
        };
        let Some(spelled) = self.items.known_lang(LangItem::Spelled) else {
            return Err(Unrevealed::IllFormed);
        };
        // The items lack a closure that its function doesn't return.
        if !from.has(ty) || !self.items.knows_table(from) {
            return Err(Unrevealed::NotAny);
        }

        let mut inference = Inference::new();
        let solver = Solver::new(self.items, self.impls, &mut inference, self.owner);
        let parameters = own_parameters(&mut inference, owner);
        let witness = find_witness(
            &solver,
            &mut inference,
            spelled,
            from,
            ty,
            parameters.as_slice(),
        )?;
        Ok(inference.copy_into(to, witness))
    }
}

fn find_witness(
    solver: &Solver<'_>,
    inference: &mut Inference,
    trait_id: ItemId,
    from: &Table,
    ty: Ty,
    parameters: &[Ty],
) -> Result<Ty, Unrevealed>
    requires ready { IsReady solver.now inference.old }
    requires is_trait { IsTrait solver.now.items.now trait_id }
    requires known { Knows solver.now.items.now from.now }
    requires has { Has from.now ty }
    requires parameters { HasAll inference.old.table parameters.now }
    ensures { IfOk result (Has inference.new.table) }
{
    let mut goals = inference.take_goals();
    let subject = inference.instantiate_within(from, ty, parameters, &mut goals);
    // A type that an opened `dyn` hides is no parameter of the owner, which notes a flaw.
    if !solver.solve_fully(inference, goals) || inference.take_flaw() {
        return Err(Unrevealed::NotAny);
    }
    match solver.witness(inference, trait_id, subject) {
        Some(witness) => Ok(witness),
        None => Err(Unrevealed::NotAny),
    }
}

/// Each witness that spells a type as a hidden one, with that type.
fn stale_spellings(items: &Items, table: &Table) -> Vec<(Ty, Ty)> {
    let mut found = Vec::new();
    for index in 0..table.len() {
        let witness = Ty::from_index(index);
        if let (Head::Impl(id), &[ty, hash, ..]) = (
            table.head_at(witness),
            table.children_at(witness),
        )
            && table.head_at(hash) == Head::Number(HIDDEN_HASH)
            && items.implemented_by(id) == items.lang(LangItem::Spelled)
        {
            found.push((witness, ty));
        }
    }
    found
}
