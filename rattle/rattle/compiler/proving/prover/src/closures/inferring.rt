// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Infers the levels in each function's bodies.

use crate::{Crate, Error, error};
use antt::Location;
use base::ItemId;
use elaborate::Elaborated;
use goals::Asked;
use levels::{Inferred, OwnItems, Solution, Source};
use std::collections::BTreeMap;
use types::{ClosedItems, Items};

/// One function's.
#[derive(Drop)]
pub struct BodyLevels {
    pub own: OwnItems,
    solutions: BTreeMap<ItemId, Solution>,
    bare: Solution,
    /// They matter only if the function is to be proved.
    pub errors: Vec<Error>,
}

impl BodyLevels {
    #[never_panics]
    pub fn of(&self, body: ItemId) -> &Solution {
        self.solutions.get(&body).unwrap_or(&self.bare)
    }

    #[never_panics]
    pub fn asked_by(&self, body: ItemId) -> Vec<Asked> {
        let mut asked = Vec::new();
        for (item, levels) in self.of(body).instances() {
            asked.push(Asked {
                item: *item,
                levels: levels.clone(),
            });
        }
        asked
    }
}

#[never_panics]
pub fn with_unknowns(items: &Items, own: &[types::Item]) -> Result<OwnItems, Vec<Error>> {
    OwnItems::with_unknowns(items, own).ok_or_else(error::ill_formed)
}

/// `items` has the closures of `own`, and `header` is where the function is.
#[never_panics]
pub fn infer(
    source: &Crate<'_>,
    items: ClosedItems<'_>,
    elaborated: &Elaborated,
    own: levels::Own<'_>,
    header: Option<Location>,
) -> BodyLevels {
    let mut bodies = Vec::new();
    for (id, body) in elaborated.bodies() {
        bodies.push(Source {
            id: *id,
            function: body.ranged(),
            coroutine: body.coroutine(),
        });
    }

    let mut leveled = BodyLevels {
        own: OwnItems::unchanged(own.unchanged),
        solutions: BTreeMap::new(),
        bare: Solution::bare(),
        errors: Vec::new(),
    };
    match levels::infer(items, &bodies, own) {
        Ok(Inferred { solutions, own }) => {
            leveled.own = own;
            for (body, solution) in bodies.iter().zip(solutions) {
                leveled.solutions.insert(body.id, solution);
            }
        }
        Err(errors) => {
            if let (Some(function), Some(header)) = (bodies.first(), header) {
                let file = source.file_of_body(function.id, header);
                for (span, error) in &errors {
                    let text = error.message(function.function.generics());
                    leveled
                        .errors
                        .push(Error::Levels(Location::new(file, *span), text));
                }
            }
        }
    }
    leveled
}
