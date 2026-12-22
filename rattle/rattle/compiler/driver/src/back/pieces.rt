// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a proved build's pieces need of the rest of the crate.

use crate::Session;
use crate::back::used::Used;
use crate::checked::Checked;
use base::ItemId;
use codegen::{Declarations, Named, Unit};
use limits::CompilationConfig;
use mir::PackedDeclaration;
use pool::Pool;
use std::collections::HashMap;
use std::sync::Arc;

#[derive(Drop)]
pub struct Prepared {
    pub(crate) declarations: Declarations,
    /// Each batch that has a function, by the first one's id.
    batches: HashMap<ItemId, Arc<Checked>>,
}

impl Prepared {
    pub fn empty(limits: CompilationConfig) -> Self {
        Prepared {
            declarations: Declarations::empty(limits),
            batches: HashMap::new(),
        }
    }

    pub fn new(session: &Session, checked: &[Arc<Checked>], used: &Used, pool: &Pool) -> Self {
        let mut batches = HashMap::new();
        for batch in checked {
            if let Some(first) = batch.unit.functions().first() {
                batches.insert(first.id(), batch.clone());
            }
        }

        let declarations = Declarations::new(
            &all_declarations(session, checked, used),
            session.passes.limits,
            pool,
        );
        Prepared {
            declarations,
            batches,
        }
    }
}

/// The batches' own, and those of other crates that they may lay out.
fn all_declarations<'a>(
    session: &'a Session,
    batches: &'a [Arc<Checked>],
    used: &Used,
) -> Vec<&'a Named<PackedDeclaration>> {
    let (imported, mut all) = (&session.imported, Vec::new());
    for id in &used.declarations {
        if let Some(declaration) = imported.declaration(*id) {
            all.push(declaration);
        }
    }
    for batch in batches {
        for declaration in batch.unit.declarations() {
            all.push(declaration);
        }
    }
    all
}

pub(crate) fn callees_of<'a>(session: &'a Session, unit: &Unit) -> Option<&'a [ItemId]> {
    let batch = session
        .prepared
        .batches
        .get(&unit.functions().first()?.id())?;
    Some(batch.callees.as_slice())
}
