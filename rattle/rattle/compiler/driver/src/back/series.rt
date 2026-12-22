// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A one-shot build's code. Nothing is recorded or changes, so neighboring batches share their layouts.

use crate::Session;
use crate::back::Compiled;
use crate::checked::Checked;
use crate::imports::Outside;
use crate::query::Key;
use base::ItemId;
use codegen::{Context, Header, Series};
use engine::Mode;
use layout::{Items, Missing};
use limits::{BATCHES_PER_SERIES, CompilationConfig, SERIES_PER_THREAD};
use mir::PackedFunction;
use pool::Pool;
use std::sync::Arc;

/// What the queries would give, or `None` if they have to run, as for an error.
pub fn code(
    session: &Session,
    batches: &[Arc<Checked>],
    pool: &Pool,
) -> Option<Vec<Arc<Compiled>>> {
    if matches!(session.passes.mode, Mode::Incremental) {
        return None;
    }

    let others = pool.threads().saturating_sub(1);
    let wanted = others.saturating_mul(SERIES_PER_THREAD).saturating_add(1);
    let size = batches.len().div_ceil(wanted).min(BATCHES_PER_SERIES);
    let mut all = Vec::with_capacity(batches.len());
    for some in pool.map(&parallel::pieces(batches, size), |it| {
        in_series(session, it)
    }) {
        all.append(&mut some?);
    }
    Some(all)
}

fn in_series(session: &Session, batches: &[Arc<Checked>]) -> Option<Vec<Arc<Compiled>>> {
    let mut scratch = session.passes.scratches.take();
    let compiled = compile_all(session, batches, &mut scratch.codegen);
    session.passes.scratches.give_back(scratch);
    compiled
}

fn compile_all(
    session: &Session,
    batches: &[Arc<Checked>],
    scratch: &mut codegen::Scratch,
) -> Option<Vec<Arc<Compiled>>> {
    let mut own = Vec::new();
    'own: for batch in batches {
        own.append(&mut codegen::own_declarations(&batch.items()));
    }

    let mut series = Series::new(&own, session.passes.limits);
    let (mut all, mut outside) = (Vec::with_capacity(batches.len()), Outside::new());
    'code: for batch in batches {
        let built = &mut Built { session, batch };
        let definitions = series.compile(&batch.items(), &batch.callees, built, scratch)?;
        let (functions, declarations) = definitions.into_parts();
        let symbols = outside.of_batch(&session.passes, &batch.unit, [&functions, &declarations]);
        all.push(Arc::new(Compiled {
            functions: object::Batch::new(functions),
            declarations: object::Batch::new(declarations),
            outside: symbols,
            failures: Vec::new(),
            layouts: Vec::new(),
            headers: Vec::new(),
        }));
    }
    Some(all)
}

/// The layouts and headers that the session has built.
#[derive(Drop)]
struct Built<'a> {
    session: &'a Session,
    batch: &'a Checked,
}

impl<'a> Items<'a> for Built<'a> {
    #[total]
    fn get(&mut self, id: ItemId) -> Option<&'a layout::Item> {
        self.session.find(Key::Layout(id))?.layout()
    }

    #[total]
    fn limits(&self) -> CompilationConfig {
        self.session.passes.limits
    }
}

impl<'a> Context<'a> for Built<'a> {
    fn header(&mut self, id: ItemId) -> Result<&'a Header, Missing> {
        let value = self.session.find(Key::Header(id)).ok_or(Missing(id))?;
        value.header().ok_or(Missing(id))
    }

    fn own_header(&self, id: ItemId) -> Option<&'a PackedFunction> {
        self.batch.header(id)
    }
}
