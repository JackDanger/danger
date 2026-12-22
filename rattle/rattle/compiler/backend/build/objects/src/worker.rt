// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One thread's share of an object.

ghost { from Rattle.specializer.specs.Session use handed_by };
ghost { from Rattle.specializer.specs.Shelves use IsOwn };

mod instances;
mod stages;

use crate::Scope;
use crate::claims::{Claims, Described, Own};
use crate::emitted::{Emitted, Output};
use crate::emitter::{Draft, Emitter, Subject};
use crate::linking::declare;
use base::ItemId;
use codegen::BuildError;
use fallback::Fallback;
use object::Symbol;
use specializer::{Library, Policy, Read, Session, Taken, Visitor};
use std::collections::VecDeque;

#[derive(Drop)]
pub struct Worker<'c, 'a> {
    session: Session<'a>,
    emitter: Emitter<'a>,
    claims: &'c Claims<'a>,
    emitted: Vec<Emitted>,
    described: Vec<(ItemId, Described)>,
    noted: Vec<(ItemId, Vec<Fallback>)>,
    failure: Option<BuildError>,
    is_staged: bool,
}

impl<'c, 'a> Visitor for Worker<'c, 'a> {
    type Item = Own<'a>;

    ghost leads = { λ _ _. Unit {1} };

    ghost stays = { λ _. tt {1} };

    ghost chains = { λ _ _ _ _ _. tt {1} };

    #[total]
    fn id(item: Own<'a>) -> ItemId {
        item.id()
    }

    fn visit(&mut self, item: Own<'a>, found: &mut Vec<Own<'a>>) {
        match self.item(item.library(), item.id()) {
            Ok(emitted) => self.keep(emitted, found),
            Err(error) => self.failure = Some(error),
        }
    }

    fn make_run(
        &mut self,
        turn: &mut VecDeque<Own<'a>>,
        most: usize,
        found: &mut Vec<Own<'a>>,
    ) -> bool {
        if !self.is_staged || self.has_failed() {
            return false;
        }
        match self.try_run(turn, most, found) {
            Ok(took_any) => took_any,
            Err(error) => {
                self.failure = Some(error);
                false
            }
        }
    }

    fn take_instance(&mut self, found: &mut Vec<Own<'a>>) -> Option<Taken> {
        if self.has_failed() {
            return None;
        }
        match self.add_instance(found) {
            Ok(taken) => taken,
            Err(error) => {
                self.failure = Some(error);
                None
            }
        }
    }

    fn pass_function(&mut self, id: ItemId) {
        if let Ok(mut written) = self.session.function(id) {
            self.emitter.name_callees(&mut written);
        }
    }

    /// The thread that claimed it reports a copy that is too large.
    fn pass_instance(&mut self, id: ItemId) {
        if !self.session.recall(id) {
            return;
        }
        self.session.next_instance();
        if let Ok(mut written) = self.session.write() {
            self.emitter.name_callees(&mut written);
        }
    }

    #[total]
    fn waiting(&self) -> u32 {
        self.session.waiting()
    }

    #[total]
    fn explored(&self) -> u32 {
        self.session.explored()
    }

    fn has_explored(&self, id: ItemId) -> bool {
        self.session.has_met_many_below(id)
    }

    #[total]
    fn has_failed(&self) -> bool {
        self.failure.is_some()
    }
}

impl<'c, 'a> Worker<'c, 'a> {
    pub fn new(
        crate_id: ItemId,
        library: &'a Library<'a, 'a>,
        scope: Scope,
        policy: Policy,
        claims: &'c Claims<'a>,
        is_staged: bool,
    ) -> Self {
        Worker {
            session: Session::new(crate_id, library, policy),
            emitter: Emitter::new(library, scope, policy),
            claims,
            emitted: Vec::new(),
            described: Vec::new(),
            noted: Vec::new(),
            failure: None,
            is_staged,
        }
    }

    pub fn finish(mut self) -> Result<Output, BuildError> {
        let output = self.take_output();
        self.end();
        output
    }

    /// The prover follows the parts one at a time.
    fn end(self) {
        let Worker {
            session,
            emitter,
            ..
        } = self;
        drop(session);
        drop(emitter);
    }

    fn take_output(&mut self) -> Result<Output, BuildError> {
        if let Some(error) = self.failure.take() {
            return Err(error);
        }
        let (mut laid_out, mut small) = (Vec::new(), Vec::new());
        let (mut uses, mut uses_by_statics) = (Vec::new(), Vec::new());
        if self.claims.keeps() {
            self.add_laid_out(&mut laid_out);
            self.session.add_small_functions(&mut small);
            self.session
                .add_uses_so_far(&mut uses, &mut uses_by_statics);
        }
        let emitted = std::mem::replace(&mut self.emitted, Vec::new());
        let fallbacks = std::mem::replace(&mut self.emitter.fallbacks, Vec::new());
        let described = std::mem::replace(&mut self.described, Vec::new());
        let noted = std::mem::replace(&mut self.noted, Vec::new());
        Ok(Output {
            emitted,
            laid_out,
            fallbacks,
            described,
            noted,
            small,
            uses,
            uses_by_statics,
        })
    }

    fn keep(&mut self, emitted: Emitted, found: &mut Vec<Own<'a>>) {
        for symbol in &emitted.symbols {
            found.extend(self.claims.item(symbol.0));
        }
        if self.claims.keeps() && !self.emitter.fallbacks.is_empty() {
            let fallbacks = std::mem::replace(&mut self.emitter.fallbacks, Vec::new());
            self.noted.push((emitted.id, fallbacks));
        }
        self.emitted.push(emitted);
    }

    /// Adds each type, impl and static's value that its code may rely on.
    fn add_laid_out(&self, out: &mut Vec<ItemId>) {
        self.session.add_known_types(out);
        'lent: for lent in self.session.lender().lent() {
            out.push(lent.0);
        }
        'statics: for read in self.session.read() {
            if let Read::Static(_) = read.1 {
                out.push(read.0);
            }
        }
        'noted: for id in self.emitter.items.ids.iter() {
            out.push(*id);
        }
    }

    fn item(&mut self, library: &'a Library<'a, 'a>, id: ItemId) -> Result<Emitted, BuildError>
        requires { IsOwn library.now id }
    {
        let (subject, draft) = self.draft_item(library, id, false)?;
        self.emitter.emit(&subject, draft)
    }

    fn draft_item(
        &mut self,
        library: &'a Library<'a, 'a>,
        id: ItemId,
        is_kept: bool,
    ) -> Result<(Subject, Draft<'a>), BuildError>
        requires { IsOwn library.now id }
    {
        let subject = Subject {
            id,
            declared: declare(library, id, Symbol::Function(id)).unwrap(),
            is_private: false,
        };
        let Some(function) = library.own_function(id) else {
            let it = library.declaration(id).unwrap();
            return Ok((subject, Draft::Declaration(it.declaration)));
        };

        let original = function.body.ok_or(BuildError::Missing(id))?;
        let made = if is_kept {
            self.session.kept_function(id)
        } else {
            self.session.function(id)
        };
        let draft = match made {
            Ok(mut written) => self.emitter.draft(&subject, &mut written),
            Err(_) => Draft::Unspecialized(original),
        };
        Ok((subject, draft))
    }
}
