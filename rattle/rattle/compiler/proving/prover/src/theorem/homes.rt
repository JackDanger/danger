// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds an author's proof in any public module of `proofs/`, so that its root needn't export it.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use crate::generated::answers::module_of;
use crate::prover::FOR_TESTS;
use antt::{File, Module, SubtermsMut, Term};
use base::{ItemPath, Name};
use goals::Library;
use std::collections::BTreeMap;

#[derive(Drop)]
pub(super) struct Homes {
    root: ItemPath,
    /// Where to cite each public function. That is the root, if its module is private or several declare it.
    modules: BTreeMap<Name, ItemPath>,
}

impl Homes {
    pub(super) fn new(krate: &str, proofs: &[File]) -> Self
        panics_only_if { AnttMayPanic }
    {
        let (root, public) = (Library::Proofs.path(krate), public_modules(krate, proofs));
        let mut modules = BTreeMap::new();
        for file in proofs {
            let module = module_of(krate, file.path());
            let is_public = public.contains(&module);
            for function in file.public_functions() {
                let name = Name::from_string(function);
                let home = if is_public && !modules.contains_key(&name) {
                    &module
                } else {
                    &root
                };
                modules.insert(name, home.clone());
            }
        }
        Homes { root, modules }
    }

    /// Redirects what the definitions' bodies cite at the root. What they state stays as it is.
    #[never_panics]
    pub(super) fn redirect(&self, generated: &mut Module) {
        for mut definition in generated.take_definitions() {
            self.redirect_term(&mut definition.body);
            generated.add(definition);
        }
    }

    #[never_panics]
    fn redirect_term(&self, term: &mut Term) {
        let mut subterms = SubtermsMut::of(term);
        while let Some(subterm) = subterms.next() {
            match subterm {
                Term::Global(..) | Term::GlobalAt(..) => self.redirect_global(subterm),
                _ => subterms.enter(subterm),
            }
        }
    }

    /// What the root exports comes first.
    #[never_panics]
    fn redirect_global(&self, global: &mut Term) {
        let at_home = match &*global {
            Term::Global(module, name) if let Some(home) = self.home_of(module, name) =>
                Term::Global(home, name.clone()),
            Term::GlobalAt(module, name, levels) if let Some(home) = self.home_of(module, name) =>
                Term::GlobalAt(home, name.clone(), levels.clone()),
            _ => return,
        };
        let at_root = std::mem::replace(global, Term::Number(0));
        *global = Term::OrElse(Box::new(at_root), Box::new(at_home));
    }

    #[never_panics]
    fn home_of(&self, cited: &ItemPath, name: &Name) -> Option<ItemPath> {
        if *cited == self.root
            && let Some(home) = self.modules.get(name)
            && *home != self.root
        {
            return Some(home.clone());
        }
        None
    }
}

/// The root, that of the tests' proofs, and each module that `pub mod` lines lead to from those.
fn public_modules(krate: &str, proofs: &[File]) -> Vec<ItemPath>
    panics_only_if { AnttMayPanic }
{
    let root = Library::Proofs.path(krate);
    let (mut public, mut pending) = (Vec::new(), vec![root.child(FOR_TESTS), root]);
    while let Some(module) = pending.pop() {
        for file in proofs {
            if module_of(krate, file.path()) == module {
                for child in &file.public_modules() {
                    pending.push(module.child(child));
                }
            }
        }
        public.push(module);
    }
    public
}
