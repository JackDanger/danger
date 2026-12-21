// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Contracts and goals take the target as an instance. What is checked for just the build's target gives that one.

ghost { from Rattle.antt.specs.Term use term_of };
ghost { from Rattle.prover.specs.Verdict use for_the_build };

use crate::contracts::owed::is_declaration;
use crate::headers::crate_attribute;
use crate::{Crate, Error};
use antt::{Location, Module, Signature, SubtermsMut, Term};
use base::{ItemPath, Name};
use quote::cite;
use std::collections::BTreeSet;
use std::mem::replace;

const IN_SOURCE: &str =
    "the type of a ghost member or of a model's values can't name `usize_bits`, or cite a spec whose file takes the target; a trait can have a member for the width";

const IN_A_FILE: &str =
    "this needs the target, so start the file with these lines, keeping its own levels. NAME is the last name of its module, such as `specs` for specs/Lib.antt or `invariants` for proofs/Invariants.antt:\n    from RattleGenerated.Prelude use ThisTarget\n    mod NAME ⦃this_target : ThisTarget⦄ where";

/// Every target that a crate can list so far has 64 bits, and the link checks that.
#[never_panics]
pub fn are_listed(source: &Crate<'_>) -> bool {
    matches!(source.file(0), Some(root) if crate_attribute(root.parsed().file(), "targets").is_some())
}

/// The term may have no `Term::Local`, since this adds a binder around it.
#[never_panics]
pub fn for_the_build<level l>(term: Term) -> Term
    logic l
    ensures { term_of result ≡ (for_the_build {l}) (term_of term) }
{
    let target = cite("RattleLanguage", "Target", "x86_64");
    let instance = cite("RattleGlue", "Linking", "targeting").apply(target);
    Term::LetInstance(Box::new(instance), Box::new(term))
}

#[never_panics]
pub fn all_for_the_build(module: &mut Module) {
    for mut it in module.take_definitions() {
        it.ty = for_the_build(replace(&mut it.ty, Term::Number(0)));
        it.body = for_the_build(replace(&mut it.body, Term::Number(0)));
        module.add(it);
    }
}

/// For MIR, since a program's code is gathered with no target.
#[never_panics]
pub fn define_without(module: &mut Module, name: &str, ty: Term, body: Term, at: Option<Location>) {
    let mut signature = Signature::plain();
    signature.leave_out_instance();
    module.set_signature(signature);
    module.define(name, ty, body, at);
    module.set_signature(Signature::plain());
}

/// Specs cite a crate's `types`, so a definition there takes the target only if it cites one that does. That is
/// the head and the name of a type with a public field of another crate's type.
#[never_panics]
pub fn where_needed(krate: &str, mut types: Module) -> Module {
    let own = statements::Library::Values.path(krate);
    let (mut definitions, mut taking) = (types.take_definitions(), BTreeSet::new());
    loop {
        let before = taking.len();
        for it in &mut definitions {
            if needs_it(&mut it.body, &own, &taking) {
                taking.insert(it.name.clone());
            }
        }
        if taking.len() == before {
            break;
        }
    }

    statements::take_target(&mut types);
    for mut it in definitions {
        if !taking.contains(&it.name) {
            it.signature.leave_out_instance();
        }
        types.add(it);
    }
    types
}

#[never_panics]
fn needs_it(term: &mut Term, own: &ItemPath, taking: &BTreeSet<Name>) -> bool {
    let mut subterms = SubtermsMut::of(term);
    while let Some(subterm) = subterms.next() {
        if let Term::Global(path, name) | Term::GlobalAt(path, name, _) = &*subterm {
            let is_contract = matches!(path.names().last(), Some(it) if it.as_str() == "contracts");
            if is_contract && !is_declaration(name) || *path == *own && taking.contains(name) {
                return true;
            }
        }
        subterms.enter(subterm);
    }
    false
}

/// Says once for each file what to add. Its other errors of this kind have the same cause.
#[never_panics]
pub fn explain(errors: Vec<Error>, source: &Crate<'_>) -> Vec<Error> {
    let (mut explained, mut told) = (Vec::new(), Vec::new());
    for error in errors {
        if let Error::Antt(antt::Error::Rejected { location, message }) = &error
            && message.contains("ThisTarget`, is left out, and no instance in scope fits")
        {
            if location.file() < source.file_count() {
                explained.push(Error::NoRule(*location, String::from(IN_SOURCE)));
            } else if !told.contains(&location.file()) {
                told.push(location.file());
                explained.push(Error::NoRule(*location, String::from(IN_A_FILE)));
            }
        } else {
            explained.push(error);
        }
    }
    explained
}
