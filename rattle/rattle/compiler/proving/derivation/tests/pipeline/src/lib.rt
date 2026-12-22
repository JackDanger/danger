// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Takes source through the front end and the borrow checker, for tests of what comes after them.

#![targets("x86_64-linux")]

ghost { from Rattle.body.specs.Ranges use CanStart, IsInRange };

use base::{ItemId, Name};
use borrowck::Solution;
use derivation::{Cause, Derivation, Source, derive_coroutine, derive_function};
use elaborate::{Elaborated, TypedBody};
use expecting::ExpectInItems;
use pool::Pool;
use resolve::{BodyScope, Definitions, Interface, Resolved};
use syntax::{ItemKind, parse_body};
use traits::{Impls, Solver};
use types::{Implementation, Inference, Items, Tested};

#[derive(Drop)]
pub struct Crate {
    definitions: Definitions,
    functions: Vec<Elaborated>,
    bodies: Vec<CheckedBody>,
    rejected: Vec<ItemId>,
}

/// A function's own body, or one of its closures'.
#[derive(Drop)]
pub struct CheckedBody {
    function: usize,
    position: usize,
    solution: Solution,
}

impl Crate {
    #[unconfined]
    pub fn new(written: &crate_loader::Crate, dependencies: &[Interface]) -> Self {
        let files = written.parse();
        let sources = written.sources(&files);
        let Resolved {
            mut definitions,
            locations,
            ..
        } = written.resolve(&Pool::new(1), &sources, dependencies);

        let impls = Impls::new(definitions.items());
        for location in locations.as_slice() {
            if is_impl(definitions.items(), location.id) {
                traits::add_witnesses(
                    definitions.items_mut(),
                    &impls,
                    &mut Inference::new(),
                    location.id,
                );
            }
        }

        let mut checked = Crate {
            definitions,
            functions: Vec::new(),
            bodies: Vec::new(),
            rejected: Vec::new(),
        };
        for location in locations.as_slice() {
            if let ItemKind::Function(function) = location.item.kind()
                && is_written(checked.definitions.items(), location.id)
                && checked
                    .add_function(&impls, location.id, function, written.text(location.file))
                    .is_none()
            {
                checked.rejected.push(location.id);
            }
        }
        checked
    }

    #[unconfined]
    pub fn from_text(name: &str, text: &str, dependencies: &[Interface]) -> Self {
        Crate::new(&crate_loader::Crate::from_text(name, text), dependencies)
    }

    #[unconfined]
    pub fn interface(&self) -> Interface {
        Interface::new(&self.definitions, &pool::Pool::new(1))
    }

    pub fn bodies(&self) -> &[CheckedBody] {
        self.bodies.as_slice()
    }

    /// The functions that have an error.
    pub fn rejected(&self) -> &[ItemId] {
        self.rejected.as_slice()
    }

    pub fn typed_body(&self, body: &CheckedBody) -> &TypedBody {
        let bodies = self.function_of(body).bodies();
        &bodies
            .get(body.position)
            .expect("the body is this crate's")
            .1
    }

    #[unconfined]
    pub fn source(&self, body: &CheckedBody) -> Source<'_>
        ensures ranged { IsInRange result.function.now × CanStart result.function.now }
    {
        Source::new(
            self.definitions.items(),
            self.function_of(body).items(),
            self.typed_body(body).function(),
        )
    }

    #[unconfined]
    pub fn derive(&self, body: &CheckedBody, by_hand: &[Name]) -> Result<Derivation, Cause> {
        match self.typed_body(body).coroutine() {
            None => derive_function(self.source(body), &body.solution, by_hand),
            Some(it) => derive_coroutine(
                self.source(body),
                it.is_linear(),
                &body.solution,
                by_hand,
            ),
        }
    }

    fn function_of(&self, body: &CheckedBody) -> &Elaborated {
        self.functions
            .get(body.function)
            .expect("the body is this crate's")
    }

    #[unconfined]
    fn add_function(
        &mut self,
        impls: &Impls,
        id: ItemId,
        function: syntax::Function,
        text: &str,
    ) -> Option<()> {
        let (items, written) = (self.definitions.items(), function.body()?);
        let parsed = parse_body(written.as_str()).ok()?;

        let mut inference = Inference::new();
        let scope = BodyScope::new(&self.definitions, id, &mut inference.inner).expect(
            "the item is there",
        );
        let Some(solver) = Solver::new(items, impls, &mut inference, id) else {
            panic!("the items are closed");
        };
        let mut checking = typeck::Scratch::new();
        let (own, errors) = typeck::check(
            scope,
            &solver,
            &mut inference,
            &mut checking,
            syntax::Input::source(text),
            function,
            parsed.block(),
        );
        if !errors.is_empty() {
            return None;
        }

        let (scratch, tree) = (&mut elaborate::Scratch::new(), checking.tree());
        let elaborated = elaborate::elaborate(
            scratch,
            items,
            &solver,
            &mut inference,
            id,
            tree,
            own,
            syntax::Input::source(text),
        )
        .ok()?;
        for (position, solution) in solve(items, &elaborated)? {
            self.bodies.push(CheckedBody {
                function: self.functions.len(),
                position,
                solution,
            });
        }
        self.functions.push(elaborated);
        Some(())
    }
}

#[unconfined]
fn solve(items: &Items, function: &Elaborated) -> Option<Vec<(usize, Solution)>> {
    let mut bodies = Vec::new();
    for (id, body) in function.bodies() {
        bodies.push((*id, body.function()));
    }
    borrowck::solve_item(&mut Tested::new(items), function.items(), &bodies).ok()
}

fn is_impl(items: &Items, id: ItemId) -> bool {
    match items.find(id) {
        Some(item) => matches!(item.kind(), types::ItemKind::Impl(_)),
        None => false,
    }
}

fn is_written(items: &Items, function: ItemId) -> bool {
    match items.get(function).kind() {
        types::ItemKind::Function(it) => matches!(it.implementation(), Implementation::Written),
        _ => false,
    }
}
