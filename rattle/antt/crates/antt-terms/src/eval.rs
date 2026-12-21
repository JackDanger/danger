// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a task that walks terms may read.

use crate::published::{Carried, Items, View};
use crate::syntax::Terms;
use crate::value::Store;

#[derive(Clone)]
pub struct Ev<'g, 'v> {
    view: &'g View<'g>,
    brand: std::marker::PhantomData<fn(&'v ()) -> &'v ()>,
}

impl<'g, 'v> Ev<'g, 'v> {
    pub(crate) fn over(view: &'g View<'g>, st: &Store<'v>) -> Ev<'g, 'v> {
        assert!(
            st.task.session() == view.token.id(),
            "a task of one session over the items of another"
        );
        let brand = std::marker::PhantomData;
        Ev { view, brand }
    }

    pub fn terms(&self) -> &'g Terms {
        self.view.terms
    }

    pub fn items(&self) -> Items<'g> {
        self.view.items
    }

    /// [`crate::Globals::carrying`].
    pub fn carried(&self) -> Option<&'g Carried> {
        self.view.items.tables.carried.as_deref()
    }
}
