// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The way between a place and its variable.

use crate::handles::{Place, Places, Step};
use base::SmallVec;

/// How `place` is reached.
#[derive(Clone, Copy)]
pub(crate) struct Link<'a> {
    pub(crate) parent: Place<'a>,
    pub(crate) step: Step<'a>,
    pub(crate) place: Place<'a>,
}

/// Goes up from a place, and remembers the way.
#[derive(Drop)]
pub(crate) struct Climb<'a> {
    places: Places<'a>,
    top: Place<'a>,
    links: SmallVec<Link<'a>>,
}

impl<'a> Climb<'a> {
    pub(crate) fn at(places: Places<'a>, place: Place<'a>) -> Self {
        Climb {
            places,
            top: place,
            links: SmallVec::new(),
        }
    }

    pub(crate) fn to_variable(places: Places<'a>, place: Place<'a>) -> Self {
        let mut climb = Climb::at(places, place);
        while climb.up().is_some() {}
        climb
    }

    pub(crate) fn top(&self) -> Place<'a> {
        self.top
    }

    /// Gives `None` at the variable.
    pub(crate) fn up(&mut self) -> Option<Link<'a>> {
        let (parent, step) = self.places.split(self.top)?;
        let link = Link {
            parent,
            step,
            place: self.top,
        };
        self.links.push(link);
        self.top = parent;
        Some(link)
    }

    /// From the place up.
    pub(crate) fn links(&self) -> &[Link<'a>] {
        self.links.as_slice()
    }
}
