// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type takes the ghost parameters of the types in its fields, and a trait those in its methods' headers.

use super::{DataRef, HeadRef, ItemRef, KindRef, ParameterRef, PartRef, TraitRef, TypeRef};
use crate::Head;

impl<'a> DataRef<'a> {
    /// Each type whose ghost parameters this one takes, with their names. It is none if a field names one
    /// that is generic, since each use of that has its own, or one that its crate doesn't show.
    pub fn ghost_sources(self) -> Option<Vec<(DataRef<'a>, Vec<&'a str>)>> {
        let mut search = Search::new();
        if !search.add_type(self) {
            return None;
        }

        let mut sources = Vec::new();
        for source in search.finish() {
            let mut names = Vec::new();
            for (_, name) in source.get().ghost_parameters() {
                names.push(name.as_str());
            }
            sources.push((source, names));
        }
        Some(sources)
    }

    pub fn takes_ghosts(self) -> bool {
        !matches!(&self.ghost_sources(), Some(sources) if sources.is_empty())
    }
}

impl<'a> TraitRef<'a> {
    /// Each type whose ghost parameters it takes, through the other traits that it mentions too. It leaves out
    /// a generic one, so a trait that names one isn't stated.
    pub fn ghost_sources(self) -> Vec<DataRef<'a>> {
        let mut search = Search::new();
        search.add_trait(self);

        // Traits that mention each other take them in one order.
        let mut sources = search.finish();
        sources.sort_by_key(|it| it.id());
        sources
    }
}

#[derive(Drop)]
struct Search<'a> {
    sources: Vec<DataRef<'a>>,
    traits: Vec<TraitRef<'a>>,
}

impl<'a> Search<'a> {
    fn new() -> Self {
        Search {
            sources: Vec::new(),
            traits: Vec::new(),
        }
    }

    fn finish(mut self) -> Vec<DataRef<'a>> {
        let mut next = 0usize;
        while let Some(of) = self.traits.get(next).copied() {
            self.search_trait(of);
            next = next.saturating_add(1);
        }
        self.sources
    }

    /// Whether it could add all that the type lists.
    fn add_type(&mut self, ty: DataRef<'a>) -> bool {
        for (id, name) in ty.get().ghost_parameters() {
            match ty.item().items().find(*id).map(|it| it.kind()) {
                Some(KindRef::Type(source)) if *id == ty.id() || !is_generic(source) => {
                    self.add_source(source)
                }
                Some(KindRef::Trait(of)) => self.add_trait(of),
                // Another crate's private trait, which has none as far as this one can tell.
                None if name.as_str().is_empty() => {}
                _ => return false,
            }
        }
        true
    }

    fn add_source(&mut self, source: DataRef<'a>) {
        if !self.sources.iter().any(|it| it.id() == source.id()) {
            self.sources.push(source);
        }
    }

    /// The library's traits mention no such type, and most bounds reach hundreds of their methods.
    fn add_trait(&mut self, of: TraitRef<'a>) {
        if !of.item().get().is_in_library() && !self.traits.iter().any(|it| it.id() == of.id()) {
            self.traits.push(of);
        }
    }

    fn search_trait(&mut self, of: TraitRef<'a>) {
        self.search_bounds(of.item());
        for part in of.parts() {
            match part {
                PartRef::Witness(bound) => self.search_type(bound.ty),
                PartRef::Family(family) => self.add_trait(family.as_trait()),
                PartRef::Type(_) => {}
            }
        }
        for method in of.methods() {
            self.search_type(method.ty());
            self.search_bounds(method.item());
        }
    }

    fn search_bounds(&mut self, item: ItemRef<'a>) {
        for parameter in item.parameters() {
            if let ParameterRef::Witness(bound) = parameter {
                self.search_type(bound.ty);
            }
        }
    }

    fn search_type(&mut self, root: TypeRef<'a>) {
        let mut walk = root.parts();
        while let Some(ty) = walk.next() {
            match ty.head_ref() {
                // A raw pointer's name in the logic has nothing of its target.
                HeadRef::Plain(Head::Pointer { .. }) => walk.skip_children(),
                HeadRef::Bound { of, .. } if of.get().is_marker() => walk.skip_children(),
                HeadRef::Bound { of, .. } => self.add_trait(of),
                HeadRef::Named(it) if it.get().has_ghost_parameters() && is_generic(it) => {}
                HeadRef::Named(it) => {
                    self.add_type(it);
                }
                _ => {}
            }
        }
    }
}

fn is_generic(ty: DataRef<'_>) -> bool {
    let generics = ty.item().generics();
    !generics.parameters().is_empty()
        || !generics.lifetimes().is_empty()
        || !generics.levels().is_empty()
}
