// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Moving a type into binders and out of them.

ghost { from Rattle.types.specs.Known use AddsNothing };
ghost { from Rattle.types.specs.Table use Has };

use super::shift_lifetime;
use crate::terms::binders::binders_inside;
use base::SmallVec;
use types::proved::Inference;
use types::{Lifetime, Ty};
use walk::{Postorder, Step};

/// A change to the binders around a type.
#[derive(Clone, Copy)]
pub(crate) enum Rebinding<'a> {
    /// There are this many more.
    Add(u32),
    /// The innermost one is gone. These replace its first lifetimes, and the rest are inferred.
    Remove(&'a [Lifetime]),
    /// The innermost one is gone, and the type has none of its lifetimes. A witness in it keeps those of
    /// its own bound's `for<..>`.
    Leave,
    /// The innermost one's lifetimes are declared, and numbered from this.
    Declare(u32),
    /// The innermost one's lifetimes move to the type's own binder, which has none.
    Merge,
}

impl Rebinding<'_> {
    /// Rebinds a type that is already under `own` binders of its own.
    pub(crate) fn apply(self, types: &mut Inference, ty: Ty, own: u32) -> Ty
        requires { Has types.old.table ty }
        ensures keeps { AddsNothing types.old.table types.new.table }
        ensures has { Has types.new.table result }
    {
        if self.shares(types, ty) {
            return ty;
        }

        let mut walk = Postorder::new((ty, (types.head(ty), own)));
        loop {
            match walk.step() {
                Step::Enter((part, (_, outside))) => {
                    if self.shares(types, part) {
                        walk.finish(part);
                        continue;
                    }
                    let (head, children) = types.node(part);
                    match binders_inside(head, outside) {
                        Some(inner) => {
                            walk.open_with((part, (head, inner)), children, (head, inner))
                        }
                        None => walk.finish(part),
                    }
                }
                Step::Leave((part, (head, inner))) => {
                    let lifetimes = self.apply_to_lifetimes(types.lifetimes(part), inner);
                    let copy = types.remake(part, head, lifetimes.as_slice(), walk.results());
                    walk.finish(copy);
                }
                Step::Done => return walk.result(),
            }
        }
    }

    /// Whether the copy uses this part as it is.
    fn shares(self, types: &mut Inference, part: Ty) -> bool
        requires { Has types.old.table part }
        ensures { types.new ≡ types.old }
    {
        if matches!(self, Rebinding::Add(_))
            && types.children(part).is_empty()
            && types.lifetimes(part).is_empty()
        {
            return true;
        }
        types.find_plain(part);
        types.share_if_plain(part)
    }

    pub(crate) fn apply_to_lifetimes(self, lifetimes: &[Lifetime], own: u32) -> SmallVec<Lifetime> {
        let mut moved = SmallVec::new();
        for &lifetime in lifetimes {
            moved.push(self.apply_to_lifetime(lifetime, own));
        }
        moved
    }

    pub(crate) fn apply_to_lifetime(self, lifetime: Lifetime, own: u32) -> Lifetime {
        let Lifetime::HigherRanked { depth, index } = lifetime else {
            return lifetime;
        };
        match self {
            Rebinding::Add(by) => shift_lifetime(lifetime, by, own),
            Rebinding::Remove(_) | Rebinding::Leave if depth > own => Lifetime::HigherRanked {
                depth: depth - 1,
                index,
            },
            Rebinding::Remove(given) if depth == own => match given.get(index as usize) {
                Some(value) => value.under(own),
                None => Lifetime::Inferred,
            },
            Rebinding::Merge if depth >= own => Lifetime::HigherRanked {
                depth: depth.saturating_sub(1),
                index,
            },
            Rebinding::Declare(first) if depth == own => {
                Lifetime::Declared(first.saturating_add(index))
            }
            _ => lifetime,
        }
    }
}
