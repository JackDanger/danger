// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a `dyn`'s type says of the type that it hides, if a call of one of its methods has to open it.

ghost { from Rattle.types.specs.Internal.Hiding use IsRouteBelow };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use super::members::reached_from;
use super::{FunctionRef, Group, HeadRef, HiddenFuture, OwnerRef, PartRef, TraitRef, TypeRef};
use crate::{GhostMembers, Head, LangItem, Parameter, Part};
use base::ItemId;
use base::checked::to_u32;

/// Its witnesses are numbered, and the table is 0.
#[derive(Drop)]
pub struct Hiding<'a> {
    pub table_trait: ItemId,
    /// How many witnesses the table has as parts. It is 0 if the table is the only one.
    pub bundled: usize,
    /// Whether clauses can tell the hidden type's values apart.
    pub is_seen: bool,
    /// In the order of their witnesses.
    pub bounds: Vec<HiddenBound<'a>>,
}

#[derive(Clone, Copy)]
pub struct HiddenBound<'a> {
    pub of: TraitRef<'a>,
    pub witness: usize,
    pub route: Route,
    pub subject: Subject,
    /// `Clone` never is, since its clause equates values whose models may differ.
    pub is_seen: bool,
}

/// The type that a bound is on. Any but the hidden one belongs to the listed bound with this witness.
#[derive(Clone, Copy, PartialEq)]
pub enum Subject {
    Hidden,
    /// By its position after `Self`.
    Argument { witness: usize, position: usize },
    Associated { witness: usize, index: u32 },
}

impl Subject {
    pub fn owner(self) -> Option<usize> {
        match self {
            Subject::Hidden => None,
            Subject::Argument { witness, .. } | Subject::Associated { witness, .. } => Some(
                witness,
            ),
        }
    }

    /// Among its owner's arguments after `Self`, and then its associated types, which are a trait's first parts.
    pub fn position_in(self, owner: TraitRef<'_>) -> usize {
        // Its other parameters are `Self` and the witness.
        let arguments = owner.item().generics().parameters().len().saturating_sub(2);
        match self {
            Subject::Hidden => 0,
            Subject::Argument { position, .. } => position,
            Subject::Associated { index, .. } => {
                arguments.saturating_add(index.saturating_sub(1) as usize)
            }
        }
    }
}

/// What a `dyn` says of its bounds, besides their traits.
#[derive(Clone, Copy)]
pub struct Listing {
    pub has_open_type: bool,
    pub binds_lifetimes: bool,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Route {
    /// Its position among the `dyn`'s bounds.
    Listed(usize),
    /// A part of another witness, which may be a bound on any of that one's types. It has its trait's default members.
    Supertrait { witness: usize, index: usize },
}

/// A table whose parts are `Self` and then a witness for each bound. An upcast takes some of those.
#[derive(Drop)]
pub struct Bundle {
    pub table_trait: ItemId,
    pub count: usize,
}

impl Bundle {
    /// A `dyn` of one trait other than `Drop` has that trait's own table instead.
    pub fn of(listed: &[TraitRef<'_>]) -> Option<Self> {
        let tables = tables_among(listed);
        if let &[(_, only)] = tables.as_slice()
            && only.item().lang() != Some(LangItem::Drop)
        {
            return None;
        }
        Some(Bundle {
            table_trait: bundle_id(tables.len()),
            count: tables.len(),
        })
    }
}

impl<'a> Hiding<'a> {
    /// `listed` has the trait of each of a `dyn`'s bounds. This is `None` if a proof can't open that `dyn`.
    pub fn of(listed: &[TraitRef<'a>], listing: Listing) -> Option<Self>
        ensures {
            IfSome result
              λ it. All (λ bound. IsRouteBelow (length listed.now) bound.route) it.bounds
        }
    {
        let tables = tables_among(listed);
        let (mut opens, mut clones, mut has_members) = (listing.has_open_type, false, false);
        for &(_, of) in &tables {
            opens = opens || has_to_open(of);
            clones = clones || leads_to_clone(of);
            has_members = has_members
                || of.item().lang().is_none() && of.ghosts() != GhostMembers::Absent;
        }
        if !opens || is_plain_writer(listed) {
            return None;
        }

        let (table_trait, bundled) = match tables.as_slice() {
            &[(_, only)] => (only.id(), 0),
            _ => (bundle_id(tables.len()), tables.len()),
        };
        let mut hiding = Hiding {
            table_trait,
            bundled,
            is_seen: has_members || !clones,
            bounds: Vec::new(),
        };
        for &(position, of) in &tables {
            hiding.add(of, Route::Listed(position), Subject::Hidden);
        }

        let mut done: usize = 0;
        while let Some(outer) = hiding.bounds.get(done).copied() {
            let must_be_hidden = listing.binds_lifetimes || Group::of(outer.of).is_some();
            if !has_only_types(outer.of) || must_be_hidden && outer.subject != Subject::Hidden {
                return None;
            }
            hiding.add_supertraits(outer)?;
            done += 1;
        }
        Some(hiding)
    }

    /// Their witnesses follow those of `bounds`.
    pub fn futures(&self) -> Vec<HiddenFuture<'a>> {
        let (mut all, mut first) = (
            Vec::new(),
            self.bounds
                .len()
                .saturating_add((self.bundled > 0) as usize),
        );
        for bound in &self.bounds {
            for &it in &bound.of.awaited() {
                all.push(HiddenFuture {
                    witness: bound.witness,
                    first,
                    it,
                });
                first = first.saturating_add(4);
            }
        }
        all
    }

    /// That which this method of this witness returns.
    pub fn future_of(&self, witness: usize, method: usize) -> Option<HiddenFuture<'a>> {
        for &future in &self.futures() {
            if future.witness == witness && future.it.method == method {
                return Some(future);
            }
        }
        None
    }

    fn family(&self, witness: usize, index: usize) -> Option<usize> {
        for future in &self.futures() {
            if future.witness == witness && future.it.family.index() as usize == index {
                return Some(future.first);
            } else if future.witness == witness && future.it.bounds.index() as usize == index {
                return Some(future.first.saturating_add(1));
            }
        }
        None
    }

    /// The number of the witness that is this part of another.
    pub fn supertrait(&self, witness: usize, index: usize) -> Option<usize> {
        let route = Route::Supertrait { witness, index };
        for bound in &self.bounds {
            if bound.route == route {
                return Some(bound.witness);
            }
        }
        self.family(witness, index)
    }

    fn add(&mut self, of: TraitRef<'a>, route: Route, subject: Subject)
        ensures {
            (count : _)
            → IsRouteBelow count route
            → All (λ bound. IsRouteBelow count bound.route) self.old.bounds
            → All (λ bound. IsRouteBelow count bound.route) self.new.bounds
        }
    {
        let bound = HiddenBound {
            of,
            witness: self.bounds.len() + (self.bundled > 0) as usize,
            route,
            subject,
            is_seen: self.is_seen && !is_clone(of),
        };
        self.bounds.push(bound);
    }

    /// Each has to be on one of the trait's own types, with no other argument and no associated type.
    fn add_supertraits(&mut self, outer: HiddenBound<'a>) -> Option<()>
        ensures {
            (count : _)
            → All (λ bound. IsRouteBelow count bound.route) self.old.bounds
            → All (λ bound. IsRouteBelow count bound.route) self.new.bounds
        }
    {
        let (witness, parts) = (outer.witness, outer.of.parts());
        for (index, part) in parts.iter().enumerate() {
            if let PartRef::Witness(bound) = part
                && !bound.of.get().is_marker()
            {
                let subject = subject_of(outer, bound.ty.only_child()?)?;
                if !bound.ty.lifetimes().is_empty()
                    || has_associated_type(bound.of)
                    || outer.of.leaves_out(index)
                {
                    return None;
                }
                self.add(bound.of, Route::Supertrait { witness, index }, subject);
            }
        }
        Some(())
    }
}

impl<'a> FunctionRef<'a> {
    /// Whether it is an upcast that keeps its table, and what it says of the hidden type.
    pub fn sheds_only_markers(self) -> bool {
        let mut pointers = self.ty().children();
        let (Some(new), Some(old)) = (pointers.next(), pointers.next()) else {
            return false;
        };
        self.item().get().is_upcast()
            && new.dyn_traits().len() == old.dyn_traits().len()
            && is_plain_writer(&new.dyn_bounds()) == is_plain_writer(&old.dyn_bounds())
    }

    /// Whether a trait's method takes `self` by a reference, and names `Self` nowhere else.
    pub fn needs_only_a_table(self) -> bool {
        for (position, ty) in self.ty().children().enumerate() {
            let is_lent = position == 1
                && matches!(self.get().receiver(), Some(crate::Receiver::Reference(_)));
            if !is_lent && ty.names_self() {
                return false;
            }
        }
        self.get().receiver().is_some() && !self.finishes() && self.result_family().is_none()
    }

    /// `Future::finish` requires that a poll was ready, which a `dyn` doesn't record.
    fn finishes(self) -> bool {
        matches!(self.owner(), OwnerRef::Trait(of, _) if of.item().lang() == Some(LangItem::Future))
            && self.item().name() == "finish"
    }

    /// Whether a trait's method has this one of the trait's associated types in its signature.
    fn names_part(self, index: u32) -> bool {
        let witness = Head::Parameter(self.item().generics().inherited().saturating_sub(1));
        let mut walk = self.ty().parts();
        while let Some(ty) = walk.next() {
            if ty.head() == Head::Part(index)
                && matches!(ty.only_child(), Some(it) if it.head() == witness)
            {
                return true;
            }
        }
        false
    }

    /// Whether a `dyn` that leaves these associated types open can call it without being opened.
    pub fn is_listed(self, open: &[u32]) -> bool {
        for &index in open {
            if self.names_part(index) {
                return false;
            }
        }
        self.needs_only_a_table()
    }
}

impl<'a> TraitRef<'a> {
    /// Its plain associated types, other than these.
    pub fn open_types(self, given: &[u32]) -> Vec<u32> {
        let (parts, mut open) = (self.get().parts(), Vec::new());
        // The first part is `Self`.
        for position in 1..parts.len() {
            let index = to_u32(position);
            if matches!(parts.get(position), Some(Part::Type(_))) && !given.contains(&index) {
                open.push(index);
            }
        }
        open
    }
}

impl<'a> TypeRef<'a> {
    /// The traits of the `dyn` behind this pointer.
    pub fn dyn_bounds(self) -> Vec<TraitRef<'a>> {
        let mut traits = Vec::new();
        for object in self.children() {
            for bound in object.children() {
                if let HeadRef::Bound { of, .. } = bound.head_ref() {
                    traits.push(of);
                }
            }
        }
        traits
    }

    /// The same, without its markers.
    pub fn dyn_traits(self) -> Vec<TraitRef<'a>> {
        let mut traits = self.dyn_bounds();
        traits.retain(|of| !of.get().is_marker());
        traits
    }

    /// In a trait or one of its methods. `Self::Item` doesn't count.
    pub fn names_self(self) -> bool {
        let mut pending = vec![self];
        while let Some(ty) = pending.pop() {
            if ty.head() == Head::Parameter(0) {
                return true;
            }
            for child in ty.children() {
                pending.push(child);
            }
        }
        false
    }
}

/// `written` is in the header of `outer`'s trait.
fn subject_of(outer: HiddenBound<'_>, written: TypeRef<'_>) -> Option<Subject> {
    let witness = outer.witness;
    match written.head() {
        Head::Parameter(0) => Some(outer.subject),
        Head::Parameter(index) => Some(Subject::Argument {
            witness,
            position: index.checked_sub(1)? as usize,
        }),
        Head::Part(index) => match written.only_child()?.head() {
            Head::Parameter(_) => Some(Subject::Associated { witness, index }),
            _ => None,
        },
        _ => None,
    }
}

/// Each trait that isn't a marker, with its position. `Drop` is first, as it is in a table.
fn tables_among<'a>(listed: &[TraitRef<'a>]) -> Vec<(usize, TraitRef<'a>)>
    ensures { All (λ it. it.0 < length listed.now) result }
{
    let (mut tables, mut others) = (Vec::new(), Vec::new());
    for position in 0..listed.len() {
        let of = listed[position];
        if of.item().lang() == Some(LangItem::Drop) {
            tables.push((position, of));
        } else if !of.get().is_marker() {
            others.push((position, of));
        }
    }
    tables.append(&mut others);
    tables
}

/// Whether it has no lifetime, constant or generic associated type, besides its methods' futures.
fn has_only_types(of: TraitRef<'_>) -> bool {
    let generics = of.item().generics();
    for parameter in generics.parameters() {
        if matches!(parameter, Parameter::Const(_)) {
            return false;
        }
    }
    for index in 0..to_u32(of.get().parts().len()) {
        if of.family(index).is_some() && of.awaited_at(index).is_none() {
            return false;
        }
    }
    generics.lifetimes().is_empty()
}

fn has_associated_type(of: TraitRef<'_>) -> bool {
    // The first part is `Self`.
    let parts = of.get().parts();
    for index in 1..parts.len() {
        if matches!(parts.get(index), Some(Part::Type(_))) {
            return true;
        }
    }
    false
}

fn has_to_open(of: TraitRef<'_>) -> bool {
    for method in &of.methods() {
        if method.get().receiver().is_some() && !method.needs_only_a_table() && !method.finishes() {
            return true;
        }
    }

    for inherited in reached_from(vec![of]) {
        if !inherited.awaited().is_empty() {
            return true;
        }
    }

    // These are in no table, and are generic over `Self`.
    !of.get().final_methods().is_empty()
}

/// Whether it lists `fmt::Write` and at most `Drop`, `Send` and `Sync`. The final method then runs on the pointer.
fn is_plain_writer(listed: &[TraitRef<'_>]) -> bool {
    let mut writes = false;
    for of in listed {
        match of.item().lang() {
            Some(LangItem::FmtWrite) => writes = true,
            Some(LangItem::Drop | LangItem::Send | LangItem::Sync) => {}
            _ => return false,
        }
    }
    writes
}

fn leads_to_clone(first: TraitRef<'_>) -> bool {
    for of in reached_from(vec![first]) {
        if is_clone(of) {
            return true;
        }
    }
    false
}

fn is_clone(of: TraitRef<'_>) -> bool {
    of.item().lang() == Some(LangItem::Clone)
}

fn bundle_id(count: usize) -> ItemId {
    // The first is for `Self`.
    let mut id = ItemId::root("{bundle}").child("_");
    for _ in 0..count {
        id = id.child("_");
    }
    id
}
