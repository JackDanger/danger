// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which lists of levels each function's uses have.

use crate::levels::{self, Asked, Instance, levels_of};
use crate::{Group, Groups, Plan, Planned, at_levels, instances};
use antt::Term;
use base::{ItemId, checked};
use quote::quote_id;
use statements::list;
use std::collections::{BTreeMap, BTreeSet};
use types::{ClosedItems, HeadRef, ItemRef, KindRef, Level, Origin, Owner};

/// Lists of levels for one callee, each with its number.
pub(crate) type Numbered = Vec<(u64, Vec<Level>)>;

impl<'a> Plan<'a> {
    /// How many further levels an item has.
    pub fn level_count(&self, id: ItemId) -> usize {
        match self.items.find(id) {
            Some(item) => item.generics().levels().len(),
            None => 0,
        }
    }

    /// The instance that its crate's theorem has even if nothing uses it. It is at the logic's level, if
    /// the bounds allow that.
    pub fn first_instance(&self, id: ItemId) -> Option<Instance> {
        if self.fits_at_logic(id) {
            Some(Instance::LOGIC)
        } else {
            levels::least_instance(self.items.find(id)?.generics())
        }
    }

    fn fits_at_logic(&self, id: ItemId) -> bool {
        match self.items.find(id) {
            Some(item) => levels::fits_at_logic(item.generics()),
            None => true,
        }
    }

    /// The number of the use of `callee` at these levels, among the caller's.
    pub fn number_of(&self, caller: &Planned, callee: ItemId, levels: &[Level]) -> Option<u64> {
        for (number, own) in &self.numbered(caller, callee, None) {
            if own.as_slice() == levels {
                return Some(*number);
            }
        }
        None
    }

    /// As the caller's goals number them, or as the link does for this instance of the caller.
    pub(crate) fn numbered(
        &self,
        caller: &Planned,
        callee: ItemId,
        linked: Option<Instance>,
    ) -> Numbered {
        if self.level_count(callee) == 0 {
            vec![(0, Vec::new())]
        } else {
            numbered(caller.asked(), callee, linked)
        }
    }

    /// What a static's proof or a law may use.
    pub(crate) fn at_logic(&self, id: ItemId) -> Numbered {
        if self.fits_at_logic(id) {
            self.only(id, Instance::LOGIC)
        } else {
            Vec::new()
        }
    }

    pub(crate) fn only(&self, id: ItemId, instance: Instance) -> Numbered {
        vec![(instance.number(), instance.levels(self.level_count(id)))]
    }

    /// `named` has the items that the function's body names with levels. An impl stands for its methods,
    /// and any other function is at the logic's level. An opaque type comes with each of its functions.
    pub(crate) fn find_asked(
        &self,
        function: ItemId,
        named: &[Asked],
        reached: &[ItemId],
    ) -> Vec<Asked> {
        let mut all = Vec::new();
        for &item in reached {
            if self.level_count(item) == 0 || self.callee(item).is_none() {
                continue;
            }

            let before = all.len();
            for it in named {
                if let Some(levels) = self.levels_through(it, item) {
                    push_if_new(&mut all, Asked { item, levels });
                }
            }
            if all.len() == before {
                for (_, levels) in self.at_logic(item) {
                    all.push(Asked { item, levels });
                }
            }
        }

        let mut types = all.clone();
        types.extend_from_slice(named);
        types.append(&mut self.types_of(function, reached));
        self.add_types(types, reached, &mut all);
        all
    }

    /// The types whose levels follow from the headers.
    fn types_of(&self, function: ItemId, reached: &[ItemId]) -> Vec<Asked> {
        let own = own_levels(self.level_count(function));
        let mut types = vec![Asked {
            item: function,
            levels: own.clone(),
        }];
        if let Some(item) = self.closed.find(function) {
            types.append(&mut with_levels_in(item));
        }
        for &item in reached {
            if self.level_count(item) == 0 {
                if let Some(fields) = self.fields_with_levels.get(&item) {
                    types.extend_from_slice(fields);
                }
            } else if self.closure(item).is_some() {
                let levels = own.clone();
                types.push(Asked { item, levels });
            }
        }
        types
    }

    /// Adds the types among these, the opaque types that they belong to, and their fields' types.
    fn add_types(&self, mut pending: Vec<Asked>, reached: &[ItemId], all: &mut Vec<Asked>) {
        pending.reverse();
        while let Some(Asked { item, levels }) = pending.pop() {
            let item = match self.opaque_id_of(item) {
                Some(opaque) => opaque,
                None if self.is_known_type(item) && reached.contains(&item) => item,
                None => continue,
            };
            let arguments: Vec<Option<Level>> = levels.iter().map(|it| Some(*it)).collect();
            if levels.is_empty() || !push_if_new(all, Asked { item, levels }) {
                continue;
            }

            for field in self.fields_with_levels.get(&item).into_iter().flatten() {
                let at = field.levels.iter().map(|it| it.at(&arguments, None));
                if let Some(levels) = at.collect::<Option<Vec<Level>>>() {
                    let item = field.item;
                    pending.push(Asked { item, levels });
                }
            }
        }

        for &item in reached {
            if self.is_known_type(item) && !all.iter().any(|it| it.item == item) {
                for (_, levels) in self.at_logic(item) {
                    all.push(Asked { item, levels });
                }
            }
        }
    }

    /// Whether it is a type with further levels that says what it owns.
    pub fn has_meaning(&self, id: ItemId) -> bool {
        self.level_count(id) > 0 && self.ownership(id).is_some()
    }

    /// The same, or another crate's hidden type, which says only when it is `Send` and `Sync`.
    fn is_known_type(&self, id: ItemId) -> bool {
        self.has_meaning(id) || self.level_count(id) > 0 && self.has_rule(id)
    }

    /// The types with further levels that a static's proof or a type's laws use.
    pub fn asked_beside(&self, subject: ItemId) -> Vec<Asked> {
        let mut all = self.find_asked(subject, &[], &self.reached_from(vec![subject]));
        all.retain(|it| it.item != subject && self.is_known_type(it.item));
        all
    }

    /// What these types own, and their markers. With no instance, they are at any levels.
    pub fn meanings(&self, asked: &[Asked], linked: Option<Instance>) -> Groups {
        self.keyed_meanings(asked, linked, false)
    }

    /// The same for a proof that looks them up.
    pub fn meanings_with_keys(&self, asked: &[Asked]) -> Groups {
        self.keyed_meanings(asked, None, true)
    }

    fn keyed_meanings(&self, asked: &[Asked], linked: Option<Instance>, is_keyed: bool) -> Groups {
        let (mut groups, mut seen) = (Vec::new(), BTreeSet::new());
        for it in asked {
            if !self.is_known_type(it.item) || !seen.insert(it.item) {
                continue;
            }

            let lists = numbered(asked, it.item, linked);
            let is_local = is_keyed && lists.iter().any(|it| levels::names_a_parameter(&it.1));

            for (number, levels) in lists {
                for (group, mut uses) in self.meaning(it.item, number, &levels) {
                    if is_local && !matches!(group, Group::Held(..)) {
                        uses = each_locally(it.item, number, uses);
                    }
                    groups.push((group, uses));
                }
            }
        }
        groups
    }

    fn meaning(&self, ty: ItemId, number: u64, levels: &[Level]) -> Groups {
        let mut groups = Vec::new();
        if self.is_unstated(ty) {
            self.add_rule(ty, number, levels, &mut groups);
            return groups;
        }

        if let Some(ownership) = self.ownership(ty) {
            let only = list(vec![at_levels(ownership, levels)]);
            groups.push((Group::Owned(ty, number), only));
        }
        if let Some(uses) = self.built_in_markers(ty, levels) {
            groups.push((Group::Marker(ty, number), uses));
        }
        if let Some(markers) = self.markers.get(&ty) {
            markers.add_groups(number, levels, &mut groups);
        }
        self.add_rule(ty, number, levels, &mut groups);
        groups
    }

    /// The levels that `named` gives the function, if it is that function or an impl that has it.
    fn levels_through(&self, named: &Asked, function: ItemId) -> Option<Vec<Level>> {
        if named.item == function {
            return Some(named.levels.clone());
        }
        let KindRef::Impl(implementation) = self.closed.find(named.item)?.kind() else {
            return None;
        };

        match self.callee(function)?.function.get().owner() {
            Owner::Impl(owner) if owner == named.item => Some(named.levels.clone()),
            Owner::Trait(owner, _) if implementation.trait_of()?.id() == owner => {
                let bound = implementation.implements()?;
                let arguments: Vec<Option<Level>> = named
                    .levels
                    .iter()
                    .map(|it| Some(*it))
                    .collect();
                let mut levels = Vec::new();
                for index in 0..checked::to_u32(self.level_count(function)) {
                    levels.push(bound.level(index).at(&arguments, None)?);
                }
                Some(levels)
            }
            _ => None,
        }
    }
}

/// What `locally` takes for the list of a type's levels that has this number.
pub fn local_key(ty: ItemId, number: u64) -> Term {
    instances("key_for_list")
        .apply(quote_id(ty))
        .apply(Term::Number(number))
}

fn each_locally(ty: ItemId, number: u64, uses: Term) -> Term {
    instances("each_locally")
        .apply(local_key(ty, number))
        .apply(uses)
}

fn numbered(asked: &[Asked], item: ItemId, linked: Option<Instance>) -> Numbered {
    let mut all = Numbered::new();
    for it in asked.iter().filter(|it| it.item == item) {
        match linked {
            None => all.push((all.len() as u64, it.levels.clone())),
            Some(own) => {
                if let Some(instance) = own.of_callee(&it.levels)
                    && !all.iter().any(|known| known.0 == instance.number())
                {
                    all.push((instance.number(), instance.levels(it.levels.len())));
                }
            }
        }
    }
    all
}

fn push_if_new(all: &mut Vec<Asked>, asked: Asked) -> bool {
    let is_same = |it: &Asked| it.item == asked.item && it.levels == asked.levels;
    let is_new = !all.iter().any(is_same);
    if is_new {
        all.push(asked);
    }
    is_new
}

/// For each type whose fields have any.
pub(crate) fn find_fields_with_levels(items: ClosedItems<'_>) -> BTreeMap<ItemId, Vec<Asked>> {
    let mut all = BTreeMap::new();
    for item in items.all() {
        if let KindRef::Type(_) = item.kind() {
            let fields = with_levels_in(item);
            if !fields.is_empty() {
                all.insert(item.id(), fields);
            }
        }
    }
    all
}

/// The types with further levels in an item's header. A closure or the item's own opaque type has the
/// item's levels.
fn with_levels_in(item: ItemRef<'_>) -> Vec<Asked> {
    let own = statements::opaque_type_of(item).map(|it| it.id());
    let mut all = Vec::new();
    for ty in item.types() {
        let HeadRef::Named(named) = ty.head_ref() else {
            continue;
        };
        let count = named.item().generics().levels().len();
        let levels = if matches!(named.get().origin(), Origin::Closure(_))
            && !named.item().is_public()
            || own == Some(named.id())
        {
            own_levels(count)
        } else {
            levels_of(ty)
        };
        if count > 0 {
            let item = named.id();
            all.push(Asked { item, levels });
        }
    }
    all
}

fn own_levels(count: usize) -> Vec<Level> {
    (0..checked::to_u32(count))
        .filter_map(|it| Level::declared(it))
        .collect()
}
