// Modified by Anthropic, 2026-12-14

//! The names that globs bring.
//!
//! A glob brings each name that its module can see, and makes it no more visible than itself.

use super::common::Binders;
use super::{Binding, Names, Namespace, Target};
use crate::Error;
use crate::definitions::index::{Ids, or_empty, push};
use base::ItemId;
use std::collections::{HashMap, HashSet};
use types::Visibility;
use walk::{Distinct, Preorder};

#[derive(Clone, Copy)]
enum Sought<'a> {
    Name(&'a str, Namespace),
    /// An import as `_`, which nothing hides.
    Unnamed(&'a Binding),
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Meaning {
    /// An ambiguous name has none.
    target: Option<Target>,
    visibility: Visibility,
}

/// The modules that a name may come through, and what their own globs are known to bring.
#[derive(Drop)]
struct Relays {
    modules: Vec<ItemId>,
    meanings: HashMap<ItemId, Option<Meaning>>,
}

/// A module with at most this many globs has them all searched.
pub(super) const FEW_GLOBS: usize = 16;

/// Lets a module with many globs search only those that could bring a name. It may list too much.
#[derive(Drop)]
pub(super) struct GlobIndex {
    /// The widest visibility of a module's globs of another.
    opened: HashMap<(ItemId, ItemId), Visibility>,
    /// For each module, the enums and other crates' modules that it opens.
    unlisted: HashMap<ItemId, Ids>,
    /// Names are listed only once a module has many globs.
    has_names: bool,
    /// By a name's hash, the modules that let others see such a name.
    binders: HashMap<ItemId, Ids>,
    listed: HashSet<(ItemId, ItemId)>,
}

impl GlobIndex {
    pub(super) fn new() -> Self {
        GlobIndex {
            opened: HashMap::new(),
            unlisted: HashMap::new(),
            has_names: false,
            binders: HashMap::new(),
            listed: HashSet::new(),
        }
    }

    pub(super) fn forget_globs(&mut self) {
        self.opened.clear();
        self.unlisted.clear();
    }

    #[inline]
    pub(super) fn add_name(&mut self, binding: &Binding) {
        if self.has_names && binding.visibility != Visibility::Within(binding.parent) {
            let hash = ItemId::root(binding.name.as_str());
            if self.listed.insert((hash, binding.parent)) {
                push(&mut self.binders, hash, binding.parent);
            }
        }
    }

    fn add_names(&mut self, bindings: &[Binding]) {
        self.has_names = true;
        for binding in bindings {
            self.add_name(binding);
        }
    }

    fn push_opened(
        &self,
        module: ItemId,
        sources: &[ItemId],
        globs: &mut Vec<(ItemId, Visibility)>,
    ) {
        for &from in sources {
            if let Some(&visibility) = self.opened.get(&(module, from)) {
                globs.push((from, visibility));
            }
        }
    }
}

impl Names {
    pub(super) fn index_glob(&mut self, module: ItemId, from: ItemId, visibility: Visibility) {
        let earlier = self.glob_index.opened.get(&(module, from)).copied();
        let is_new = earlier.is_none();
        let widest = self.wider(earlier.unwrap_or(visibility), visibility);
        self.glob_index.opened.insert((module, from), widest);
        if is_new && self.parent(from).is_none() {
            push(&mut self.glob_index.unlisted, module, from);
        }
        if !self.glob_index.has_names && self.globs_of(module).len() > FEW_GLOBS {
            self.glob_index.add_names(self.index.own());
        }
    }

    /// Those of a module's globs that could bring a name, unless searching them all is as quick.
    fn globs_for(&self, module: ItemId, sought: Sought<'_>) -> Option<Vec<(ItemId, Visibility)>> {
        let (index, count) = (&self.glob_index, self.globs_of(module).len());
        let Sought::Name(name, _) = sought else {
            return None;
        };
        if count <= FEW_GLOBS {
            return None;
        }
        let binders = or_empty(index.binders.get(&ItemId::root(name)));
        if binders.len().saturating_add(self.reexporters.len()) >= count {
            return None;
        }

        let mut globs = Vec::new();
        index.push_opened(module, binders, &mut globs);
        index.push_opened(module, &self.reexporters, &mut globs);
        index.push_opened(module, or_empty(index.unlisted.get(&module)), &mut globs);

        // It sees the private names and globs of the modules around it.
        let mut around = self.parent(module);
        while let Some(outer) = around {
            index.push_opened(module, &[outer], &mut globs);
            around = self.parent(outer);
        }
        Some(globs)
    }

    fn some_or_all<'g>(
        &'g self,
        module: ItemId,
        some: &'g Option<Vec<(ItemId, Visibility)>>,
    ) -> &'g [(ItemId, Visibility)] {
        match some {
            Some(globs) => globs.as_slice(),
            None => self.globs_of(module),
        }
    }

    /// Whether this crate's imports can't change what the module's names mean. The library's lists
    /// of loose names can change them, while it is being resolved.
    pub(crate) fn is_fixed(&self, module: ItemId) -> bool {
        module != self.root
            && !self.modules.contains_key(&module)
            && !self.has_globs(module)
            && self.root != ItemId::root("core")
            && self.root != ItemId::root("std")
    }

    #[inline(always)]
    pub(crate) fn through_globs(
        &self,
        module: ItemId,
        name: &str,
        namespace: Namespace,
    ) -> Result<Option<(Target, Visibility)>, Error> {
        if self.has_globs(module) && self.binders_of(module, name, namespace) == Binders::Any {
            return self.search_globs(module, name, namespace);
        }
        Ok(None)
    }

    pub(super) fn search_globs(
        &self,
        module: ItemId,
        name: &str,
        namespace: Namespace,
    ) -> Result<Option<(Target, Visibility)>, Error> {
        if !self.has_globs(module) {
            return Ok(None);
        }
        match self.brought(module, Sought::Name(name, namespace)) {
            Some(it) => Ok(Some((it.target.ok_or(Error::AmbiguousName)?, it.visibility))),
            None => Ok(None),
        }
    }

    /// How visible another module's binding is in this one, if a glob brings it and nothing hides it.
    pub(crate) fn visibility_in(
        &self,
        module: ItemId,
        binding: &Binding,
    ) -> Result<Option<Visibility>, Error> {
        match self.namesake_in(module, binding)? {
            Some((target, visibility)) if target == binding.target => Ok(Some(visibility)),
            _ => Ok(None),
        }
    }

    /// What a module's globs give the name of another's binding, if nothing hides it. That may be the
    /// dialect's replacement for it.
    pub(crate) fn namesake_in(
        &self,
        module: ItemId,
        binding: &Binding,
    ) -> Result<Option<(Target, Visibility)>, Error> {
        let sought = match binding.name.as_str() {
            "_" => Sought::Unnamed(binding),
            name => Sought::Name(name, binding.namespace),
        };
        if self.own_meaning(module, sought).is_some() {
            return Ok(None);
        }

        let Some(meaning) = self.brought(module, sought) else {
            return Ok(None);
        };
        let target = meaning.target.ok_or(Error::AmbiguousName)?;
        Ok(Some((target, meaning.visibility)))
    }

    /// Adds each glob that could bring a name into the module, directly or through others.
    pub(crate) fn push_globs_into(&self, module: ItemId, globs: &mut Distinct<(ItemId, ItemId)>) {
        let mut walk = Preorder::new(module);
        while let Some(importer) = walk.next() {
            for &(from, _) in self.globs_of(importer) {
                if globs.add((importer, from)) && self.relays_to(from, importer) {
                    walk.push(from);
                }
            }
        }
    }

    /// Whether a module has a glob that this other one can see.
    pub(crate) fn relays_to(&self, module: ItemId, importer: ItemId) -> bool {
        for &(_, visibility) in self.globs_of(module) {
            if self.can_see(importer, visibility) {
                return true;
            }
        }
        false
    }

    pub(crate) fn is_at_least(&self, wider: Visibility, narrower: Visibility) -> bool {
        match narrower {
            Visibility::Public => wider == Visibility::Public,
            Visibility::Within(module) => self.can_see(module, wider),
        }
    }

    /// Globs may form a cycle, so this goes round until no meaning changes. One can only widen.
    fn brought(&self, module: ItemId, sought: Sought<'_>) -> Option<Meaning> {
        let Relays {
            modules,
            mut meanings,
        } = self.relays(module, sought);
        let mut has_changed = true;
        while has_changed {
            has_changed = false;
            for &relay in modules.iter().rev() {
                let meaning = self.gather(relay, sought, &meanings);
                has_changed |= meanings.insert(relay, meaning) != Some(meaning);
            }
        }
        self.gather(module, sought, &meanings)
    }

    fn relays(&self, module: ItemId, sought: Sought<'_>) -> Relays {
        let mut relays = Relays {
            modules: Vec::new(),
            meanings: HashMap::new(),
        };
        let (mut next, mut visited) = (Some(module), 0usize);
        while let Some(importer) = next {
            let some = self.globs_for(importer, sought);
            for &(from, _) in self.some_or_all(importer, &some) {
                if self.relays_to(from, importer)
                    && self.own_meaning(from, sought).is_none()
                    && relays.meanings.insert(from, None).is_none()
                {
                    relays.modules.push(from);
                }
            }
            next = relays.modules.get(visited).copied();
            visited = visited.saturating_add(1);
        }
        relays
    }

    /// What a module's globs bring, given what those of the modules that they open do.
    fn gather(
        &self,
        module: ItemId,
        sought: Sought<'_>,
        relayed: &HashMap<ItemId, Option<Meaning>>,
    ) -> Option<Meaning> {
        let mut found = None;
        let some = self.globs_for(module, sought);
        for &(from, most) in self.some_or_all(module, &some) {
            let offered = match relayed.get(&from) {
                Some(meaning) => *meaning,
                None => self.own_meaning(from, sought),
            };
            if let Some(mut meaning) = offered
                && self.can_see(module, meaning.visibility)
            {
                if self.is_at_least(meaning.visibility, most) {
                    meaning.visibility = most;
                }
                if let (Sought::Name(name, namespace), Some(target)) = (sought, meaning.target) {
                    meaning.target = Some(self.loosened(
                        module,
                        Some(from),
                        name,
                        namespace,
                        target,
                    ));
                }
                found = Some(self.joined(found.unwrap_or(meaning), meaning));
            }
        }
        found
    }

    fn joined(&self, first: Meaning, second: Meaning) -> Meaning {
        Meaning {
            target: if first.target == second.target {
                first.target
            } else {
                None
            },
            visibility: self.wider(first.visibility, second.visibility),
        }
    }

    fn wider(&self, first: Visibility, second: Visibility) -> Visibility {
        if self.is_at_least(first, second) {
            return first;
        }
        second
    }

    fn own_meaning(&self, module: ItemId, sought: Sought<'_>) -> Option<Meaning> {
        match sought {
            Sought::Name(name, namespace) => Some(meaning_of(self.get(module, name, namespace)?)),
            Sought::Unnamed(binding) => (binding.parent == module).then_some(meaning_of(binding)),
        }
    }
}

fn meaning_of(binding: &Binding) -> Meaning {
    Meaning {
        target: Some(binding.target),
        visibility: binding.visibility,
    }
}
