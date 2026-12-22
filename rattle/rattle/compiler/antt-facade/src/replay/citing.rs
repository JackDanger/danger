// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A definition's levels, and the items that it cites at them.

use std::ptr;
use std::rc::Rc;

use antt_elab::ast::BinderKind;
use antt_elab::ast::GlobalId;
use antt_elab::ast::Passes;
use antt_elab::build::ArgPat;
use antt_elab::build::Argument;
use antt_elab::build::Bind;
use antt_elab::build::Group;
use antt_elab::build::Level;
use antt_elab::build::Node;
use antt_elab::build::Pat;
use antt_elab::build::Var;
use antt_elab::names::Name;
use antt_elab::names::NameRef;
use antt_elab::plugin::Refusal;
use antt_elab::scope::GlobalKind;
use antt_elab::span::Span;
use antt_terms::level;

use super::LEVEL;
use super::Replay;
use super::name;
use crate::HOST;
use crate::floors::Floor;
use crate::levels;
use crate::module::Definition;
use crate::module::numbers_module;
use crate::project::Path;
use crate::report::UNDEFINED;
use crate::term::Term;

/// What a cited name stands for, wherever in the module it is.
pub(super) struct Found<'m> {
    id: GlobalId,
    /// Constructors may share a name.
    all: Vec<GlobalId>,
    is_constructor: bool,
    is_imported: bool,
    is_in_folder: bool,
    is_authors: bool,
    /// See [`Replay::exported_at`].
    fixed: Passes,
    floor: Option<&'m Floor>,
}

impl<'m, 't> Replay<'m, '_, '_, 't> {
    /// A definition with further levels takes them first, so that the bound on the logic's can name them.
    pub(super) fn new_group(
        &mut self,
        own: Option<NameRef<'t>>,
        at: Span,
    ) -> Result<Group<'t>, Refusal> {
        self.scope.locals.clear();
        self.generics.clear();
        self.numbers.clear();
        let block = self.block.as_ref();
        let block = block.filter(|_| !self.signature.has_no_instance);
        if !self.module.has_level || self.signature.has_no_level {
            return Ok(self.filling.builder().group(&[], &[]));
        } else if let Some((logic, line)) = &self.line {
            let levels = Vec::from_iter([*logic].into_iter().chain(own));
            let around = Vec::from_iter([line].into_iter().chain(block));
            return Ok(self.filling.builder().group(&levels, &around));
        }

        let mut levels = Vec::new();
        for parameter in &self.signature.further {
            levels.push(self.names.given(&name(&parameter.name, at)?, HOST, at)?);
        }
        levels.push(self.names.given(&name(LEVEL, at)?, HOST, at)?);
        levels.extend(own);

        let mut group = self.filling.builder().group(&levels, block.as_slice());
        let bounds = self.signature.further.iter().map(|it| &it.least);
        for (index, least) in bounds.chain([&self.signature.least]).enumerate() {
            if *least != levels::Level::default() {
                let least = self.level(&mut group, least, at)?;
                group.level_at_least(index as u32, least, at);
            }
        }
        Ok(group)
    }

    /// The number of the logic's level among the definition's.
    pub(super) fn logic(&self) -> u32 {
        self.signature.further.len() as u32
    }

    pub(super) fn level(
        &self,
        group: &mut Group<'t>,
        level: &levels::Level,
        at: Span,
    ) -> Result<Level, Refusal> {
        if level.is_blank {
            return Ok(Level::blank());
        }
        if level.above_further.keys().any(|&index| index >= self.logic()) {
            let message = "a compiler bug named a level that this definition doesn't take";
            return Err(Refusal::new(at, message.to_string()));
        }

        let logic = level.above_logic.map(|steps| (self.logic(), steps));
        let further = level
            .above_further
            .iter()
            .map(|(&index, &steps)| (index, steps));

        let mut joined = Level::num(level.constant);
        for (index, steps) in further.chain(logic) {
            let above = group.level_plus(Level::param(index), steps.into(), at);
            joined = group.level_max(joined, above, at);
        }
        Ok(joined)
    }

    pub(super) fn own_level(&self) -> Passes {
        let logic = level::LevelParam(self.logic());
        Passes::new(vec![Some(level::Level::param(logic, 0))])
    }

    pub(super) fn needs_level(&self, item: GlobalId) -> bool {
        self.module.has_level && self.filling.levels_taken(item) == 1
    }

    pub(super) fn bind_numbers(
        &mut self,
        group: &mut Group<'t>,
        definition: &Definition,
        at: Span,
    ) -> Result<Vec<Bind<'t>>, Refusal> {
        let mut binders = Vec::new();
        for (index, spelling) in &definition.numbers {
            binders.push(Bind::Named {
                ty: self.global(group, &numbers_module(), "ℕ", at)?,
                name: self.bind_number(*index, spelling, at)?,
                kind: BinderKind::Implicit,
            });
        }
        Ok(binders)
    }

    pub(super) fn number_patterns(
        &mut self,
        definition: &Definition,
        at: Span,
    ) -> Result<Vec<ArgPat<'t>>, Refusal> {
        let mut patterns = Vec::new();
        for (index, spelling) in &definition.numbers {
            let field = self.names.given(&name(spelling, at)?, HOST, at)?;
            let variable = self.bind_number(*index, spelling, at)?;
            patterns.push(ArgPat::named(field, Pat::var(variable)));
        }
        Ok(patterns)
    }

    fn bind_number(&mut self, index: u32, spelling: &str, at: Span) -> Result<Var<'t>, Refusal> {
        let var = Var::given(&mut self.names, &name(spelling, at)?, HOST, at)?;
        self.numbers.insert(index, var);
        Ok(var)
    }

    pub(super) fn level_number(
        &mut self,
        group: &mut Group<'t>,
        level: &levels::Level,
        at: Span,
    ) -> Result<Node, Refusal> {
        let refuse = |message: &str| Err(Refusal::new(at, message.to_string()));
        match level.above_logic {
            Some(0) => return Ok(group.numeral_of(0, at)),
            Some(_) => return refuse("no type is above the logic's level"),
            None => {}
        }

        let mut parts = Vec::new();
        for (index, &steps) in &level.above_further {
            let Some(var) = self.numbers.get(index) else {
                return refuse("a compiler bug left a level without its number");
            };
            let (number, steps) = (group.local(*var, at), u128::from(steps));
            parts.push(if steps == 0 {
                number
            } else {
                let plus = self.global(group, &numbers_module(), "◌+◌", at)?;
                let steps = group.numeral_of(steps, at);
                apply_to_both(group, plus, number, steps, at)
            });
        }
        if level.above_further.values().all(|&it| it < level.constant) {
            parts.push(group.numeral_of(u128::from(level.constant) + 1, at));
        }

        let mut parts = parts.into_iter();
        let mut greatest = parts.next().expect("a level has a part");
        for part in parts {
            let Some((module, item)) = &self.module.greater_number else {
                return refuse("nothing says how to number the greater of two levels");
            };
            let greater = self.global(group, module, item, at)?;
            greatest = apply_to_both(group, greater, greatest, part, at);
        }
        Ok(greatest)
    }

    pub(super) fn global(
        &mut self,
        group: &mut Group<'t>,
        module: &Path,
        item: &str,
        at: Span,
    ) -> Result<Node, Refusal> {
        if let Some(sibling) = self.sibling(module, item) {
            return Ok(group.sibling(sibling, at));
        }
        let found = self.look_up(module, item, at)?;
        self.cite(group, &found, None, at)
    }

    /// The same for a node of this module, whose item is looked up only once.
    pub(super) fn global_at(
        &mut self,
        group: &mut Group<'t>,
        node: &Term,
        (module, item): (&Path, &str),
        written: Option<&Vec<levels::Level>>,
        at: Span,
    ) -> Result<Node, Refusal> {
        if let Some(sibling) = self.sibling(module, item) {
            return Ok(group.sibling(sibling, at));
        }
        if let Some(found) = self.found.get(&ptr::from_ref(node)).cloned() {
            return self.cite(group, &found, written, at);
        }

        let found = Rc::new(self.look_up(module, item, at)?);
        // A later constructor of this module may share an earlier one's name.
        if found.is_imported || !found.is_constructor {
            self.found.insert(ptr::from_ref(node), found.clone());
        }
        self.cite(group, &found, written, at)
    }

    fn sibling(&self, module: &Path, item: &str) -> Option<NameRef<'t>> {
        let sibling = self.cycle.get(item)?;
        (*module == self.module.path).then_some(*sibling)
    }

    fn look_up(&mut self, module: &Path, item: &str, at: Span) -> Result<Found<'m>, Refusal> {
        let (id, all) = self.find(module, item, at)?;
        let kind = self.filling.global(id).map(|it| &it.kind);
        let is_constructor = matches!(kind, Some(GlobalKind::Con { .. }));
        let own = self.module;
        Ok(Found {
            id,
            all,
            is_constructor,
            is_imported: self.import_of(module, item).is_some(),
            is_in_folder: own.folders.contains(module),
            is_authors: own.authors.contains(module),
            fixed: self.exported_at(module, &name(item, at)?),
            floor: own.cited_floors.get(&(module.clone(), item.to_string())),
        })
    }

    fn cite(
        &mut self,
        group: &mut Group<'t>,
        found: &Found<'m>,
        written: Option<&Vec<levels::Level>>,
        at: Span,
    ) -> Result<Node, Refusal> {
        let (id, fixed) = (found.id, &found.fixed);
        if found.is_constructor {
            return Ok(group.constructor_ref(found.all.clone(), at));
        }

        // An item that takes only its line's level may be given another than the logic's.
        if let Some([only]) = written.map(Vec::as_slice)
            && found.is_in_folder
            && self.needs_level(id)
            && self.own_levels(id) == 0
        {
            let (head, level) = (group.global(id, at), self.level(group, only, at)?);
            return Ok(group.app(head, Argument::Levels(vec![level]), at));
        }

        let is_beside = !found.is_imported && self.signature.further.is_empty();
        let head = if !fixed.is_empty() && self.filling.levels_taken(id) > 0 {
            group.global_at(id, fixed.at((1, 0), &self.own_level()), at)
        } else if !is_beside && self.needs_level(id) {
            group.global_at(id, self.own_level(), at)
        } else {
            group.global(id, at)
        };

        let further = self.further_levels(found, written);
        if further.is_empty() {
            return self.pass_numbers(group, head, found, &further, at);
        }
        let passed = further.iter().map(|it| self.level(group, it, at));
        let mut passed = passed.collect::<Result<Vec<_>, _>>()?;
        let is_complete = self.own_levels(id) == passed.len();
        if !self.needs_level(id) && !is_complete {
            passed.push(Level::param(self.logic()));
        }
        passed.extend((passed.len()..self.own_levels(id)).map(|_| Level::blank()));
        let applied = group.app(head, Argument::Levels(passed), at);
        self.pass_numbers(group, applied, found, &further, at)
    }

    /// An author's item takes the number of its level `m` if it has an implicit argument `m-number`.
    fn pass_numbers(
        &mut self,
        group: &mut Group<'t>,
        mut cited: Node,
        found: &Found<'m>,
        further: &[levels::Level],
        at: Span,
    ) -> Result<Node, Refusal> {
        let (id, mut taken) = (found.id, Vec::new());
        if found.is_authors {
            let names = self.filling.level_names(id).unwrap_or_default();
            let own = &names[names.len() - self.own_levels(id)..];
            let binders = self.filling.implicit_arguments(id).unwrap_or_default();
            for binder in binders.iter().flatten().filter(|it| !it.instance) {
                let Some(level) = binder.name.strip_suffix("-number") else {
                    continue;
                };
                let given = own.iter().position(|it| it == level);
                let given = given.and_then(|index| further.get(index)).cloned();
                let given = given.unwrap_or_else(|| self.signature.level_named(level));
                taken.push((binder.name.clone(), given));
            }
        } else if let Some(floor) = found.floor {
            for (index, spelling) in &floor.numbers {
                let given = further.get(*index as usize);
                taken.extend(given.map(|it| (spelling.clone(), it.clone())));
            }
        }

        for (spelling, level) in taken.iter().filter(|(_, level)| !level.is_blank) {
            let field = self.names.given(&name(spelling, at)?, HOST, at)?;
            let number = self.level_number(group, level, at)?;
            cited = group.app(cited, Argument::Named(field, number), at);
        }
        Ok(cited)
    }

    /// An author's item that isn't given its levels gets those of the same names.
    fn further_levels(
        &self,
        found: &Found<'m>,
        written: Option<&Vec<levels::Level>>,
    ) -> Vec<levels::Level> {
        let (id, is_authors) = (found.id, found.is_authors);
        if is_authors && self.own_levels(id) == 0 {
            Vec::new()
        } else if let Some(floor) = found.floor {
            let passes = || self.signature.passes_for(&floor.keys);
            written.cloned().unwrap_or_else(passes)
        } else if let Some(written) = written.filter(|_| is_authors || found.is_in_folder) {
            written.clone()
        } else if is_authors {
            let names = self.filling.level_names(id).unwrap_or_default();
            let own = names.iter().skip(self.filling.levels_taken(id) as usize);
            let named = |name: &String| match name.as_str() {
                LEVEL => levels::Level::logic(),
                name => self.signature.level_named(name),
            };
            own.map(named).collect()
        } else {
            Vec::new()
        }
    }

    /// How many levels it takes besides those of its module's line.
    pub(super) fn own_levels(&self, id: GlobalId) -> usize {
        let all = self.filling.level_names(id).map_or(0, |names| names.len());
        all.saturating_sub(self.filling.levels_taken(id) as usize)
    }

    /// antt's name for the module that has the item, unless it is this one.
    pub(super) fn import_of(&self, module: &Path, item: &str) -> Option<&'m String> {
        if *module == self.module.path {
            self.module.below.get(item)
        } else {
            self.module.imports.get(module)
        }
    }

    /// The `{3}` of an item that its module exports by `pub from M {3} use item`.
    pub(super) fn exported_at(&mut self, module: &Path, item: &Name) -> Passes {
        let Some(import) = self.module.imports.get(module) else {
            return Passes::default();
        };
        let rows = self.filling.named(import, item);
        rows.first()
            .map(|row| fixed_levels(&row.passes))
            .unwrap_or_default()
    }

    /// Returns the first item of this name, and all of them. Constructors may share a name, and antt
    /// picks one by its type.
    pub(super) fn find(
        &mut self,
        module: &Path,
        item: &str,
        at: Span,
    ) -> Result<(GlobalId, Vec<GlobalId>), Refusal> {
        let name = name(item, at)?;
        let ids: Vec<GlobalId> = match self.import_of(module, item) {
            Some(import) => self
                .filling
                .named(import, &name)
                .iter()
                .map(|row| row.global)
                .collect(),
            None => self.defined.get(item).cloned().unwrap_or_default(),
        };

        let Some(&first) = ids.first() else {
            let message = format!("`{module}` doesn't export `{name}`");
            return Err(Refusal::new(at, message).with(UNDEFINED));
        };
        Ok((first, ids))
    }
}

/// A module that passes an item on with its level parameter fixes none.
pub(super) fn fixed_levels(passes: &Passes) -> Passes {
    if passes.is_same() {
        Passes::default()
    } else {
        passes.clone()
    }
}

fn apply_to_both(group: &mut Group<'_>, function: Node, a: Node, b: Node, at: Span) -> Node {
    let partial = group.app(function, Argument::Explicit(a), at);
    group.app(partial, Argument::Explicit(b), at)
}
