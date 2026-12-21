// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Adds an author's imports to a snippet's scope.
//!
//! An import only gives a meaning to a name that has none, or adds an instance, of which antt never prefers
//! one to another. So text that is valid without it means the same with it, or is an error.

use std::mem;
use std::sync::Arc;

use antt_elab::ast::GlobalId;
use antt_elab::ast::Passes;
use antt_elab::build::Group;
use antt_elab::build::Node;
use antt_elab::build::Var;
use antt_elab::names::Name;
use antt_elab::plugin::Refusal;
use antt_elab::scope::GlobalKind;
use antt_elab::scope::Import;
use antt_elab::scope::ModuleExports;
use antt_elab::session::entry::GuestBrings;
use antt_elab::session::entry::GuestUse;
use antt_elab::session::entry::Lent;
use antt_elab::span::Handle;
use antt_elab::span::Span;
use antt_terms::level::Level;
use antt_terms::level::LevelParam;

use super::INSTANCE;
use super::PROVERS;
use super::Replay;
use super::citing::fixed_levels;
use super::name;
use crate::HOST;
use crate::check::BUILT_IN;
use crate::import_line;
use crate::import_line::APPLIED;
use crate::import_line::Brings;
use crate::import_line::HOLE;
use crate::import_line::Line;
use crate::import_line::parts;
use crate::project::Path;
use crate::report::NO_LOCATION;
use crate::term::Snippet;

/// A variable that has to be bound around a snippet, to the arguments of an import.
pub(super) struct Given<'t> {
    pub(super) variable: Var<'t>,
    pub(super) value: Node,
    pub(super) at: Span,
}

/// A snippet's imports, each with its place and with what it gives to its module.
type Applied<'m> = Vec<(&'m Line, Passes, Span)>;

impl<'m, 't> Replay<'m, '_, '_, 't> {
    /// Reads the arguments of a snippet's imports. It leaves out each that gives terms and isn't used.
    pub(super) fn apply_imports(
        &mut self,
        group: &mut Group<'t>,
        snippet: &Snippet,
    ) -> Result<(Applied<'m>, Vec<Given<'t>>), Refusal> {
        let (imports, id) = (&self.module.authors_imports, snippet.location_id);
        let mut lines = Vec::from_iter(imports.serving(id));
        let has_terms = |(_, line): &(&u32, &Line)| line.terms.is_some();
        if lines.iter().any(has_terms) {
            let used = imports.used_by(snippet, |word| self.is_of_the_source(id, word));
            lines.retain(|it| !has_terms(it) || used.contains_key(it.0));
        }

        let (mut applied, mut all_given) = (Vec::new(), Vec::new());
        for (&location_id, line) in lines {
            let (from, at) = (&line.from, self.names.place(Handle(location_id)));
            let import = self.import(from)?;
            if import == BUILT_IN || self.filling.takes(import).is_none() {
                return Err(Refusal::new(at, format!("can't import `{from}`")));
            } else if matches!(line.brings, Brings::Nothing) {
                let message = format!("can't import `{from}`, which isn't a direct dependency's");
                return Err(Refusal::new(at, message));
            }

            let Some(terms) = &line.terms else {
                let levels = line.levels.iter().map(|it| self.level_given(it));
                applied.push((line, Passes::new(levels.collect()), at));
                continue;
            };
            let Some(parameters) = self.filling.parameters_of(import) else {
                return Err(Refusal::new(at, format!("`{from}` takes no terms")));
            };

            let around = self.scope.clone();
            let entered = self.enter_scope_of(line, &applied, parameters, id);
            let value = entered.and_then(|()| self.read(group, terms));
            self.scope = around;

            let variable = Var::generated(&mut self.names, &name(APPLIED, at)?, HOST, at)?;
            let value = value?;
            all_given.push(Given { variable, value, at });
            applied.push((line, variable.gives(parameters), at));
        }
        Ok((applied, all_given))
    }

    /// Leaves the scope where an import stands, which has its generics and the earlier imports. Nothing that is
    /// declared around the snippet is in it, or hides anything.
    fn enter_scope_of(
        &mut self,
        line: &Line,
        earlier: &Applied<'m>,
        parameters: GlobalId,
        snippet: u32,
    ) -> Result<(), Refusal> {
        let at = self.names.place(Handle(snippet));
        let (locals, levels) = (mem::take(&mut self.scope.locals), mem::take(&mut self.scope.levels));
        self.bring_in(NO_LOCATION, earlier)?;

        // antt would bind each by a `let` around the application, where it allows none.
        self.scope.instances.clear();

        for generic in &line.generics {
            let (word, identity) = generic.split_once('.').unwrap_or((generic, ""));
            let is_it = |it: &&(Name, Var<'t>)| self.generics.contains(&(it.1, identity.to_string()));
            let level = levels.iter().find(|it| it.0.canonical() == generic);

            if let Some(level) = level {
                self.scope.levels.push(level.clone());
            } else if let Some((_, variable)) = locals.iter().rfind(is_it) {
                self.scope.locals.push((name(word, at)?, *variable));
            } else {
                let message = format!("this uses an import whose `{word}` isn't in scope here");
                return Err(Refusal::new(at, message));
            }
        }

        // They would see every hypothesis around the snippet.
        for tactic in PROVERS {
            self.scope.tactics_refused.push(name(tactic, at)?);
        }

        let module = Import::lent(&name(APPLIED, at)?, parameters, None);
        self.scope.globals.push(module);
        Ok(())
    }

    pub(super) fn bring_in(&mut self, snippet: u32, lines: &Applied<'m>) -> Result<(), Refusal> {
        for (line, passes, at) in lines {
            let (from, at) = ((&line.from, passes), *at);
            match &line.brings {
                Brings::Module(alias) => self.bring_module(snippet, from, name(alias, at)?, at)?,
                Brings::Items(items) => {
                    for (item, alias) in items {
                        self.bring_item(snippet, from, (&name(item, at)?, &name(alias, at)?), at)?;
                    }
                }
                Brings::Nothing => {}
            }
        }
        Ok(())
    }

    /// It is none if the snippet lacks one of its names. antt then refuses a term that uses the import.
    fn level_given(&self, written: &import_line::Level) -> Option<Level> {
        let mut above = Vec::new();
        for (name, steps) in &written.above {
            let mut levels = self.scope.levels.iter();
            let (_, index) = levels.find(|(it, _)| it.canonical() == name)?;
            above.push((LevelParam(*index), u64::from(*steps)));
        }
        Level::from_summands(written.constant.into(), &above)
    }

    fn bring_module(
        &mut self,
        snippet: u32,
        (from, passes): (&Path, &Passes),
        alias: Name,
        at: Span,
    ) -> Result<(), Refusal> {
        let rename = Some(alias.clone());
        let leaf = leaf_at(from, passes, GuestBrings::Module { rename }, at)?;
        check_spelling(&alias, at)?;
        let earlier = self.module_named(alias.canonical());
        if self.is_hidden(snippet, &alias) || earlier.is_some_and(|it| leads_alike(it, &leaf)) {
            return Ok(());
        }
        if leaf.path[..] != [alias.clone()] {
            self.check_begins_no_path(&alias, at)?;
        }
        if !self.meanings(alias.canonical()).is_empty() {
            return Err(names_an_item(&alias, at));
        }
        self.check_unreserved(&alias, at)?;

        self.scope.uses.push(leaf);
        Ok(())
    }

    fn bring_item(
        &mut self,
        snippet: u32,
        (from, passes): (&Path, &Passes),
        (item, alias): (&Name, &Name),
        at: Span,
    ) -> Result<(), Refusal> {
        let import = self.import(from)?;
        let rows = self.filling.named(import, item).into_iter();
        let mut rows = Vec::from_iter(rows.filter(|row| row.public).cloned());

        // A tactic under another name would pass for a function.
        for own in self.built_in().iter().flat_map(|it| &it.names) {
            rows.retain(|row| row.global != own.global);
        }
        if rows.is_empty() {
            let message = format!("`{from}` doesn't export an item `{item}`");
            return Err(Refusal::new(at, message));
        }

        // Only a leaf can give an item arguments, so it takes the place of the rows.
        let rename = Some(alias.clone());
        let mut leaf = leaf_at(from, passes, GuestBrings::Item { rename }, at)?;
        leaf.path.push(item.clone());
        leaf.places.push(at);
        let mut leaves = self.scope.uses.iter();
        if leaves.any(|it| it.brings == leaf.brings && leads_alike(it, &leaf)) {
            return Ok(());
        }

        // antt says why a name lacks its module's arguments only if a leaf brings it.
        let takes = self.parameters_taken(import);
        for row in &mut rows {
            row.passes = fixed_levels(&row.passes).at(takes, &Passes::default());
        }
        let is_whole = |row: &Import| row.passes.all_given() || self.is_constructor(row.global);
        let is_lent = passes.is_empty() && rows.iter().all(is_whole);

        let earlier = self.meanings(alias.canonical());
        for mut row in rows {
            if is_lent && self.is_plain_instance(&row) {
                let instance = (Lent::Global(row.global), Vec::new());
                self.scope.instances.push(instance);
            }

            row.spelling = alias.canonical().to_string();
            if is_lent && earlier.contains(&(row.global, row.passes.clone())) {
                continue;
            }

            check_spelling(alias, at)?;
            if self.is_renamed_constructor(row.global, alias) {
                let message = "a constructor can be imported only under its declared name";
                return Err(Refusal::new(at, message));
            }
            if self.is_hidden(snippet, alias) {
                continue;
            }

            // antt tells constructors apart by their types, unless a leaf brings one.
            let mut all = earlier.iter().map(|(other, _)| *other);
            let may_share = is_lent && self.is_constructor(row.global);
            let overloads = |other| may_share && self.is_constructor(other);
            if !all.all(overloads) {
                return Err(names_an_item(alias, at));
            }
            self.check_unreserved(alias, at)?;
            self.check_begins_no_path(alias, at)?;
            if is_lent {
                self.scope.globals.push(row);
            }
        }

        if !is_lent && !self.is_hidden(snippet, alias) {
            self.scope.uses.push(leaf);
        }
        Ok(())
    }

    /// How many levels a module takes, and 1 if it takes terms too.
    fn parameters_taken(&mut self, import: &str) -> (u32, u32) {
        let has_terms = self.filling.parameters_of(import).is_some();
        (self.filling.takes(import).unwrap_or(0), has_terms.into())
    }

    /// antt binds each instance's bare name by a `let` around the snippet. That fails if it takes a level or an
    /// implicit argument, even where nothing uses it, and loses any argument that its module was given.
    fn is_plain_instance(&self, row: &Import) -> bool {
        let id = row.global;
        if !self.filling.is_an_instance(id) || !row.passes.is_empty() {
            return false;
        }

        let has_target = self.block.is_some() && !self.signature.has_no_instance;
        let binders = self.filling.implicit_arguments(id).unwrap_or_default();
        let mut binders = binders.iter().flatten();
        binders.all(|it| has_target && it.instance && it.name == INSTANCE)
            && self.filling.level_names(id).unwrap_or_default().is_empty()
    }

    /// A variable from which the text projects in a way that reads as a library's path.
    pub(super) fn variable_like_a_library<'a>(&self, text: &'a str) -> Option<&'a str> {
        let is_break = |it: char| !it.is_alphanumeric() && !matches!(it, '_' | '.');
        let (mut alone, mut in_paths) = (Vec::new(), Vec::new());
        for word in text.split(is_break) {
            let mut names = word.split('.');
            let first = names.next().unwrap_or_default();
            let Some(below) = self.roots.get(first) else {
                continue;
            };
            match names.next().unwrap_or_default() {
                "" => alone.push(first),
                second if below.contains(second) || first == BUILT_IN => in_paths.push(first),
                _ => {}
            }
        }

        let is_local = |name| self.scope.locals.iter().any(|it| it.0.canonical() == name);
        let mut in_paths = in_paths.into_iter();
        in_paths.find(|name| alone.contains(name) || is_local(*name))
    }

    /// A name of the source hides an import, as it does the prelude's item. It also hides an
    /// operator that has it for a part.
    fn is_hidden(&self, snippet: u32, alias: &Name) -> bool {
        parts(alias.canonical()).any(|part| self.is_of_the_source(snippet, part))
    }

    fn is_of_the_source(&self, snippet: u32, word: &str) -> bool {
        let mut locals = self.scope.locals.iter();
        locals.any(|(local, _)| local.canonical() == word)
            || self.module.withheld.contains(&(snippet, word.to_string()))
    }

    /// It can't be a module's name, one of antt's own, or that of an item at given arguments. An operator needs
    /// a part that no other has, and no part that is a name, or it could take over text that already parses.
    fn check_unreserved(&mut self, alias: &Name, at: Span) -> Result<(), Refusal> {
        let built_in = self.built_in();
        let mut own = built_in.iter().flat_map(|it| &it.names);
        let mut at_levels = self.scope.uses.iter().filter_map(|it| match &it.brings {
            GuestBrings::Item { rename } => rename.as_ref().map(Name::canonical),
            _ => None,
        });
        if !alias.canonical().contains(HOLE) {
            return if self.module_named(alias.canonical()).is_some() {
                Err(already_in_scope(alias, "as a module", at))
            } else if own.any(|it| it.spelling == alias.canonical()) {
                Err(already_in_scope(alias, "as one of antt's own names", at))
            } else if at_levels.any(|it| it == alias.canonical()) {
                Err(names_an_item(alias, at))
            } else {
                Ok(())
            };
        }

        let rows = own.chain(&self.scope.globals);
        let all = Vec::from_iter(rows.map(|it| it.spelling.as_str()).chain(at_levels));
        let is_name = |part| all.contains(&part) || self.module_named(part).is_some();
        let is_taken = |part| all.iter().any(|it| parts(it).any(|other| other == part));
        if parts(alias.canonical()).any(is_name) || parts(alias.canonical()).all(is_taken) {
            return Err(already_in_scope(alias, "by its parts", at));
        }
        Ok(())
    }

    /// A path from a library's first name would read as one into that library.
    fn check_begins_no_path(&self, alias: &Name, at: Span) -> Result<(), Refusal> {
        if self.roots.contains_key(alias.canonical()) {
            return Err(already_in_scope(alias, "as a library", at));
        }
        Ok(())
    }

    fn built_in(&mut self) -> Option<Arc<ModuleExports>> {
        self.filling.import(BUILT_IN)?.clone().ok()
    }

    fn module_named(&self, wanted: &str) -> Option<&GuestUse> {
        self.scope.uses.iter().find(|it| match &it.brings {
            GuestBrings::Module { rename } => {
                rename.as_ref().or(it.path.last()).map(Name::canonical) == Some(wanted)
            }
            _ => false,
        })
    }

    /// The items in scope that have this name.
    fn meanings(&self, spelling: &str) -> Vec<(GlobalId, Passes)> {
        let named = self.scope.globals.iter();
        let named = named.filter(|item| item.spelling == spelling);
        Vec::from_iter(named.map(|item| (item.global, item.passes.clone())))
    }

    /// Where it isn't in scope, a pattern would read it as a variable, and antt wouldn't warn.
    fn is_renamed_constructor(&self, id: GlobalId, alias: &Name) -> bool {
        let declared = self.filling.global(id).map(|it| it.name.as_str());
        let declared = declared.and_then(|it| it.rsplit('.').next());
        self.is_constructor(id) && declared != Some(alias.canonical())
    }

    fn is_constructor(&self, id: GlobalId) -> bool {
        let entry = self.filling.global(id);
        entry.is_some_and(|entry| matches!(entry.kind, GlobalKind::Con { .. }))
    }
}

/// A leaf for the module itself.
fn leaf_at(
    from: &Path,
    passes: &Passes,
    brings: GuestBrings,
    at: Span,
) -> Result<GuestUse, Refusal> {
    let path = from.names().iter().map(|part| name(part, at));
    let mut leaf = GuestUse::new(path.collect::<Result<_, _>>()?, false, brings);
    leaf.applied = (!passes.is_empty()).then(|| (leaf.path.len(), passes.clone()));
    leaf.places = vec![at; leaf.path.len()];
    Ok(leaf)
}

fn leads_alike(one: &GuestUse, other: &GuestUse) -> bool {
    one.path == other.path && one.applied == other.applied
}

/// An antt name may be `n-1` or `x≤3`, which would pass for an expression. Only some clauses bind
/// `result`, or a generated name such as `T-Shape`, and an import would pass for it in the others.
fn check_spelling(name: &Name, at: Span) -> Result<(), Refusal> {
    let is_in_word = |it: char| it.is_alphanumeric() || it == '_' || it == '\'';
    let is_symbol = |it: char| !it.is_ascii_alphanumeric() && it != '_';
    let is_plain = |part: &str| part.chars().all(is_in_word) || part.chars().all(is_symbol);

    for part in parts(name.canonical()) {
        // As in `get_elem?`.
        let part = part.strip_suffix('?').unwrap_or(part);
        if ["Self", "io", "result", "self"].contains(&part) {
            return Err(already_in_scope(name, "as a name that clauses bind", at));
        } else if !is_plain(part) {
            let is_stray = |it| !is_in_word(it) && it != HOLE;
            let word = name.canonical().replace(is_stray, "_");
            let message = format!("`{name}` mixes words and symbols, so import it `as {word}`");
            return Err(Refusal::new(at, message));
        }
    }
    Ok(())
}

fn names_an_item(name: &Name, at: Span) -> Refusal {
    already_in_scope(name, "from the prelude or another import", at)
}

fn already_in_scope(name: &Name, meaning: &str, at: Span) -> Refusal {
    let mut message =
        format!("`{name}` already has a meaning here, {meaning}, so import it under another name");
    if name.canonical().contains(HOLE) {
        message += "; or import its module `as m`, and write `m.` before the operator";
    }
    Refusal::new(at, message)
}
