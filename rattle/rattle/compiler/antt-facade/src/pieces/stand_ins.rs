// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lets generated modules cite an interface's layered module without opening it.
//!
//! antt reads the row for a module's own item when it is needed, but all the rows that pass items on when the
//! module is opened. A layered module has only those. So a small module stands in for it, which passes on the
//! items that are cited, and is mounted at its path. Messages then name those items as they would otherwise.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::collections::HashSet;
use std::ptr;

use crate::library::Library;
use crate::library::Source;
use crate::module::Definition;
use crate::module::Module;
use crate::pieces::PassedOn;
use crate::pieces::Pieces;
use crate::pieces::homes::Homes;
use crate::pieces::homes::table_of;
use crate::pieces::layers::LAYERS;
use crate::project::JOINER;
use crate::project::Path;

/// antt takes about this many times as long to check a line that passes an item on as to read its row.
const CHECKING_PER_READING: usize = 10;

fn stand_in_for(layered: &str) -> String {
    format!("{layered}{LAYERS}{LAYERS}")
}

/// The module that this library stands in for, if any.
pub(crate) fn stands_in_for(library: &str) -> Option<&str> {
    library.strip_suffix(LAYERS)?.strip_suffix(LAYERS)
}

/// Returns their lines in antt's form.
pub(crate) fn add_stand_ins(libraries: &mut Vec<Library>, homes: &Homes) -> Vec<Vec<u8>> {
    let mut wanted = BTreeMap::<String, (BTreeSet<PassedOn>, Vec<(usize, Path)>)>::new();
    for (index, library) in libraries.iter().enumerate() {
        if let Source::Module(module) = &library.source {
            for (path, lines) in cited_alone(module, homes) {
                let (all, users) = wanted.entry(module.imports[path].clone()).or_default();
                all.extend(lines);
                users.push((index, path.clone()));
            }
        }
    }

    let (mut added, mut tables) = (Vec::new(), Vec::new());
    for (layered, (lines, users)) in wanted {
        let all = homes.of(&layered).map_or(0, |it| it.count());
        let Some(&(first, _)) = users.first().filter(|_| lines.len() * CHECKING_PER_READING < all) else {
            continue;
        };

        let name = stand_in_for(&layered);
        for (index, path) in users {
            libraries[index].sees.insert(name.clone());
            if let Source::Module(module) = &mut libraries[index].source {
                module.imports.insert(path, name.clone());
            }
        }
        let is_kept = |item: &str| homes.of(&layered).is_some_and(|it| it.would_keep(item));
        tables.push(table_of(&name, lines.iter(), is_kept));
        let lines = Pieces::passing_on(lines.into_iter().collect());
        added.push((first, libraries[first].beside(name, lines)));
    }

    added.sort_by_key(|it| it.0);
    for (index, stand_in) in added.into_iter().rev() {
        libraries.insert(index, stand_in);
    }
    tables
}

/// The layered modules that it needs for nothing but to cite their items, each with the lines for those.
fn cited_alone<'a>(module: &'a Module, homes: &Homes) -> BTreeMap<&'a Path, Vec<PassedOn>> {
    let layered = module.imports.iter().filter(|it| homes.of(it.1).is_some());
    let mut found = BTreeMap::from_iter(layered.map(|it| (it.0, Vec::new())));
    if found.is_empty() {
        return found;
    }
    found.retain(|path, _| !may_be_named(module, path));

    // Definitions mostly share one copy of a citation.
    let mut seen = HashSet::new();
    let cited = module.definitions.iter().flat_map(Definition::cited);
    for (path, item, _) in cited.filter(|it| seen.insert(ptr::from_ref(*it))) {
        let Some(lines) = found.get_mut(path) else {
            continue;
        };
        match homes.of(&module.imports[path]).and_then(|it| it.home_of(item)) {
            Some((home, level)) => lines.push((home.clone(), item.clone(), level)),
            None => _ = found.remove(path),
        }
    }
    found
}

/// Whether a snippet or a line may name the module, or antt looks through it for a snippet with cases.
fn may_be_named(module: &Module, path: &Path) -> bool {
    let is_used = module.used.contains(path);
    let names = path.names();
    let end = names[names.len().saturating_sub(if is_used { 1 } else { 2 })..].join(".");
    let (own_name, has_cases) = (names.join(JOINER), |text: &str| text.contains('↦'));
    let words = [end.as_str(), &own_name, "«"];
    let names_it = |text: &str| words.iter().any(|it| text.contains(it)) || is_used && has_cases(text);

    let lines = module.instance.iter().chain(&module.greater_number);
    let lines = lines.chain(&module.unfolded).chain(&module.passed_on);

    // antt mounts nothing at a library's own name.
    names.len() < 2
        || lines.map(|it| &it.0).chain(&module.opened).any(|it| it == path)
        || module.authors_imports.location_id(path).is_some()
        || module.snippets().iter().any(|it| names_it(&it.text))
}

/// A module that only passes items on takes them from where they are declared. Its other lines, an author's
/// imports among them, serve only definitions.
pub(crate) fn pass_on_directly(module: &Module, homes: &Homes) -> Option<Pieces> {
    let mut imports = module.imports.values();
    if module.has_level || !module.definitions.is_empty() || imports.all(|it| homes.of(it).is_none()) {
        return None;
    }
    let lines = Pieces::new(BTreeMap::new(), module).passed_on;
    Some(Pieces::passing_on(lines.iter().map(|it| homes.follow(it)).collect()))
}
