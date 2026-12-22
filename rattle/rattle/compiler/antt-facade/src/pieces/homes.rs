// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Says where each item of a layered module is declared, so that a later check needn't open that module.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::collections::HashSet;
use std::sync::Arc;

use antt_elab::passes;

use crate::pieces::PassedOn;

/// Begins each module's text, and then its table, which has only names, digits, tabs and line ends.
pub(crate) const START: char = '\u{1}';
const TABLE: char = '\u{2}';

/// Whether it has none of the characters at which the text is cut.
pub(crate) fn can_be_listed(name: &str) -> bool {
    !name.chars().any(|it| it.is_whitespace() || it.is_control())
}

/// By antt's name for the layered module.
#[derive(Default)]
pub(crate) struct Homes(BTreeMap<String, Listed>);

/// One module's items. A check looks few of them up, so they stay as text.
pub(crate) struct Listed {
    modules: Vec<String>,
    /// A line for each item, in order: its name, its module's index, and 0 if it isn't given the level, or
    /// else 1, or 2 if the module would declare it.
    lines: String,
    starts: Vec<usize>,
    /// The same in antt's form, by which it names an item in a message without opening the module.
    table: Arc<[u8]>,
}

impl Listed {
    /// `kept` has the items that the module would declare itself if it weren't layered.
    pub(crate) fn new(layered: &str, all: &[PassedOn], kept: &HashSet<String>) -> Listed {
        let table = table_of(layered, all.iter(), |item| kept.contains(item));
        let by_item = all.iter().map(|(module, item, level)| (item, (module, level)));
        let by_item = BTreeMap::from_iter(by_item);
        let modules = BTreeSet::from_iter(by_item.values().map(|it| it.0));
        let modules = Vec::from_iter(modules.into_iter().cloned());

        let mut lines = String::new();
        for (item, (module, has_level)) in by_item {
            let index = modules.partition_point(|it| it < module);
            lines += &format!("{item} {index} {}\n", u8::from(*has_level) + u8::from(*has_level && kept.contains(item)));
        }
        Listed::of_lines(modules, lines, table.into())
    }

    fn of_lines(modules: Vec<String>, lines: String, table: Arc<[u8]>) -> Listed {
        let ends = lines.match_indices('\n').map(|(end, _)| end + 1);
        let mut starts = Vec::from_iter([0].into_iter().chain(ends));
        starts.pop();
        Listed {
            modules,
            lines,
            starts,
            table,
        }
    }

    /// The words of the item's line, after its name.
    fn line_of(&self, item: &str) -> Option<impl Iterator<Item = &str>> {
        let words = |start: usize| self.lines[start..].split([' ', '\n']);
        let found = self.starts.binary_search_by(|&it| words(it).next().cmp(&Some(item)));
        Some(words(self.starts[found.ok()?]).skip(1))
    }

    /// The module that has the item, and whether the layered one gives it the level.
    pub(crate) fn home_of(&self, item: &str) -> Option<(&String, bool)> {
        let mut rest = self.line_of(item)?;
        let module = self.modules.get(rest.next()?.parse::<usize>().ok()?)?;
        Some((module, rest.next()? != "0"))
    }

    pub(crate) fn would_keep(&self, item: &str) -> bool {
        self.line_of(item).is_some_and(|mut it| it.nth(1) == Some("2"))
    }

    pub(crate) fn count(&self) -> usize {
        self.starts.len()
    }

    /// The libraries that have its items.
    fn libraries(&self) -> impl Iterator<Item = &str> {
        self.modules.iter().filter_map(|it| it.split('.').next())
    }
}

/// antt's form of the lines by which `holder` passes items on. It goes by them only in messages.
pub(crate) fn table_of<'a>(
    holder: &str,
    lines: impl Iterator<Item = &'a PassedOn>,
    is_kept: impl Fn(&str) -> bool,
) -> Vec<u8> {
    passes::table(lines.map(|(module, item, has_level)| passes::Row {
        module: module.clone(),
        item: Some(item.clone()),
        holder: holder.to_string(),
        private_to: None,
        unfoldable: true,
        gives_its_levels: *has_level && is_kept(item),
        spelling: item.clone(),
    }))
}

impl Homes {
    pub(crate) fn of(&self, module: &str) -> Option<&Listed> {
        self.0.get(module)
    }

    pub(crate) fn modules(&self) -> impl Iterator<Item = &String> {
        self.0.keys()
    }

    pub(crate) fn insert(&mut self, module: &str, listed: Listed) {
        self.0.insert(module.to_string(), listed);
    }

    pub(crate) fn extend(&mut self, other: Homes) {
        self.0.extend(other.0);
    }

    /// The same line, from the item's home if it has one.
    pub(crate) fn follow(&self, (module, item, has_level): &PassedOn) -> PassedOn {
        let home = self.of(module).and_then(|it| it.home_of(item));
        let (from, takes_level) = home.unwrap_or((module, true));
        (from.clone(), item.clone(), *has_level && takes_level)
    }

    /// What else has to be exported for later checks to find these modules' items.
    pub(crate) fn libraries_behind(&self, exports: &BTreeSet<String>) -> Vec<String> {
        let listed = exports.iter().filter_map(|it| self.0.get(it));
        listed.flat_map(Listed::libraries).map(String::from).collect()
    }

    pub(crate) fn remove(&mut self, module: &str) {
        self.0.remove(module);
    }

    pub(crate) fn tables(&self) -> Vec<passes::Table> {
        let all = self.0.values();
        all.map(|it| passes::Table::Bytes(it.table.clone())).collect()
    }

    /// For each module, a line with its name and those of its items' modules, their lines and the table.
    pub(crate) fn encode(&self, keeps: impl Fn(&String) -> bool) -> String {
        let mut text = String::new();
        for (module, listed) in self.0.iter().filter(|it| keeps(it.0)) {
            let (modules, lines) = (listed.modules.join(" "), &listed.lines);
            let table = String::from_utf8_lossy(&listed.table);
            text += &format!("{START}{module} {modules}\n{lines}{TABLE}{table}");
        }
        text
    }

    pub(crate) fn decode(text: &str) -> Option<Homes> {
        let mut homes = Homes::default();
        for part in text.split(START).skip(1) {
            let (names, rest) = part.split_once('\n')?;
            let (lines, table) = rest.split_once(TABLE)?;
            let mut names = names.split(' ').map(String::from);
            let module = names.next()?;
            let listed = Listed::of_lines(names.collect(), lines.into(), table.as_bytes().into());
            homes.insert(&module, listed);
        }
        Some(homes)
    }
}
