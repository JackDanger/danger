// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the modules of a library pass on, by their headers alone ([`crate::passes`]).
//!
//! No module is checked for it. The `use` lines say what a module passes on, and where they do not tell what a name means there, nothing is said of the name.

pub(crate) mod homes;

use super::{Header, Kept, LeafForm, Map, ModuleExports, Resolve, Rows, Tree, line_of};
use crate::hash::TextSet;
use crate::passes::Row;
use crate::session::{Modules, ProjectModules};
use crate::token::may_show_a_line;
use antt_terms::StackBudget;
use antt_text::show::first_name;
use std::sync::Arc;

/// The rows by which the module `root` and those below it pass something on. A name is followed to where it is declared, through the libraries `through`. At a module of
/// another library it is left: the table of that library says where it goes on. Of `opts`: the stack, and the directories below the cache.
pub fn passed_on_below(
    root: &str,
    through: &[String],
    resolve: &mut Resolve<'_>,
    opts: &crate::session::CheckOptions,
) -> Vec<Row> {
    let mut rows = |all: bool| {
        let mut reader = Reader::new(Some(through.to_vec()), &[], opts.limits.stack);
        reader.tree.below = crate::session::Lower::of(&opts.cache_below);
        let rows = reader.below(root, resolve, all);
        (all || !reader.tree.met_a_circle).then_some(rows)
    };
    rows(false).or_else(|| rows(true)).expect("all were read")
}

/// What the files of `project` pass on, for a run that has plug-ins for the roots `hosts` and has read `texts`.
pub(crate) fn passed_on_beside(
    hosts: &[String],
    project: &crate::project::Project,
    texts: Kept,
) -> OfFiles {
    let mut resolve = ProjectModules::new(project.clone(), 0);
    *resolve.kept().expect("it keeps what it sees") = texts;
    OfFiles {
        reader: Reader::new(None, hosts, StackBudget::UNLIMITED),
        resolve,
        rows: Map::default(),
    }
}

/// The rows of a project's libraries of files, as [`passed_on_below`] gives them through all libraries, found by what they denote. A library's lines are indexed once, and a name is
/// followed when somebody asks for what it may lead to.
pub(crate) struct OfFiles {
    reader: Reader,
    resolve: ProjectModules,
    /// by a module and a name: the row, of those that have been asked for
    rows: Map<Held, Option<Row>>,
}

impl OfFiles {
    /// Reads the headers of `libraries`. `stack`: the calling thread's.
    pub(crate) fn read(&mut self, libraries: &[String], stack: StackBudget, each: Each<'_>) {
        self.reader.tree.stack = stack;
        (libraries.iter()).for_each(|it| self.reader.read(it, &mut self.resolve, each));
    }

    /// Follows the lines of what has been read, before anything is asked.
    pub(crate) fn take_the_lines(&mut self) {
        self.reader.take_the_lines(&mut self.resolve);
    }

    /// The names that may denote the module `module`, or its item `item`, in those modules of the libraries read so far of which `counts` holds. The way there is followed through
    /// such modules alone.
    pub(crate) fn may_denote(
        &self,
        (module, item): (&str, Option<&str>),
        counts: impl Fn(&str) -> bool,
    ) -> Vec<Held> {
        let lines = &self.reader.lines;
        let Some(item) = item else {
            let rows = lines.modules.get(module).into_iter().flatten();
            return rows.filter(|it| counts(&it.0)).cloned().collect();
        };
        let mut met = std::collections::BTreeSet::new();
        let mut todo = vec![(module.to_string(), item.to_string())];
        // (a name that passes on an item of another module is no item of this one)
        todo.retain(|it| !matches!(self.rows.get(it), Some(Some(row)) if row.item.is_some()));
        while let Some(it) = todo.pop() {
            let leaves = lines.leaves.get(&it).into_iter().flatten();
            let leaves = leaves.map(|(holder, name)| (holder, name));
            let globs =
                (lines.globs.get(&it.0).into_iter().flatten()).map(|holder| (holder, &it.1));
            let next = leaves.chain(globs).filter(|(holder, _)| counts(holder));
            let next = next.map(|(holder, name)| (holder.clone(), name.clone()));
            todo.extend(next.filter(|it| met.insert(it.clone())));
        }
        met.into_iter().collect()
    }

    /// Whether each of `names` has been followed.
    pub(crate) fn knows(&self, names: &[Held]) -> bool {
        names.iter().all(|it| self.rows.contains_key(it))
    }

    /// Follows those of `names` that have not been. `stack`: the calling thread's.
    pub(crate) fn follow(&mut self, names: &[Held], stack: StackBudget) {
        self.reader.tree.stack = stack;
        for it in names {
            if !self.rows.contains_key(it) {
                let holder = Arc::clone(&self.reader.lines.holders[&it.0]);
                let row = self.reader.row(&holder, &it.1, &mut self.resolve);
                self.rows.insert(it.clone(), row);
            }
        }
    }

    /// The rows of those of `names` that have been followed and have one.
    pub(crate) fn rows<'s>(&'s self, names: &'s [Held]) -> impl Iterator<Item = &'s Row> {
        names.iter().filter_map(|it| self.rows.get(it)?.as_ref())
    }
}

#[cfg(test)]
thread_local! {
    /// the paths of all modules are followed, which must change nothing but the cost
    pub(crate) static EVERY_PATH: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Called with the text of each module that is read.
type Each<'e> = &'e mut dyn FnMut(&crate::session::ModuleText);

/// An item: a module that has it in its table, and its name there.
type Held = (String, String);

/// A module to which `mod` lines lead from its library's root.
struct Holder {
    name: String,
    private_to: Option<String>,
    /// it may have a `pub` line
    shows: bool,
    /// its rows that denote modules, if it shows
    modules: Rows,
}

/// Modules, each with what it brings if its paths have been followed.
type Walked = Vec<(Holder, Option<Arc<Brought>>)>;

/// The lines of the libraries that have been read whole, by what they name.
#[derive(Default)]
struct Lines {
    libraries: TextSet<String>,
    holders: Map<String, Arc<Holder>>,
    /// by the item that a leaf names: the module that has the leaf, and the name that it brings
    leaves: Map<Held, Vec<Held>>,
    /// by module: those that take it by a glob
    globs: Map<String, Vec<String>>,
    /// by module: the `pub` rows that denote it
    modules: Map<String, Vec<Held>>,
}

/// By name, the globs of a module that may bring it: each one's module, and whether it is `pub`.
type Globbed = Map<String, Vec<(String, bool)>>;

/// What the `use` lines of a module bring, modules apart.
#[derive(Default)]
struct Brought {
    /// each leaf: the name that it brings, whether it is `pub`, and from where. `None`: the header does not tell
    leaves: Vec<(String, bool, Option<Held>)>,
    /// each glob: its module, and whether it is `pub`
    globs: Vec<(String, bool)>,
    /// the names that `pub` leaves marked `unfoldable` bring, and the modules of such globs
    unfoldable: TextSet<String>,
    /// The module declares nothing that a line of it brings. (One that a plug-in builds could declare a constructor so: that is not seen.)
    alone: bool,
    /// A line brings syntax for which the run has no plug-in, so the module cannot be imported.
    refused: bool,
}

struct Reader {
    tree: Tree,
    /// `None`: through all, and a library is read whole before a name is followed into it
    through: Option<Vec<String>>,
    /// the roots of plug-ins of which the resolver does not know
    hosts: Vec<String>,
    lines: Lines,
    /// the libraries whose lines are yet to be taken
    walked: Vec<(String, Walked)>,
    brought: Map<String, Arc<Brought>>,
    declared: Map<String, Option<Arc<TextSet<String>>>>,
    globbed: Map<String, Arc<Globbed>>,
    meant: Map<(Held, [bool; 2]), Option<Vec<Held>>>,
}

impl Reader {
    fn new(through: Option<Vec<String>>, hosts: &[String], stack: StackBudget) -> Reader {
        let mut tree = Tree::new(stack);
        tree.for_its_rows = true;
        Reader {
            tree,
            through,
            hosts: hosts.to_vec(),
            lines: Lines::default(),
            walked: Vec::new(),
            brought: Map::default(),
            declared: Map::default(),
            globbed: Map::default(),
            meant: Map::default(),
        }
    }

    /// The next of the modules `todo`, to which its children are added.
    fn next(
        &mut self,
        todo: &mut Vec<String>,
        resolve: &mut Resolve<'_>,
        (all, each): (bool, Each<'_>),
    ) -> Option<Holder> {
        let named = |it: &String| resolve.named_whole(it).is_ok();
        let name = std::iter::from_fn(|| todo.pop()).find(named)?;
        let private_to = self.tree.private_to(&name).map(str::to_string);
        let mut holder = Holder {
            name,
            private_to,
            shows: false,
            modules: Rows::default(),
        };
        let name = &holder.name;
        // (most files have no child and no `pub` line, and their headers are long)
        let of_a_file = resolve.plugins().leave_to_a_file(name);
        if let Some(text) = of_a_file.then(|| resolve.read(name).ok()).flatten() {
            each(&text);
            if !all
                && resolve.children_given(name).is_none()
                && let [false, shows] = may_show_a_line(&text.src)
            {
                self.tree.knows_of_no_line(name);
                self.tree.show_no_row.extend((!shows).then(|| name.clone()));
                holder.shows = shows;
                return Some(holder);
            }
        }
        let children = self.tree.children_of(name, resolve);
        let children = children.iter().flat_map(|all| all.iter());
        todo.extend(children.map(|child| format!("{name}.{}", child.name)));
        holder.shows = all || self.shows(name, resolve);
        Some(holder)
    }

    /// Whether the module may have a `pub` line, by its header.
    fn shows(&mut self, name: &str, resolve: &mut Resolve<'_>) -> bool {
        let header = self.tree.header_of(name, resolve).ok().flatten();
        header.is_none_or(|it| (it.paths.iter()).any(|it| it.public && it.block.is_none()))
    }

    fn follow(&mut self, holder: &mut Holder, resolve: &mut Resolve<'_>) -> Arc<Brought> {
        self.give_its_rows(holder, resolve);
        self.brought_anew(&holder.name, resolve)
    }

    fn give_its_rows(&mut self, holder: &mut Holder, resolve: &mut Resolve<'_>) {
        let name = &holder.name;
        if !self.tree.shows_no_row(name, resolve) {
            let modules = self.tree.rows_of(name, resolve).ok().flatten();
            holder.modules = modules.unwrap_or_default();
        }
        // (a row that takes its module at levels is no way to the module's items at any level)
        let header = self.tree.header_of(name, resolve).ok().flatten();
        for path in header.iter().flat_map(|it| &it.paths) {
            if path.may_pass {
                Arc::make_mut(&mut holder.modules).remove(&path.local);
            }
        }
    }

    fn below(&mut self, root: &str, resolve: &mut Resolve<'_>, all: bool) -> Vec<Row> {
        #[cfg(test)]
        let all = all || EVERY_PATH.get();
        let (mut todo, mut rows) = (vec![root.to_string()], Vec::new());
        self.tree.asks_for_all_rows = all;
        if !all {
            self.walk(root, resolve, (false, &mut |_| {}));
        }
        while let Some(mut holder) = self.next(&mut todo, resolve, (all, &mut |_| {})) {
            if !holder.shows {
                continue;
            }
            self.give_its_rows(&mut holder, resolve);
            let mut names = self.names_shown(&holder.name, resolve);
            names.extend(holder.modules.sorted().map(|(name, _)| name.clone()));
            names.sort();
            names.dedup();
            rows.extend((names.iter()).filter_map(|name| self.row(&holder, name, resolve)));
        }
        rows
    }

    /// Begins to take the lines of `library` into [`Reader::lines`], if they are not there. Where modules pass one another on in a circle, what the tree says of them goes by where it
    /// entered the circle. So it begins each library with no rows kept, and what is read does not go by who asked first.
    /// A line that is not `pub` is seen from its module and from below alone, so it leads outward only through a `pub` line there: the other modules' paths are not followed,
    /// unless there is a circle, which they may enter.
    fn read(&mut self, library: &str, resolve: &mut Resolve<'_>, each: Each<'_>) {
        if self.lines.libraries.contains(library) {
            return;
        }
        self.lines.libraries.insert(library.to_string());
        let walked = self.walk(library, resolve, (false, each));
        self.walked.push((library.to_string(), walked));
    }

    /// Finishes what [`Reader::read`] began, for the libraries that have been walked.
    fn take_the_lines(&mut self, resolve: &mut Resolve<'_>) {
        if self.walked.is_empty() {
            return;
        }
        for (library, walked) in std::mem::take(&mut self.walked) {
            self.tree.keep_no_rows();
            let mut read = self.followed(walked, resolve);
            if self.tree.met_a_circle {
                let known = std::mem::take(&mut self.tree.show_no_row);
                self.tree.keep_no_rows();
                self.tree.asks_for_all_rows = true;
                read = self.walk(&library, resolve, (true, &mut |_| {}));
                (self.tree.show_no_row, self.tree.asks_for_all_rows) = (known, false);
            }
            self.index(read);
        }
        self.tree.keep_the_lines_alone();
        self.tree.forget_texts();
        self.tree.read.clear();
    }

    fn index(&mut self, read: Walked) {
        for (holder, brought) in read {
            let (name, brought) = (&holder.name, brought.unwrap_or_default());
            let from_within = |leaf: &(_, _, Option<Held>)| leaf.2.iter().any(|of| of.0 == *name);
            let all = !self.tree.has_no_child(name) || brought.leaves.iter().any(from_within);
            for (local, public, of) in &brought.leaves {
                if let Some(of) = of.as_ref().filter(|_| all || *public) {
                    let by = self.lines.leaves.entry(of.clone()).or_default();
                    by.push((name.clone(), local.clone()));
                }
            }
            for (below, _) in &brought.globs {
                (self.lines.globs.entry(below.clone()).or_default()).push(name.clone());
            }
            for (row, of) in holder.modules.sorted() {
                if let (Some(module), true) = of {
                    let by = self.lines.modules.entry(module.clone()).or_default();
                    by.push((name.clone(), row.clone()));
                }
            }
            self.lines.holders.insert(name.clone(), holder.into());
        }
    }

    /// The modules at and below `root`. `all`: the paths of each are followed at its turn.
    fn walk(
        &mut self,
        root: &str,
        resolve: &mut Resolve<'_>,
        (all, each): (bool, Each<'_>),
    ) -> Walked {
        let (mut todo, mut read) = (vec![root.to_string()], Vec::new());
        while let Some(mut holder) = self.next(&mut todo, resolve, (all, &mut *each)) {
            let brought = all.then(|| self.follow(&mut holder, resolve));
            read.push((holder, brought));
        }
        read
    }

    /// Follows the paths of the modules that show a line, and of those above them.
    fn followed(&mut self, mut read: Walked, resolve: &mut Resolve<'_>) -> Walked {
        let mut above = TextSet::default();
        for (Holder { name, .. }, _) in read.iter().filter(|it| it.0.shows) {
            above.extend((name.match_indices('.')).map(|(dot, _)| name[..dot].to_string()));
        }
        for (holder, brought) in &mut read {
            if brought.is_none() && (holder.shows || above.contains(&holder.name)) {
                *brought = Some(self.follow(holder, resolve));
            }
        }
        read
    }

    /// The row of `holder` under `name`, if that means one item of another module there, or a module.
    fn row(&mut self, holder: &Holder, name: &str, resolve: &mut Resolve<'_>) -> Option<Row> {
        // (as a module of another library sees it: none has the empty name)
        let items = self.meant((&holder.name, name), "", false, resolve);
        let (module, item) = match (items.as_deref(), holder.modules.get(name)) {
            (Some([(module, item)]), _) if *module != holder.name => (module, Some(item)),
            (Some([]), Some((Some(module), true))) => (module, None),
            _ => return None,
        };
        Some(Row {
            module: module.clone(),
            item: item.cloned(),
            holder: holder.name.clone(),
            private_to: holder.private_to.clone(),
            unfoldable: item.is_some() && self.unfolds(&holder.name, name, resolve),
            gives_its_levels: false,
            spelling: name.to_string(),
        })
    }

    /// Whether `holder` passes on with `name` the right to unfold it, if the item gives one. (A leaf so marked is refused where it has no such right to pass on.)
    fn unfolds(&mut self, holder: &str, name: &str, resolve: &mut Resolve<'_>) -> bool {
        let brought = self.brought(holder, resolve);
        if brought.leaves.iter().any(|leaf| leaf.0 == name) {
            return brought.unfoldable.contains(name);
        }
        let globbed = self.globbed(holder, resolve);
        (globbed.get(name).into_iter().flatten()).any(|(below, _)| {
            brought.unfoldable.contains(below)
                && ((self.declared(below, resolve)).is_some_and(|all| all.contains(name))
                    || !self.tree.stack.exhausted() && self.unfolds(below, name, resolve))
        })
    }

    /// The names that the `pub` lines of `module` may bring.
    fn names_shown(&mut self, module: &str, resolve: &mut Resolve<'_>) -> Vec<String> {
        let (brought, globbed) = (self.brought(module, resolve), self.globbed(module, resolve));
        let leaves = (brought.leaves.iter()).filter_map(|leaf| leaf.1.then_some(&leaf.0));
        let globbed = (globbed.sorted()).filter(|(_, by)| by.iter().any(|glob| glob.1));
        leaves.chain(globbed.map(|it| it.0)).cloned().collect()
    }

    fn globbed(&mut self, module: &str, resolve: &mut Resolve<'_>) -> Arc<Globbed> {
        if let Some(known) = self.globbed.get(module) {
            return Arc::clone(known);
        }
        let mut globbed = Globbed::default();
        for glob in &self.brought(module, resolve).globs {
            if self.tree.stack.exhausted() {
                break;
            }
            let mut names = self.names_shown(&glob.0, resolve);
            let declared = self.declared(&glob.0, resolve);
            names.extend(declared.iter().flat_map(|all| all.sorted()).cloned());
            for name in names {
                globbed.entry(name).or_default().push(glob.clone());
            }
        }
        let globbed = Arc::new(globbed);
        (self.globbed).insert(module.to_string(), Arc::clone(&globbed));
        globbed
    }

    /// The items that `name` means in the table of `holder`, as the module `from` sees it, each where it is declared. `there`: it is known to mean one. `None`: the headers do not tell.
    fn meant(
        &mut self,
        (holder, name): (&str, &str),
        from: &str,
        there: bool,
        resolve: &mut Resolve<'_>,
    ) -> Option<Vec<Held>> {
        let all = ModuleExports::seen_whole_from(holder, from);
        let asked = ((holder.to_string(), name.to_string()), [all, there]);
        if let Some(known) = self.meant.get(&asked) {
            return known.clone();
        }
        // (lines that go round in a circle tell nothing)
        self.meant.insert(asked.clone(), None);
        let meant = self.meant_anew((holder, name), [all, there], resolve);
        self.meant.insert(asked, meant.clone());
        meant
    }

    fn meant_anew(
        &mut self,
        (holder, name): (&str, &str),
        [all, there]: [bool; 2],
        resolve: &mut Resolve<'_>,
    ) -> Option<Vec<Held>> {
        if self.tree.stack.exhausted() {
            return None;
        }
        let brought = self.brought(holder, resolve);
        if brought.refused {
            return None;
        }
        let (mut meant, mut covered) = (Vec::new(), false);
        for (_, public, of) in brought.leaves.iter().filter(|leaf| leaf.0 == name) {
            covered = true;
            if all || *public {
                let (module, item) = of.as_ref()?;
                meant.extend(self.meant((module, item), holder, true, resolve)?);
            }
        }
        let its_own = match there && !covered && brought.globs.is_empty() {
            true => true,
            false if brought.alone => false,
            false => self.declared(holder, resolve)?.contains(name),
        };
        meant.extend(its_own.then(|| (holder.to_string(), name.to_string())));
        // (what a module names covers what a glob brings)
        let children = self.tree.children_of(holder, resolve);
        if !covered && !its_own && children.is_none_or(|all| line_of(&all, name).is_none()) {
            let globbed = self.globbed(holder, resolve);
            let globs = globbed.get(name).into_iter().flatten();
            for (below, _) in globs.filter(|glob| all || glob.1) {
                meant.extend(self.meant((below, name), "", false, resolve)?);
            }
        }
        meant.sort();
        meant.dedup();
        Some(meant)
    }

    fn declared(
        &mut self,
        module: &str,
        resolve: &mut Resolve<'_>,
    ) -> Option<Arc<TextSet<String>>> {
        let mut read = || {
            Some(Arc::new(TextSet::from_iter(
                self.tree.declared_in(module, resolve)?,
            )))
        };
        let names = self.declared.entry(module.to_string());
        names.or_insert_with(&mut read).clone()
    }

    fn brought(&mut self, module: &str, resolve: &mut Resolve<'_>) -> Arc<Brought> {
        if self.through.is_none() {
            self.read(first_name(module), resolve, &mut |_| {});
            self.take_the_lines(resolve);
        }
        match self.brought.get(module) {
            Some(known) => Arc::clone(known),
            None => self.brought_anew(module, resolve),
        }
    }

    fn brought_anew(&mut self, module: &str, resolve: &mut Resolve<'_>) -> Arc<Brought> {
        let read = (self.through.as_ref())
            .is_none_or(|through| through.iter().any(|it| it == first_name(module)));
        let brought = match read.then(|| self.tree.header_of(module, resolve)) {
            Some(Ok(Some(header))) => self.brought_by(module, &header, resolve),
            _ => Brought::default(),
        };
        let brought = Arc::new(brought);
        (self.brought).insert(module.to_string(), Arc::clone(&brought));
        brought
    }

    /// [`Brought::refused`]
    fn is_refused(&self, header: &Header, resolve: &Resolve<'_>) -> bool {
        let plugins = resolve.plugins();
        let hosted = |root: &str| {
            plugins.of_root(root).is_some() || self.hosts.iter().any(|host| host == root)
        };
        (header.paths.iter()).any(|path| path.syntax && !hosted(first_name(&path.whole)))
    }

    fn brought_by(&mut self, module: &str, header: &Header, resolve: &mut Resolve<'_>) -> Brought {
        let mut brought = Brought {
            alone: header.alone || !header.of_a_text,
            refused: self.is_refused(header, resolve),
            ..Brought::default()
        };
        let found = self.tree.find_all(header, module, resolve);
        let found = header.paths.iter().zip(found);
        for (path, found) in found.filter(|it| it.0.block.is_none()) {
            if path.public && path.unfoldable {
                let a_glob = found.denotes.as_ref().filter(|_| path.local.is_empty());
                (brought.unfoldable).insert(a_glob.unwrap_or(&path.local).clone());
            }
            if path.whole.ends_with(".*") && path.local.is_empty() {
                // (a glob takes a module below its own)
                let below = |it: &String| it.starts_with(&format!("{module}."));
                (brought.globs).extend(found.denotes.filter(below).map(|it| (it, path.public)));
            } else if path.form != Some(LeafForm::Module)
                && !(path.syntax || path.for_a_term || found.all || found.denotes.is_some())
            {
                let behind: Vec<&str> = path.whole.split('.').skip(found.names).collect();
                let of = match (found.module, &behind[..]) {
                    (Ok(holder), [name]) if !path.may_pass => Some((holder, name.to_string())),
                    _ => None,
                };
                brought.leaves.push((path.local.clone(), path.public, of));
            }
        }
        brought
    }
}
