// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A project: the libraries of one check, each of which may import those added before it.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fmt;
use std::fs::DirEntry;
use std::path::PathBuf;
use std::sync::Arc;
use std::thread::JoinHandle;

use antt_elab::session::RestedOn;

use crate::check::hashed::Hashed;
use crate::check::hashed::Texts;
use crate::check::BUILT_IN;
use crate::floors::Floors;
use crate::floors::TypedBy;
use crate::handles::Handles;
use crate::interface::Bytes;
use crate::interface::Head;
use crate::interface::Interface;
use crate::interface::Stored;
use crate::library::Files;
use crate::library::Library;
use crate::library::Roots;
use crate::library::Source;
use crate::module::Module;
use crate::module::Sum;
use crate::pieces::Pieces;
use crate::pieces::homes::Homes;
use crate::pieces::homes::Listed;
use crate::pieces::layers::in_layers;
use crate::pieces::layers::is_set_apart;
use crate::pieces::layers::layers_of;
use crate::pieces::layers::rejoin;
use crate::pieces::stand_ins::pass_on_directly;
use crate::records::IN_CACHE;
use crate::records::Records;
use crate::threads;

/// The path by which source names a library or a module, like `Geometry.specs.Shapes`.
#[derive(Clone, Default, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub struct Path(Arc<Vec<String>>);

impl Path {
    pub(crate) fn new(names: Vec<String>) -> Path {
        Path(names.into())
    }

    pub(crate) fn names(&self) -> &[String] {
        &self.0
    }

    pub fn push(&mut self, name: &str) {
        Arc::make_mut(&mut self.0).push(name.to_string());
    }
}

impl fmt::Display for Path {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0.join("."))
    }
}

/// A library's own name has one segment in antt. So we join its path with this, and mount the
/// library at the path.
pub(crate) const JOINER: &str = "-";

/// Past this many items, having a module in scope takes longer than reading a snippet does.
const MANY_ITEMS: usize = 1000;

pub(crate) const DAMAGED: &str = "an interface is damaged";

#[derive(Default)]
pub struct Project {
    pub(crate) folders: Vec<(String, PathBuf)>,
    pub(crate) hashed: Hashed,
    /// The folders' modules that are checked even if nothing imports them.
    pub(crate) whole: Vec<String>,
    /// The accepted axioms, each with where its library is.
    pub(crate) axioms: BTreeMap<RestedOn, String>,
    pub(crate) caches: Vec<PathBuf>,
    /// Each with whether the check passes it on.
    pub(crate) interfaces: Vec<(Arc<Interface>, bool)>,
    pub(crate) looking_for_damage: Vec<JoinHandle<()>>,
    /// The interfaces' libraries that each later check has without this one.
    pub(crate) shared: BTreeSet<String>,
    /// The layered modules that this one exports as they came.
    passed_on: BTreeSet<String>,
    pub(crate) records: Records,
    pub(crate) libraries: Vec<Library>,
    pub(crate) exports: BTreeSet<String>,
    pub(crate) reported_alone: BTreeSet<String>,
    pub(crate) indirect: BTreeSet<String>,
    /// The definitions whose bytes are wanted, each after antt's name for its module.
    pub(crate) computed: Vec<(String, String)>,
    pub(crate) handles: Handles,
    redirects: BTreeMap<Path, Path>,
    /// Those of the interfaces' items.
    floors: Floors,
    pub(crate) homes: Homes,
    /// What the stand-ins pass on, in antt's form.
    pub(crate) stand_in_tables: Vec<Vec<u8>>,
    typed_by: Vec<TypedBy>,
    greater_number: Option<(Path, String)>,
    /// Whether a library may name only what it imports. antt's tables of the rest grow with the square of
    /// their count, and only messages read them.
    pub(crate) has_few_mounts: bool,
    /// What was wrong with the inputs, for the check to report.
    pub(crate) problems: Vec<String>,
}

impl Project {
    /// Adds a library that is read from disk, and checked only as far as it is imported.
    pub fn add_folder(&mut self, name: &str, folder: &str) {
        self.folders.push((name.to_string(), folder.into()));
    }

    /// Fails the check if antt finds that library's folder otherwise. `paths` has blanks between them, and
    /// `bytes` a zero after each file.
    pub fn hold_folder(&mut self, name: &str, paths: &str, bytes: &[u8]) {
        match Texts::new(name, paths, bytes) {
            Some(texts) => _ = self.hashed.libraries.insert(name.to_string(), Arc::new(texts)),
            None => self.problems.push(format!("the files of {name} don't fit their paths")),
        }
    }

    /// Checks all of a folder's library, and not only what is imported.
    pub fn check_whole(&mut self, name: &str) {
        let Some((_, folder)) = self.folders.iter().find(|(library, _)| library == name) else {
            return self
                .problems
                .push(format!("no folder has the library {name}"));
        };

        let earlier = self.whole.len();
        if let Some(texts) = self.hashed.libraries.get(name) {
            self.whole.extend(texts.modules().cloned());
        } else if let Err(error) = list_modules(name, folder, &mut self.whole) {
            self.problems
                .push(format!("can't read {}: {error}", folder.display()));
        }
        if self.whole.len() == earlier {
            self.problems
                .push(format!("{} has no modules", folder.display()));
        }
        self.whole.sort();
    }

    /// Takes the folders' checked files from an earlier check's cache, which is only read.
    pub fn add_cache(&mut self, folder: &str) {
        // The link fails unless they reach it, from here or from an interface.
        let folder = PathBuf::from(folder);
        let records = std::fs::read(folder.join(IN_CACHE)).unwrap_or_default();
        self.records.take_from(&records);
        self.caches.push(folder);
    }

    /// Adds the libraries that an earlier check exported. The bytes are trusted.
    pub fn add_interface(&mut self, bytes: &[u8]) {
        let bytes = self.records.take_from(bytes);
        let Some(head) = self.add_head(&bytes, None, false, false) else {
            return;
        };
        match head.with_all_parts(bytes) {
            Some(interface) => self.interfaces.push((Arc::new(interface), false)),
            None => self.problems.push(DAMAGED.to_string()),
        }
    }

    /// The same, from a range of a file that begins with `checksum`, after its records were cut off. The
    /// check keeps only what it needs of that.
    ///
    /// If it is shared, each later check has its libraries from elsewhere, so this one exports nothing
    /// of them. If it is passed on, this one exports it whole.
    #[allow(clippy::too_many_arguments)]
    pub fn add_stored_interface(
        &mut self,
        records: &[u8],
        path: &str,
        start: u64,
        length: u64,
        checksum: &[u8],
        is_shared: bool,
        is_passed_on: bool,
    ) {
        let is_cut = records.last().is_some_and(|it| *it != b'\n');
        if !self.records.take_from(records).is_empty() || is_cut {
            return self.problems.push(DAMAGED.to_string());
        }
        let Some(stored) = Stored::open(path, start, length) else {
            return self.problems.push(DAMAGED.to_string());
        };
        let Some(head) = self.add_head(&stored, Some(checksum), is_shared, is_passed_on) else {
            return;
        };

        let interface = Arc::new(head.over(stored));
        self.looking_for_damage.extend(interface.look_for_damage());
        self.interfaces.push((interface, is_passed_on));
    }

    fn add_head(
        &mut self,
        bytes: &impl Bytes,
        checksum: Option<&[u8]>,
        is_shared: bool,
        is_passed_on: bool,
    ) -> Option<Head> {
        let Some((head, floors, homes)) = Head::read(bytes, checksum) else {
            self.problems.push(DAMAGED.to_string());
            return None;
        };

        for name in head.libraries() {
            if !self.has_library(name) {
                self.libraries.push(Library::new(name, Source::Interface));
            } else if self.has_source(name, |it| !matches!(it, Source::Interface)) {
                self.problems.push(given_both_ways(name));
            }
            if is_shared || is_passed_on {
                self.shared.insert(name.to_string());
            }
        }
        if is_passed_on {
            self.passed_on.extend(homes.modules().cloned());
        }
        self.floors.extend(floors);
        self.homes.extend(homes);
        Some(head)
    }

    /// Adds a library that an author wrote.
    pub fn add_files(&mut self, path: &Path, files: Files) {
        for suffix in files.duplicates() {
            self.problems
                .push(format!("two files define `{path}{suffix}`"));
        }
        self.add_library(path, Source::Files(files));
    }

    /// Has later generated modules find the items of `from` in `to`, which is trusted to pass them on.
    pub fn redirect(&mut self, from: Path, to: Path) {
        self.redirects.insert(from, to);
    }

    /// Names the function that gives the number of the greater of two levels, from their numbers.
    pub fn number_greater_level_by(&mut self, module: Path, item: &str) {
        self.greater_number = Some((module, item.to_string()));
    }

    /// Says that an author's item `f` in `written` has the type `f` + `suffix` in `generated`, and so
    /// its bound on the level.
    pub fn type_by(&mut self, written: Path, generated: Path, suffix: &str) {
        self.typed_by.push(TypedBy {
            written,
            generated,
            suffix: suffix.to_string(),
        });
    }

    /// Adds a library of one generated module.
    pub fn add_module(&mut self, path: &Path, mut module: Module) {
        if !module.passes_on_only_names() {
            self.problems
                .push(format!("{path} may only pass on items by their names"));
        }
        if module.has_wrong_parts {
            self.problems
                .push(format!("a part of {path} is repeated or missing"));
        }

        if let Some((from, _)) = &self.greater_number
            && module
                .definitions
                .iter()
                .any(|it| !it.signature.further.is_empty())
        {
            module.imports.entry(from.clone()).or_default();
            module.greater_number = self.greater_number.clone();
        }

        Arc::make_mut(&mut module.authors_imports).refuse(|from| self.is_indirect(from));
        module.place(path, |import| {
            self.module_name(self.redirects.get(import).unwrap_or(import))
        });
        self.handles.number(&mut module);
        self.add_library(path, Source::Module(module));
    }

    /// Puts a library of files or a generated one in the interface that the check returns.
    pub fn export(&mut self, path: &Path) {
        self.exports.insert(path.0.join(JOINER));
    }

    /// Marks a library that others build on. If a marked one has errors, no unmarked one's are reported.
    pub fn report_alone(&mut self, path: &Path) {
        self.reported_alone.insert(path.0.join(JOINER));
    }

    /// Keeps authors' files, and their imports in later generated modules, from naming a library.
    pub fn mark_indirect(&mut self, path: &Path) {
        self.indirect.insert(path.0.join(JOINER));
    }

    /// Whether no author may import from it.
    fn is_indirect(&self, module: &Path) -> bool {
        let name = self.module_name(module);
        name.split('.')
            .next()
            .is_some_and(|library| self.indirect.contains(library) || is_set_apart(library))
    }

    /// Has the check compute a generated definition, whose type is `Option (List ℕ)`.
    pub fn compute(&mut self, path: &Path, item: &str) {
        self.computed.push((path.0.join(JOINER), item.to_string()));
    }

    /// A copy with no file, generated module or interface.
    pub(crate) fn folders_alone(&self) -> Project {
        let mut project = Project {
            folders: self.folders.clone(),
            hashed: self.hashed.clone(),
            axioms: self.axioms.clone(),
            problems: self.problems.clone(),
            ..Project::default()
        };
        for cache in &self.caches {
            project.add_cache(&cache.to_string_lossy());
        }
        project
    }

    /// Returns the bounds that a later check may need.
    pub(crate) fn divide_by_floor(&mut self, threads: usize) -> Floors {
        let mut floors = std::mem::take(&mut self.floors);
        let (mut private, mut written) = (BTreeSet::new(), BTreeSet::new());
        let mut small = BTreeSet::new();
        for library in &mut self.libraries {
            let Source::Module(module) = &mut library.source else {
                if let Source::Files(_) = library.source {
                    written.insert(library.name.clone());
                }
                continue;
            };

            let is_written = |name: &String| {
                name.split('.')
                    .next()
                    .is_some_and(|it| written.contains(it))
            };
            let authors = module.imports.iter().filter(|(_, name)| is_written(name));
            module.authors = authors.map(|(path, _)| path.clone()).collect();
            let is_read = |path: &Path| {
                self.folders
                    .iter()
                    .any(|(name, _)| path.names().first() == Some(name))
            };
            module.folders = module
                .imports
                .keys()
                .filter(|it| is_read(it))
                .cloned()
                .collect();
            let few = module.imports.iter().filter(|(_, name)| small.contains(*name));
            module.small = few.map(|(path, _)| path.clone()).collect();
            if module.item_count() <= MANY_ITEMS {
                small.insert(library.name.clone());
            }
            floors.add(module, &self.typed_by, threads);
            if !self.exports.contains(&library.name) {
                private.insert(module.path.names().to_vec());
            }
        }

        let mut layered = Vec::from_iter(self.libraries.iter().map(|_| None));
        threads::for_each(self.libraries.iter_mut().zip(&mut layered), threads, |(library, layered)| {
            let is_private = !self.exports.contains(&library.name);
            let is_computed = self.computed.iter().any(|(own, _)| *own == library.name);
            let Source::Module(module) = &mut library.source else {
                return;
            };
            if let Some(lines) = pass_on_directly(module, &self.homes) {
                library.divide(lines);
            } else if !is_private
                && !is_computed
                && let Some((layers, rest)) = in_layers(&library.name, module, threads)
            {
                *layered = Some(library.beside(layers_of(&library.name), layers));
                library.divide(rest);
            } else if let Some(pieces) = Pieces::by_level(&library.name, module, is_private, threads) {
                library.divide(pieces);
            }
        });
        let layered = layered.into_iter().enumerate().filter_map(|(index, it)| Some((index, it?)));
        for (added, (index, layers)) in layered.enumerate() {
            self.add_layers(index + added, layers);
        }
        self.exports.extend(self.homes.libraries_behind(&self.exports));
        floors.retain(|module| !private.contains(module));
        floors
    }

    /// Puts them before the library at this index, which passes their items on.
    fn add_layers(&mut self, index: usize, layers: Library) {
        let owner = &self.libraries[index];
        self.exports.insert(layers.name.clone());
        if self.reported_alone.contains(&owner.name) {
            self.reported_alone.insert(layers.name.clone());
        }
        if let Source::Pieces(pieces) = &owner.source {
            let library = |module: &str| module.split('.').next().unwrap_or_default().to_string();
            let all = pieces.passed_on.iter().map(|it| self.homes.follow(it));
            let shown = Vec::from_iter(all.filter(|it| self.exports.contains(&library(&it.0))));
            self.homes.insert(&owner.name, Listed::new(&owner.name, &shown, &pieces.kept));
        }
        self.libraries.insert(index, layers);
    }

    /// Puts each module that was divided in layers together again.
    pub(crate) fn rejoin_layers(&mut self, threads: usize) {
        for mut library in std::mem::take(&mut self.libraries) {
            if let Source::Pieces(pieces) = &mut library.source
                && let Some(emptied) = pieces.emptied.take()
                && let Some(Source::Pieces(layers)) = self.libraries.pop().map(|it| it.source)
            {
                let mut module = rejoin(layers, *emptied);
                self.exports.remove(&layers_of(&library.name));
                self.homes.remove(&library.name);
                match Pieces::by_level(&library.name, &mut module, false, threads) {
                    Some(pieces) => library.replace(Source::Pieces(pieces)),
                    None => library.replace(Source::Module(module)),
                }
            }
            self.libraries.push(library);
        }
    }

    /// Those that later checks can use.
    pub(crate) fn exported_homes(&self) -> String {
        let is_exported = |it: &String| self.exports.contains(it) || self.passed_on.contains(it);
        self.homes.encode(is_exported)
    }

    /// An exported module isn't divided like this. A piece is part of its items' names in an interface, so
    /// a new definition could rename others, and change the interfaces of later checks that don't use it.
    /// Nor is one whose definitions are computed, since those are found by their names.
    pub(crate) fn divide_large_modules(&mut self, threads: usize) {
        for library in &mut self.libraries {
            if let Source::Module(module) = &mut library.source
                && !self.exports.contains(&library.name)
                && self.computed.iter().all(|(own, _)| *own != library.name)
                && let Some(pieces) = Pieces::take(&library.name, module, threads)
            {
                library.source = Source::Pieces(pieces);
            }
        }
    }

    /// Tells each library how all their paths begin.
    pub(crate) fn share_roots(&mut self) {
        let mut roots = Roots::from([(BUILT_IN.to_string(), BTreeSet::new())]);
        for library in self.libraries.iter().filter(|it| !is_set_apart(&it.name)) {
            let files = library.files().map(|(name, _)| name);
            for name in files.chain([library.name.clone()]) {
                let path = name.replace(JOINER, ".");
                let mut names = path.split('.').map(String::from);
                let root = names.next().unwrap_or_default();
                roots.entry(root).or_default().extend(names.next());
            }
        }
        for (name, folder) in &self.folders {
            let below = roots.entry(name.clone()).or_default();
            if let Some(texts) = self.hashed.libraries.get(name) {
                below.extend(texts.modules().filter_map(|it| Some(it.split('.').nth(1)?.to_string())));
                continue;
            }
            let entries = std::fs::read_dir(folder).into_iter().flatten().flatten();
            let stem = |it: DirEntry| Some(it.path().file_stem()?.to_str()?.to_string());
            below.extend(entries.filter_map(stem));
        }

        let (sum, roots) = (Sum::of(&roots), Arc::new(roots));
        for library in &mut self.libraries {
            (library.roots, library.sum_of_roots) = (roots.clone(), sum);
        }
    }

    /// Returns a file that is a module at the top of its library, and would hide another library there.
    pub(crate) fn find_shadowing_file(&self) -> Option<(u32, &str)> {
        self.libraries.iter().find_map(|library| {
            library.files().find_map(|(name, file)| {
                let below = name.strip_prefix(&library.name)?.strip_prefix('.')?;
                let (root, _) = library.roots.get_key_value(below.split('.').next()?)?;
                Some((file.location_id, root.as_str()))
            })
        })
    }

    /// Returns a folder's name under which antt could find a built-in module, or another library's.
    pub(crate) fn find_shadowing_folder(&self) -> Option<&str> {
        let roots = self
            .libraries
            .iter()
            .filter_map(|library| library.name.split(JOINER).next());
        let mut taken = BTreeSet::from_iter(roots.chain([BUILT_IN]));

        let is_plain = |name: &str| {
            name.chars()
                .all(|it| it.is_ascii_alphanumeric() || it == '_')
        };
        let mut names = self.folders.iter().map(|(name, _)| name.as_str());
        names.find(|name| !is_plain(name) || !taken.insert(name))
    }

    fn add_library(&mut self, path: &Path, source: Source) {
        let name = path.0.join(JOINER);
        if path.0.iter().any(|name| name.contains(JOINER)) || is_set_apart(&name) {
            self.problems
                .push(format!("`{path}` may not contain `{JOINER}`, or end in `.'`"));
        }
        if self.has_source(&name, |it| matches!(it, Source::Interface)) {
            self.problems.push(given_both_ways(&name));
        }
        self.libraries.push(Library::new(&name, source));
    }

    fn has_source(&self, name: &str, is_wanted: fn(&Source) -> bool) -> bool {
        let mut libraries = self.libraries.iter();
        libraries.any(|library| library.name == name && is_wanted(&library.source))
    }

    fn has_library(&self, name: &str) -> bool {
        self.libraries.iter().any(|library| library.name == name)
    }

    /// Returns antt's own name for the module at `path`. As in antt, the longest library's path wins.
    fn module_name(&self, Path(names): &Path) -> String {
        let mut library = (1..=names.len()).map(|len| (names[..len].join(JOINER), &names[len..]));

        match library.rfind(|(name, _)| self.has_library(name)) {
            Some((name, rest)) => [&[name], rest].concat().join("."),
            None => names.join("."),
        }
    }
}

/// The two could be of different builds, and a name could then mean one thing in each.
fn given_both_ways(name: &str) -> String {
    format!("the library `{name}` is both checked here and given by an interface")
}

/// Adds the modules below a folder, which is the module `root`. A folder's own text is in `Lib.antt`.
fn list_modules(
    root: &str,
    folder: &std::path::Path,
    modules: &mut Vec<String>,
) -> std::io::Result<()> {
    let mut open = vec![(root.to_string(), std::fs::read_dir(folder)?)];

    while let Some((parent, entries)) = open.last_mut() {
        let Some(entry) = entries.next() else {
            open.pop();
            continue;
        };
        let path = entry?.path();
        let child = format!(
            "{parent}.{}",
            path.file_stem().unwrap_or_default().display()
        );

        if path.is_dir() {
            open.push((child, std::fs::read_dir(&path)?));
        } else if path.ends_with("Lib.antt") {
            modules.push(parent.clone());
        } else if path.extension().is_some_and(|it| it == "antt") {
            modules.push(child);
        }
    }
    Ok(())
}
