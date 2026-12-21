// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What one check takes and gives.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };
ghost {
  from Rattle.antt.specs.Project use
    Accepted, definitions_of, generated, libraries_of, sent_to, unseen
};
ghost { from RattleLemmas.Results use IfOk };

use crate::import::Import;
use crate::send::{
    Locations, Sent, add_imports, add_location, by_file, into_raw_module, raw_module, raw_path,
    read_error, withhold, without_definitions,
};
use crate::{Definition, Error, Location, Mentions, Module, facade};
use base::{ItemPath, Name};
use pool::Pool;
use std::collections::{BTreeMap, BTreeSet};

/// A large module's location ids are apart from the others. So an edit to it doesn't change the libraries
/// before it, and antt can take those from its cache.
const FIRST_LARGE_ID: usize = 0x8000_0000;

/// An antt file that an author wrote.
#[derive(Drop)]
pub struct File {
    path: String,
    text: String,
    location: Location,
}

impl File {
    /// `path` is relative to the file's library, like `Lib.antt` or `Lists/Sorted.antt`.
    pub fn new(path: &str, text: &str, location: Location) -> Self {
        File {
            path: String::from(path),
            text: String::from(text),
            location,
        }
    }

    pub fn path(&self) -> &str {
        self.path.as_str()
    }

    pub fn location(&self) -> Location {
        self.location
    }

    pub fn text(&self) -> &str {
        self.text.as_str()
    }

    /// The functions that it declares `pub`, by antt's parser. A file that doesn't parse has none.
    pub fn public_functions(&self) -> Vec<String>
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        crate::positions::strings(&facade::public_functions(self.text()))
    }

    /// The children that it declares by `pub mod`.
    pub fn public_modules(&self) -> Vec<String>
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        crate::positions::strings(&facade::public_modules(self.text()))
    }

    /// Each field of each function whose result is written as a record, as `function.field`.
    pub fn given_fields(&self) -> Vec<String>
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        crate::positions::strings(&facade::given_fields(self.text()))
    }

    /// Its path inside this top-level module, whose own file is `Lib.antt`.
    pub fn path_in(&self, module: &str) -> Option<&str> {
        match self.path().strip_prefix(module)? {
            ".antt" => Some("Lib.antt"),
            rest => rest.strip_prefix("/"),
        }
    }

    /// The dotted paths by which it may name other modules. Each may go on past its module.
    pub fn named_paths(&self) -> Vec<String>
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        crate::positions::strings(&facade::named_paths(self.text()))
    }

    /// The same file at another path.
    pub fn at(mut self, path: &str) -> Self {
        self.path = String::from(path);
        self
    }
}

/// The libraries that a check exported, without opaque bodies, and what they mention of the others, but for
/// those that later checks are given anyway ([`Later`]).
///
/// Editing an exported body that nothing can unfold mostly doesn't change it. It starts with records of
/// what its check read, by which [`Project::check_last`] refuses interfaces from two builds. That can't
/// tell that an interface is merely older than its sources.
#[derive(Drop)]
pub struct Interface {
    bytes: Vec<u8>,
}

impl Interface {
    /// antt trusts that an earlier check wrote these bytes. It notices damage, but not forgery.
    pub fn from_bytes(bytes: Vec<u8>) -> Self {
        Interface { bytes }
    }

    pub fn into_bytes(self) -> Vec<u8> {
        let Interface { bytes } = self;
        bytes
    }

    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    /// Splits an interface's bytes into its records and the rest, which is an interface too. The last
    /// check fails unless the records reach it in some other.
    pub fn split_records(bytes: &[u8]) -> (&[u8], &[u8])
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        let length = facade::records_length(bytes);
        match (bytes.get(..length), bytes.get(length..)) {
            (Some(records), Some(rest)) => (records, rest),
            _ => (&[], bytes),
        }
    }
}

/// An interface that is left in a file, for antt to read.
#[derive(Drop)]
pub struct StoredInterface {
    /// Those that were split off, if the check needs them.
    pub records: Vec<u8>,
    pub path: String,
    pub start: u64,
    pub length: u64,
    /// Its first bytes, which tie it to the file that named it.
    pub checksum: Vec<u8>,
}

/// How later checks get the items of an interface that this check mentions.
#[derive(Clone, Copy)]
pub enum Later {
    /// This check exports those items.
    Carried,
    /// They have the interface from elsewhere.
    Shared,
    /// This check exports the whole interface.
    PassedOn,
}

/// A list of libraries. Each may import those of the folders and interfaces, and those that were
/// added before it.
pub struct Project {
    raw: facade::Project,
    libraries: Vec<(ItemPath, Source)>,
    /// The facade gets them only when the check begins.
    axioms: Vec<String>,
    withheld: Vec<(Location, Vec<Name>)>,
    large_locations: Locations,
    imports: Vec<Import>,
    /// See [`Project::follow_earlier_split`].
    earlier_moves: Vec<(ItemPath, BTreeSet<Name>)>,
    has_exports: bool,
}

impl Drop for Project {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

enum Source {
    Files(Vec<File>),
    Module(Module),
    Large(LargeModule),
    /// Only a record: the facade has it already.
    Redirect(ItemPath),
}

impl Drop for Source {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

/// A generated module that is built a few definitions at a time, in one project. It keeps them packed, so
/// they can't be read back.
pub struct LargeModule {
    raw: facade::Module,
}

impl Drop for LargeModule {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

/// Generated modules that are already in the facade, by their positions among the libraries.
type Ahead = BTreeMap<usize, (facade::Module, Sent)>;

impl Project {
    pub fn new<level l>() -> Self
        logic l
        ensures libraries { (libraries_of {l}) result ≡ [] }
        ensures axioms { result.axioms ≡ [] }
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        Project {
            raw: facade::new_project(),
            libraries: Vec::new(),
            axioms: Vec::new(),
            withheld: Vec::new(),
            large_locations: Locations::new(FIRST_LARGE_ID),
            imports: Vec::new(),
            earlier_moves: Vec::new(),
            has_exports: true,
        }
    }

    /// Adds a library that antt reads from disk, and checks as far as it is imported.
    pub fn add_folder<level l>(&mut self, library: &str, folder: &str)
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        facade::add_folder(&mut self.raw, library, folder);
    }

    /// Fails the check if antt finds that library's folder otherwise. `paths` has blanks between them, and
    /// `bytes` a zero after each file.
    pub fn hold_folder<level l>(&mut self, library: &str, paths: &str, bytes: &[u8])
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        facade::hold_folder(&mut self.raw, library, paths, bytes);
    }

    /// Checks all of a folder's library, and not only what is imported.
    pub fn check_whole<level l>(&mut self, library: &str)
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        facade::check_whole(&mut self.raw, library);
    }

    /// Lets the check rest on an axiom of `Prim` or of a folder that was added. Another library's fails the check.
    pub fn accept_axiom<level l>(&mut self, name: &str)
        logic l
        ensures libraries { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
        ensures axioms { self.new.axioms ≡ self.old.axioms ++ [ name.now ] }
    {
        self.axioms.push(String::from(name));
    }

    /// For each of these axioms, its name, where its library is, and its statement as antt's kernel holds it.
    /// A repeated name counts once.
    pub fn describe_axioms(
        mut self,
        names: &[String],
        cache: &str,
        threads: usize,
    ) -> Result<Vec<String>, Vec<Error>>
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        for name in names {
            facade::accept_axiom(&mut self.raw, name);
        }
        let report = facade::describe_axioms(&self.raw, cache, threads);
        if facade::is_accepted(&report) {
            return Ok(crate::positions::strings(&facade::described_axioms(&report)));
        }
        Err(vec![read_error(&facade::error_at(&report, 0), None)])
    }

    /// Reuses an earlier check's work on the same folders. The cache is only read.
    pub fn add_cache<level l>(&mut self, cache: &str)
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        facade::add_cache(&mut self.raw, cache);
    }

    /// Names the function that gives the number of the greater of two levels, from their numbers.
    pub fn number_greater_level_by<level l>(&mut self, module: &ItemPath, item: &str)
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        facade::number_greater_level_by(&mut self.raw, raw_path(module), item);
    }

    /// Says that an author's item `f` in `written` has the type `f` + `suffix` in `generated`, and so its
    /// bound on the level.
    pub fn type_by<level l>(&mut self, written: &ItemPath, generated: &ItemPath, suffix: &str)
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        facade::type_by(
            &mut self.raw,
            raw_path(written),
            raw_path(generated),
            suffix,
        );
    }

    /// Adds the libraries that an earlier check exported.
    pub fn add_interface<level l>(&mut self, interface: &Interface)
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        facade::add_interface(&mut self.raw, interface.as_bytes());
    }

    pub fn add_stored<level l>(&mut self, interface: &StoredInterface, later: Later)
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        facade::add_stored_interface(
            &mut self.raw,
            &interface.records,
            &interface.path,
            interface.start,
            interface.length,
            &interface.checksum,
            matches!(later, Later::Shared),
            matches!(later, Later::PassedOn),
        );
    }

    /// Adds a library that an author wrote. Its root is `Lib.antt`, unless it has no files at all.
    pub fn add_files<level l>(&mut self, library: ItemPath, files: Vec<File>)
        logic l
        ensures libraries {
            (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old ++ [ (library, unseen) ]
        }
        ensures axioms { self.new.axioms ≡ self.old.axioms }
    {
        self.libraries.push((library, Source::Files(files)));
    }

    /// Adds a library of one generated module.
    pub fn add_module<level l>(&mut self, library: ItemPath, definitions: Module)
        logic l
        ensures {
            (libraries_of {l}) self.new
            ≡ (libraries_of {l}) self.old ++ [ (library, generated (definitions_of definitions)) ]
        }
    {
        self.libraries.push((library, Source::Module(definitions)));
    }

    pub fn begin_large<level l>(&mut self, start: &Module) -> LargeModule
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        LargeModule {
            raw: raw_module(&mut self.large_locations, start),
        }
    }

    #[partial]
    pub fn extend_large<level l>(
        &mut self,
        large: &mut LargeModule,
        more: Vec<Definition>,
        pool: &Pool,
    )
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
        panics_only_if { AnttMayPanic }
    {
        let sent = Sent::new(&large.raw, &more, pool);
        sent.add_to(&mut large.raw, &mut self.large_locations);
        parallel::drop_all(pool, more);
    }

    /// Adds a library of one large module.
    pub fn add_large<level l>(&mut self, library: ItemPath, large: LargeModule)
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old ++ [ (library, unseen) ] }
    {
        self.libraries.push((library, Source::Large(large)));
    }

    /// Puts a library in the interface. It can't be one that is read from a folder.
    pub fn export<level l>(&mut self, library: &ItemPath)
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        if self.has_exports {
            facade::export(&mut self.raw, &raw_path(library));
        }
    }

    /// Ignores each later call of [`Project::export`]. antt then needn't load the modules that it has cached.
    pub fn export_no_more<level l>(&mut self)
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
    {
        self.has_exports = false;
    }

    /// Marks a library that others build on. If a marked one has errors, no unmarked one's are reported.
    pub fn report_alone<level l>(&mut self, library: &ItemPath)
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        facade::report_alone(&mut self.raw, &raw_path(library));
    }

    /// Keeps authors' files and imports from naming a library. Generated modules still cite it.
    pub fn mark_indirect<level l>(&mut self, library: &ItemPath)
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        facade::mark_indirect(&mut self.raw, &raw_path(library));
    }

    /// Asks [`Project::into_bytes`] for a generated definition, whose type is `Option (List ℕ)`.
    pub fn compute<level l>(&mut self, library: &ItemPath, item: &str)
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        facade::compute(&mut self.raw, &raw_path(library), item);
    }

    /// Has generated modules find the items of `from` in `to`, which is trusted to pass them on.
    pub fn redirect<level l>(&mut self, from: &ItemPath, to: &ItemPath)
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old ++ [ (from.now, sent_to to.now) ] }
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        facade::redirect(&mut self.raw, raw_path(from), raw_path(to));
        self.libraries
            .push((from.clone(), Source::Redirect(to.clone())));
    }

    /// Keeps opened modules' items of these names from the snippets that start within each location. A
    /// variable of such a name stays in scope.
    pub fn withhold<level l>(&mut self, mut names: Vec<(Location, Vec<Name>)>)
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
    {
        self.withheld.append(&mut names);
    }

    /// Each serves its snippets in every generated module after the library that it names.
    pub fn import<level l>(&mut self, mut imports: Vec<Import>)
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
    {
        self.imports.append(&mut imports);
    }

    /// In each of the authors' libraries that has this module, makes it a library of its own, which the
    /// root needn't declare and can't import. The generated modules after it cite it for what only its files
    /// declare, and their snippets can name it if they can name the root. A large module is left as it is.
    #[partial]
    pub fn split_off(&mut self, module: &str)
        panics_only_if { AnttMayPanic }
    {
        let mut moves = Vec::new();
        for (path, names) in std::mem::replace(&mut self.earlier_moves, Vec::new()) {
            let own = path.child(module);
            moves.push((path, own, names));
        }
        for (path, source) in std::mem::replace(&mut self.libraries, Vec::new()) {
            match source {
                Source::Files(files) => {
                    let names = moved_by_split(&files, module);
                    let (kept, moved) = split_files(files, module);
                    if moved.is_empty() {
                        self.add_files(path, kept);
                        continue;
                    }

                    let own = path.child(module);
                    self.add_files(path.clone(), kept);
                    self.add_files(own.clone(), moved);
                    moves.push((path, own, names));
                }
                Source::Module(mut generated) => {
                    for (from, to, names) in &moves {
                        follow_split(&mut generated, from, to, names);
                    }
                    self.add_module(path, generated);
                }
                Source::Large(large) => self.add_large(path, large),
                Source::Redirect(to) => self.libraries.push((path, Source::Redirect(to))),
            }
        }
    }

    /// Leaves out each definition of `mentions`'s libraries that nothing else leads to, so antt doesn't
    /// check it. `mentions` has to have what the large modules mention.
    #[partial]
    #[never_panics]
    pub fn drop_unmentioned(&mut self, mut mentions: Mentions, pool: &Pool) {
        for (path, source) in &self.libraries {
            match source {
                Source::Files(files) => {
                    for file in files {
                        mentions.add_text(file.text());
                    }
                }
                Source::Module(module) => mentions.add_module(path, module, pool),
                Source::Large(_) | Source::Redirect(_) => {}
            }
        }
        for import in &self.imports {
            mentions.add_text(&import.text);
        }

        mentions.close();
        for (path, source) in &mut self.libraries {
            if let Source::Module(module) = source {
                parallel::drop_all(pool, mentions.keep_in(path, module));
            }
        }
    }

    /// Each of the authors' libraries so far, with the functions that [`Project::split_off`] will move, or
    /// that an earlier check moved.
    #[partial]
    pub fn moves_by_split(&self, module: &str) -> Vec<(ItemPath, BTreeSet<Name>)>
        panics_only_if { AnttMayPanic }
    {
        let mut moves = Vec::new();
        for (path, names) in &self.earlier_moves {
            moves.push((path.clone(), names.clone()));
        }
        for (path, source) in &self.libraries {
            if let Source::Files(files) = source {
                moves.push((path.clone(), moved_by_split(files, module)));
            }
        }
        moves
    }

    /// Says that this library comes from an interface whose check split it, and moved these functions. Then
    /// [`Project::split_off`] treats the generated modules as if it had split the library itself.
    pub fn follow_earlier_split<level l>(&mut self, library: ItemPath, moved: BTreeSet<Name>)
        logic l
        ensures { (libraries_of {l}) self.new ≡ (libraries_of {l}) self.old }
    {
        self.earlier_moves.push((library, moved));
    }

    /// Checks every file and generated module. It refuses any hole and any axiom that wasn't accepted, and
    /// fails if antt catches a fault of its own. Outside a folder, it also refuses antt's warnings about a
    /// pattern's variable, but no other warning.
    ///
    /// If it exports anything, it assumes that its interfaces are from one build.
    ///
    /// antt keeps its work in the folder `cache`, and skips most of what hasn't changed since the last
    /// check there. Only one check may use a cache at a time.
    pub fn check(self, cache: &str, threads: usize) -> Result<Interface, Vec<Error>>
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        let report = self.run(cache, threads, Ahead::new())?;
        Ok(Interface::from_bytes(facade::interface(&report).to_vec()))
    }

    /// The same check, but the pool hands antt the generated modules. Its workers then exit, since an idle
    /// thread keeps the memory that others have freed for it.
    #[partial]
    pub fn check_on(
        mut self,
        cache: &str,
        threads: usize,
        pool: &Pool,
    ) -> Result<Interface, Vec<Error>>
        panics_only_if { AnttMayPanic }
    {
        let ahead = self.send_ahead(pool);
        pool.dismiss_workers();
        let report = self.run(cache, threads, ahead)?;
        Ok(Interface::from_bytes(facade::interface(&report).to_vec()))
    }

    #[partial]
    fn send_ahead(&mut self, pool: &Pool) -> Ahead
        panics_only_if { AnttMayPanic }
    {
        let (mut positions, mut modules) = (Vec::new(), Vec::new());
        for (position, (_, source)) in self.libraries.iter_mut().enumerate() {
            if let Source::Module(module) = source {
                positions.push(position);
                modules.push((without_definitions(module), module.take_definitions()));
            }
        }

        let (each, mut ahead, mut garbage) = (Sent::each(&modules, pool), Ahead::new(), Vec::new());
        for ((position, sent), (raw, mut definitions)) in positions.iter().zip(each).zip(modules) {
            ahead.insert(*position, (raw, sent));
            garbage.append(&mut definitions);
        }
        parallel::drop_all(pool, garbage);
        ahead
    }

    /// The same check, which gives what each definition computes to. That is empty unless it is some bytes.
    pub fn into_bytes(self, cache: &str, threads: usize) -> Result<Vec<Vec<u8>>, Vec<Error>>
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        let (report, mut all) = (self.run(cache, threads, Ahead::new())?, Vec::new());
        for index in 0..facade::computed_count(&report) {
            all.push(facade::computed_at(&report, index).to_vec());
        }
        Ok(all)
    }

    fn run(
        self,
        cache: &str,
        threads: usize,
        mut ahead: Ahead,
    ) -> Result<facade::Report, Vec<Error>>
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        let Project {
            mut raw,
            libraries,
            axioms,
            withheld,
            mut large_locations,
            imports,
            earlier_moves: _,
            has_exports: _,
        } = self;

        let (mut locations, ready) = (Locations::new(0), ready_at(imports, &libraries));
        let (mut imports, mut index, withheld) = (Vec::new(), 0usize, by_file(withheld));
        for (path, source) in libraries {
            // They keep their order, since an import's terms see the earlier ones.
            let mut position = 0usize;
            for (at, import) in &ready {
                if *at == index {
                    imports.insert(position.min(imports.len()), import.clone());
                }
                position = position.saturating_add(usize::from(*at <= index));
            }
            let early = ahead.remove(&index);
            index = index.saturating_add(1);

            let (path, first) = (raw_path(&path), locations.count());
            match source {
                Source::Files(files) => {
                    facade::add_files(&mut raw, &path, raw_files(&mut locations, &files))
                }
                Source::Module(module) => {
                    let mut sent = match early {
                        Some((mut start, definitions)) => {
                            definitions.add_to(&mut start, &mut locations);
                            start
                        }
                        None => into_raw_module(&mut locations, module),
                    };
                    withhold(&mut sent, &locations, first, &withheld);
                    add_imports(&mut sent, &mut locations, first, &imports);
                    facade::add_module(&mut raw, &path, sent)
                }
                Source::Large(large) => {
                    let LargeModule { raw: mut module } = large;
                    withhold(&mut module, &large_locations, 0, &withheld);
                    add_imports(&mut module, &mut large_locations, 0, &imports);
                    facade::add_module(&mut raw, &path, module)
                }
                Source::Redirect(_) => {}
            }
        }

        for name in &axioms {
            facade::accept_axiom(&mut raw, name);
        }
        // These are small, but keep many of the heap's pages in use.
        drop((ready, imports, withheld));

        // The heap keeps what was freed for later blocks, but antt has an allocator of its own.
        heap::release_kept();

        let report = facade::check(raw, cache, threads);
        if facade::is_accepted(&report) {
            return Ok(report);
        }

        let mut errors = Vec::new();
        for index in 0..facade::error_count(&report) {
            let error = facade::error_at(&report, index);
            let id = facade::location_id(&error);
            errors.push(read_error(&error, locations.find(id).or(large_locations.find(id))));
        }
        Err(errors)
    }

    /// The same, but it also checks that its interfaces are from one build. So it may export nothing.
    /// It gives the axioms that it accepted.
    pub fn check_last<level l>(self, cache: &str, threads: usize) -> Result<Vec<String>, Vec<Error>>
        logic l
        ensures accepted { IfOk result λ axioms. (Accepted {l}) axioms ((libraries_of {l}) self) }
        ensures own { IfOk result λ axioms. axioms ≡ self.axioms }
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        let axioms = self.axioms.clone();
        if self.check(cache, threads)?.as_bytes().is_empty() {
            return Ok(axioms);
        }
        let message = String::from("the last check of a build can't leave a library for others");
        Err(vec![Error::Other { message }])
    }
}

/// Each import, with the index of the first library that can have it.
fn ready_at(imports: Vec<Import>, libraries: &[(ItemPath, Source)]) -> Vec<(usize, Import)> {
    let mut ready = Vec::new();
    for import in imports {
        let (mut at, mut count) = (0, 0usize);
        for (path, source) in libraries {
            count = count.saturating_add(1);
            if import.is_from(path) && !matches!(source, Source::Redirect(_)) {
                at = count;
            }
        }
        ready.push((at, import));
    }
    ready
}

/// The files outside a module, and then those in it, as a library.
fn split_files(files: Vec<File>, module: &str) -> (Vec<File>, Vec<File>) {
    let (mut outside, mut inside) = (Vec::new(), Vec::new());
    for file in files {
        match file.path_in(module) {
            Some(path) => inside.push(File::new(path, file.text(), file.location)),
            None => outside.push(file),
        }
    }
    (outside, inside)
}

#[partial]
#[never_panics]
fn follow_split(generated: &mut Module, from: &ItemPath, to: &ItemPath, moved: &BTreeSet<Name>) {
    if generated.used().contains(from) {
        generated.use_module(to.clone());
    }
    for mut definition in generated.take_definitions() {
        definition.follow_moves(from, to, moved);
        generated.add(definition);
    }
}

/// The functions that only this module's files declare, which [`Project::split_off`] moves.
#[partial]
pub fn moved_by_split(files: &[File], module: &str) -> BTreeSet<Name>
    panics_only_if { AnttMayPanic }
{
    let mut names = BTreeSet::new();
    for file in files {
        if file.path_in(module).is_some() {
            for name in &file.public_functions() {
                names.insert(Name::new(name));
            }
        }
    }
    for file in files {
        if !names.is_empty() && file.path_in(module).is_none() {
            for name in &file.public_functions() {
                names.remove(&Name::new(name));
            }
        }
    }
    names
}

fn raw_files(locations: &mut Locations, files: &[File]) -> facade::Files
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    let mut raw = facade::new_files();
    for file in files {
        let location_id = add_location(locations, file.location);
        facade::add_file(
            &mut raw,
            file.path.as_str(),
            file.text.as_str(),
            location_id,
        );
    }
    raw
}
