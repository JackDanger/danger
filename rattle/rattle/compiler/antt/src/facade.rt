// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The imports from the facade. We assume only that each is safe to call, and that it ends:
//! it returns or aborts. `AnttMayPanic` is true, so it assumes nothing. It is opaque so that no proof of ours
//! can use it.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

#[rust_path = "antt_facade"]
unsafe extern "Rust" {
    pub type Path;

    #[rust_name = "Path::default"]
    pub safe fn new_path() -> Path
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Path::push"]
    pub safe fn push_name(path: &mut Path, name: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub type Term;

    #[rust_name = "Term::Universe"]
    pub safe fn universe(n: u32) -> Term
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Term::UniverseAboveLevel"]
    pub safe fn universe_above_level(n: u32) -> Term
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Term::UniverseAt"]
    pub safe fn universe_at(level: Level) -> Term
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Term::LevelNumber"]
    pub safe fn number_of_level(level: Level) -> Term
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Term::global_at"]
    pub safe fn global_at(path: Path, item: &str, levels: Levels) -> Term
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Term::universe_of_body"]
    pub safe fn universe_of_body() -> Term
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Term::own_universe"]
    pub safe fn own_universe() -> Term
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Term::universe_above_both_levels"]
    pub safe fn universe_above_both_levels() -> Term
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Term::snippet"]
    pub safe fn snippet(text: &str, column: usize, location_id: u32, level: &str) -> Term
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub type Level;

    #[rust_name = "Level::number"]
    pub safe fn level_number(constant: u32) -> Level
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Level::blank"]
    pub safe fn blank_level() -> Level
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Level::raise_to_logic"]
    pub safe fn raise_to_logic(level: &mut Level, steps: u32)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Level::raise_to_further"]
    pub safe fn raise_to_further(level: &mut Level, index: u32, steps: u32)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub type Levels;

    #[rust_name = "Levels::default"]
    pub safe fn new_levels() -> Levels
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Levels::push"]
    pub safe fn push_level(levels: &mut Levels, level: Level)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub type Signature;

    #[rust_name = "Signature::above"]
    pub safe fn signature_above(least: Level) -> Signature
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Signature::push"]
    pub safe fn push_parameter(signature: &mut Signature, name: &str, key: u64, least: Level)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Signature::make_optional"]
    pub safe fn make_optional(signature: &mut Signature)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Signature::leave_out_level"]
    pub safe fn leave_out_level(signature: &mut Signature)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Signature::allow_empty"]
    pub safe fn allow_empty(signature: &mut Signature)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Signature::leave_out_instance"]
    pub safe fn leave_out_instance(signature: &mut Signature)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub type Packer;

    #[rust_name = "Packer::of"]
    pub safe fn packer_of(module: &Module) -> Packer
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::push_word"]
    pub safe fn push_word(terms: &mut Packer, word: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::push"]
    pub safe fn push_node(terms: &mut Packer, node: Term)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::finish"]
    pub safe fn finish(terms: &mut Packer)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::global"]
    pub safe fn global(terms: &mut Packer, item: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::innermost"]
    pub safe fn innermost(terms: &mut Packer, index: usize)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::local"]
    pub safe fn local(terms: &mut Packer, level: usize)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::number"]
    pub safe fn number(terms: &mut Packer, high: u64, low: u64)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::variable"]
    pub safe fn variable(terms: &mut Packer, name: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::apply"]
    pub safe fn apply(terms: &mut Packer)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::lambda"]
    pub safe fn lambda(terms: &mut Packer, name: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::pi"]
    pub safe fn pi(terms: &mut Packer, name: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::record_type"]
    pub safe fn record_type(terms: &mut Packer)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::let_instance"]
    pub safe fn let_instance(terms: &mut Packer)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::let_in"]
    pub safe fn let_in(terms: &mut Packer, name: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::telescope"]
    pub safe fn telescope(terms: &mut Packer)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::record"]
    pub safe fn record_value(terms: &mut Packer)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::project"]
    pub safe fn project_field(terms: &mut Packer, field: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::or_else"]
    pub safe fn or_else(terms: &mut Packer)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::pair"]
    pub safe fn pair(terms: &mut Packer)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::instance_pi"]
    pub safe fn instance_pi(terms: &mut Packer, name: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::opened"]
    pub safe fn opened_field(terms: &mut Packer)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::tactic"]
    pub safe fn tactic(terms: &mut Packer, name: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::cases"]
    pub safe fn cases(terms: &mut Packer, path_length: usize)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::declared"]
    pub safe fn declared(terms: &mut Packer)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Packer::data"]
    pub safe fn data_type(terms: &mut Packer)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub type Module;

    #[rust_name = "Module::default"]
    pub safe fn new_module() -> Module
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Module::set_signature"]
    pub safe fn set_signature(module: &mut Module, signature: Signature)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Module::take_level"]
    pub safe fn take_level(module: &mut Module)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Module::take_instance"]
    pub safe fn take_instance(module: &mut Module, from: Path, item: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Module::fingerprint"]
    pub safe fn fingerprint(module: &Module) -> Fingerprint
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Module::open"]
    pub safe fn open_module(module: &mut Module, opened: Path)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Module::use_module"]
    pub safe fn use_module(module: &mut Module, used: Path)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Module::pass_on"]
    pub safe fn pass_on(module: &mut Module, from: Path, item: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Module::unfold"]
    pub safe fn unfold(module: &mut Module, from: Path, item: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Module::withhold"]
    pub safe fn withhold(module: &mut Module, location_id: u32, name: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Module::import_line"]
    pub safe fn import_line(module: &mut Module, snippet: u32, text: &str, generics: &str, at: u32)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Module::define_sent"]
    pub safe fn define(
        module: &mut Module,
        name: &str,
        terms: &mut Packer,
        opaque: bool,
        location_id: u32,
    )
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub type Parts: Send + Sync;

    #[rust_name = "Parts::of"]
    pub safe fn parts_of(module: &Module, total: usize) -> Parts
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Parts::begin"]
    pub safe fn begin_part(parts: &Parts) -> Module
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Parts::finish"]
    pub safe fn finish_part(parts: &Parts, position: usize, part: Module, location_count: u32)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Parts::add_to"]
    pub safe fn add_parts(parts: Parts, module: &mut Module, first_location_id: u32)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub type Files;

    #[rust_name = "Files::default"]
    pub safe fn new_files() -> Files
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Files::add"]
    pub safe fn add_file(files: &mut Files, path: &str, text: &str, location_id: u32)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub type Project;

    #[rust_name = "Project::default"]
    pub safe fn new_project() -> Project
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Project::add_folder"]
    pub safe fn add_folder(project: &mut Project, name: &str, folder: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Project::hold_folder"]
    pub safe fn hold_folder(project: &mut Project, name: &str, paths: &str, bytes: &[u8])
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Project::check_whole"]
    pub safe fn check_whole(project: &mut Project, library: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Project::accept_axiom"]
    pub safe fn accept_axiom(project: &mut Project, name: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Project::describe_axioms"]
    pub safe fn describe_axioms(project: &Project, cache: &str, threads: usize) -> Report
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Project::add_cache"]
    pub safe fn add_cache(project: &mut Project, folder: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Project::number_greater_level_by"]
    pub safe fn number_greater_level_by(project: &mut Project, module: Path, item: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Project::type_by"]
    pub safe fn type_by(project: &mut Project, written: Path, generated: Path, suffix: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Project::add_interface"]
    pub safe fn add_interface(project: &mut Project, bytes: &[u8])
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Project::add_stored_interface"]
    pub safe fn add_stored_interface(
        project: &mut Project,
        records: &[u8],
        path: &str,
        start: u64,
        length: u64,
        checksum: &[u8],
        is_shared: bool,
        is_passed_on: bool,
    )
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Project::add_files"]
    pub safe fn add_files(project: &mut Project, library: &Path, files: Files)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Project::redirect"]
    pub safe fn redirect(project: &mut Project, from: Path, to: Path)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Project::add_module"]
    pub safe fn add_module(project: &mut Project, library: &Path, module: Module)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Project::export"]
    pub safe fn export(project: &mut Project, library: &Path)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Project::report_alone"]
    pub safe fn report_alone(project: &mut Project, library: &Path)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Project::mark_indirect"]
    pub safe fn mark_indirect(project: &mut Project, library: &Path)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Project::compute"]
    pub safe fn compute(project: &mut Project, library: &Path, item: &str)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub safe fn check(project: Project, cache: &str, threads: usize) -> Report
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub type Fingerprint;

    #[rust_name = "Fingerprint::word"]
    pub safe fn fingerprint_word(fingerprint: &Fingerprint, index: usize) -> u64
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub type Names;

    pub safe fn public_functions(text: &str) -> Names
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub safe fn given_fields(text: &str) -> Names
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub safe fn public_modules(text: &str) -> Names
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub safe fn named_paths(text: &str) -> Names
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Names::count"]
    pub safe fn name_count(names: &Names) -> usize
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Names::get"]
    pub safe fn name_at(names: &Names, index: usize) -> &str
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub type Product;

    #[rust_name = "Product::new"]
    pub safe fn product(text: &str) -> Product
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Product::variable"]
    pub safe fn product_variable(product: &Product) -> &str
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Product::count"]
    pub safe fn factor_count(product: &Product) -> usize
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Product::head"]
    pub safe fn factor_head(product: &Product, index: usize) -> &str
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Product::start"]
    pub safe fn factor_start(product: &Product, index: usize) -> usize
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Product::end"]
    pub safe fn factor_end(product: &Product, index: usize) -> usize
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub safe fn binds_elsewhere(text: &str, name: &str, position: usize) -> bool
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub safe fn binders(text: &str) -> Names
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub safe fn arguments(text: &str, head: &str, index: usize) -> Names
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub safe fn names_in_import(text: &str) -> Names
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub safe fn whole_paths(import: &str, path: &str) -> Names
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub type Parsed;

    #[rust_name = "Parsed::new"]
    pub safe fn parsed(text: &str) -> Parsed
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Parsed::count"]
    pub safe fn part_count(parsed: &Parsed) -> usize
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Parsed::kind"]
    pub safe fn part_kind(parsed: &Parsed, part: usize) -> u32
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Parsed::name"]
    pub safe fn part_name(parsed: &Parsed, part: usize) -> &str
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Parsed::first"]
    pub safe fn first_child(parsed: &Parsed, part: usize) -> u32
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Parsed::child_count"]
    pub safe fn child_count(parsed: &Parsed, part: usize) -> u32
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub safe fn has_hash(bytes: &[u8], hash: &str) -> bool
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub safe fn records_length(interface: &[u8]) -> usize
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub type Report;

    #[rust_name = "Report::is_accepted"]
    pub safe fn is_accepted(report: &Report) -> bool
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Report::interface"]
    pub safe fn interface(report: &Report) -> &[u8]
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Report::axioms"]
    pub safe fn described_axioms(report: &Report) -> Names
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Report::computed_count"]
    pub safe fn computed_count(report: &Report) -> usize
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Report::computed"]
    pub safe fn computed_at(report: &Report, index: usize) -> &[u8]
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Report::error_count"]
    pub safe fn error_count(report: &Report) -> usize
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Report::error"]
    pub safe fn error_at(report: &Report, index: usize) -> Error
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    pub type Error;

    #[rust_name = "Error::location_id"]
    pub safe fn location_id(error: &Error) -> u32
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Error::has_range"]
    pub safe fn has_range(error: &Error) -> bool
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Error::start"]
    pub safe fn start(error: &Error) -> u32
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Error::end"]
    pub safe fn end(error: &Error) -> u32
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Error::is_undefined"]
    pub safe fn is_undefined(error: &Error) -> bool
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };

    #[rust_name = "Error::message"]
    pub safe fn message(error: &Error) -> &str
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

unsafe impl Drop for Path {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

unsafe impl Drop for Term {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

unsafe impl Drop for Level {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

unsafe impl Drop for Levels {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

unsafe impl Drop for Signature {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

unsafe impl Drop for Packer {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

unsafe impl Drop for Module {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

unsafe impl Drop for Parts {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

unsafe impl Drop for Files {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

unsafe impl Drop for Project {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

unsafe impl Drop for Fingerprint {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

unsafe impl Drop for Names {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

unsafe impl Drop for Product {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

unsafe impl Drop for Parsed {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

unsafe impl Drop for Report {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

unsafe impl Drop for Error {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}
