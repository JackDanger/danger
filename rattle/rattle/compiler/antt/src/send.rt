// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies libraries into the facade, and errors out of it. This is trusted.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use crate::facade::Packer;
use crate::import::Import;
use crate::module::Definition;
use crate::parsed::parse;
use crate::{Error, Fields, Level, Location, Module, Signature, Snippet, Subterms, Term, facade};
use base::{ItemPath, Name, checked};
use limits::DEFINITIONS_PER_TASK;
use parallel::{concat, cuts};
use pool::Pool;
use std::collections::BTreeMap;

/// The facade's location ids count through `all`, from `first`.
#[derive(Drop)]
pub struct Locations {
    first: usize,
    all: Vec<Location>,
}

impl Locations {
    pub fn new(first: usize) -> Self {
        Locations {
            first,
            all: Vec::new(),
        }
    }

    pub fn find(&self, location_id: u32) -> Option<Location> {
        let index = (location_id as usize).checked_sub(self.first)?;
        self.all.get(index).copied()
    }

    pub fn count(&self) -> usize {
        self.all.len()
    }

    fn id_at(&self, index: usize) -> u32 {
        checked::to_u32(self.first.saturating_add(index))
    }
}

/// The facade's location id for what has no location.
const NO_LOCATION: u32 = u32::MAX;

pub fn raw_module(locations: &mut Locations, module: &Module) -> facade::Module
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    let mut raw = without_definitions(module);
    let mut terms = facade::packer_of(&raw);
    for definition in module.definitions() {
        add_definition(&mut raw, &mut terms, locations, definition);
    }
    raw
}

pub fn without_definitions(module: &Module) -> facade::Module
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    let mut raw = facade::new_module();
    if module.has_level() {
        facade::take_level(&mut raw);
    }
    if let Some((from, item)) = module.instance() {
        facade::take_instance(&mut raw, raw_path(from), item.as_str());
    }
    for opened in module.opened() {
        facade::open_module(&mut raw, raw_path(opened));
    }
    for used in module.used() {
        facade::use_module(&mut raw, raw_path(used));
    }
    for (from, item) in module.passed_on() {
        facade::pass_on(&mut raw, raw_path(from), item.as_str());
    }
    for (from, item) in module.unfolded() {
        facade::unfold(&mut raw, raw_path(from), item.as_str());
    }
    raw
}

/// This frees each definition as it goes.
pub fn into_raw_module(locations: &mut Locations, mut module: Module) -> facade::Module
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    let mut raw = without_definitions(&module);
    let mut terms = facade::packer_of(&raw);
    for definition in module.take_definitions() {
        add_definition(&mut raw, &mut terms, locations, &definition);
    }
    raw
}

/// Definitions that are in the facade, and aren't yet in their module.
pub struct Sent {
    parts: facade::Parts,
    locations: Vec<Location>,
}

impl Drop for Sent {
    fn drop(&mut self)
        total_if { ⊤ }
        panics_only_if { AnttMayPanic };
}

impl Sent {
    #[partial]
    pub fn new(raw: &facade::Module, definitions: &[Definition], pool: &Pool) -> Self
        panics_only_if { AnttMayPanic }
    {
        let parts = facade::parts_of(raw, definitions.len());
        let locations = pool.map_aside(
            &cuts(definitions.len(), DEFINITIONS_PER_TASK),
            |cut|
                requires { cut.now.end ≤ length definitions.now }
                panics_only_if { AnttMayPanic }
            { send_part(&parts, cut.start(), cut.within(definitions)) },
        );
        Sent {
            parts,
            locations: concat(locations),
        }
    }

    /// The same for several modules, so that no thread waits for the end of each.
    #[partial]
    pub fn each(modules: &[(facade::Module, Vec<Definition>)], pool: &Pool) -> Vec<Self>
        panics_only_if { AnttMayPanic }
    {
        let mut all = Vec::new();
        for (raw, definitions) in modules {
            all.push(Sent {
                parts: facade::parts_of(raw, definitions.len()),
                locations: Vec::new(),
            });
        }

        let mut tasks = Vec::new();
        for (module, (sent, (_, definitions))) in all.iter().zip(modules.iter()).enumerate() {
            for (index, some) in definitions.chunks(DEFINITIONS_PER_TASK).enumerate() {
                let start = index.saturating_mul(DEFINITIONS_PER_TASK);
                tasks.push((module, &sent.parts, start, some));
            }
        }
        let found = pool.map_aside(
            &tasks,
            |it|
                panics_only_if { AnttMayPanic }
            { (it.0, send_part(it.1, it.2, it.3)) },
        );
        for (module, mut locations) in found {
            if let Some(sent) = all.get_mut(module) {
                sent.locations.append(&mut locations);
            }
        }
        all
    }

    /// The module is then as if it had been given them one at a time.
    pub fn add_to(self, raw: &mut facade::Module, locations: &mut Locations)
        total_if { bounds-end }
        panics_only_if { AnttMayPanic }
    {
        let Sent {
            parts,
            locations: mut more,
        } = self;
        facade::add_parts(parts, raw, locations.id_at(locations.count()));
        locations.all.append(&mut more);
    }
}

fn send_part(parts: &facade::Parts, position: usize, definitions: &[Definition]) -> Vec<Location>
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    let (mut part, mut locations) = (facade::begin_part(parts), Locations::new(0));
    let mut terms = facade::packer_of(&part);
    for definition in definitions {
        add_definition(&mut part, &mut terms, &mut locations, definition);
    }
    facade::finish_part(parts, position, part, checked::to_u32(locations.count()));

    let Locations { all, .. } = locations;
    all
}

/// The names to withhold within each location, by its file.
pub type Withheld = BTreeMap<u32, Vec<(Location, Vec<Name>)>>;

pub fn by_file(withheld: Vec<(Location, Vec<Name>)>) -> Withheld {
    let mut files = Withheld::new();
    for it in withheld {
        files.entry(it.0.file()).or_insert(Vec::new()).push(it);
    }
    files
}

/// The module's own locations start at the index `first`.
pub fn withhold(raw: &mut facade::Module, locations: &Locations, first: usize, withheld: &Withheld)
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    for (index, location) in locations.all.iter().skip(first).enumerate() {
        let Some(in_file) = withheld.get(&location.file()) else {
            continue;
        };
        for (scope, names) in in_file {
            if !scope.has_start_of(location) {
                continue;
            }
            for name in names {
                let id = locations.id_at(first.saturating_add(index));
                facade::withhold(raw, id, name.as_str());
            }
        }
    }
}

/// The module's own locations start at the index `first`.
pub fn add_imports(
    raw: &mut facade::Module,
    locations: &mut Locations,
    first: usize,
    imports: &[Import],
)
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    let mut by_file = BTreeMap::new();
    for (index, location) in locations.all.iter().enumerate().skip(first) {
        let in_file = by_file.entry(location.file()).or_insert(Vec::new());
        in_file.push((index, *location));
    }

    for import in imports {
        let Some(in_file) = by_file.get(&import.scope.file()) else {
            continue;
        };

        // One that serves nothing takes no id, so it doesn't change a fingerprint.
        let mut id = None;
        for &(index, location) in in_file {
            if !import.scope.has_start_of(&location) {
                continue;
            }

            let at = match id {
                Some(it) => it,
                None => add_location(locations, import.location),
            };
            id = Some(at);
            let generics = import.generics.join(" ");
            facade::import_line(raw, locations.id_at(index), &import.text, &generics, at);
        }
    }
}

pub fn add_location(locations: &mut Locations, location: Location) -> u32 {
    let location_id = locations.id_at(locations.all.len());
    locations.all.push(location);
    location_id
}

fn add_definition(
    module: &mut facade::Module,
    terms: &mut Packer,
    locations: &mut Locations,
    definition: &Definition,
)
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    send_term(terms, locations, &definition.ty);
    send_term(terms, locations, &definition.body);
    let location_id = match definition.location {
        Some(location) => add_location(locations, location),
        None => NO_LOCATION,
    };
    facade::set_signature(module, raw_signature(&definition.signature));
    facade::define(
        module,
        definition.name.as_str(),
        terms,
        definition.is_opaque,
        location_id,
    );
}

fn raw_signature(signature: &Signature) -> facade::Signature
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    let mut raw = facade::signature_above(raw_level(signature.least()));
    for it in signature.further() {
        facade::push_parameter(&mut raw, it.name.as_str(), it.key, raw_level(&it.least));
    }
    if signature.is_optional() {
        facade::make_optional(&mut raw);
    }
    if signature.may_be_empty() {
        facade::allow_empty(&mut raw);
    }
    if signature.has_no_level() {
        facade::leave_out_level(&mut raw);
    }
    if signature.has_no_instance() {
        facade::leave_out_instance(&mut raw);
    }
    raw
}

fn raw_level(level: &Level) -> facade::Level
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    if level.is_blank() {
        return facade::blank_level();
    }
    let mut raw = facade::level_number(level.constant());
    if let Some(steps) = level.above_logic() {
        facade::raise_to_logic(&mut raw, steps);
    }
    for (index, steps) in level.above_further() {
        facade::raise_to_further(&mut raw, *index, *steps);
    }
    raw
}

fn raw_levels(levels: &[Level]) -> facade::Levels
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    let mut raw = facade::new_levels();
    for level in levels {
        facade::push_level(&mut raw, raw_level(level));
    }
    raw
}

pub fn raw_path(path: &ItemPath) -> facade::Path
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    let mut raw = facade::new_path();
    for name in path.names() {
        facade::push_name(&mut raw, name.as_str());
    }
    raw
}

fn send_term(terms: &mut Packer, locations: &mut Locations, term: &Term)
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    for subterm in Subterms::of(term) {
        send_node(terms, locations, subterm);
    }
    facade::finish(terms);
}

/// Its children are the nodes that follow.
fn send_node(terms: &mut Packer, locations: &mut Locations, term: &Term)
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    match term {
        Term::Global(path, item) => {
            send_path(terms, path);
            facade::global(terms, item.as_str())
        }
        Term::GlobalAt(path, item, levels) => {
            let node = facade::global_at(raw_path(path), item.as_str(), raw_levels(levels));
            facade::push_node(terms, node)
        }
        Term::LevelNumber(level) => {
            facade::push_node(terms, facade::number_of_level(raw_level(level)))
        }
        Term::UniverseAt(level) => facade::push_node(terms, facade::universe_at(raw_level(level))),
        Term::Innermost(index) => facade::innermost(terms, *index),
        Term::Local(level) => facade::local(terms, *level),
        Term::Number(value) => facade::number(terms, 0, *value),
        Term::WideNumber(value) => facade::number(terms, low_half(*value >> 64), low_half(*value)),
        Term::Apply(..) => facade::apply(terms),
        Term::Lambda(name, _) => facade::lambda(terms, name.as_str()),
        Term::Pi(name, ..) => facade::pi(terms, name.as_str()),
        Term::Let(name, ..) => facade::let_in(terms, name.as_str()),
        Term::Pair(..) => facade::pair(terms),
        Term::OrElse(..) => facade::or_else(terms),
        Term::Universe(n) => facade::push_node(terms, facade::universe(*n)),
        Term::UniverseAboveLevel(n) => facade::push_node(terms, facade::universe_above_level(*n)),
        Term::UniverseOfBody => facade::push_node(terms, facade::universe_of_body()),
        Term::OwnUniverse => facade::push_node(terms, facade::own_universe()),
        Term::UniverseAboveBothLevels => {
            facade::push_node(terms, facade::universe_above_both_levels())
        }
        Term::InstancePi(name, ..) => facade::instance_pi(terms, name.as_str()),
        Term::Opened(_) => facade::opened_field(terms),
        Term::Declared(fields) => {
            send_names(terms, fields);
            facade::declared(terms)
        }
        Term::Data(fields) => {
            send_names(terms, fields);
            facade::data_type(terms)
        }
        Term::LetInstance(..) => facade::let_instance(terms),
        Term::Variable(name) => facade::variable(terms, name.as_str()),
        Term::Snippet(snippet) => facade::push_node(terms, raw_snippet(locations, snippet)),
        Term::Tactic(name, fields) => {
            send_names(terms, fields);
            facade::tactic(terms, name.as_str())
        }
        Term::Cases(module, fields) => {
            send_path(terms, module);
            send_names(terms, fields);
            facade::cases(terms, module.names().len())
        }
        Term::RecordType(fields) => {
            send_names(terms, fields);
            facade::record_type(terms)
        }
        Term::Telescope(fields) => {
            send_names(terms, fields);
            facade::telescope(terms)
        }
        Term::Record(fields) => {
            send_names(terms, fields);
            facade::record_value(terms)
        }
        Term::Project(_, field) => facade::project_field(terms, field.as_str()),
    }
}

fn send_path(terms: &mut Packer, path: &ItemPath)
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    for name in path.names() {
        facade::push_word(terms, name.as_str());
    }
}

fn send_names(terms: &mut Packer, mut fields: &Fields)
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    while let Fields::Field(name, _, rest) = fields {
        facade::push_word(terms, name.as_str());
        fields = rest;
    }
}

fn low_half(value: u128) -> u64 {
    (value % 0x1_0000_0000_0000_0000) as u64
}

fn raw_snippet(locations: &mut Locations, snippet: &Snippet) -> facade::Term
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    let location_id = add_location(locations, snippet.location());
    facade::snippet(
        snippet.text(),
        snippet.column(),
        location_id,
        snippet.level(),
    )
}

pub fn read_error(raw: &facade::Error, found: Option<Location>) -> Error
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    let message = String::from(facade::message(raw));
    let Some(location) = found else {
        return Error::Other { message };
    };

    if facade::is_undefined(raw) {
        Error::Undefined { location, message }
    } else if facade::has_range(raw) {
        Error::Rejected {
            location: location.slice(facade::start(raw), facade::end(raw)),
            message: advised(message),
        }
    } else {
        Error::Rejected { location, message }
    }
}

/// Says how to write the word at which the parser stopped, if that may be an author's name.
fn advised(message: String) -> String
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    match reserved_word(&message) {
        Some(word) => {
            format!("{message}\nantt reserves this word; if it is a name, write `«{word}»`")
        }
        None => message,
    }
}

/// A word that doesn't parse alone is reserved.
fn reserved_word(message: &str) -> Option<&str>
    total_if { bounds-end }
    panics_only_if { AnttMayPanic }
{
    let (_, found) = message.rsplit_once(", found `")?;
    let word = found.strip_suffix("`")?;
    let is_plain = word.bytes().all(|it| it.is_ascii_lowercase());
    (is_plain && parse(word).is_empty()).then_some(word)
}
