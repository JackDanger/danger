// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Divides a generated module into pieces. Each is a private child of the module, which passes on all
//! their items, so whoever imports it sees the same definitions under the same names.
//!
//! A large module is divided since antt mostly checks a module on one thread. Such a piece cites only
//! earlier ones. One whose definitions differ in their levels is divided by those, since antt takes a bound
//! only on a module's first line. An exported one keeps what it can, since an interface has a row for
//! each item that is passed on. But a large one is divided in layers (`pieces/layers.rs`).

pub(crate) mod homes;
pub(crate) mod layers;
pub(crate) mod stand_ins;

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::collections::HashMap;
use std::collections::HashSet;
use std::hash::Hash;
use std::hash::Hasher;
use std::ptr;
use std::sync::Arc;

use antt_elab::ast::Passes;
use antt_elab::plugin::BuiltModule;
use antt_elab::plugin::BuiltUse;
use antt_terms::store::FixedState;

use crate::module::Bytes;
use crate::module::Definition;
use crate::module::Module;
use crate::module::Sum;
use crate::module::level_of_the_line;
use crate::module::pub_use;
use crate::order::postorder;
use crate::pieces::layers::LAYERS;
use crate::pieces::layers::is_set_apart;
use crate::project::Path;
use crate::threads;

/// A piece's name is its module's, this and a number.
const PIECE: &str = ".piece'";

pub(crate) fn is_piece(module: &str) -> bool {
    module.contains(PIECE)
}

// The number of pieces doesn't go by the threads, so that those change no output.
const DEFINITIONS_PER_PIECE: usize = 32;
const MOST_PIECES: usize = 32;
const MANY_TOGETHER: usize = 64;
const DEFINITIONS_PER_EARLY_PIECE: usize = 8;
const EARLY_OF_ONE_SET: usize = 16;
const EARLY_ROUNDS: usize = 2;
/// For a set that is as large as an average piece, and as `HUGE`, which would otherwise be the last to end.
const ROUNDS_FOR_HUGE: usize = 5;
const HUGE: usize = 256;
/// The names of the generator's definitions for many functions begin with this. They cite each other to a
/// greater depth, and no author's text names them.
const SHARED: &str = "crate-";
/// No round follows these, for any set.
const ROUNDS_FOR_SHARED: usize = 64;
/// The first number of a piece for a large set. Two such sets seldom get the same.
const ALONE: usize = 1 << 16;

pub(crate) struct Pieces {
    /// By antt's own names for them. What the module keeps is among them, under its own name.
    pub(crate) all: BTreeMap<String, Module>,
    /// What the module passes on from others.
    pub(crate) passed_on: Vec<PassedOn>,
    /// A layered module without its definitions, and their names in order.
    pub(crate) emptied: Option<Box<(Module, Vec<String>)>>,
    /// Those of its items that it would declare itself if it weren't layered.
    pub(crate) kept: HashSet<String>,
}

/// antt's name for a module, one of its items, and whether that is given the level.
pub(crate) type PassedOn = (String, String, bool);

impl Pieces {
    pub(crate) fn new(all: BTreeMap<String, Module>, module: &Module) -> Pieces {
        Pieces {
            all,
            ..Pieces::passing_on(passed_on(module))
        }
    }

    pub(crate) fn passing_on(passed_on: Vec<PassedOn>) -> Pieces {
        Pieces {
            all: BTreeMap::new(),
            passed_on,
            emptied: None,
            kept: HashSet::new(),
        }
    }

    /// Takes a private module's definitions, unless it has too few. `name` is antt's own name for it.
    pub(crate) fn take(name: &str, module: &mut Module, threads: usize) -> Option<Pieces> {
        Pieces::take_as(&format!("{name}{PIECE}"), module, threads)
    }

    /// Each piece's name is `start` and a number.
    fn take_as(start: &str, module: &mut Module, threads: usize) -> Option<Pieces> {
        let numbers = assign(module, threads)?;
        let definitions = std::mem::take(&mut module.definitions);

        let mut pieces = BTreeMap::new();
        for (definition, number) in definitions.into_iter().zip(numbers) {
            let own = format!("{start}{number}");
            if (MOST_PIECES..ALONE).contains(&number) {
                let placed = definition.names().map(|item| (item.clone(), own.clone()));
                module.below.extend(placed);
            }
            let piece = pieces.entry(own).or_insert_with(|| module.with_no_items());
            piece.definitions.push(definition);
        }
        let threads = threads.min(pieces.len());
        threads::for_each(pieces.values_mut(), threads, |it| {
            it.definitions.shrink_to_fit();
            copy_needed(module, it);
        });
        Some(Pieces::new(pieces, module))
    }

    /// Takes the module's definitions, unless none has a bound or a further level. With `is_private`, it
    /// also divides each large piece. Otherwise the module keeps those that have neither and that no piece
    /// cites.
    pub(crate) fn by_level(
        name: &str,
        module: &mut Module,
        is_private: bool,
        threads: usize,
    ) -> Option<Pieces> {
        let mut signatures = module.definitions.iter().map(|it| &it.signature);
        if signatures.all(|it| it.further.is_empty() && it.least.constant == 0) {
            return None;
        }
        let places = places(module, |_| 0, threads);

        // What the module keeps has to give it a line, from which its pieces get their level.
        let moves = match is_private {
            true => vec![true; places.len()],
            false => must_move(module, &places, threads),
        };
        let mut all = module.definitions.iter().zip(&moves);
        let keeps = all.any(|(it, moves)| !moves && !it.signature.has_no_level);

        let (mut by_place, mut kept) = (BTreeMap::new(), Vec::new());
        let definitions = std::mem::take(&mut module.definitions);
        for ((definition, place), moves) in definitions.into_iter().zip(places).zip(moves) {
            if keeps && !moves {
                kept.push(definition);
                continue;
            }
            let piece = by_place.entry(place);
            let piece = piece.or_insert_with(|| module.with_no_items());
            piece.definitions.push(definition);
        }

        let number = |place: &Place| delimited(place.layer + 100) + &delimited(place.floor);
        let divides = is_private.then_some(threads);
        let mut pieces = name_by_place(name, module, by_place, number, divides);
        if !kept.is_empty() {
            let mut rest = module.with_no_items();
            rest.definitions = kept;
            copy_needed(module, &mut rest);
            pieces.insert(name.to_string(), rest);
        }
        Some(Pieces::new(pieces, module))
    }

    /// The items that `by_level` would leave in an exported module, which goes by the places' levels alone.
    pub(crate) fn kept_by_level(module: &Module, places: &[Place], threads: usize) -> HashSet<String> {
        let moves = must_move(module, places, threads);
        let kept = module.definitions.iter().zip(moves).filter(|it| !it.1);
        kept.flat_map(|it| it.0.names()).cloned().collect()
    }

    /// Each piece but what the module keeps, with whether it has a line and the items that it declares.
    pub(crate) fn below(&self, own: &str) -> impl Iterator<Item = (&String, bool, BTreeSet<&String>)> {
        let pieces = self.all.iter().filter(move |(name, _)| *name != own);
        pieces.map(|(name, piece)| {
            let items = piece.definitions.iter().flat_map(Definition::names);
            (name, piece.has_line(), items.collect())
        })
    }

    /// Of the module itself.
    pub(crate) fn identity(&self, own: &str, roots: &Sum) -> String {
        let kept = self.all.get(own).map(|kept| kept.identity(roots));
        let mut contents = Bytes::default();
        let below = Vec::from_iter(self.below(own));
        (kept, below, &self.passed_on).hash(&mut contents);
        contents.sha256()
    }

    /// Returns the module itself, which passes on its pieces' items and their level parameter.
    pub(crate) fn header(&self, own: &str) -> BuiltModule {
        if is_set_apart(own) && !self.all.is_empty() {
            return BuiltModule::default();
        }
        let (mut uses, kept) = (Vec::new(), self.all.get(own));
        let level = || kept.map_or_else(Passes::same, |_| level_of_the_line());

        for (name, has_line, items) in self.below(own) {
            let applied = has_line.then(|| (2, level()));
            uses.extend(items.into_iter().map(|item| BuiltUse {
                applied: applied.clone(),
                ..pub_use(name, item)
            }));
        }

        for (module, item, has_level) in &self.passed_on {
            uses.push(BuiltUse {
                applied: has_level.then(|| (module.split('.').count(), level())),
                ..pub_use(module, item)
            });
        }

        match kept {
            Some(kept) => kept.header(uses),
            None => BuiltModule {
                uses,
                ..BuiltModule::default()
            },
        }
    }
}

/// Spells a number so that its end is clear, whatever follows it. `without_pieces` removes these characters.
fn delimited(number: u32) -> String {
    if number < 1000 {
        format!("{number:03}")
    } else {
        format!("_{number}_")
    }
}

/// Names each piece as a child of `parent`, and tells it where the earlier ones' items are. A number has only
/// digits and underscores, which `without_pieces` removes. With threads, it divides each large piece.
pub(crate) fn name_by_place(
    parent: &str,
    module: &mut Module,
    by_place: BTreeMap<Place, Module>,
    number: impl Fn(&Place) -> String,
    divides: Option<usize>,
) -> BTreeMap<String, Module> {
    let mut pieces = BTreeMap::new();
    for (place, mut piece) in by_place {
        (piece.floor, piece.has_no_line) = (place.floor, place.has_further_levels);
        copy_needed(module, &mut piece);

        let start = format!("{parent}{PIECE}{}", number(&place));
        let divided = divides.and_then(|threads| Pieces::take_as(&start, &mut piece, threads));
        let whole = || BTreeMap::from([(start, piece)]);
        for (own, part) in divided.map_or_else(whole, |it| it.all) {
            let names = part.definitions.iter().flat_map(Definition::names);
            let placed = names.map(|item| (item.clone(), own.clone()));
            module.below.extend(placed);
            pieces.insert(own, part);
        }
    }
    pieces
}

/// Gives a piece what its module knows of its snippets and of the items that it cites. So it imports only the
/// pieces that it needs, and an edit to another piece doesn't change its hash.
fn copy_needed(module: &Module, piece: &mut Module) {
    // Definitions mostly share one copy of a citation.
    let mut seen = HashSet::with_hasher(FixedState::default());
    let cited = piece.definitions.iter().flat_map(Definition::cited);
    for (path, item, _) in cited.filter(|it| seen.insert(ptr::from_ref(*it))) {
        if let Some(name) = module.below.get(item).filter(|_| *path == module.path) {
            piece.below.insert(item.clone(), name.clone());
        }

        let key = (path.clone(), item.clone());
        if let Some(floor) = module.cited_floors.get(&key) {
            piece.cited_floors.insert(key, floor.clone());
        }
    }

    let snippets = || piece.definitions.iter().flat_map(Definition::snippet_ids);
    for snippet in snippets() {
        let later = module.withheld.range((snippet, String::new())..);
        let own = later.take_while(|(location_id, _)| *location_id == snippet);
        piece.withheld.extend(own.cloned());
    }
    piece.authors_imports = Arc::new(module.authors_imports.only_for(snippets()));
}

fn passed_on(module: &Module) -> Vec<PassedOn> {
    let named = |(from, item): &(Path, String)| {
        let from = module.imports.get(from)?.clone();
        Some((from, item.clone(), module.passes_level_to(item)))
    };
    module.passed_on.iter().filter_map(named).collect()
}

/// Which piece has a definition. It cites only its own and earlier ones.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Place {
    /// The two kinds of definition can't share a module, so they take turns. So do the columns.
    layer: u32,
    floor: u32,
    has_further_levels: bool,
    column: u64,
}

impl Place {
    pub(crate) fn number_in_layers(&self) -> String {
        let further = u8::from(self.has_further_levels);
        format!("{}_{}_{further}_{}", self.layer, self.floor, self.column)
    }
}

/// The few definitions from this layer on share the first column.
const WIDE_LAYERS: u32 = 10;

pub(crate) fn places(
    module: &Module,
    column_of: impl Fn(&[&Definition]) -> u64,
    threads: usize,
) -> Vec<Place> {
    let mut found = HashMap::<&String, Place, FixedState>::default();
    for cycle in module.groups(threads) {
        let has_further_levels = cycle.iter().any(|it| !it.signature.further.is_empty());
        let cited = cycle.iter().flat_map(|it| it.cited_in(&module.path));
        let cited = Vec::from_iter(cited.filter_map(|item| found.get(item)));
        let layer_in = |column| {
            let kind = (has_further_levels, column);
            let after = |it: &&Place| it.layer + u32::from((it.has_further_levels, it.column) != kind);
            cited.iter().map(after).max().unwrap_or(has_further_levels.into())
        };
        let mut column = column_of(&cycle);
        let mut layer = layer_in(column);
        if column > 0 && layer >= WIDE_LAYERS {
            (column, layer) = (0, layer_in(0).max(WIDE_LAYERS));
        }

        for definition in &cycle {
            let floor = definition.signature.least.constant;
            let place = Place {
                layer,
                floor: if has_further_levels { 0 } else { floor },
                has_further_levels,
                column,
            };
            for name in definition.names() {
                let known = found.entry(name).or_default();
                *known = place.max(*known);
            }
        }
    }

    let place_of = |it: &Definition| found.get(&it.name).copied().unwrap_or_default();
    module.definitions.iter().map(place_of).collect()
}

/// For each definition, its namesakes and those that it cites.
fn leads_to(module: &Module, threads: usize) -> Vec<Vec<usize>> {
    let by_name = module.by_name();
    threads::map(&module.definitions, threads, |definition| {
        let names = definition.names().chain(definition.cited_in(&module.path));
        let found = names.filter_map(|name| by_name.get(name));
        found.flatten().copied().collect()
    })
}

/// Whether each definition has a bound or a further level, or else such a one leads to it or to a namesake.
fn must_move(module: &Module, places: &[Place], threads: usize) -> Vec<bool> {
    let edges = leads_to(module, threads);
    let mut moves = vec![false; edges.len()];
    for (index, place) in places.iter().enumerate() {
        if place.floor > 0 || place.has_further_levels {
            postorder(&edges, index, &mut moves);
        }
    }
    moves
}

/// Returns each definition's piece, unless there are too few. It shares one with those that it cites, and with
/// any namesake. Where that would join too many, the lowest get earlier pieces, numbered after the others,
/// and what is still large gets a piece apart. Namesakes lead to each other, so neither is among the lowest.
fn assign(module: &Module, threads: usize) -> Option<Vec<usize>> {
    let total = module.definitions.len();
    if total < 4 * DEFINITIONS_PER_PIECE {
        return None;
    }

    let count = (total / DEFINITIONS_PER_PIECE).next_power_of_two().min(MOST_PIECES);
    let edges = leads_to(module, threads);
    let many = MANY_TOGETHER.max(total / count / 4);
    let large = joined(&edges, vec![false; total]).into_iter().filter(|it| it.len() >= many);
    let large = Vec::from_iter(large);
    let mut rounds = vec![EARLY_ROUNDS; total];
    let huge = large.iter().filter(|it| it.len() >= HUGE.max(total / count));
    huge.flatten().for_each(|&it| rounds[it] = ROUNDS_FOR_HUGE);
    let stays = beside_messages(module, &edges);
    let is_shared = |it: usize| module.definitions[it].name.starts_with(SHARED);
    let is_free = |it: usize| is_shared(it) || !stays[it];
    let may_move = |&it: &usize| is_free(it) && !cites_itself(module, &module.definitions[it]);
    let mut waiting = Vec::from_iter(large.into_iter().flatten().filter(may_move));

    // A set's early definitions lie in few pieces, so that an edit of it leaves most pieces alone.
    let (mut firsts, mut sizes) = (vec![0; total], vec![0_usize; total]);
    for together in joined(&edges, (0..total).map(is_shared).collect()) {
        let first = together.iter().copied().min().unwrap_or_default();
        together.iter().for_each(|&it| firsts[it] = first);
    }

    let (mut numbers, mut is_early) = (vec![0; total], vec![false; total]);
    for round in 1..=ROUNDS_FOR_SHARED {
        let is_low = |it: usize| edges[it].iter().all(|&to| to == it || is_early[to]);
        let has_turn = |it: usize| round <= rounds[it] || is_shared(it);
        let low = Vec::from_iter(waiting.extract_if(.., |it| has_turn(*it) && is_low(*it)));
        let count = (low.len() / DEFINITIONS_PER_EARLY_PIECE).next_power_of_two().min(MOST_PIECES);
        sizes.fill(0);
        low.iter().filter(|it| !is_shared(**it)).for_each(|&it| sizes[firsts[it]] += 1);
        for index in low {
            let (own, first) = (&module.definitions[index], &module.definitions[firsts[index]]);
            let spread = (sizes[firsts[index]] / EARLY_OF_ONE_SET).next_power_of_two();
            let number = match is_shared(index) {
                true => number_for(own, count),
                false => (number_for(first, count) + number_for(own, spread)) % count,
            };
            (numbers[index], is_early[index]) = (round * MOST_PIECES + number, true);
        }
    }

    for together in joined(&edges, is_early) {
        let first = &module.definitions[together.iter().copied().min().unwrap_or_default()];
        let number = if together.len() >= many {
            ALONE + number_for(first, ALONE)
        } else {
            number_for(first, count)
        };
        together.iter().for_each(|&index| numbers[index] = number);
    }
    Some(numbers)
}

/// The sets of definitions that lead to each other in either direction, but not through one that is left out.
fn joined(edges: &[Vec<usize>], mut is_left_out: Vec<bool>) -> Vec<Vec<usize>> {
    let mut neighbors = edges.to_vec();
    for (index, others) in edges.iter().enumerate() {
        others.iter().for_each(|&other| neighbors[other].push(index));
    }
    let sets = (0..edges.len()).map(|first| postorder(&neighbors, first, &mut is_left_out));
    sets.filter(|it| !it.is_empty()).collect()
}

fn cites_itself(module: &Module, definition: &Definition) -> bool {
    let mut cited = definition.cited_in(&module.path);
    cited.any(|item| definition.names().any(|own| own == item))
}

/// By its name, so that most edits elsewhere leave it in place, and so in antt's cache.
fn number_for(definition: &Definition, count: usize) -> usize {
    let mut name = Bytes::default();
    name.write(definition.name.as_bytes());
    name.finish() as usize % count
}

/// Whether a message about an author's text may name each definition, which it does more briefly in the same
/// piece. An opaque one that nothing here cites may be a check of such a text, unless it rests on a lemma.
fn beside_messages(module: &Module, edges: &[Vec<usize>]) -> Vec<bool> {
    let others = |index: usize| edges[index].iter().copied().filter(move |it| *it != index);
    let mut is_cited = vec![false; edges.len()];
    (0..edges.len()).flat_map(others).for_each(|it| is_cited[it] = true);

    let mut stays = vec![false; edges.len()];
    for (index, definition) in module.definitions.iter().enumerate() {
        let has_lemma = others(index).any(|it| module.definitions[it].opaque);
        let is_check = definition.opaque && !is_cited[index] && !has_lemma;
        if is_check || definition.snippet_ids().next().is_some() {
            postorder(edges, index, &mut stays);
        }
    }
    stays
}

/// Has a message name each piece by its module, which is all that an author knows.
pub(crate) fn without_pieces(message: &str) -> String {
    let message = message.replace(&format!("{LAYERS}{PIECE}"), PIECE);
    let mut parts = message.split(PIECE);
    let first = parts.next();
    let is_in_number = |it: char| it.is_ascii_digit() || it == '_';
    let later = parts.map(|part| part.trim_start_matches(is_in_number));
    first.into_iter().chain(later).collect()
}
