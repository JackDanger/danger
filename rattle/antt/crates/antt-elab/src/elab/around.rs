// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What lies around the module that is being checked, for the display.
//!
//! An item that no shorter text stands for is written by its whole name. A text of the module can write that name only if a path leads from
//! there to the item's module. The module's library has to be the file's own or one that it declares. And each `mod` line on
//! the way down has to be `pub`, or the file has to stand below it. Where no path leads, the item may still be within reach: a module to which a
//! path does lead may pass it on, `pub use home.A.{x}` in `face.S`, and then `face.S.x` is read; under another name too, `{x as y}` and `face.S.y`. Or it may pass on the item's module, `pub use home.A`, and
//! then `face.S.A.x` is read; or a module above that one, from which `pub mod` lines lead down. So too through a module that is itself only passed on, row after row.
//!
//! The module that keeps the item's module private is asked first, and alone if it passes the item on. Else: which modules pass an item on is looked for among the modules that the one being checked reaches through imports. That follows from the
//! texts alone. Which other modules a session holds goes by what is checked beside the module, and in which order. None of those that it reaches
//! imports it, so a path to one closes no cycle. If none of them passes the item on, the tables of the other libraries say which of their modules do ([`crate::passes`]).
//!
//! A named block counts as a child of the module or block around it, with a node of its own. Its rows are kept among its file's ([`of_a_block`]).
//!
//! What is done for every module takes time by the module's own size: the checking loop keeps a [`Node`] of each module that it is done with, and
//! hands the module that it comes to the nodes of its imports. Whether a path leads to an item's module is seen from that module's node alone. What a
//! module reaches is walked only when an item is printed to whose module none leads.

use crate::passes::{Tables, Within};
use crate::pieces::InPieces;
use crate::scope::ModuleExports;
pub use antt_formats::head::{Denotes, Row};
use antt_text::atoms::canonical;
use antt_text::show::{Applying, Gives, Mounts, Spelling, Ways, first_name};
use std::borrow::Cow;
use std::sync::Arc;

/// Of `rows`, those of each spelling that has a `pub` row. The rows of one spelling stay together (constructors may share one): a module that sees them
/// all, from below, is told what the name means there from all of them.
pub(crate) fn of_the_spellings_with_a_pub_row(mut rows: Vec<Row>) -> Vec<Row> {
    rows.sort();
    (rows.chunk_by(|a, b| a.spelling == b.spelling))
        .filter(|of_one| (of_one.iter()).any(|row| row.public || row.spelling.ends_with('.')))
        .flatten()
        .cloned()
        .collect()
}

/// The rows of the block at `path` as its file keeps them: each spelled behind the path, `X.f`; and a row `X.` for the block, an item's if a type is spelled like the block.
/// Then what the block itself declares has to be among `rows`.
pub(crate) fn of_a_block(
    (whole, path): (&str, &str),
    (public, beside_a_type): (bool, bool),
    rows: Vec<Row>,
) -> impl Iterator<Item = Row> {
    let own = Row::new(String::new(), whole.into(), public, !beside_a_type);
    (rows.into_iter().chain([own])).map(move |row| Row {
        spelling: format!("{path}.{}", row.spelling),
        ..row
    })
}

/// The path of the block that has `row`, with its dot; empty for the file's own.
fn its_block(row: &Row) -> &str {
    let covers = usize::from(row.denotes == Denotes::AMember);
    let dot = row.spelling.rmatch_indices('.').nth(covers);
    &row.spelling[..dot.map_or(0, |it| it.0 + 1)]
}

/// The texts `Q.x` that mean, behind a module's name, a member of its item `Q`, and not the `x` of the module that it passes on as `Q` too. They are kept among the module's rows.
pub(crate) struct Covered(pub Vec<String>);

impl Covered {
    pub(crate) fn among<'r>(rows: impl IntoIterator<Item = &'r Row>) -> Covered {
        let rows = rows
            .into_iter()
            .filter(|row| row.denotes == Denotes::AMember && its_block(row).is_empty());
        Covered(rows.map(|row| row.spelling.clone()).collect())
    }

    /// `rows`, and a row for each text whose `Q` has two rows there, a module and an item. (A type of the prelude that no line brings has none.) The new row is `pub` only if both are: a reader
    /// meets the cover only where it sees both.
    pub(crate) fn beside(self, mut rows: Vec<Row>) -> Vec<Row> {
        for text in self.0 {
            let of_it = |row: &&Row| canonical(&row.spelling) == canonical(first_name(&text));
            let both = Vec::from_iter(rows.iter().filter(of_it));
            if both.iter().any(|it| it.module().is_some()) && both.iter().any(|it| it.is_an_item())
            {
                let public = both.iter().all(|it| it.public);
                rows.push(Row::covers(text, public));
            }
        }
        rows
    }
}

/// A module that the checking loop is done with, or that a host's entry has begun. It holds names, and no table of the session's: it stays in what a check leaves behind, which
/// goes from thread to thread.
pub(crate) struct Node {
    /// the module's whole name
    module: Arc<str>,
    /// [`Kept::number`] of that name
    number: u32,
    /// how many nodes were kept before it, or [`NOT_KEPT`]
    serial: u32,
    /// the module at and below which alone it can be named, if a `mod` line on the way to it is not `pub`; else its own name, which marks a part that shows nothing ([`Node::shows_nothing`])
    private_to: Option<String>,
    /// the rows of its table under each spelling by which it passes on an item of another module, or a module, in the order of the spellings
    passes_on: Vec<Row>,
    /// whether one of them denotes a module
    passes_on_a_module: bool,
    /// the rows that give arguments, which are not among those
    applies: Vec<Row>,
    /// the places in `passes_on`, once asked for: those of the rows for items and then those for modules, each in the order of what the row denotes
    by_what_is_denoted: std::sync::OnceLock<Box<[u32]>>,
    /// the modules that its own lines and paths lead to
    leads_to: InPieces<LedTo, A_PIECE>,
    /// of a file: the rows of its named blocks ([`of_a_block`])
    of_its_blocks: Vec<Row>,
    /// of a named block: [`ModuleExports::block_in`], and whether a type is spelled like it
    block: (usize, bool),
    /// it is a part that shows nothing, whether or not a `mod` line keeps it private: its blocks have no nodes
    bare: bool,
}

/// A node with its number and serial, so that a walk can pass over a node that it has met without reading it.
type LedTo = (Arc<Node>, u32, u32);

/// So that a piece with its `Arc`'s counts fits a block of 512 bytes, a size that the allocator has.
const A_PIECE: usize = 31;

fn led_to(node: &Arc<Node>) -> LedTo {
    (Arc::clone(node), node.number, node.serial)
}

fn named_among<'r>(sorted: &'r [Row], spelling: &str) -> &'r [Row] {
    let rest = &sorted[sorted.partition_point(|row| *row.spelling < *spelling)..];
    &rest[..rest.partition_point(|row| row.spelling == spelling)]
}

impl Node {
    fn new(
        (module, number, serial): (Arc<str>, u32, u32),
        private_to: Option<String>,
        mut passes_on: Vec<Row>,
        leads_to: InPieces<LedTo, A_PIECE>,
        (of_its_blocks, block, bare): (Vec<Row>, (usize, bool), bool),
    ) -> Arc<Node> {
        passes_on.sort();
        let applies = passes_on
            .extract_if(.., |row| row.gives.is_some())
            .collect();
        crate::hash::fit(&mut passes_on);
        Arc::new(Node {
            module,
            number,
            serial,
            private_to,
            passes_on_a_module: passes_on.iter().any(|row| row.module().is_some()),
            passes_on,
            applies,
            by_what_is_denoted: Default::default(),
            leads_to,
            of_its_blocks,
            block,
            bare,
        })
    }

    /// Whether what is named `rest` behind this node's name is its own, and no member of a type that is spelled like it.
    fn has(&self, rest: &str) -> bool {
        !self.block.1 || self.all_named(first_name(rest)).next().is_some()
    }

    /// All its rows, for the module's checked file, which keeps them for a run that leaves the module unopened.
    pub(crate) fn rows(&self) -> impl Iterator<Item = &Row> {
        (self.passes_on.iter().chain(&self.applies)).chain(&self.of_its_blocks)
    }

    /// A hash of the rows, and of `private_to` unless the module is a part. (A part's goes by which `mod` lines the run has read so far, and the parts alone decide it.)
    pub(crate) fn hash(&self, a_part: bool) -> antt_text::hash::Digest {
        let private_to = self.private_to.as_ref().filter(|_| !a_part);
        let mut h = antt_text::hash::Sha256::new();
        h.str(&format!("{private_to:?}"));
        for rows in [&self.passes_on[..], &self.applies, &self.of_its_blocks] {
            h.u64(rows.len() as u64);
            for row in rows {
                let (whole, module) = row.whole().map_or(("", None), |it| (it.0, Some(it.1)));
                let marks = [Some(row.public), module, Some(row.gives.is_some())];
                h.bytes(&marks.map(|it| it.map_or(2, u8::from)));
                [
                    &row.spelling,
                    whole,
                    row.gives.as_deref().unwrap_or_default(),
                ]
                .into_iter()
                .for_each(|it| h.str(it));
            }
        }
        h.finish()
    }

    /// Its rows of that spelling that give nothing.
    fn named(&self, spelling: &str) -> &[Row] {
        named_among(&self.passes_on, spelling)
    }

    fn all_named(&self, spelling: &str) -> impl Iterator<Item = &Row> {
        (self.named(spelling).iter()).chain(named_among(&self.applies, spelling))
    }

    /// Whether the text is [`Covered`] for a reader who sees `all` rows, or the `pub` ones.
    fn covers(&self, text: &str, all: bool) -> bool {
        (self.named(text).iter()).any(|row| row.denotes == Denotes::AMember && (all || row.public))
    }

    /// Its rows for modules, or for items; with `whole`, only those that denote what is so named. Rows that denote one thing come in the order of their spellings.
    fn denoting(&self, modules: bool, whole: Option<&str>) -> impl Iterator<Item = &Row> {
        let row = |at: &u32| &self.passes_on[*at as usize];
        let key = move |at: &u32| row(at).whole().map(|(whole, module)| (module, &**whole));
        let all = self.by_what_is_denoted.get_or_init(|| {
            let mut all = Vec::from_iter(0..self.passes_on.len() as u32);
            all.sort_by(|a, b| key(a).cmp(&key(b)));
            all.into()
        });
        let from = all.partition_point(|at| key(at) < Some((modules, whole.unwrap_or_default())));
        let is_one = move |at: &&u32| {
            key(at).is_some_and(|it| it.0 == modules && whole.is_none_or(|whole| it.1 == whole))
        };
        all[from..].iter().take_while(is_one).map(row)
    }

    /// Whether it is the module of that number or leads to it, by the nodes that it holds. `known`: [`Kept::reaches`] of that module.
    fn reaches(&self, number: u32, known: &mut Vec<Option<bool>>) -> bool {
        // (a node, and how many of those that it leads to have been taken up)
        let (mut path, mut yes) = (vec![(self, 0)], false);
        while let Some((node, at)) = path.last_mut() {
            yes |= node.number == number;
            match node.leads_to.get(*at).filter(|_| !yes) {
                Some((next, _, serial)) => {
                    *at += 1;
                    match known.get(*serial as usize) {
                        Some(Some(told)) => yes = *told,
                        _ => path.push((next, 0)),
                    }
                }
                None => {
                    if node.serial != NOT_KEPT {
                        let serial = node.serial as usize;
                        known.resize(known.len().max(serial + 1), None);
                        known[serial] = Some(yes);
                    }
                    path.pop();
                }
            }
        }
        yes
    }

    /// Whether it is a part that shows nothing, so that no item can be named through it. A module that a `mod` line keeps private goes by that line, and this says no.
    fn shows_nothing(&self) -> bool {
        self.private_to.as_deref() == Some(&*self.module)
    }
}

/// Freed by a loop: a node holds those of its module's imports, as deep as modules import one another.
impl Drop for Node {
    fn drop(&mut self) {
        let mut held = Vec::from_iter(std::mem::take(&mut self.leads_to).into_its_own());
        while let Some((node, ..)) = held.pop() {
            if let Some(mut last_use) = Arc::into_inner(node) {
                held.extend(std::mem::take(&mut last_use.leads_to).into_its_own());
            }
        }
    }
}

/// The nodes of a session's modules, by the modules' names. The checking loop's graph and each [`Around`] hold the one list; so do a host's entry and, for as long as that entry lasts, the table
/// ([`super::Table::in_an_entry_over`]).
#[derive(Default)]
pub(crate) struct Nodes(std::sync::Mutex<Kept>);

#[derive(Default)]
struct Kept {
    /// by number: the newest node of each module that has one
    nodes: Vec<Option<Arc<Node>>>,
    numbers: crate::hash::TextMap<Arc<str>, u32>,
    /// how many nodes have been kept
    serials: u32,
    /// By a module's number, and then by a node's serial: [`Node::reaches`], if that has been asked.
    reaches: crate::hash::Map<u32, Arc<std::sync::Mutex<Vec<Option<bool>>>>>,
    denoted: Denoted,
    /// what the nodes' lists share
    pieces: crate::pieces::Pieces<LedTo, A_PIECE>,
}

/// For [`Kept::may_be_denoted`].
#[derive(Default)]
struct Denoted {
    asked: u32,
    /// of the names that rows denote
    sums: crate::hash::Set<u64>,
    /// the numbers of the modules whose rows are not yet among them
    new: Vec<u32>,
}

impl Kept {
    fn node(&self, module: &str) -> Option<&Arc<Node>> {
        (self.nodes.get(*self.numbers.get(module)? as usize))?.as_ref()
    }

    /// `false`: no row of a module kept here denotes one of `names`. (The rows are gone through only from the eighth asking on: for fewer a walk is cheaper.)
    fn may_be_denoted<'n>(&mut self, mut names: impl Iterator<Item = &'n str>) -> bool {
        let sum = |name: &str| {
            let mut sum = crate::checksum::Xxh64::new();
            sum.update(name.as_bytes());
            sum.finish()
        };
        let Denoted { asked, sums, new } = &mut self.denoted;
        *asked += 1;
        if *asked < 8 {
            return true;
        }
        // (of a module with two nodes the newer, which says the same)
        for node in new.drain(..).flat_map(|it| &self.nodes[it as usize]) {
            (node.rows().filter_map(Row::whole)).for_each(|it| _ = sums.insert(sum(it.0)));
        }
        names.any(|name| sums.contains(&sum(name)))
    }

    /// A number for the module's name, from 0 up, so that a walk over many nodes hashes no name. A module that was left unopened and is opened later is given a second node, which says the same,
    /// while the nodes that were kept between the two hold the first: both have the one number.
    fn number(&mut self, module: &Arc<str>) -> u32 {
        let next = self.numbers.len() as u32;
        *self.numbers.entry(Arc::clone(module)).or_insert(next)
    }
}

/// (without the modules)
impl std::fmt::Debug for Nodes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Nodes").finish_non_exhaustive()
    }
}

fn held<T>(it: &std::sync::Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    (it.lock()).unwrap_or_else(std::sync::PoisonError::into_inner)
}

impl Nodes {
    fn held(&self) -> std::sync::MutexGuard<'_, Kept> {
        held(&self.0)
    }

    pub(crate) fn is_a_block(&self, module: &str) -> bool {
        self.of(module).is_some_and(|it| it.block.0 > 0)
    }

    pub(crate) fn of(&self, module: &str) -> Option<Arc<Node>> {
        self.held().node(module).cloned()
    }

    /// Drops the nodes of the file `module` and of its named blocks.
    pub(crate) fn forget(&self, module: &str) {
        let its = |it: &mut Arc<Node>| match it.block.0 {
            0 => *it.module == *module,
            file => it.module[..file] == *module,
        };
        (self.held().nodes.iter_mut()).for_each(|it| _ = it.take_if(its));
    }

    /// The longest beginning of `whole` ([`antt_text::show::may_be_its_module`]) that is the name of a module kept here, or is `in_hand`: the module that the checking loop has in hand has no node yet.
    pub(crate) fn module_of<'w>(&self, whole: &'w str, in_hand: Option<&str>) -> Option<&'w str> {
        let held = self.held();
        antt_text::show::may_be_its_module(whole)
            .find(|it| Some(*it) == in_hand || held.node(it).is_some_and(|it| it.block.0 == 0))
    }

    /// Keeps a node of `module`, in the place of an older one if there is one. `private_to`: the module at and below which alone it can be named.
    /// `passes_on`: the rows of its table under each spelling by which it passes on an item of another module, or a module.
    /// `leads_to`: the modules that its own lines and paths lead to. Each has its node by now, unless it could not be had.
    pub(crate) fn keep<'m>(
        &self,
        module: &str,
        private_to: Option<String>,
        passes_on: Vec<Row>,
        leads_to: impl Iterator<Item = &'m str>,
    ) {
        self.keep_by_numbers(module, (private_to, false), passes_on, leads_to.map(Err));
    }

    /// [`Nodes::keep`]. It gives the module's number, by which one of `leads_to` can be named in the place of its name.
    pub(crate) fn keep_by_numbers<'m>(
        &self,
        module: &str,
        (private_to, bare): (Option<String>, bool),
        mut passes_on: Vec<Row>,
        leads_to: impl Iterator<Item = Result<u32, &'m str>>,
    ) -> u32 {
        let mut held = self.held();
        let node = |next| match next {
            Ok(number) => held.nodes[number as usize].as_ref(),
            Err(name) => held.node(name),
        };
        let mut leads_to: Vec<LedTo> = leads_to.filter_map(node).map(led_to).collect();
        let in_a_block = |row: &mut Row| !its_block(row).is_empty();
        let mut of_blocks = Vec::from_iter(passes_on.extract_if(.., in_a_block));
        of_blocks.sort_by(|a, b| (its_block(a), a).cmp(&(its_block(b), b)));
        let blocks = held.keep_blocks((module, &private_to), &of_blocks, &leads_to);
        leads_to.extend(blocks);
        let blocks = (of_blocks, (0, false), bare);
        held.keep(module, private_to, passes_on, leads_to, blocks).1
    }
}

impl Kept {
    fn keep(
        &mut self,
        module: &str,
        private_to: Option<String>,
        passes_on: Vec<Row>,
        leads_to: Vec<LedTo>,
        blocks: (Vec<Row>, (usize, bool), bool),
    ) -> LedTo {
        let leads_to = (self.pieces).cut(leads_to, |it| Arc::as_ptr(&it.0));
        let module: Arc<str> = module.into();
        let (number, serial) = (self.number(&module), self.serials);
        self.serials += 1;
        (self.denoted.new).extend((!passes_on.is_empty()).then_some(number));
        let it = (module, number, serial);
        let node = Node::new(it, private_to, passes_on, leads_to, blocks);
        self.nodes.resize(self.numbers.len(), None);
        led_to(self.nodes[number as usize].insert(node))
    }

    /// Keeps a node for each block of `file` that `rows` tell of, which are in the order of the blocks' paths: each after the blocks of the file to which its rows lead, but for those around it.
    fn keep_blocks(
        &mut self,
        (file, private_to): (&str, &Option<String>),
        rows: &[Row],
        imports: &[LedTo],
    ) -> Vec<LedTo> {
        let blocks = Vec::from_iter(rows.chunk_by(|a, b| its_block(a) == its_block(b)));
        let at = |path: &str| (blocks.binary_search_by(|it| its_block(&it[0]).cmp(path))).ok();
        let is_shut = |k: usize| blocks[k][0].spelling.ends_with('.') && !blocks[k][0].public;
        let needs = |k: usize| {
            let below = |row: &Row| {
                let rest = row.whole()?.0.strip_prefix(file)?.strip_prefix('.')?;
                let (rest, own) = (format!("{rest}."), its_block(row));
                let mut ends = rest.rmatch_indices('.').map(|it| &rest[..=it.0]);
                ends.find_map(at)
                    .filter(|j| !own.starts_with(its_block(&blocks[*j][0])))
            };
            Vec::from_iter(blocks[k].iter().filter_map(below))
        };
        let (mut kept, mut begun) = (vec![None; blocks.len()], vec![false; blocks.len()]);
        let mut todo = Vec::from_iter((0..blocks.len()).map(|k| (k, false)));
        while let Some((k, ready)) = todo.pop() {
            if !ready {
                if !std::mem::replace(&mut begun[k], true) {
                    todo.push((k, true));
                    todo.extend(needs(k).into_iter().map(|j| (j, false)));
                }
                continue;
            }
            let (path, own) = (its_block(&blocks[k][0]), &blocks[k][0]);
            let whole = format!("{file}.{path}");
            // (the nearest block on the way that is not `pub` can be named in the one around it alone)
            let mut above = path.rmatch_indices('.').map(|it| &path[..=it.0]);
            let shut = above.find(|it| at(it).is_some_and(is_shut)).map(|it| {
                let shut = &whole[..file.len() + it.len()];
                shut[..shut.rfind('.').unwrap_or(0)].to_string()
            });
            let bare = |row: &Row| Row {
                spelling: row.spelling[path.len()..].into(),
                ..row.clone()
            };
            let its = blocks[k].iter().filter(|it| it.spelling != path).map(bare);
            let met = needs(k).into_iter().filter_map(|j| kept[j].clone());
            let leads_to = imports.iter().cloned().chain(met).collect();
            let block = (file.len(), own.spelling == path && own.is_an_item());
            let (whole, shut) = (&whole[..whole.len() - 1], shut.or(private_to.clone()));
            let block = (Vec::new(), block, false);
            kept[k] = Some(self.keep(whole, shut, its.collect(), leads_to, block));
        }
        kept.into_iter().flatten().collect()
    }
}

/// The modules that one module reaches through imports.
struct Reached {
    /// each after all that it leads to
    nodes: Vec<Arc<Node>>,
    /// by a module's number: where in `nodes` it stands, or [`NOT_REACHED`]
    place: Vec<u32>,
    /// the places in `nodes`, in the order of the modules' names, once asked for
    by_name: std::sync::OnceLock<Vec<u32>>,
    /// [`Reached::applying`]'s rows, by their places in `nodes` and in [`Node::applies`], in the order of what they denote
    applying: std::sync::OnceLock<Vec<(u32, u32)>>,
    /// the session's
    all: Arc<Nodes>,
    /// for each of `nodes`, [`Node::serial`]: kept here so that a walk need not open each node
    serials: Vec<u32>,
    /// for each of `nodes`, whether a row of another denotes it
    passed_on: Vec<bool>,
    /// for each of `nodes`, [`Around::a_path_leads_to`]
    by_a_path: Vec<bool>,
}

const NOT_REACHED: u32 = u32::MAX;
const NOT_KEPT: u32 = u32::MAX;

impl Reached {
    fn from<'n>(around: &'n Around) -> Reached {
        let first = around.first.iter();
        let numbers = around.nodes.held().numbers.len();
        let (mut place, mut begun) = (vec![NOT_REACHED; numbers], vec![false; numbers]);
        let (mut nodes, mut met): (Vec<Arc<Node>>, _) = (Vec::new(), Vec::new());
        // (a node, and whether all that it leads to has been put down)
        let mut todo: Vec<(&'n Arc<Node>, bool)> = first.map(|node| (node, false)).collect();
        while let Some((node, ready)) = todo.pop() {
            if ready {
                place[node.number as usize] = nodes.len() as u32;
                nodes.push(Arc::clone(node));
                met.push(node);
            } else if !std::mem::replace(&mut begun[node.number as usize], true) {
                todo.push((node, true));
                let new = (node.leads_to.iter()).filter(|(_, number, _)| !begun[*number as usize]);
                todo.extend(new.map(|(next, ..)| (next, false)));
            }
        }
        // (modules of one library mostly stand together)
        let mut last = ("", false);
        let by_a_path = |node: &'n Arc<Node>| {
            let below = node.module.strip_prefix(last.0);
            if !below.is_some_and(|it| it.starts_with('.')) {
                let library = first_name(&node.module);
                let mounted = || around.ways_to_the_mounted().contains_key(library);
                last = (library, around.may_begin_with(library) || mounted());
            }
            last.1 && around.sees(&node.private_to) && !node.shows_nothing()
        };
        let by_a_path = met.into_iter().map(by_a_path).collect();
        let mut reached = Reached {
            by_a_path,
            passed_on: vec![false; nodes.len()],
            serials: nodes.iter().map(|node| node.serial).collect(),
            nodes,
            place,
            by_name: Default::default(),
            applying: Default::default(),
            all: Arc::clone(&around.nodes),
        };
        let rows = (reached.nodes.iter().filter(|node| node.passes_on_a_module))
            .flat_map(|node| node.denoting(true, None));
        let denoted: Vec<usize> = (rows.filter_map(|row| reached.named(row.module()?))).collect();
        denoted
            .into_iter()
            .for_each(|at| reached.passed_on[at] = true);
        reached
    }

    /// Where in `nodes` the modules stand that are below the one at `above` in the tree of modules.
    fn below(&self, above: usize) -> impl Iterator<Item = usize> {
        let begins = format!("{}.", self.nodes[above].module);
        let module = |at: &u32| &*self.nodes[*at as usize].module;
        let by_name = self.by_name.get_or_init(|| {
            let mut by_name: Vec<u32> = (0..self.nodes.len() as u32).collect();
            by_name.sort_by(|a, b| module(a).cmp(module(b)));
            by_name
        });
        let first = by_name.partition_point(|at| module(at) < &*begins);
        (by_name[first..].iter())
            .take_while(move |at| module(at).starts_with(&begins))
            .map(|at| *at as usize)
    }

    /// The rows that give arguments to the item or module `denoted`, each with the place of the module that has it.
    fn applying(&self, denoted: (&str, bool)) -> impl Iterator<Item = (usize, &Row)> {
        let row = |&(at, k): &(u32, u32)| &self.nodes[at as usize].applies[k as usize];
        let key = move |it: &(u32, u32)| row(it).whole().map(|(whole, module)| (&**whole, module));
        let denoted = Some(denoted);
        let all = self.applying.get_or_init(|| {
            let of = |(at, node): (u32, &Arc<Node>)| {
                (0..node.applies.len() as u32).map(move |k| (at, k))
            };
            let mut all = Vec::from_iter((0..).zip(&self.nodes).flat_map(of));
            all.sort_by(|a, b| key(a).cmp(&key(b)));
            all
        });
        let from = all.partition_point(|it| key(it) < denoted);
        let upto = from + all[from..].partition_point(|it| key(it) == denoted);
        all[from..upto]
            .iter()
            .map(move |it| (it.0 as usize, row(it)))
    }

    /// Where in `nodes` the module `name` stands.
    fn named(&self, name: &str) -> Option<usize> {
        let number = *self.all.held().numbers.get(name)?;
        let at = self
            .place
            .get(number as usize)
            .filter(|at| **at != NOT_REACHED);
        at.map(|at| *at as usize)
    }

    /// `marked` says something of each of `nodes`: the one at `home` is marked, and each that reaches it.
    fn mark_what_reaches(&self, home: usize, marked: &mut [bool]) {
        let number = self.nodes[home].number;
        let known = Arc::clone(self.all.held().reaches.entry(number).or_default());
        let mut known = held(&known);
        // (one that reaches `home` stands after it)
        for (at, serial) in self.serials.iter().enumerate().skip(home) {
            let told = known.get(*serial as usize).copied().flatten();
            marked[at] |= told.unwrap_or_else(|| self.nodes[at].reaches(number, &mut known));
        }
    }
}

/// A walk over the modules that one module reaches, the nearest first, which goes only as far as it is asked to.
#[derive(Default)]
struct Near {
    met: Vec<Arc<Node>>,
    /// by a module's number: where in `met` it stands, or [`NOT_REACHED`]
    place: Vec<u32>,
    /// how many of `met` have been followed
    followed: usize,
}

impl Near {
    fn meets(&mut self, node: &Arc<Node>) {
        let number = node.number as usize;
        self.place
            .resize(self.place.len().max(number + 1), NOT_REACHED);
        if self.place[number] == NOT_REACHED {
            self.place[number] = self.met.len() as u32;
            self.met.push(Arc::clone(node));
        }
    }

    /// The node of the module of that number, if it is reached.
    fn to(&mut self, number: u32) -> Option<Arc<Node>> {
        loop {
            let at = self.place.get(number as usize);
            if let Some(met) = at.and_then(|at| self.met.get(*at as usize)) {
                return Some(Arc::clone(met));
            }
            let next = Arc::clone(self.met.get(self.followed)?);
            self.followed += 1;
            next.leads_to.iter().for_each(|it| self.meets(&it.0));
        }
    }
}

/// What an answer rests on in another module's table: the module, whether every row of it was in view or the `pub` rows alone, and the spelling that
/// was asked for. The empty spelling: which modules it passes on, and under which names.
pub(crate) type AskedOfATable = (String, bool, String);

/// An answer ([`Around::way_to`]), what it rests on, and [`Around::passed_on_by`].
type Answer = (Option<Spelling>, Vec<AskedOfATable>, Option<String>);

/// A text for a module and, if its last step is a row, that row: the place of the module that has it, and its spelling.
type Way = (String, Option<(usize, String)>);

/// What [`Around::written_toward`] gives: the best way to each module, and every way to the item's module, `home`.
type Toward = (Vec<Option<Way>>, Vec<Way>);

/// What lies around one module while it is checked ([`super::Shared::around`]).
pub struct Around {
    /// the module
    from: String,
    /// the libraries with whose names a path of its text may begin, sorted: its own, and those that this declares. `None`: there are no libraries,
    /// and a path may begin with any module's name
    libraries: Option<Arc<[String]>>,
    /// the modules that its `use` lines and the paths of its text lead to
    first: Vec<Arc<Node>>,
    /// the session's
    nodes: Arc<Nodes>,
    /// the children at which libraries are mounted: each one's whole name, the library, and to what it is private
    mounted: Arc<[(String, String, Option<String>)]>,
    /// what is mounted for the module's text
    mounts: Mounts,
    /// by library: the best way to it through those
    ways_to_the_mounted: std::sync::OnceLock<crate::hash::TextMap<String, String>>,
    /// the `pub` rows of the module's own table that its `use` lines made, once its scope check has ended ([`Around::passes_on`])
    own_rows: std::sync::OnceLock<Vec<Row>>,
    reached: std::sync::OnceLock<Reached>,
    near: std::sync::Mutex<Near>,
    /// for the module of the item that was asked about last, by its place among `reached`: [`Around::written_toward`]
    toward: std::sync::Mutex<Option<(usize, Toward)>>,
    /// the text is to name modules by `use` lines of its own, behind which no member covers a name ([`Around::beside`])
    by_use_lines: bool,
    /// where to look if no module that it reaches passes an item on
    afar: Arc<Tables>,
    /// the libraries through which a way from afar may lead
    within: std::sync::OnceLock<Within>,
    /// the answers so far
    answers: std::sync::Mutex<crate::hash::TextMap<String, Answer>>,
}

/// (without the modules around)
impl std::fmt::Debug for Around {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Around")
            .field("from", &self.from)
            .field("libraries", &self.libraries)
            .finish_non_exhaustive()
    }
}

impl Around {
    pub(crate) fn new(
        from: &str,
        libraries: Option<Arc<[String]>>,
        first: Vec<Arc<Node>>,
        nodes: Arc<Nodes>,
    ) -> Around {
        Around {
            from: from.to_string(),
            libraries,
            first,
            nodes,
            mounted: Default::default(),
            mounts: Default::default(),
            ways_to_the_mounted: Default::default(),
            own_rows: Default::default(),
            reached: Default::default(),
            near: Default::default(),
            toward: Default::default(),
            by_use_lines: false,
            afar: Default::default(),
            within: Default::default(),
            answers: Default::default(),
        }
    }

    pub(crate) fn with_mounts(self, mounts: Mounts) -> Around {
        Around { mounts, ..self }
    }

    pub(crate) fn with_afar(self, afar: Arc<Tables>) -> Around {
        Around { afar, ..self }
    }

    /// Whether the answer about `whole` may go by the headers of files which the module does not reach.
    pub(crate) fn files_may_tell(&self, whole: &str) -> bool {
        self.afar.files_may_tell(whole, &self.from)
    }

    /// The answers about those of `asked` that have one.
    pub(crate) fn told_by_files(
        &self,
        asked: std::collections::BTreeSet<String>,
    ) -> Vec<(String, Option<Spelling>)> {
        let answers = held(&self.answers);
        let told = |it: String| Some((answers.get(&it)?.0.clone(), it));
        Vec::from_iter(
            asked
                .into_iter()
                .filter_map(told)
                .map(|(way, it)| (it, way)),
        )
    }

    /// The answer about the item `whole` of the module `home` among the modules of other libraries, reached or not. (One of the module's own library may import it, and a path to that
    /// one would close a cycle.) No read holds what it rests on: whoever keeps the answer asks again.
    fn look_afar(&self, whole: &str, home: &Node, own: usize) -> Answer {
        type Met = std::collections::BTreeMap<String, (Option<String>, Vec<Row>)>;
        let name = first_name(&whole[own..]);
        let within = self.within.get_or_init(|| {
            let mounted =
                std::collections::BTreeSet::from_iter(self.mounted.iter().map(|it| &*it.1));
            let first = |it: &str| self.may_begin_with(it) || mounted.contains(it);
            self.afar.reached_from(&self.from, first)
        });
        let (mut met, mut asked) = (Met::new(), std::collections::BTreeSet::new());
        // a module, to what it is private, and the item's name there if it has the item
        let (its, private_to) = (Arc::<str>::from(&whole[..own - 1]), home.private_to.clone());
        let mut todo = vec![(its.to_string(), private_to, Some(name.to_string()))];
        let mut unfold = Vec::new();
        while let Some((module, private_to, name_there)) = todo.pop() {
            if !asked.insert((module.clone(), name_there.clone())) {
                continue;
            }
            met.entry(module.clone()).or_default().0 = private_to.clone();
            let node = Node::new(
                (module.as_str().into(), 0, NOT_KEPT),
                private_to,
                vec![],
                Default::default(),
                Default::default(),
            );
            let denotes = match (&name_there, self.path_to(&node)) {
                (Some(_), _) => {
                    todo.push((module.clone(), node.private_to.clone(), None));
                    &whole[..own + name.len()]
                }
                (None, Some(_)) => continue,
                (None, None) => {
                    // (from a module above, which may be passed on, `pub mod` lines lead down)
                    if let Some((above, _)) = module.rsplit_once('.')
                        && (node.private_to.as_ref()).is_none_or(|shut| shut.len() < above.len())
                    {
                        todo.push((above.to_string(), node.private_to.clone(), None));
                    }
                    &module
                }
            };
            let it = (&*module, name_there.as_deref());
            for row in self.afar.rows_for(it, &self.from, within) {
                if (self.nodes.of(&row.holder)).is_some_and(|it| it.shows_nothing()) {
                    continue;
                }
                if row.unfoldable {
                    unfold.push((row.holder.clone(), format!(".{}", row.spelling)));
                }
                let its = &mut met.entry(row.holder.clone()).or_default().1;
                let it = Row::new(row.spelling, denotes.into(), true, row.item.is_none());
                let name_there = row.item.map(|_| it.spelling.clone());
                todo.push((row.holder, row.private_to, name_there));
                its.extend((!its.contains(&it)).then_some(it));
            }
        }
        // (each after those that its rows denote)
        let (nodes, mut left) = (Arc::new(Nodes::default()), met.len());
        while left > 0 {
            let before = left;
            for (module, (private_to, rows)) in &met {
                let to = |row: &'_ Row| row.module().unwrap_or(&its).clone();
                let leads_to: Vec<Arc<str>> = rows.iter().map(to).collect();
                if nodes.of(module).is_none() && leads_to.iter().all(|it| nodes.of(it).is_some()) {
                    let leads_to = leads_to.iter().map(|it| &**it);
                    nodes.keep(module, private_to.clone(), rows.clone(), leads_to);
                    left -= 1;
                }
            }
            if left == before {
                break;
            }
        }
        let all = met.keys().filter_map(|module| nodes.of(module)).collect();
        let afar = Around {
            by_use_lines: self.by_use_lines,
            mounted: Arc::clone(&self.mounted),
            ..Around::new(&self.from, self.libraries.clone(), all, Arc::clone(&nodes))
        };
        let home = nodes.of(&its);
        let (way, asked, by) = home.map_or_else(Answer::default, |it| {
            afar.look_for_a_way_to(whole, &it, own)
        });
        let shut = |by: &String| match &way {
            Some(Spelling::Through(text)) => {
                !(unfold.iter()).any(|(holder, name)| holder == by && text.ends_with(name))
            }
            _ => true,
        };
        let by = by.filter(shut);
        (way, asked, by)
    }

    pub(crate) fn with_mounted(self, mounted: Arc<[(String, String, Option<String>)]>) -> Around {
        Around { mounted, ..self }
    }

    /// Said when the module's scope check has ended: `rows` are the `pub` rows of its table that its own `use` lines made. Only [`Around::beside`] asks for them.
    pub(crate) fn passes_on(&self, rows: Vec<Row>) {
        let _ = self.own_rows.set(rows);
    }

    /// What lies around a new module beside this one: a child of the same parent, or of the library's root if this is the root. It reaches all that this module reaches, and
    /// does not see what is private to this module and the modules below it. `importing_it`: it also imports this module, and so reaches what this one passes on. (Its name
    /// is no module's: no name holds a space. Whatever `mod` line bars the way to this module stands at or above the parent of the two, so it bars no module beside this one.)
    pub(crate) fn beside(&self, importing_it: bool) -> Around {
        let parent = self
            .from
            .rsplit_once('.')
            .map_or(&*self.from, |(parent, _)| parent);
        let first = match importing_it {
            true => {
                let rows = self.own_rows.get().cloned().unwrap_or_default();
                let module: Arc<str> = self.from.as_str().into();
                let number = self.nodes.held().number(&module);
                vec![Node::new(
                    (module, number, NOT_KEPT),
                    None,
                    rows,
                    Vec::from_iter(self.first.iter().map(led_to)).into(),
                    Default::default(),
                )]
            }
            false => self.first.clone(),
        };
        Around {
            by_use_lines: true,
            mounted: Arc::clone(&self.mounted),
            afar: Arc::clone(&self.afar),
            ..Around::new(
                &format!("{parent}.a new module"),
                self.libraries.clone(),
                first,
                Arc::clone(&self.nodes),
            )
        }
    }

    /// Whether a path of the module's text may begin with that library's name.
    fn may_begin_with(&self, library: &str) -> bool {
        (self.libraries.as_ref())
            .is_none_or(|all| all.binary_search_by(|l| (**l).cmp(library)).is_ok())
    }

    /// Whether the project lets a path begin with `word`: a mount at the top begins so, or it names a library that the module may name and no mount hides.
    pub(crate) fn begins_a_path(&self, word: &str) -> bool {
        let a_library = self.libraries.is_some() && self.may_begin_with(word);
        self.mounts.first_names().contains(word) || a_library && !self.mounts.hide(word)
    }

    /// Whether a path of the module's text leads to `other`: by its library, and by the `mod` lines on the way down to it.
    fn a_path_leads_to(&self, other: &Node) -> bool {
        self.may_begin_with(first_name(&other.module))
            && self.sees(&other.private_to)
            && !other.shows_nothing()
    }

    /// The path by which the module's text names `other` with no row on the way: its whole name, or the way through a child at which its library is mounted.
    fn path_to(&self, other: &Node) -> Option<String> {
        if self.a_path_leads_to(other) {
            return Some(other.module.to_string());
        }
        let library = first_name(&other.module);
        let open = self.sees(&other.private_to) && !other.shows_nothing();
        let way = self.ways_to_the_mounted().get(library).filter(|_| open)?;
        Some(format!("{way}{}", &other.module[library.len()..]))
    }

    fn ways_to_the_mounted(&self) -> &crate::hash::TextMap<String, String> {
        self.ways_to_the_mounted.get_or_init(|| {
            let mut ways: crate::hash::TextMap<String, String> = Default::default();
            // (a child may lie in a library that is itself reached through a child)
            for _ in 0..self.mounted.len() {
                for (child, of, _) in self.mounted.iter().filter(|it| self.sees(&it.2)) {
                    let owner = first_name(child);
                    let way = match self.may_begin_with(owner) {
                        true => Some(child.clone()),
                        false => {
                            (ways.get(owner)).map(|it| format!("{it}{}", &child[owner.len()..]))
                        }
                    };
                    let better = |way: &String| {
                        (ways.get(of)).is_none_or(|had| Ways::rank(way) < Ways::rank(had))
                    };
                    if let Some(way) = way.filter(better) {
                        ways.insert(of.clone(), way);
                    }
                }
            }
            ways
        })
    }

    /// Whether the `mod` lines lead the module's text down from `above`, which it can name, to `below`.
    pub(crate) fn leads_down(&self, above: &str, below: &str) -> bool {
        (self.nodes.of(below)).is_none_or(|node| {
            let shut_above = |shut: &String| shut.len() < above.len();
            node.private_to.as_ref().is_some_and(shut_above) || self.sees(&node.private_to)
        })
    }

    /// Whether the module may name what is private to `above`, if to anything.
    fn sees(&self, above: &Option<String>) -> bool {
        (above.as_ref()).is_none_or(|above| ModuleExports::seen_whole_from(above, &self.from))
    }

    /// How the item of the whole name `whole` is written in the module where no shorter text for it can be. `None`: by that name, which is read there.
    /// So too for a name that begins with no module's name that is known here, as those of the build's own modules. (Whether the name is one that
    /// somebody declared is the asker's to know: what antt made has no row, so nothing passes it on.)
    pub fn way_to(&self, whole: &str) -> Option<Spelling> {
        (self.answer(whole, |answer| answer.0.clone())).flatten()
    }

    /// `whole` as [`Self::way_to`] and its kin are to be asked. A part that shows nothing has no node for a block, so the name says where an item of one ends: a dot behind it, and one more if
    /// the last name is `a_member` of a type.
    pub(crate) fn as_asked<'w>(
        &self,
        whole: &'w str,
        a_member: impl Fn(&str) -> bool,
    ) -> Cow<'w, str> {
        let item = antt_text::names::made_for(whole);
        let shut = |it: &&str| (self.nodes.of(it)).is_some_and(|it| it.bare);
        let module = (self.module_of(item).filter(shut)).filter(|_| !whole.ends_with('.'));
        let dots = module.map_or(0, |it| item[it.len() + 1..].matches('.').count());
        match dots > 0 && a_member(item) {
            true if dots > 1 => format!("{whole}..").into(),
            false if dots > 0 => format!("{whole}.").into(),
            _ => whole.into(),
        }
    }

    /// The module that declares the item of the whole name `whole`, which the asker holds: the longest beginning of the name that may be its module's name and is a module's, among all the session's modules and
    /// the module itself. (Why that is safe: [`Self::answer`].) `None`: no beginning is one.
    pub(crate) fn module_of<'w>(&self, whole: &'w str) -> Option<&'w str> {
        self.nodes.module_of(whole, Some(&self.from))
    }

    /// [`ModuleExports::block_in`] of `module`.
    pub(crate) fn block_in(&self, module: &str) -> usize {
        self.nodes.of(module).map_or(0, |it| it.block.0)
    }

    /// The module that has the row for the item `whole` itself through which the way to it goes ([`Self::way_to`]). `None`: there is no way; or the item
    /// unfolds by it as it was declared to: the way goes through a row that denotes the item's module, or a table says that the row is `unfoldable`.
    pub(crate) fn passed_on_by(&self, whole: &str) -> Option<String> {
        (self.answer(whole, |answer| answer.2.clone())).flatten()
    }

    /// [`Tables::give_its_levels`], of the item `whole`.
    pub(crate) fn give_its_levels(&self, whole: &str) -> Vec<String> {
        let of = |module: &str| {
            Some(
                self.afar
                    .give_its_levels(module, whole.get(module.len() + 1..)?),
            )
        };
        self.module_of(whole).and_then(of).unwrap_or_default()
    }

    /// What the tables say through which the way to `whole` goes. It follows from the name, whoever asked and whenever. (That no other table gives a better way is not among it:
    /// whoever keeps the answer asks again.)
    pub(crate) fn rests_on(&self, whole: &str) -> Vec<AskedOfATable> {
        (self.answer(whole, |answer| answer.1.clone())).unwrap_or_default()
    }

    /// `None`: a path leads to the item's module, or nothing is known of the name. That is seen with nothing walked.
    fn answer<T>(&self, asked: &str, of: impl Fn(&Answer) -> T) -> Option<T> {
        let whole = asked.trim_end_matches('.');
        if first_name(whole) == crate::session::PRIM_MODULE_NAME {
            return None;
        }
        // The item's module is the longest beginning of its whole name that is a module's name: a module has nothing spelled like a child of its own, but for a definition.
        // It is looked for among all the session's modules. That is safe: what is printed here is an item of a module that this one reaches, and a
        // module that it does not reach can have no longer beginning of the name for its own, since it would be a child of the item's module.
        // (An item of the module itself, which a nearer name hides, is another matter.)
        let has = |module: &str| {
            let own = module.len() + 1;
            Some((
                self.nodes.of(module).filter(|it| it.has(&whole[own..]))?,
                own,
            ))
        };
        let (home, own) = antt_text::show::may_be_its_module(whole)
            .take_while(|module| **module != *self.from)
            .find_map(has)?;
        let (file, behind) = whole.split_at(home.block.0);
        let sees_all = ModuleExports::seen_whole_from(file, &self.from);
        if (self.nodes.of(file)).is_some_and(|it| it.covers(&behind[1..], sees_all)) {
            return Some(of(&(
                Some(Spelling::OutOfReach([].into())),
                Vec::new(),
                None,
            )));
        }
        if self.a_path_leads_to(&home) || file == self.from {
            return None;
        }
        if let Some(answer) = held(&self.answers).get(asked) {
            return Some(of(answer));
        }
        let dots = (asked.len() - whole.len()).checked_sub(1);
        let mut back = antt_text::names::made_for(whole).rmatch_indices('.');
        let in_a_block = dots.filter(|_| home.bare);
        let own = (in_a_block.and_then(|it| back.nth(it))).map_or(own, |it| it.0 + 1);
        let mut answer = self.look_for_a_way_to(whole, &home, own);
        if answer.0.as_ref().is_some_and(Spelling::is_out_of_reach)
            && let (way @ Some(Spelling::Through(_)), _, by) = self.look_afar(whole, &home, own)
        {
            (answer.0, answer.2) = (way, by);
        }
        let it = of(&answer);
        held(&self.answers).insert(asked.to_string(), answer);
        Some(it)
    }

    /// By which text the file can write each of the `reached` modules that reach the one at `home`, and that one. A module to which a path leads: by its whole name. Any
    /// other: by the text of a module that the file can write, a dot, and the name of a row of that module's table which the file sees and which denotes it,
    /// `face.S.A` for `home.A` where `face.S` has `pub use home.A`; or down from a module that is so written, `face.S.A.B`; of several such texts the best. So the modules count too that
    /// reach one which is passed on and has such a module below it. `None`: the file cannot write it. And every text for `home`.
    fn written_toward(&self, reached: &Reached, home: usize) -> Toward {
        // the modules to which `mod` lines lead the file down from the one at `above`, if that is passed on
        let down_from = |above: usize| {
            let below = reached.passed_on[above].then(|| reached.below(above));
            below.into_iter().flatten().filter(move |at| {
                (reached.nodes[*at].private_to.as_ref()).is_none_or(|shut| {
                    shut.len() < reached.nodes[above].module.len()
                        || ModuleExports::seen_whole_from(shut, &self.from)
                })
            })
        };
        let by_a_path = &reached.by_a_path;
        let mut counts = vec![false; reached.nodes.len()];
        let mut more = vec![home];
        while !more.is_empty() {
            (more.iter()).for_each(|at| reached.mark_what_reaches(*at, &mut counts));
            more = (0..counts.len())
                .filter(|at| !counts[*at] && down_from(*at).any(|b| counts[b] && !by_a_path[b]))
                .collect();
        }
        let by_its_name = |at: usize| (self.path_to(&reached.nodes[at]).expect("it leads"), None);
        let mut written: Vec<Option<Way>> = (0..counts.len())
            .map(|at| (counts[at] && by_a_path[at]).then(|| by_its_name(at)))
            .collect();
        // (Whoever has a row for a module leads to it, and so stands after it: when a module's turn comes, every row that denotes it has been looked at. A module below may have had its turn.)
        let (mut again, mut to_home) = (true, Vec::new());
        while std::mem::take(&mut again) {
            to_home.clear();
            for (at, node) in reached.nodes.iter().enumerate().rev() {
                let Some((text, _)) = written[at].clone().filter(|_| at != home) else {
                    continue;
                };
                let all = ModuleExports::seen_whole_from(&node.module, &self.from);
                let rows = (node.denoting(true, None).filter(|row| all || row.public))
                    .filter_map(|row| Some((reached.named(row.module()?)?, &*row.spelling, true)));
                let down = down_from(at).map(|to| {
                    (
                        to,
                        &reached.nodes[to].module[node.module.len() + 1..],
                        false,
                    )
                });
                for (to, names, a_row) in rows.chain(down) {
                    if !counts[to] || by_a_path[to] {
                        continue;
                    }
                    let row = a_row.then(|| (at, names.to_string()));
                    let way = (format!("{text}.{names}"), row);
                    to_home.extend((to == home).then(|| way.clone()));
                    let better = |had: &Way| Ways::rank(&way.0) < Ways::rank(&had.0);
                    if written[to].as_ref().is_none_or(better) {
                        written[to] = Some(way);
                        again |= to > at;
                    }
                }
            }
        }
        (written, to_home)
    }

    /// [`Near::to`]
    fn reaches(&self, number: u32) -> Option<Arc<Node>> {
        let mut near = held(&self.near);
        if near.met.is_empty() {
            self.first.iter().for_each(|node| near.meets(node));
        }
        near.to(number)
    }

    /// The way through the module whose `mod` line keeps `home` private, if a path leads there and it shows the file one row: for `item` under its own name `row`, or else for `home`. That is the
    /// item's name for the world, as a whole name is where a path leads. So no other module is asked, and the answer rests on that one table.
    fn by_who_keeps_it_private(
        &self,
        home: &Node,
        (whole, item, row): (&str, &str, &str),
    ) -> Option<Answer> {
        let keeper = *(self.nodes.held().numbers).get(&**home.private_to.as_ref()?)?;
        let node = self.reaches(keeper)?;
        let (module, behind) = (&*node.module, &whole[item.len()..]);
        let path = self.path_to(&node)?;
        let asked = |spelling: &str| (module.to_string(), false, spelling.to_string());
        let through = |text: String| Some(Spelling::Through(text.into()));
        let seen = node.named(row).iter().filter(|it| it.public);
        let (modules, items): (Vec<_>, Vec<_>) = seen.filter_map(Row::whole).partition(|it| it.1);
        // (with two names behind a spelling that a module shares, the text would go to the module)
        let to_the_item = behind.matches('.').count() < 2 || modules.is_empty();
        if matches!(items[..], [one] if **one.0 == *item) && to_the_item {
            let way = through(format!("{path}.{row}{behind}"));
            return Some((way, vec![asked(""), asked(row)], Some(module.to_string())));
        }
        let mut rows = (node.denoting(true, Some(&home.module))).filter(|it| it.public);
        let (Some(Row { spelling: name, .. }), None) = (rows.next(), rows.next()) else {
            return None;
        };
        let covered = item == whole && node.covers(&format!("{name}.{row}"), false);
        let way = through(format!("{path}.{name}.{row}{behind}"));
        (!covered).then(|| (way, vec![asked(""), asked(row), asked(name)], None))
    }

    /// The answer about the item `whole` of the module `home`, to which no path leads. `own`: where the module's name ends in `whole`.
    fn look_for_a_way_to(&self, whole: &str, home: &Arc<Node>, own: usize) -> Answer {
        if let Some(path) = self.path_to(home) {
            let way = format!("{path}{}", &whole[home.module.len()..]);
            return (Some(Spelling::Through(way.into())), Vec::new(), None);
        }
        // (what is printed for the module's reader is an item of a module that it reaches)
        if self.reaches(home.number).is_none() {
            return Default::default();
        }
        // What stands behind the module's name begins with the name of a row of its table. (Behind that: a member's.)
        let row = first_name(&whole[own..]);
        let item = &whole[..own + row.len()];
        if let Some(answer) = self.by_who_keeps_it_private(home, (whole, item, row)) {
            return answer;
        }
        // (A way goes through a row for the item, for its module or for one above that. If the session has none, nothing need be walked.)
        let above = (home.module.match_indices('.')).map(|(dot, _)| &home.module[..dot]);
        if self.first.iter().all(|node| node.serial != NOT_KEPT)
            && !(self.nodes.held()).may_be_denoted(above.chain([&*home.module, item]))
        {
            return (Some(Spelling::OutOfReach([].into())), Vec::new(), None);
        }
        let reached = self.reached.get_or_init(|| Reached::from(self));
        let Some(home_at) = reached.named(&home.module) else {
            return Default::default();
        };
        let mut kept = held(&self.toward);
        let (_, (written, to_home)) = match kept.take() {
            Some(last) if last.0 == home_at => kept.insert(last),
            _ => kept.insert((home_at, self.written_toward(reached, home_at))),
        };
        // The best way so far to the row's item, and the module that has a row for the item, if the way goes through one. First the item's own module, as far as rows lead
        // to it.
        // (Not through a row `Q` where the text would end in `Q.x` and that is covered. A longer text goes to the module.)
        let covered = |(_, by): &Way, last: &str| {
            (by.as_ref().filter(|_| !self.by_use_lines)).is_some_and(|(at, name)| {
                let node = &reached.nodes[*at];
                let all = ModuleExports::seen_whole_from(&node.module, &self.from);
                item == whole && node.covers(&format!("{name}.{last}"), all)
            })
        };
        let mut best: Option<(String, Option<&str>)> = (to_home.iter())
            .filter(|way| !home.shows_nothing() && !covered(way, row))
            .min_by_key(|(text, _)| Ways::rank(text))
            .map(|(text, _)| (format!("{text}.{row}"), None));
        // (The best way through a row under another name. It counts only where there is no way under the item's own: a reader knows the item by that name, and what is said of a
        // way, that the item unfolds by it as it was declared to, need not hold of a row that renames it.)
        let mut renamed: Option<(String, Option<&str>)> = None;
        let behind = whole[item.len()..].matches('.').count();
        // Whoever has a row for the item has it from the item's module or from another that has one: so it reaches that module.
        for (at, node) in reached.nodes.iter().enumerate() {
            let Some(to_it @ (text, _)) = written[at].as_ref().filter(|_| at != home_at) else {
                continue;
            };
            let all = ModuleExports::seen_whole_from(&node.module, &self.from);
            // Each spelling under which the file sees a row for the item there, its own or an `as` name's, `pub use home.A.{x as y}`, if the file sees no other item so spelled.
            // (A module may share the spelling. With two names behind it the text would go to the module.)
            let sees = |row: &&Row| (all || row.public) && !(behind < 2 && row.module().is_some());
            for Row { spelling, .. } in node.denoting(false, Some(item)).filter(sees) {
                if node.named(spelling).iter().filter(sees).count() != 1 || covered(to_it, spelling)
                {
                    continue;
                }
                let best = match spelling == row {
                    true => &mut best,
                    false => &mut renamed,
                };
                let way = format!("{text}.{spelling}");
                if (best.as_ref()).is_none_or(|(best, _)| Ways::rank(&way) < Ways::rank(best)) {
                    *best = Some((way, Some(&node.module)));
                }
            }
        }
        let (best, mut asked) = (best.or(renamed), Vec::new());
        // (of each module on the way: which modules it passes on, and its rows that are spelled like the item or like the way's last name)
        for (at, node) in reached.nodes.iter().enumerate() {
            let behind = |(text, _): &Way| best.as_ref()?.0.strip_prefix(text)?.strip_prefix('.');
            if let Some(rest) = written[at]
                .as_ref()
                .filter(|_| at != home_at)
                .and_then(behind)
            {
                let all = ModuleExports::seen_whole_from(&node.module, &self.from);
                let other = Some(rest).filter(|it| *it != row && !it.contains('.'));
                let spellings = ["", row].into_iter().chain(other);
                asked.extend(spellings.map(|it| (node.module.to_string(), all, it.to_string())));
            }
        }
        // (then what the whole name holds behind the row's name: a member's name, if any)
        let way = match &best {
            Some((to_the_item, _)) => {
                Spelling::Through(format!("{to_the_item}{}", &whole[item.len()..]).into())
            }
            None => Spelling::OutOfReach(
                (self.through_what_applies(reached, written, (home_at, item, row), &mut asked))
                    .into(),
            ),
        };
        let passed_on_by = best.and_then(|(_, module)| Some(module?.to_string()));
        (Some(way), asked, passed_on_by)
    }

    /// A few of the shortest paths to `item` through rows that give arguments, those that end in its own name `row` first. `home`: where its module stands among `reached`. `written`: [`Self::written_toward`].
    /// Their tables join `asked`.
    fn through_what_applies(
        &self,
        reached: &Reached,
        written: &[Option<Way>],
        (home, item, row): (usize, &str, &str),
        asked: &mut Vec<AskedOfATable>,
    ) -> Vec<Applying> {
        /// How many beginnings of such paths are looked at, and how many paths are kept.
        const MOST: (usize, usize) = (64, 8);
        let all = |at: usize| ModuleExports::seen_whole_from(&reached.nodes[at].module, &self.from);
        // (a row whose spelling means that to the file: where an item and a module share it, the item)
        let serves = |at: usize, it: &Row| {
            let seen = |other: &&Row| all(at) || other.public;
            let mut alike = reached.nodes[at].all_named(&it.spelling).filter(seen);
            let yields = |other: &Row| other.module().is_some() && it.is_an_item();
            seen(&it) && alike.all(|other| yields(other) || other.denotes == it.denotes)
        };
        let rows = |denoted: &str, a_module: bool| {
            let rows = reached.applying((denoted, a_module));
            let rows = rows.filter(|(at, it)| serves(*at, it));
            let read = |it: &Row| Gives::read(it.gives.as_ref()?);
            Vec::from_iter(rows.filter_map(|(at, it)| Some((at, &it.spelling, read(it)?))))
        };
        // a module, the path behind it, and what that gives; nothing yet in the item's own module, whose levels the item takes
        let mut todo = std::collections::VecDeque::new();
        todo.extend((!reached.nodes[home].shows_nothing()).then(|| (home, row.to_string(), None)));
        todo.extend(
            (rows(item, false).into_iter()).map(|(at, it, gives)| (at, it.clone(), Some(gives))),
        );
        let mut found = Vec::new();
        for _ in 0..MOST.0 {
            let Some((at, rest, gives)) = todo.pop_front() else {
                break;
            };
            let module = &reached.nodes[at].module;
            for (above, it, row) in rows(module, true) {
                let gives = gives
                    .as_ref()
                    .map_or(row.clone(), |it: &Gives| it.through(&row));
                todo.push_back((above, format!("{it}.{rest}"), Some(gives)));
            }
            // (behind a name that an item has too, the item's members come first)
            let beside_an_item = |(holder, name): &(usize, String)| {
                let mut rows = reached.nodes[*holder].all_named(name);
                rows.any(|it| it.is_an_item() && (all(*holder) || it.public))
            };
            if let (Some((text, by)), Some(gives)) = (&written[at], gives)
                && !by.as_ref().is_some_and(beside_an_item)
            {
                asked.push((module.to_string(), all(at), first_name(&rest).to_string()));
                let module = text.clone();
                found.push(Applying {
                    module,
                    rest,
                    gives,
                });
            }
        }
        found.sort_by_cached_key(|it| {
            let (renamed, path) = (it.rest.rsplit('.').next() != Some(row), it.path());
            (renamed, path.split('.').count(), path.chars().count(), path)
        });
        found.truncate(MOST.1);
        found
    }
}

#[cfg(test)]
mod tests {
    use super::{Around, Nodes};
    use antt_text::show::Spelling;
    use std::sync::Arc;

    /// `R.N`'s text has no `mod` line, so only the spellings that have a `pub` row are kept of it. Two constructors share `mk`: one row is `pub`, one is not.
    /// `R.Q` sees the first alone, and for it `home.A.mk` is written `R.N.mk`. A plug-in gives `R.N` the child `R.N.C`, which sees both: there `R.N.mk` means two
    /// things, so the item is written through `face.S`. (With the `pub` rows alone kept, the child would be told `R.N.mk` too.)
    #[test]
    fn the_rows_of_a_spelling_are_kept_together() {
        let row = |spelling: &str, denotes: &str, public| {
            super::Row::new(spelling.into(), denotes.into(), public, false)
        };
        let kept = super::of_the_spellings_with_a_pub_row(vec![
            row("y", "home.A.y", false),
            row("mk", "home.B.mk", false),
            row("mk", "home.A.mk", true),
        ]);
        assert_eq!(
            kept,
            [row("mk", "home.A.mk", true), row("mk", "home.B.mk", false)]
        );
        let nodes = Arc::new(Nodes::default());
        nodes.keep("home.A", None, Vec::new(), std::iter::empty());
        let through = vec![row("mk", "home.A.mk", true)];
        nodes.keep("face.S", None, through, std::iter::once("home.A"));
        nodes.keep("R.N", None, kept, std::iter::once("face.S"));
        let written_in = |from: &str| {
            let libraries: Arc<[String]> = Arc::from(["R".to_string(), "face".to_string()]);
            let first = vec![nodes.of("R.N").expect("kept")];
            Around::new(from, Some(libraries), first, Arc::clone(&nodes)).way_to("home.A.mk")
        };
        assert_eq!(written_in("R.Q"), Some(Spelling::Through("R.N.mk".into())));
        assert_eq!(
            written_in("R.N.C"),
            Some(Spelling::Through("face.S.mk".into()))
        );
    }

    /// Who reaches a module is remembered for the session, by that module and by node: not by the number of the module that reaches, and through other modules too.
    #[test]
    fn what_reaches_a_module_is_remembered_by_node() {
        let nodes = Arc::new(Nodes::default());
        let row = |name: &str| vec![super::Row::new(name.into(), "home.A.x".into(), true, false)];
        nodes.keep("home.A", None, Vec::new(), std::iter::empty());
        nodes.keep("face.Long", None, row("x"), std::iter::once("home.A"));
        let way = |first: &[&str]| {
            let libraries: Arc<[String]> = Arc::from(["R".to_string(), "face".to_string()]);
            let first = first.iter().map(|it| nodes.of(it).expect("kept")).collect();
            Around::new("R.Q", Some(libraries), first, Arc::clone(&nodes)).way_to("home.A.x")
        };
        let through = |text: &str| Some(Spelling::Through(text.into()));
        nodes.keep("face.S", None, Vec::new(), std::iter::empty());
        assert_eq!(way(&["face.S", "face.Long"]), through("face.Long.x"));
        nodes.keep("face.S", None, row("x"), std::iter::once("home.A"));
        assert_eq!(way(&["face.S", "face.Long"]), through("face.S.x"));
        assert_eq!(way(&["face.Long"]), through("face.Long.x"));
        // (another module, which the first of these does not reach)
        let far = vec![super::Row::new("y".into(), "home.B.y".into(), true, false)];
        nodes.keep("home.B", None, Vec::new(), std::iter::empty());
        nodes.keep("home.C", None, far.clone(), std::iter::once("home.B"));
        nodes.keep("face.T", None, far, std::iter::once("home.C"));
        let libraries: Arc<[String]> = Arc::from(["R".to_string(), "face".to_string()]);
        let first = ["face.Long", "face.T"].map(|it| nodes.of(it).expect("kept"));
        let around = Around::new("R.Q", Some(libraries), first.into(), Arc::clone(&nodes));
        assert_eq!(around.way_to("home.B.y"), through("face.T.y"));
        let mut asked = Vec::from_iter(around.rests_on("home.B.y").into_iter().map(|it| it.0));
        asked.dedup();
        assert_eq!(asked, ["face.T"]);
    }

    /// An item's module is the longest beginning of its whole name that is a module's name and has no helper's mark behind it, and not "all up to the last dot": an item's own name can have dots, and a module can stand
    /// beneath a module.
    #[test]
    fn the_module_of_an_item_is_the_longest_beginning_that_is_a_modules_name() {
        let nodes = Arc::new(Nodes::default());
        for module in ["lib.M", "lib.M.Sub", "other.N"] {
            nodes.keep(module, None, Vec::new(), std::iter::empty());
        }
        let around = Around::new("lib.App", None, Vec::new(), Arc::clone(&nodes));
        for (whole, module) in [
            ("lib.M.x", Some("lib.M")),
            // (a record's projection function; a `where`-bound function)
            ("lib.M.R.field", Some("lib.M")),
            ("lib.M.f.@where.g", Some("lib.M")),
            ("lib.M.Sub.x", Some("lib.M.Sub")),
            ("lib.M.Sub.R.field", Some("lib.M.Sub")),
            // (the helpers of a definition `Sub` of `lib.M`; then what is of the module `lib.M.Sub`)
            ("lib.M.Sub.@where.g", Some("lib.M")),
            ("lib.M.Sub.@unfold-1.@unfolding", Some("lib.M")),
            ("lib.M.Sub.@2", Some("lib.M")),
            ("lib.M.Sub.@generated", Some("lib.M")),
            ("lib.M.Sub.unfold.1", Some("lib.M.Sub")),
            ("lib.M.Sub.2", Some("lib.M.Sub")),
            ("lib.M.Sub.where.@where.g", Some("lib.M.Sub")),
            ("lib.M.Sub.@{x,y}", Some("lib.M.Sub")),
            ("other.N.x", Some("other.N")),
            // (the module itself, which has no node while it is checked)
            ("lib.App.x", Some("lib.App")),
            ("lib.App.R.field", Some("lib.App")),
            // (nothing is known of these)
            ("lib.Other.x", None),
            ("x", None),
            // (a module's own name is no item of it)
            ("lib.M", None),
        ] {
            assert_eq!(around.module_of(whole), module, "{whole}");
        }
    }

    /// A new module beside `lib.Par` does not see `lib.Par.Sec`, which is private to `lib.Par`, though `lib.Par` does. It can take from `lib.Par` what that passes on. Beside
    /// a library's root stands no module: the new one stands below it, and sees what is private to the root.
    #[test]
    fn a_module_beside_one_sees_what_that_passes_on_and_not_what_is_private_to_it() {
        let nodes = Arc::new(Nodes::default());
        let around = |from: &str, child: &str| {
            nodes.keep(
                child,
                Some(from.to_string()),
                Vec::new(),
                std::iter::empty(),
            );
            let first = vec![nodes.of(child).expect("kept")];
            Around::new(
                from,
                Some(Arc::from(["lib".to_string()])),
                first,
                Arc::clone(&nodes),
            )
        };
        let par = around("lib.Par", "lib.Par.Sec");
        assert_eq!(par.way_to("lib.Par.Sec.W"), None);
        assert_eq!(
            par.beside(true).way_to("lib.Par.Sec.W"),
            Some(Spelling::OutOfReach([].into()))
        );
        let row = super::Row::new("W".into(), "lib.Par.Sec.W".into(), true, false);
        par.passes_on(vec![row]);
        assert_eq!(
            par.beside(false).way_to("lib.Par.Sec.W"),
            Some(Spelling::OutOfReach([].into()))
        );
        assert_eq!(
            par.beside(true).way_to("lib.Par.Sec.W"),
            Some(Spelling::Through("lib.Par.W".into()))
        );
        assert_eq!(
            around("lib", "lib.Sec").beside(false).way_to("lib.Sec.W"),
            None
        );
    }

    /// `lib.F` keeps `Defs` private and passes on an item and a module of it. The way goes through `lib.F`, though `lib` has a shorter text, and rests on that table alone. What it does not
    /// pass on is looked for everywhere.
    #[test]
    fn an_item_is_written_through_the_module_that_keeps_it_private() {
        let row = |spelling: &str, denotes: &str| {
            super::Row::new(spelling.into(), denotes.into(), true, spelling == "N")
        };
        let nodes = Arc::new(Nodes::default());
        for hidden in ["lib.F.Defs.M", "lib.F.Defs"] {
            nodes.keep(hidden, Some("lib.F".into()), Vec::new(), std::iter::empty());
        }
        let below = || ["lib.F.Defs", "lib.F.Defs.M"].into_iter();
        // (`m`: a definition that is spelled like the child `M`)
        let rows = [("x", "x"), ("N", "M"), ("m", "M")];
        let rows = rows
            .map(|(name, of)| row(name, &format!("lib.F.Defs.{of}")))
            .into();
        nodes.keep("lib.F", None, rows, below());
        let rows = ["x", "y"].map(|it| row(it, &format!("lib.F.Defs.{it}")));
        nodes.keep("lib", None, rows.into(), below());
        let first = ["lib.F", "lib"].map(|module| nodes.of(module).expect("kept"));
        let libraries: Arc<[String]> = ["lib", "user"].map(str::to_string).into();
        let around = Around::new("user.App", Some(libraries), first.into(), nodes);
        for (whole, way, tables) in [
            ("lib.F.Defs.x", "lib.F.x", 1),
            ("lib.F.Defs.M", "lib.F.m", 2),
            ("lib.F.Defs.M.z.c", "lib.F.N.z.c", 1),
            ("lib.F.Defs.y", "lib.y", 1),
        ] {
            assert_eq!(around.way_to(whole), Some(Spelling::Through(way.into())));
            let mut asked: Vec<_> = around.rests_on(whole).into_iter().map(|it| it.0).collect();
            asked.dedup();
            assert_eq!(asked.len(), tables, "{whole}");
        }
    }

    /// No path leads from `user.App` to `lib.Hid.K`, whose parent is private to `lib`. A module that passes `lib.Hid.K` itself on gives a way to its items, under the name
    /// that its row has. A row that is not `pub` gives none from outside, and neither does a row for the module above. Of two ways the better text wins, whichever
    /// kind each is of. Where the user's library does not declare `lib`, no path leads to `lib.Open` either, and a row that denotes that leads on to its rows.
    #[test]
    fn an_item_is_written_through_rows_that_denote_modules() {
        let row = |spelling: &str, denotes: &str, public| {
            let a_module = !denotes.ends_with(".T");
            super::Row::new(spelling.into(), denotes.into(), public, a_module)
        };
        // (each module with its one row and the module that it leads to, those that are led to first)
        let asked_from = |libraries: [&str; 2], others: &[(&str, super::Row, &str)]| {
            let nodes = Arc::new(Nodes::default());
            let private_to = Some("lib".to_string());
            nodes.keep("lib.Hid.K", private_to, Vec::new(), std::iter::empty());
            for (module, row, leads_to) in others {
                nodes.keep(module, None, vec![row.clone()], std::iter::once(*leads_to));
            }
            let libraries: Arc<[String]> = libraries.map(str::to_string).into();
            let first = (others.iter())
                .map(|(module, ..)| nodes.of(module).expect("kept"))
                .collect();
            Around::new("user.App", Some(libraries), first, Arc::clone(&nodes))
        };
        let written = |others: &[(&str, super::Row, &str)]| {
            asked_from(["lib", "user"], others).way_to("lib.Hid.K.T.c")
        };
        let through = |text: &str| Some(Spelling::Through(text.into()));
        let open = |row| ("lib.Open", row, "lib.Hid.K");
        assert_eq!(
            written(&[open(row("K", "lib.Hid.K", true))]),
            through("lib.Open.K.T.c")
        );
        assert_eq!(
            written(&[open(row("DK", "lib.Hid.K", true))]),
            through("lib.Open.DK.T.c")
        );
        assert_eq!(
            written(&[open(row("K", "lib.Hid.K", false))]),
            Some(Spelling::OutOfReach([].into()))
        );
        assert_eq!(
            written(&[open(row("Hid", "lib.Hid", true))]),
            Some(Spelling::OutOfReach([].into()))
        );
        let the_item = |module| (module, row("T", "lib.Hid.K.T", true), "lib.Hid.K");
        let its_module = open(row("K", "lib.Hid.K", true));
        assert_eq!(
            written(&[its_module.clone(), the_item("lib.LongerName")]),
            through("lib.LongerName.T.c")
        );
        assert_eq!(
            written(&[its_module.clone(), the_item("lib.Far.Down.Below")]),
            through("lib.Open.K.T.c")
        );
        // a row that leads to a row; the answer rests on what each of the two tables passes on, and on its rows spelled like the item
        let face = ("mid.Face", row("Open", "lib.Open", true), "lib.Open");
        let around = asked_from(["mid", "user"], &[its_module, face.clone()]);
        assert_eq!(
            around.way_to("lib.Hid.K.T.c"),
            through("mid.Face.Open.K.T.c")
        );
        let asked =
            |module: &str, spelling: &str| (module.to_string(), false, spelling.to_string());
        assert_eq!(
            around.rests_on("lib.Hid.K.T.c"),
            [
                asked("lib.Open", ""),
                asked("lib.Open", "T"),
                asked("mid.Face", ""),
                asked("mid.Face", "T")
            ]
        );
        assert_eq!(around.passed_on_by("lib.Hid.K.T.c"), None);
        // a row for the item, in a module that is itself only passed on
        let around = asked_from(["mid", "user"], &[the_item("lib.Open"), face]);
        assert_eq!(around.way_to("lib.Hid.K.T.c"), through("mid.Face.Open.T.c"));
        assert_eq!(
            around.passed_on_by("lib.Hid.K.T.c").as_deref(),
            Some("lib.Open")
        );
        // A row for the item under another name. The answer rests on the rows of that spelling too.
        let renamed = |module| (module, row("M", "lib.Hid.K.T", true), "lib.Hid.K");
        let around = asked_from(["lib", "user"], &[renamed("lib.Ren")]);
        assert_eq!(around.way_to("lib.Hid.K.T.c"), through("lib.Ren.M.c"));
        assert_eq!(around.way_to("lib.Hid.K.T"), through("lib.Ren.M"));
        assert_eq!(
            around.rests_on("lib.Hid.K.T"),
            [
                asked("lib.Ren", ""),
                asked("lib.Ren", "T"),
                asked("lib.Ren", "M")
            ]
        );
        assert_eq!(
            around.passed_on_by("lib.Hid.K.T").as_deref(),
            Some("lib.Ren")
        );
        // (not one that the file does not see; a way under the item's own name goes first, however long, through a row for the item or for its module; of two other names the
        // better text)
        let private = ("lib.Ren", row("M", "lib.Hid.K.T", false), "lib.Hid.K");
        assert_eq!(written(&[private]), Some(Spelling::OutOfReach([].into())));
        assert_eq!(
            written(&[renamed("lib.Ren"), the_item("lib.LongerName")]),
            through("lib.LongerName.T.c")
        );
        assert_eq!(
            written(&[renamed("lib.R"), open(row("K", "lib.Hid.K", true))]),
            through("lib.Open.K.T.c")
        );
        assert_eq!(
            written(&[renamed("lib.LongerName"), renamed("lib.Ren")]),
            through("lib.Ren.M.c")
        );
    }

    /// A session that asks often looks first whether any row denotes the item, its module or one above. It sees a row that comes later, and what an answer rests on is told whole.
    #[test]
    fn a_session_that_asks_often_gets_the_same_answers() {
        for (spelling, denotes, way) in [
            ("y", "home.Up.A.x", "face.T.y"),
            ("B", "home.Up.A", "face.T.B.x"),
            ("U", "home.Up", "face.T.U.A.x"),
        ] {
            let nodes = Arc::new(Nodes::default());
            nodes.keep("home.Up", None, Vec::new(), std::iter::empty());
            nodes.keep("home.Up.A", None, Vec::new(), std::iter::empty());
            let below = || ["home.Up", "home.Up.A"].into_iter();
            let over = |first: &str| {
                let libraries: Arc<[String]> = ["R", "face"].map(str::to_string).into();
                let first = vec![nodes.of(first).expect("kept")];
                Around::new("R.Q", Some(libraries), first, Arc::clone(&nodes))
            };
            nodes.keep("face.S", None, Vec::new(), below());
            for _ in 0..10 {
                let around = over("face.S");
                assert_eq!(
                    around.way_to("home.Up.A.x"),
                    Some(Spelling::OutOfReach([].into()))
                );
                assert_eq!(around.rests_on("home.Up.A.x"), []);
            }
            let row = super::Row::new(spelling.into(), denotes.into(), true, spelling != "y");
            nodes.keep("face.T", None, vec![row], below());
            let told = over("face.T").way_to("home.Up.A.x");
            assert_eq!(told, Some(Spelling::Through(way.into())));
        }
    }

    /// Modules that import one another in a long chain: their nodes are freed by a loop ([`super::Node`]'s `Drop`).
    #[test]
    fn a_long_chain_of_nodes_is_freed_on_a_small_stack() {
        let chain = || {
            let nodes = Nodes::default();
            let mut last = String::new();
            for k in 0..200_000 {
                let name = format!("lib.M{k}");
                let before = std::iter::once(last.as_str()).filter(|name| !name.is_empty());
                nodes.keep(&name, None, Vec::new(), before);
                last = name;
            }
            // (the last one alone, so that its drop frees the whole chain)
            let top = nodes.of(&last).expect("kept");
            drop(nodes);
            drop(top);
        };
        let small = std::thread::Builder::new().stack_size(64 * 1024);
        small.spawn(chain).expect("a thread").join().expect("freed");
    }
}
