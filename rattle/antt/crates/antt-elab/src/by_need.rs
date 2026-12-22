// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! LOADING BY NEED (docs/packaging.md, "By need").
//!
//! A check over a cache needs a small share of the kernel items of the modules that it reaches. So that an item can come into a session
//! by itself, a module's checked file (`crate::artifact`) says of each kernel item in its body where its bytes begin, what the kernel
//! calls it, and which other items must be in the session with it: its [`Directory`]. A session keeps the directories of the modules that it has opened so, and
//! which of their items are in ([`Entered`], in the elaborator's table), and the files' bytes, from which an item comes when it is asked for ([`Loader`]).
//!
//! WHAT AN ITEM NEEDS is, first, what it MENTIONS, by the kernel's own list: the kernel takes no term that names an item which it does not
//! hold. And then its PARTNERS: items that antt finds from it by a name that it makes up, or that the elaborator's tables hold together with
//! it, though the item does not mention them. Those are a twin's `abbrev`; the sealed definition whose body `f.@unfolding` holds; a data
//! declaration's derived definitions; a record's projection functions; the other items of its
//! top-level group (the functions of a `mutual` block share one elimination, by which one is shown for another). Needs may run in a circle. What
//! enters is a set that is closed under them, each module's share in the order of its file, in which an item stands after all that it mentions.
//!
//! BY ITS STATEMENT. The definition that holds a sealed constant's body enters by its type alone ([`Statement`]), and gets its body before the first group under
//! which the seal can hold ([`Loader::open_under`]).
//!
//! OPENED LATE. A module that a plug-in fills can stay unopened until its table or one of its items is needed ([`Late`]).

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "the cache's own code: it writes and reads a module's saved file"
)]

use crate::ast::GlobalId;
use crate::carried::Taken;
use crate::carried::shelf::{Holds, Shelf};
use crate::elab::{KernelRef, Table};
use crate::hash::Map;
use crate::incr::Marks;
use crate::scope::{GlobalKind, GlobalTable};
pub(crate) use antt_formats::directory::{Directory, Entry, Kind, Statement};
use antt_terms::Globals;
use antt_terms::globals::{DefBody, ItemRef};
use antt_terms::syntax::{DataId, DefId, Tm, TmId};
use antt_text::names::Made;
use std::borrow::Cow;
use std::sync::Arc;

#[cfg(test)]
thread_local! {
    /// A fault for a test to plant: nothing enters before a group begins. So a group that refers to a definition which has not entered comes upon it in its run.
    pub(crate) static NOTHING_ENTERS_AHEAD: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Another: no body comes before a group begins ([`Loader::open_under`]). So the group asks for one that is withheld.
    pub(crate) static NO_BODY_COMES_AHEAD: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Another: a module that was left for late cannot be opened.
    pub(crate) static NOTHING_OPENS_LATE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Another: each group asks whether this name is taken.
    pub(crate) static LOOKS_UP: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
    /// Another: the loader panics when it comes to load the kernel item of this name.
    pub(crate) static PANICS_AT: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
}

/// What the writer of a checked file hands over to have the file's directory made ([`directory_of`]).
pub(crate) struct Making<'a> {
    pub g: &'a Globals,
    pub table: &'a Table,
    /// the body's items, in its order
    pub items: &'a [ItemRef],
    /// the byte at which each of them begins (`antt_text::binary::read_back_with`)
    pub begins: &'a [usize],
    /// the module's rows
    pub rows: &'a [GlobalId],
    /// of each top-level group of the module that brought more than one item: its items
    pub groups: &'a [Vec<ItemRef>],
    /// the name of the module that brought an item which is not the module's own; `None`: the build's own
    pub module_of: &'a dyn Fn(ItemRef) -> Option<String>,
    /// the axioms under each item of the module that rests on any
    pub axioms_under: &'a Map<ItemRef, Vec<DefId>>,
}

/// If `sealed` is a constant that is sealed under some symbols: the definition that holds its body, and those symbols.
fn seal_of(g: &Globals, sealed: DefId) -> Option<(DefId, Vec<DefId>)> {
    let (ts, def) = (g.terms(), g.def(sealed)?);
    let (DefBody::Sealed, Tm::SubTy(_, psi, mut u)) = (def.body, ts.get(def.ty)) else {
        return None;
    };
    while let Tm::App(head, _) = ts.get(u) {
        u = head;
    }
    let Tm::Def(holder, _) = ts.get(u) else {
        return None;
    };
    let symbols = symbols_in(g, psi);
    (!symbols.is_empty()).then_some((holder, symbols))
}

/// The symbols that a line assumes by naming these.
fn assumed_by(g: &Globals, unfolded: &[DefId]) -> Vec<DefId> {
    let by = |&d: &DefId| match g.def(d).map(|it| it.body) {
        Some(DefBody::Symbol(_)) => vec![d],
        _ => seal_of(g, d).map_or(Vec::new(), |it| it.1),
    };
    unfolded.iter().flat_map(by).collect()
}

/// These symbols, and all that they entail: as a list, and as a set. `kept`: where that is kept for long bounds.
fn entailed(g: &Globals, mut todo: Vec<DefId>, kept: Option<&Table>) -> (Vec<DefId>, Marks) {
    let (mut all, mut assumed) = (Vec::new(), Marks::default());
    while let Some(symbol) = todo.pop() {
        if assumed.has(symbol) {
            continue;
        }
        if let Some(long) = kept.and_then(|it| it.hashes(g).entailed(symbol)) {
            all.extend(long.symbols.iter().filter(|d| assumed.mark(**d)));
        } else if assumed.mark(symbol) {
            all.push(symbol);
            if let Some(DefBody::Symbol(bound)) = g.def(symbol).map(|d| d.body) {
                todo.extend(symbols_in(g, bound));
            }
        }
    }
    (all, assumed)
}

/// All the symbols that a line assumes by naming these, and all that they entail.
pub(crate) fn entailed_by(g: &Globals, unfolded: &[DefId], kept: &Table) -> (Vec<DefId>, Marks) {
    entailed(g, assumed_by(g, unfolded), Some(kept))
}

/// Whether `sealed` unfolds where `symbol` is assumed.
pub(crate) fn opens(g: &Globals, symbol: DefId, sealed: DefId) -> bool {
    let assumed = entailed(g, vec![symbol], None).1;
    seal_of(g, sealed).is_some_and(|it| it.1.iter().all(|its| assumed.has(*its)))
}

/// The definition that holds the body of the abstract definition `sealed`, which can enter by its statement; and the symbols of the seal.
fn holder_of(g: &Globals, sealed: DefId) -> Option<(DefId, Vec<DefId>)> {
    let (holder, symbols) = seal_of(g, sealed)?;
    let def = g.def(holder)?;
    (Made::Unfolding.above(&def.name) == g.def(sealed).map(|d| &*d.name)
        && matches!(def.body, DefBody::Checked(_) | DefBody::Withheld))
    .then_some((holder, symbols))
}

/// The holders of the bodies that stay shut where all of `unfolded` are unfolded, or that are not here. `spared`: whether a symbol in a holder's seal counts as open all the same.
pub(crate) fn shut_under(
    g: &Globals,
    unfolded: &[DefId],
    spared: &dyn Fn(DefId, DefId) -> bool,
) -> Vec<DefId> {
    let (_, open) = entailed(g, assumed_by(g, unfolded), None);
    let all = || (0..g.defs().len() as u32).map(DefId);
    let absent = all().filter(|d| g.def(*d).is_some_and(|d| d.body == DefBody::Withheld));
    let shut = (all().filter_map(|d| holder_of(g, d)))
        .filter(|(of, seal)| !(seal.iter()).all(|it| open.has(*it) || spared(*of, *it)));
    shut.map(|(holder, _)| holder).chain(absent).collect()
}

/// Whether the two are of two libraries. (An `abbrev` with an `unfolding` line, or an `unfold … in`, opens with the names that it unfolds. Those of another library a step above
/// can have by another way than through what is carried.)
pub(crate) fn of_two_libraries(g: &Globals, holder: DefId, symbol: DefId) -> bool {
    let library = |d| antt_text::show::first_name(crate::artifact::item_name(g, ItemRef::Def(d)));
    library(holder) != library(symbol)
}

/// The symbols of a seal or of a symbol's bound, which the kernel holds to be a conjunction of them.
fn symbols_in(g: &Globals, psi: TmId) -> Vec<DefId> {
    let (mut symbols, mut parts) = (Vec::new(), vec![psi]);
    while let Some(part) = parts.pop() {
        match g.terms().get(part) {
            Tm::CofAnd(a, b) => parts.extend([a, b]),
            Tm::CofSym(s) => symbols.push(s),
            _ => {}
        }
    }
    symbols
}

/// The items that the term `t` names.
pub(crate) fn named_in(g: &Globals, t: TmId) -> std::collections::BTreeSet<ItemRef> {
    let mut named = std::collections::BTreeSet::new();
    g.terms().for_each_reachable(&[t], |_, node| {
        named.extend(match node {
            Tm::Def(d, _) | Tm::CofSym(d) => Some(ItemRef::Def(d)),
            Tm::DataTy(s, _) | Tm::Elim(s, _) => Some(ItemRef::Data(s.data)),
            Tm::Con(c, _) | Tm::PathCon(c, _) => Some(ItemRef::Data(c.data)),
            Tm::RecordTy(r, _) => Some(ItemRef::Record(r)),
            _ => None,
        })
    });
    named
}

/// The definitions whose bodies have not come, of those to which `from` lead by mentions. What is in `met` is passed over, and what is met goes in.
pub(crate) fn withheld_under(
    g: &Globals,
    from: impl Iterator<Item = ItemRef>,
    met: &mut crate::hash::Set<ItemRef>,
) -> Vec<DefId> {
    let from = from.flat_map(|it| g.mentions_of(it));
    let (mut todo, mut new) = (Vec::from_iter(from), Vec::new());
    while let Some(it) = todo.pop() {
        if met.insert(*it) {
            todo.extend(g.mentions_of(*it));
            new.push(*it);
        }
    }
    let shut = |d: &DefId| g.def(*d).is_some_and(|it| it.body == DefBody::Withheld);
    crate::elab::parts::definitions(&new).filter(shut).collect()
}

/// The item that a row stands for.
pub(crate) fn stands_for(kernel: KernelRef) -> Option<ItemRef> {
    match kernel {
        KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => Some(ItemRef::Def(d)),
        KernelRef::Sort(s) => Some(ItemRef::Data(s.data)),
        KernelRef::Con(c) => Some(ItemRef::Data(c.data)),
        KernelRef::Record(r) => Some(ItemRef::Record(r)),
        KernelRef::Set | KernelRef::Tactic(_) | KernelRef::Unadmitted => None,
        // (another module's row: the writer's own module has none that waits)
        KernelRef::Waiting(_) => None,
    }
}

/// The directory of the file whose body holds `m.items` (the module doc says what an item needs).
pub(crate) fn directory_of(m: &Making<'_>) -> Directory {
    let (g, n) = (m.g, m.items.len());
    assert_eq!(n, m.begins.len(), "each item of the body begins somewhere");
    let number: Map<ItemRef, u32> =
        (m.items.iter().enumerate().map(|(k, it)| (*it, k as u32))).collect();
    // of some items: those of this file, and those of other modules by their places in `met`
    type Needs = (std::collections::BTreeSet<u32>, Vec<u32>);
    let (mut met, mut place_in_met) = (Vec::new(), Map::<ItemRef, Option<u32>>::default());
    let mut where_they_lie = |items: &mut dyn Iterator<Item = ItemRef>| {
        let mut needs = Needs::default();
        for item in items {
            match number.get(&item) {
                Some(j) => drop(needs.0.insert(*j)),
                None => needs.1.extend(*place_in_met.entry(item).or_insert_with(|| {
                    let name = crate::artifact::item_name(g, item).to_string();
                    met.push(((m.module_of)(item)?, name));
                    Some(met.len() as u32 - 1)
                })),
            }
        }
        needs
    };
    let mentioned: Vec<Needs> = (m.items.iter())
        .map(|it| where_they_lie(&mut g.mentions_of(*it).iter().copied()))
        .collect();
    // what the holder of a sealed constant's body needs without that body, by its number
    let mut stated: Map<u32, (Needs, Vec<String>)> = Map::default();
    for it in m.items {
        if let ItemRef::Def(sealed) = it
            && let Some((holder, _)) = holder_of(g, *sealed)
            && let (Some(k), Some(def)) = (number.get(&ItemRef::Def(holder)), g.def(holder))
        {
            let axioms = m.axioms_under.get(&ItemRef::Def(holder));
            let axioms = || axioms.into_iter().flatten().copied();
            let mut all = (named_in(g, def.ty).into_iter()).chain(axioms().map(ItemRef::Def));
            let name = |d| g.def(d).expect("an axiom that is held").name.to_string();
            let mut names: Vec<String> = axioms().map(name).collect();
            names.sort();
            stated.insert(*k, (where_they_lie(&mut all), names));
        }
    }
    let mut partners: Vec<std::collections::BTreeSet<u32>> = vec![Default::default(); n];
    // its partners, where they are the module's own
    let mut needs = |a: ItemRef, b: ItemRef| {
        if let (Some(a), Some(b)) = (number.get(&a), number.get(&b)) {
            partners[*a as usize].insert(*b);
        }
    };
    for it in m.items {
        let ItemRef::Def(d) = it else { continue };
        let name = &g.def(*d).expect("the module's own item").name;
        for found_from_it in [
            crate::elab::twin::wrapper_name(name),
            Made::Unfolding.above(name),
        ] {
            if let Some(partner) = found_from_it.and_then(|partner| g.lookup(partner)) {
                needs(*it, ItemRef::Def(partner));
            }
        }
    }
    for it in m.items {
        let ItemRef::Data(DataId(data)) = *it else {
            continue;
        };
        for (_, derived) in m.table.derived_for_data(data) {
            derived
                .definitions()
                .for_each(|d| needs(*it, ItemRef::Def(d)));
        }
    }
    let item_of = |row: GlobalId| stands_for(m.table.filled(row)?.kernel);
    for &row in m.rows {
        if let Some(gl) = m.table.filled(row)
            && let GlobalKind::Field { record, .. } = gl.kind
            && let (Some(record), Some(projection)) = (item_of(record), stands_for(gl.kernel))
        {
            needs(record, projection);
        }
    }
    // (in a ring, so that each brings all: a group can hold thousands)
    for group in m.groups {
        for (a, b) in group.iter().zip(group.iter().cycle().skip(1)) {
            needs(*a, *b);
        }
    }
    // the lists
    let mut outside: Vec<&(String, String)> = met.iter().collect();
    outside.sort_unstable();
    outside.dedup();
    let at = |need| outside.binary_search(&need).expect("listed") as u32;
    let at: Vec<u32> = met.iter().map(at).collect();
    let mut modules: Vec<String> = outside.iter().map(|(module, _)| module.clone()).collect();
    modules.dedup();
    let module_at = |module: &String| modules.binary_search(module).expect("listed") as u32;
    let here = |k: usize, needs: &Needs| -> Vec<u32> {
        let all = needs.0.union(&partners[k]).copied();
        all.filter(|j| *j != k as u32).collect()
    };
    let beyond = |needs: &Needs| -> Vec<u32> {
        let mut all: Vec<u32> = needs.1.iter().map(|it| at[*it as usize]).collect();
        all.sort_unstable();
        all.dedup();
        all
    };
    let mut place = 0;
    let items = (m.items.iter().enumerate())
        .map(|(k, it)| Entry {
            begins: m.begins[k],
            name: crate::artifact::item_name(g, *it).to_string(),
            kind: match it {
                ItemRef::Def(_) => {
                    place += 1;
                    Kind::Definition(place - 1)
                }
                ItemRef::Data(_) => Kind::Data,
                ItemRef::Record(_) => Kind::Record,
            },
            here: here(k, &mentioned[k]),
            outside: beyond(&mentioned[k]),
            statement: stated.get(&(k as u32)).map(|(needs, rests_on)| Statement {
                here: here(k, needs),
                outside: beyond(needs),
                rests_on: rests_on.clone(),
            }),
        })
        .collect();
    Directory {
        items,
        outside: (outside
            .iter()
            .map(|(module, name)| (module_at(module), name.clone())))
        .collect(),
        modules,
    }
}

/// A module's share in what is to enter: the module's number, and the items' numbers in the body of its file, rising.
pub(crate) type Share = (usize, Vec<u32>);

/// Which items of the cached modules of a session have entered its kernel, and what must enter with an item that is asked for.
/// Modules go by the numbers that the caller gives them.
#[derive(Debug, Default)]
pub(crate) struct Entered {
    /// by module; `None`: it is not loaded by need
    modules: Vec<Option<Box<OneModule>>>,
    /// the modules' numbers by their names
    named: Map<String, usize>,
    /// the numbers of the modules that are to be opened when they are needed ([`Late`]), by their names
    late: Map<String, usize>,
    /// those that the load under way has taken off that list: to a walk on another thread they are still to be opened
    opening: Map<String, usize>,
    /// the names of the modules that were elaborated or loaded whole
    at_hand: crate::hash::Set<String>,
    /// the definitions whose bodies a part left out
    left_out: crate::hash::Set<DefId>,
}

/// A walk over what is wanted and all that it needs ([`Entered::walk_on`]).
#[derive(Default)]
pub(crate) struct Walk {
    /// each with its module's place, and with what it needs that has not entered
    taken: Map<(usize, usize, u32), Vec<(usize, u32)>>,
    todo: Vec<(usize, u32)>,
    /// items that are in by their statements, and whose bodies are to come: what those need is wanted
    bodies: Vec<(usize, u32)>,
    /// the items, or their bodies, that wait for a module to be opened
    waiting: std::collections::BTreeSet<(usize, u32, bool)>,
    /// the modules for which they wait
    late: Vec<usize>,
}

impl Walk {
    /// For each module that has a share in what the walk took, the lower first, the items' numbers, rising. That is an order in which each item comes after all that it mentions.
    /// And in that order, what each needs.
    fn shares(self) -> (Vec<Share>, Vec<Vec<(usize, u32)>>) {
        let (mut shares, mut needs): (Vec<Share>, _) = (Vec::new(), Vec::new());
        for ((_, k, item), its) in self.taken.into_sorted() {
            needs.push(its);
            match shares.last_mut() {
                Some((module, items)) if *module == k => items.push(item),
                _ => shares.push((k, vec![item])),
            }
        }
        (shares, needs)
    }
}

#[derive(Debug)]
struct OneModule {
    /// greater than the place of each module whose items its own can mention
    place: usize,
    listed: Listed,
    /// for each entry of the directory's `outside`: where it was found, once it was looked for
    found: Vec<std::sync::OnceLock<Option<(usize, u32)>>>,
    /// by item: the load with which it came into the kernel, if it has ([`Table::this_load`])
    entered: Vec<Option<usize>>,
    /// by its file's head: none of its items is an axiom or a hole, or rests on one
    rests_on_nothing: bool,
}

#[derive(Debug)]
enum Listed {
    /// with the numbers of its items, by their names
    File(Directory, Map<String, u32>),
    /// its items are clusters, and its list stands for `outside`
    Part(Arc<Shelf>),
}

impl Listed {
    fn number(&self, name: &str) -> Option<u32> {
        match self {
            Listed::File(_, items) => items.get(name).copied(),
            Listed::Part(part) => part.index().cluster_of(name).map(|k| k as u32),
        }
    }

    fn waits_to_be_asked_for(&self, item: u32) -> bool {
        match self {
            Listed::File(it, _) => it.items[item as usize].kind != Kind::Data,
            Listed::Part(part) => part.index().holds(item as usize) != Holds::Types,
        }
    }

    fn entry(&self, item: u32) -> Result<Cow<'_, Entry>, String> {
        match self {
            Listed::File(it, _) => Ok(Cow::Borrowed(&it.items[item as usize])),
            Listed::Part(part) => part.index().entry(item as usize).map(Cow::Owned),
        }
    }

    /// What an item needs of its own module, and of the list of others' items. `alone`: without its body, if it can.
    #[allow(clippy::type_complexity)]
    fn needs(&self, item: u32, alone: bool) -> Result<(Cow<'_, [u32]>, Cow<'_, [u32]>), String> {
        match self {
            Listed::File(it, _) => Ok(match &it.items[item as usize] {
                Entry {
                    statement: Some(it),
                    ..
                } if alone => ((&it.here).into(), (&it.outside).into()),
                it => ((&it.here).into(), (&it.outside).into()),
            }),
            Listed::Part(part) => {
                (part.index().links(item as usize)).map(|it| (it.0.into(), it.1.into()))
            }
        }
    }

    fn module_outside(&self, out: u32) -> &str {
        match self {
            Listed::File(it, _) => &it.modules[it.outside[out as usize].0 as usize],
            Listed::Part(part) => part.index().module_listed(out as usize),
        }
    }

    /// The module and the name of an item of another module.
    fn outside(&self, out: u32) -> (&str, Cow<'_, str>) {
        match self {
            Listed::File(it, _) => {
                let (module, name) = &it.outside[out as usize];
                (&it.modules[*module as usize], name.into())
            }
            Listed::Part(part) => {
                let (module, name) = part.index().outside(out as usize);
                (module, name.into())
            }
        }
    }
}

impl Entered {
    /// Whether a part left out the body of the abstract definition `sealed`; of a bundle, one that it opens.
    pub(crate) fn left_out(&self, globals: &Globals, sealed: DefId) -> bool {
        let is = |d| holder_of(globals, d).is_some_and(|it| self.left_out.contains(&it.0));
        let Some(DefBody::Symbol(_)) = globals.def(sealed).map(|it| it.body) else {
            return is(sealed);
        };
        let below = entailed(globals, vec![sealed], None).0.into_iter();
        let below = below.filter_map(|it| globals.def(it));
        (below.flat_map(|it| antt_text::names::symbol_members(&it.name)))
            .any(|it| globals.lookup(&it).is_some_and(is))
    }

    /// The module number `k`, called `name`, is opened, and nothing of it has entered.
    #[cfg(test)]
    pub(crate) fn open(&mut self, (k, place): (usize, usize), name: &str, directory: Directory) {
        let items = numbers_in(&directory);
        self.open_with((k, place), name, Listed::File(directory, items));
    }

    fn open_with(&mut self, (k, place): (usize, usize), name: &str, listed: Listed) {
        if self.modules.len() <= k {
            self.modules.resize_with(k + 1, || None);
        }
        self.named.insert(name.to_string(), k);
        let (items, outside) = match &listed {
            Listed::File(it, _) => (it.items.len(), it.outside.len()),
            Listed::Part(part) => (part.index().clusters(), part.index().list().len()),
        };
        self.modules[k] = Some(Box::new(OneModule {
            place,
            found: (0..outside).map(|_| Default::default()).collect(),
            entered: vec![None; items],
            rests_on_nothing: false,
            listed,
        }));
    }

    pub(crate) fn note_that_it_rests_on_nothing(&mut self, k: usize) {
        (self.modules[k].iter_mut()).for_each(|it| it.rests_on_nothing = true);
    }

    pub(crate) fn rests_on_nothing(&self, k: usize) -> bool {
        (self.modules.get(k).and_then(Option::as_ref)).is_some_and(|it| it.rests_on_nothing)
    }

    pub(crate) fn item(&self, module: &str, name: &str) -> Option<(usize, u32)> {
        let k = *self.named.get(module)?;
        Some((k, self.modules[k].as_ref()?.listed.number(name)?))
    }

    /// The module that has the item `whole`, if there can be one and it is still to be opened. ([`antt_text::show::may_be_its_module`] says which beginnings of its name count.)
    pub(crate) fn late_owner(&self, whole: &str) -> Option<usize> {
        self.owner_among(&self.late, whole)
    }

    /// The same, with the length of its name.
    pub(crate) fn late_home(&self, whole: &str) -> Option<(usize, usize)> {
        let k = self.late_owner(whole)?;
        let mut beginnings = antt_text::show::may_be_its_module(whole);
        Some((
            k,
            beginnings.find(|it| self.late.get(*it) == Some(&k))?.len(),
        ))
    }

    pub(crate) fn late_owner_for_a_walk(&self, whole: &str) -> Option<usize> {
        (self.late_owner(whole)).or_else(|| self.owner_among(&self.opening, whole))
    }

    fn opens(&mut self, name: &str) {
        let k = self.late.remove(name);
        self.opening.extend(k.map(|k| (name.to_string(), k)));
    }

    pub(crate) fn all_is_open(&mut self) {
        self.opening.clear();
    }

    fn owner_among(&self, shut: &Map<String, usize>, whole: &str) -> Option<usize> {
        let mut beginnings = antt_text::show::may_be_its_module(whole).filter(|_| !shut.is_empty());
        beginnings.find_map(|module| match shut.get(module) {
            Some(k) => Some(Some(*k)),
            None => {
                (self.named.contains_key(module) || self.at_hand.contains(module)).then_some(None)
            }
        })?
    }

    /// The module called `name` has its turn, and is not left unopened.
    pub(crate) fn is_at_hand(&mut self, name: &str) {
        self.at_hand.insert(name.to_string());
    }

    /// The definition that the kernel calls `name`, of the module called `module`, if that module is loaded by need and has one. Also a record.
    pub(crate) fn definition(&self, module: &str, name: &str) -> Option<(usize, u32)> {
        (self.item(module, name)).filter(|it| self.listed(it.0).waits_to_be_asked_for(it.1))
    }

    /// The same for the name `whole`, in whichever module. (A kernel name begins with its module's name
    /// and a dot. Which of its dots that is the name does not say, so each is tried.)
    pub(crate) fn named(&self, whole: &str) -> Option<(usize, u32)> {
        if self.named.is_empty() {
            return None;
        }
        (whole.rmatch_indices('.')).find_map(|(dot, _)| self.definition(&whole[..dot], whole))
    }

    /// Every item of the modules `of` that has not entered.
    pub(crate) fn all_that_is_left(&self, of: impl Fn(usize) -> bool) -> Vec<(usize, u32)> {
        let modules = self.modules.iter().enumerate().filter(|(k, _)| of(*k));
        modules
            .flat_map(|(k, m)| {
                m.iter()
                    .flat_map(move |m| m.entered.iter().enumerate().map(move |e| (k, e)))
            })
            .filter(|(_, (_, entered))| entered.is_none())
            .map(|(k, (item, _))| (k, item as u32))
            .collect()
    }

    /// The records of open modules that have not entered.
    pub(crate) fn records_left(&self) -> Vec<(usize, u32)> {
        let is_one = |&(k, item): &(usize, u32)| match self.listed(k) {
            Listed::Part(part) => part.index().holds(item as usize) == Holds::Record,
            Listed::File(it, _) => it.items[item as usize].kind == Kind::Record,
        };
        Vec::from_iter(self.all_that_is_left(|_| true).into_iter().filter(is_one))
    }

    /// What the items of a file with the directory `of` need of other modules that are loaded by need: so that the file can be loaded whole, with nothing brought in for it that none
    /// of its items needs. (What has entered already is passed over by [`Self::walk_on`]. A module that is in the kernel whole is not asked.)
    pub(crate) fn needed_by_a_whole_file(&self, of: &Directory) -> Vec<(usize, u32)> {
        (of.outside.iter())
            .filter_map(|(module, name)| self.item(&of.modules[*module as usize], name))
            .collect()
    }

    pub(crate) fn has_entered(&self, (k, item): (usize, u32)) -> bool {
        self.entered_with((k, item)).is_some()
    }

    pub(crate) fn entered_with(&self, (k, item): (usize, u32)) -> Option<usize> {
        self.modules.get(k)?.as_ref()?.entered[item as usize]
    }

    /// What enters when the module `k` is opened, with all that it needs: its data declarations, and a file's `records` if they are not to wait.
    pub(crate) fn at_opening(&self, k: usize, records: bool) -> Vec<(usize, u32)> {
        match self.listed(k) {
            Listed::File(it, _) => (it.items.iter().zip(0..))
                .filter(|(it, _)| it.kind == Kind::Data || records && it.kind == Kind::Record)
                .map(|(_, at)| (k, at))
                .collect(),
            Listed::Part(part) => (part.index().at_opening().map(|at| (k, at as u32))).collect(),
        }
    }

    /// Takes what `walk` wants, and all that this needs and that has not entered. `Ok(Some(k))`: items wait for the module `k` and for those in `walk.late`, which are still to be
    /// opened, and the next call goes on with them. `Err`: an item that a directory lists as another module's, which that module's directory does not
    /// have: the two files are not of one state of the sources. It comes with the number of the module whose directory lists it.
    ///
    /// `by_statement`: whether what can enter by its statement does.
    pub(crate) fn walk_on(
        &self,
        walk: &mut Walk,
        by_statement: bool,
    ) -> Result<Option<usize>, (usize, String)> {
        while let Some(((k, item), its_body)) =
            (walk.todo.pop().map(|it| (it, false))).or_else(|| Some((walk.bodies.pop()?, true)))
        {
            let Some(m) = self.modules.get(k).and_then(Option::as_ref) else {
                continue;
            };
            let at = (m.place, k, item);
            if !its_body && (m.entered[item as usize].is_some() || walk.taken.contains_key(&at)) {
                continue;
            }
            let needs = m.listed.needs(item, by_statement && !its_body);
            let (here, outside) = needs.map_err(|why| (k, why))?;
            if walk.waiting.contains(&(k, item, its_body)) {
                continue;
            }
            let had = walk.late.len();
            let left = outside
                .iter()
                .filter(|out| !self.late.is_empty() && m.found[**out as usize].get().is_none());
            walk.late
                .extend(left.filter_map(|out| self.late.get(m.listed.module_outside(*out))));
            if walk.late.len() > had {
                // (the walk goes on with what the item needs of its own module, so that more files are read side by side)
                walk.waiting.insert((k, item, its_body));
                walk.todo.extend(here.iter().map(|j| (k, *j)));
                continue;
            }
            let had = walk.todo.len();
            let left = here.iter().filter(|j| m.entered[**j as usize].is_none());
            walk.todo.extend(left.map(|j| (k, *j)));
            for &out in outside.iter() {
                let look = || {
                    let (module, name) = m.listed.outside(out);
                    self.item(module, &name)
                };
                if let Some(found) = m.found[out as usize].get_or_init(look) {
                    walk.todo
                        .extend((!self.has_entered(*found)).then_some(*found));
                    continue;
                }
                // (a module that is not loaded by need is in the kernel whole, if it is at hand; else the name would be taken from whoever has it)
                let (module, name) = m.listed.outside(out);
                if self.named.contains_key(module) || !self.at_hand.contains(module) {
                    let why = format!(
                        "{} needs {name}, which the checked file of module {module} does not hold",
                        self.name((k, item))
                    );
                    return Err((k, why));
                }
            }
            if !its_body {
                walk.taken.insert(at, walk.todo[had..].to_vec());
            }
        }
        for (k, item, its_body) in std::mem::take(&mut walk.waiting) {
            match its_body {
                true => walk.bodies.push((k, item)),
                false => walk.todo.push((k, item)),
            }
        }
        walk.late.sort_unstable();
        walk.late.dedup();
        Ok(walk.late.pop())
    }

    /// No item of the module `k` enters by its statement from now on.
    fn comes_whole(&mut self, k: usize) {
        if let Some(Listed::File(it, _)) = self.modules[k].as_mut().map(|m| &mut m.listed) {
            it.items.iter_mut().for_each(|item| item.statement = None);
        }
    }

    /// These items of the module `k` are in the kernel now.
    pub(crate) fn entered(&mut self, k: usize, items: &[u32], load: usize) {
        let m = self.modules[k]
            .as_mut()
            .expect("a module that is loaded by need");
        for item in items {
            m.entered[*item as usize] = Some(load);
        }
    }

    fn listed(&self, k: usize) -> &Listed {
        let m = self.modules[k].as_ref();
        &m.expect("a module that is loaded by need").listed
    }

    /// Whether an item needs the item of another module that the kernel calls `whole`.
    pub(crate) fn needs_from_outside(&self, (k, item): (usize, u32), whole: &str) -> bool {
        let listed = self.listed(k);
        let is = |out: &u32| *listed.outside(*out).1 == *whole;
        (listed.needs(item, false)).is_ok_and(|it| it.1.iter().any(is))
    }

    /// What the kernel calls an item; of a cluster, its key.
    pub(crate) fn name(&self, (k, item): (usize, u32)) -> String {
        match self.listed(k) {
            Listed::File(it, _) => it.items[item as usize].name.clone(),
            Listed::Part(part) => part.index().key(item as usize),
        }
    }
}

/// Why something that was asked for did not enter the kernel ([`Loader::enter`]): the number of the module whose item it is, and what was said of it.
pub(crate) type NotEntered = (usize, crate::artifact::Refused);

/// The cached modules that a session loads by need, and the way in for their kernel items. Which of the items are in, and what each needs, the
/// session's table holds (`Table::by_need`), since questions about names are put to it.
#[derive(Default)]
pub(crate) struct Loader {
    /// by module, as in the table's [`Entered`]
    files: Vec<Option<Box<File>>>,
    /// the rows that wait ([`KernelRef::Waiting`]), by what they wait for: each one's number in the table
    rows: Map<(usize, u32), u32>,
    /// whose the kernel items are that come in beside what this loader brings: the module that is being elaborated, if one is; and the
    /// number that the kernel gives what is prepared for it (`Globals::set_unfold_rank`)
    in_hand: (Option<usize>, u128),
    /// how many items have entered, all told
    pub(crate) brought: usize,
    /// how many nodes of the session's term arena those items took
    pub(crate) nodes: usize,
    /// of the two counts above, what came as a module was opened: its data types, with what they need
    pub(crate) at_openings: (usize, usize),
    /// how many bytes the opened files' items and the opened parts took as they were opened, which are held as long as this loader is
    pub(crate) held: usize,
    /// whether what can enter by its statement does
    pub(crate) by_statement: bool,
    /// Whether other hands may load ([`Loader::by_hands`]). Not for whoever prints items after the check, in the order in which they came.
    pub(crate) has_hands: bool,
    /// whether rows may be looked up late ([`crate::scope::NotLookedUp`])
    pub(crate) looks_up_late: bool,
    /// whether the members of sets may be looked up late ([`crate::elab::Members`])
    pub(crate) sets_wait: bool,
    /// whether a table has been opened with such rows
    pub(crate) some_rows_are_late: bool,
    /// whether [`Loader::open_under`] is to bring all the bodies that are carried
    pub(crate) for_those_above: bool,
    /// the definitions that are in by their statements, each with where it lies
    withheld: Map<DefId, (usize, u32)>,
    /// the sealed constants whose bodies those hold, under each symbol of their seals
    sealed_under: Map<DefId, Vec<DefId>>,
    /// those whose bodies are to come now: all that they need has entered ([`Loader::give_what_is_due`])
    due: Vec<(DefId, (usize, u32))>,
    /// Whether walks share it. Then whoever loads gives the bodies afterward, once all threads can read the rows that came for them.
    pub(crate) is_shared: bool,
    /// how many bodies have come
    pub(crate) given: usize,
    /// by module: its place in the order in which the modules were left unopened ([`Loader::was_left`])
    places: Map<usize, usize>,
    /// the modules that are to be opened when they are needed
    late: Map<usize, Late>,
    /// what fetches the files of those that a load is about to open
    pub(crate) ahead: Option<std::sync::Arc<crate::session::ForLoads>>,
    /// the parts among them ([`crate::carried`])
    late_parts: Map<usize, LatePart>,
    /// the parts that are open
    parts: Map<usize, Box<OpenPart>>,
    /// of the part whose rows were left to the caller ([`Loader::enter_the_rows_left`])
    without_rows: Option<crate::carried::Tables>,
    /// whether one of those was wanted when bodies last came
    pub(crate) none_to_be_had: bool,
    /// by module: what the step that checked it states of its items, to which they are held when their load is in
    stated: Map<usize, Arc<crate::session::Stated>>,
    /// by module: the content hash of its file and the hash of what is stated for it, until that is read from `below` ([`Loader::hold_late`])
    to_be_read: Map<usize, (Box<str>, u128)>,
    /// the directories from which [`Loader::stated`] reads
    pub(crate) below: crate::session::Lower,
    /// whether the check holds items to what they rest on, or states that ([`crate::carried`])
    pub(crate) hashes: bool,
    /// by module, when `hashes` is set: true if no hashed item can rest on an item of the module, so that its file may come by its statements
    pub(crate) under_no_hash: Vec<bool>,
    /// the modules that were left unopened though something in them rests on a hole: no body of theirs is withheld, so that the kernel's mentions lead to the hole
    pub(crate) with_bodies: crate::hash::Set<usize>,
    /// Why the check is to start over. A load that was refused may have left a module open and without its rows, so nothing is to go by what is loaded from then on.
    pub(crate) given_up: Option<NotEntered>,
    /// whether this is a check over parts in which all that a module reaches enters before it
    pub(crate) holds_all_it_can: bool,
}

/// The tables that are wanted where the graph is not at hand. Each place is made while its module may still be shut, and filled when it is open.
#[derive(Default)]
pub(crate) struct Views {
    /// by name, as for a row of a late module's table: each as it is seen from outside
    pub outside: crate::hash::TextMap<String, Option<std::sync::Arc<crate::scope::ModuleExports>>>,
    /// by number, for a plug-in that asks late, perhaps after another walk has opened the module: each as its file gave it
    pub whole: Map<usize, Option<std::sync::Arc<crate::scope::ModuleExports>>>,
}

#[derive(Clone, Default)]
pub(crate) struct SharedViews(std::sync::Arc<std::sync::Mutex<Views>>);

impl SharedViews {
    pub(crate) fn held(&self) -> std::sync::MutexGuard<'_, Views> {
        (self.0.lock()).unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// A module is opened only by whoever holds the loader, is never shut again, and has its table set down here before the loader is given back. So a walk that has taken the loader finds it.
    pub(crate) fn set_down(&self, k: usize, table: &crate::scope::ModuleExports) {
        if let Some(wanted @ None) = self.held().whole.get_mut(&k) {
            *wanted = Some(std::sync::Arc::new(table.clone()));
        }
    }
}

/// A module that stays unopened until one of its items or its table is needed, and what it takes to open it then. A row of its table that denotes a module denotes one of [`Views`].
pub(crate) struct Late {
    pub name: String,
    pub rank: u64,
    pub seen: crate::artifact::Seen,
    /// how long the head of its file is, and [`crate::artifact::seal_of`] the file
    pub head: (usize, Box<[u8]>),
    pub at: crate::session::ReadFrom,
    /// the module as the graph has it, if its plug-in gives it tactics
    pub with_tactics: Option<Box<crate::session::ModuleText>>,
    /// `None`: the text has not been read, and the file's head is the one that was held to it
    pub src: Option<std::sync::Arc<str>>,
    pub loading: crate::session::Loading,
}

impl Late {
    pub(crate) fn file(&self) -> crate::artifact::LateFile {
        crate::artifact::LateFile {
            at: self.at.clone(),
            head: self.head.clone(),
            src: self.src.clone(),
        }
    }
}

const GONE: &str = "its part is gone from the lower steps' directories";
const ANOTHER: &str = "its part has changed since an earlier check went by it";
pub(crate) const HASHES_GONE: &str =
    "the hashes that a lower step states for its file are gone, or are of another file";

pub(crate) struct LatePart {
    pub name: String,
    pub rank: u64,
    /// where it is read
    pub from: std::sync::Arc<crate::session::tree::Parts>,
    /// whether its rows are left to whoever has it opened ([`Loader::enter_the_rows_left`])
    pub rows_wait: bool,
    pub loading: crate::session::Loading,
    /// the content hash that its line in the record of what was judged states, if it was not read at its turn
    pub content: Option<String>,
}

struct OpenPart {
    it: LatePart,
    shelf: Arc<Shelf>,
    opened: crate::carried::Opened,
    /// whether two of its clusters have one name, once that was asked
    repeats: std::cell::OnceCell<bool>,
}

type TablesForRows<'a> = (
    &'a mut Table,
    &'a mut GlobalTable,
    &'a mut crate::incr::NameIndex,
);

type TableOf<'a> = &'a dyn Fn(&str) -> Option<std::sync::Arc<crate::scope::ModuleExports>>;

/// Where the rows of a module that is opened late are entered, beside the elaborator's table, and where its table is left for the caller, the lower module's first.
/// `None` where a caller has these not at hand: nothing can be opened then.
pub(crate) type Rows<'a> = Option<(
    &'a mut GlobalTable,
    &'a mut crate::incr::NameIndex,
    &'a mut OpenedLate,
)>;

/// The tables of the modules that were opened late, until the checking loop takes them in.
#[derive(Default)]
pub(crate) struct OpenedLate {
    pub tables: Vec<(usize, crate::scope::ModuleExports)>,
    pub views: SharedViews,
}

impl OpenedLate {
    /// A text's table that was opened late, as it is seen from outside.
    pub(crate) fn seen_from_outside(
        &self,
        table: &crate::scope::ModuleExports,
    ) -> std::sync::Arc<crate::scope::ModuleExports> {
        let made = || match table.whole {
            true => table.outside().into(),
            false => table.clone().into(),
        };
        let mut views = self.views.held();
        let view = views.outside.entry(table.module.clone()).or_default();
        std::sync::Arc::clone(view.get_or_insert_with(made))
    }
}

/// A checked file's directory and kernel items, read as far as that goes without a session.
pub(crate) struct Apart {
    directory: Directory,
    numbers: Map<String, u32>,
    body: Result<antt_text::binary::TablesRead, String>,
    bytes: usize,
}

impl Apart {
    /// `items`: in their binary form (`crate::artifact::Header::kernel_items`)
    pub(crate) fn of(directory: Directory, items: &[u8]) -> Apart {
        let begins = directory.items.iter().map(|item| item.begins).collect();
        let body = antt_text::binary::Opened::read(items.to_vec(), begins);
        Apart {
            numbers: numbers_in(&directory),
            directory,
            body: body.map_err(|e| e.to_string()),
            bytes: items.len(),
        }
    }
}

fn numbers_in(directory: &Directory) -> Map<String, u32> {
    (directory.items.iter().enumerate())
        .map(|(at, item)| (item.name.clone(), at as u32))
        .collect()
}

struct File {
    name: String,
    /// the module's number in the unfolding order (`crate::session::numbered`)
    rank: u64,
    body: antt_text::binary::Opened,
    bodyless: antt_text::binary::Bodyless,
    /// for what is said and done if something unwinds out of a load from it
    loading: crate::session::Loading,
}

type Which = Vec<(usize, u128, antt_text::binary::Part)>;

impl File {
    /// How these items of the module number `k` are read.
    fn which(&self, by_need: &Entered, (k, items): &Share, by_statement: bool) -> Which {
        use antt_text::binary::Part;
        let first = crate::session::numbered(self.rank).first;
        let lies = |axiom: &String| match by_need.definition(&self.name, axiom) {
            Some((_, at)) => Ok(at as usize),
            None => Err(axiom.clone()),
        };
        Vec::from_iter(items.iter().map(|&item| {
            let entry = by_need.listed(*k).entry(item).expect("a file's is read");
            let number = match entry.kind {
                Kind::Definition(place) => first + u128::from(place),
                Kind::Data | Kind::Record => first,
            };
            let part = match &entry.statement {
                Some(alone) if by_statement => Part::Statement {
                    rests_on: alone.rests_on.iter().map(lies).collect(),
                },
                _ => Part::Whole,
            };
            (item as usize, number, part)
        }))
    }

    fn the_kernel_takes(
        &mut self,
        (which, after): (&Which, u128),
        stated: Option<&crate::session::Stated>,
        globals: &mut Globals,
    ) -> Taken {
        let session = antt_text::Session::on_globals(globals);
        let mut session = session.taking_bodyless(self.bodyless.clone());
        let (body, which) = (&mut self.body, (&which[..], after));
        let came = crate::artifact::take_some_on_trust(&mut session, body, which, &self.name);
        // (a fault for a test to plant: a refusal that leaves items)
        #[cfg(test)]
        let came = match self.name.ends_with(".RefusedPartWay") {
            true => (
                crate::artifact::take_on_trust_unnoted(&mut session, &[], "")
                    .0
                    .err(),
                came.1,
            ),
            false => came,
        };
        Taken::of(&session, came, |name| stated?.rests_of(name))
    }
}

/// What one hand gives the kernel at a time.
enum Task<'l> {
    Cluster(
        &'l crate::carried::Opened,
        &'l crate::session::tree::Part,
        u64,
        u32,
    ),
    File(
        std::sync::Mutex<&'l mut File>,
        Which,
        Option<&'l crate::session::Stated>,
    ),
}

/// From this many items on, other threads help with a load.
const A_LARGE_LOAD: usize = 256;
const HELPERS: usize = 3;
/// From this many clusters or items of files on, other hands give them to the kernel too.
const FOR_HANDS: usize = if cfg!(test) { 2 } else { 128 };
const HANDS: usize = 7;
/// How many files' shares hands took.
#[cfg(test)]
pub(crate) static FILES_BY_HANDS: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);
/// How many loads went to hands.
#[cfg(test)]
pub(crate) static BY_HANDS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// Threads that read the rows of clusters which are about to enter. They have ended when this is dropped. A panic of theirs is left for the loading thread to meet.
struct RowsAhead(
    Arc<std::sync::atomic::AtomicUsize>,
    Vec<std::thread::JoinHandle<()>>,
);

impl RowsAhead {
    fn begin(helpers: usize, all: Vec<(Arc<Shelf>, Vec<u32>)>) -> RowsAhead {
        let (all, next) = (
            Arc::new(all),
            Arc::new(std::sync::atomic::AtomicUsize::new(0)),
        );
        let mut begun = Vec::new();
        for _ in 0..helpers.min(all.len() / 2) {
            let (all, next) = (Arc::clone(&all), Arc::clone(&next));
            let help = move || {
                while let Some((shelf, clusters)) =
                    all.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                {
                    let first = clusters.iter().filter_map(|c| shelf.rows_of(*c).next());
                    first.for_each(|g| _ = shelf.row(g));
                }
            };
            begun.extend(std::thread::Builder::new().spawn(help));
        }
        RowsAhead(next, begun)
    }
}

impl Drop for RowsAhead {
    fn drop(&mut self) {
        self.0
            .store(usize::MAX / 2, std::sync::atomic::Ordering::Relaxed);
        self.1.drain(..).for_each(|it| _ = it.join());
    }
}

/// The tasks that hands can take now, the one first under which most waits ([`Loader::by_hands`]).
struct ToTake(std::sync::Mutex<Ready>, std::sync::Condvar);

struct Ready {
    all: std::collections::BinaryHeap<(u32, usize)>,
    /// how many no hand has taken
    left: usize,
    idle: usize,
}

impl ToTake {
    fn new(all: std::collections::BinaryHeap<(u32, usize)>, left: usize) -> ToTake {
        ToTake(Ready { all, left, idle: 0 }.into(), Default::default())
    }

    fn held(&self) -> std::sync::MutexGuard<'_, Ready> {
        (self.0.lock()).unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// Adds `more`, and gives one. `None`: none is left. `Some(None)`, unless the hand `waits`: none is ready.
    fn next(&self, more: &mut Vec<(u32, usize)>, waits: bool) -> Option<Option<usize>> {
        let mut ready = self.held();
        ready.all.extend(more.drain(..));
        while waits && ready.all.is_empty() && ready.left > 0 {
            ready.idle += 1;
            ready = (self.1.wait(ready)).unwrap_or_else(std::sync::PoisonError::into_inner);
            ready.idle -= 1;
        }
        (ready.left > 0).then_some(())?;
        let next = ready.all.pop();
        ready.left -= usize::from(next.is_some());
        match ready.left {
            0 => self.1.notify_all(),
            _ if ready.idle > 0 && !ready.all.is_empty() => self.1.notify_one(),
            _ => {}
        }
        Some(next.map(|it| it.1))
    }

    fn stop(&self) {
        self.held().left = 0;
        self.1.notify_all();
    }
}

/// However a hand ends, no other waits for it.
struct Stops<'t>(&'t ToTake);

impl Drop for Stops<'_> {
    fn drop(&mut self) {
        self.0.stop();
    }
}

/// What hands made of a cluster or a file's share: nothing, what came, or the panic that unwound out of it.
type ByHand = Option<std::thread::Result<Taken>>;

/// How many modules of a load keep their interface lines parsed until their rows enter. Those of the others are parsed again.
const KEPT_PARSED: usize = 1024;

impl Loader {
    /// The module number `k`, called `name`, is loaded by need from now on. Nothing enters yet.
    pub(crate) fn open(
        &mut self,
        (g, table): (&Globals, &mut Table),
        (k, name, rank): (usize, &str, u64),
        (apart, loading): (Apart, crate::session::Loading),
        bodyless: antt_text::binary::Bodyless,
    ) -> Result<(), String> {
        if self.stated(k, name).is_some_and(|it| !it.fits()) {
            return Err(HASHES_GONE.into());
        }
        let mut directory = apart.directory;
        // (what rests on a body is hashed with it, unless the module's step states the hash, or nothing hashed reaches the module)
        let hashed = self.hashes && self.under_no_hash.get(k) != Some(&true);
        if (hashed && !self.stated.contains_key(&k)) || self.with_bodies.contains(&k) {
            directory
                .items
                .iter_mut()
                .for_each(|item| item.statement = None);
        }
        self.held += apart.bytes;
        let body = apart.body?.on(g);
        if self.files.len() <= k {
            self.files.resize_with(k + 1, || None);
        }
        self.files[k] = Some(Box::new(File {
            name: name.to_string(),
            rank,
            body,
            bodyless,
            loading,
        }));
        let listed = Listed::File(directory, apart.numbers);
        (table.by_need_mut()).open_with((k, self.places[&k]), name, listed);
        Ok(())
    }

    /// Sets [`Loader::under_no_hash`]. Of a module that was opened by its statements and now needs its bodies, all comes whole from here on. Gives one of which a body is withheld already, if there is one.
    pub(crate) fn set_under_no_hash(&mut self, table: &mut Table, now: Vec<bool>) -> Option<usize> {
        let was = std::mem::replace(&mut self.under_no_hash, now);
        let opened = |k: usize| self.files.get(k).is_some_and(Option::is_some);
        for k in (0..was.len()).filter(|&k| was[k] && !self.under_no_hash[k] && opened(k)) {
            if self.withheld.any(|_, at| at.0 == k) {
                return Some(k);
            }
            table.by_need_mut().comes_whole(k);
        }
        None
    }

    /// The module `k` has been left unopened, after all that it imports.
    pub(crate) fn was_left(&mut self, k: usize) {
        let place = self.places.len();
        self.places.entry(k).or_insert(place);
    }

    /// `None`: it was not left unopened.
    pub(crate) fn place(&self, k: usize) -> Option<usize> {
        self.places.get(&k).copied()
    }

    /// The module `k`, which was left unopened, is opened when it is needed.
    pub(crate) fn open_late(&mut self, table: &mut Table, k: usize, late: Late) {
        table.by_need_mut().late.insert(late.name.clone(), k);
        self.late.insert(k, late);
    }

    /// As [`Loader::open_late`], of a part.
    pub(crate) fn open_a_part_late(&mut self, table: &mut Table, k: usize, part: LatePart) {
        table.by_need_mut().late.insert(part.name.clone(), k);
        self.late_parts.insert(k, part);
    }

    /// The rows enter of the part `k`, which has just been opened without them.
    pub(crate) fn enter_the_rows_left(
        &mut self,
        (k, globals): (usize, &Globals),
        to: TablesForRows<'_>,
        table_of: TableOf<'_>,
    ) -> Result<crate::scope::ModuleExports, NotEntered> {
        let tables = self.without_rows.take().expect("it has just been opened");
        self.enter_the_rows_of((k, tables), globals, to, table_of)
    }

    fn enter_the_rows_of(
        &mut self,
        (k, tables): (usize, crate::carried::Tables),
        globals: &Globals,
        (table, scope, index): TablesForRows<'_>,
        table_of: TableOf<'_>,
    ) -> Result<crate::scope::ModuleExports, NotEntered> {
        let shelf = &self.parts[&k].shelf;
        let of = (((&shelf.part.0).into(), &shelf.part.1), tables);
        let to = (table, scope, index);
        let exports =
            crate::carried::rows_enter(of, (shelf.file(), Some(shelf)), globals, to, table_of);
        exports.map_err(|why| (k, crate::artifact::Refused::PartWay(why)))
    }

    /// The items of the module `k` are held to `stated` when their load is in.
    pub(crate) fn hold_to(&mut self, k: usize, stated: Arc<crate::session::Stated>) {
        self.to_be_read.remove(&k);
        self.stated.insert(k, stated);
    }

    /// As [`Loader::hold_to`], for what the steps state of the file with this [`crate::session::Stated::tie`]. That is read when it is first wanted, and is to have the hash `list`.
    pub(crate) fn hold_late(&mut self, k: usize, content: &str, list: u128) {
        self.to_be_read.insert(k, (content.into(), list));
    }

    /// What the items of the module `k`, called `name`, are held to. It is read now if [`Loader::hold_late`] left it; if it is gone or has another hash, it does not fit.
    pub(crate) fn stated(&mut self, k: usize, name: &str) -> Option<&crate::session::Stated> {
        if let Some((content, list)) = self.to_be_read.remove(&k) {
            let read = crate::session::Stated::of(&self.below, name, &content);
            let read = read.unwrap_or_default().held_to(list);
            self.hold_to(k, read.of_its_items().into());
        }
        self.stated.get(&k).map(|it| &**it)
    }

    pub(crate) fn is_late(&self, k: usize) -> bool {
        self.late.contains_key(&k) || self.late_parts.contains_key(&k)
    }

    /// The caller opens the module `k` itself.
    pub(crate) fn not_late(&mut self, table: &mut Table, k: usize) {
        if let Some(late) = self.late.remove(&k) {
            table.by_need_mut().opens(&late.name);
        }
    }

    /// [`Loader::enter`], and those of `modules` that are still to be opened are opened.
    pub(crate) fn enter_and_open(
        &mut self,
        globals: &mut Globals,
        table: &mut Table,
        (wanted, modules): (Vec<(usize, u32)>, Vec<usize>),
        rows: Rows<'_>,
    ) -> Result<(), NotEntered> {
        let wanted = (wanted, &[][..], modules);
        self.bring(globals, table, wanted, self.by_statement, rows)
    }

    /// The rows that `table` has given numbers from `from` on wait for items of these modules: they are settled when those enter.
    pub(crate) fn rows_wait(&mut self, table: &Table, from: usize) {
        (self.rows).extend(
            table
                .waiting_from(from)
                .map(|(n, waiting)| (waiting.item, n)),
        );
    }

    /// From now on what comes into the kernel beside this loader's loads is the module `k`'s (`None`: no module's of the graph), and the kernel
    /// gives it the number `number`.
    pub(crate) fn in_hand(&mut self, k: Option<usize>, number: u128) {
        self.in_hand = (k, number);
    }

    /// As [`Loader::in_hand`] was told last.
    pub(crate) fn has_in_hand(&self) -> (Option<usize>, u128) {
        self.in_hand
    }

    /// Brings `wanted` into the kernel with all that they need ([`Entered::walk_on`]), each admitted on trust, and settles the rows that
    /// waited for them. No group of the kernel's may be open that could be withdrawn: what has entered stays. `Err`: why something did not
    /// come, and of which module it is; what came stays, and the check is to be given up.
    pub(crate) fn enter(
        &mut self,
        globals: &mut Globals,
        table: &mut Table,
        wanted: impl IntoIterator<Item = (usize, u32)>,
        rows: Rows<'_>,
    ) -> Result<(), NotEntered> {
        let wanted = (wanted, &[][..], Vec::new());
        self.bring(globals, table, wanted, self.by_statement, rows)
    }

    /// [`Loader::enter`], with nothing by its statement, and every body comes that is withheld in the modules `of`.
    pub(crate) fn enter_whole(
        &mut self,
        globals: &mut Globals,
        table: &mut Table,
        of: impl Fn(usize) -> bool,
    ) -> Result<(), NotEntered> {
        let held = self.withheld.sorted().map(|(d, at)| (*d, *at));
        let bodies: Vec<DefId> = (held.filter(|(_, at)| of(at.0)).map(|(d, _)| d)).collect();
        let left = table.by_need().all_that_is_left(of);
        self.bring(globals, table, (left, &bodies, Vec::new()), false, None)?;
        self.give_unless_shared(globals, table)
    }

    /// The bodies come of `wanted`, as far as they are withheld, and of all that is sealed under what the seals of `unfolded` entail, with what they need.
    pub(crate) fn open_under(
        &mut self,
        globals: &mut Globals,
        table: &mut Table,
        (unfolded, wanted): (&[DefId], &[DefId]),
        rows: Rows<'_>,
    ) -> Result<(), NotEntered> {
        let symbols = entailed_by(globals, unfolded, table);
        self.open_under_symbols(globals, table, (symbols, wanted), rows)
    }

    /// [`Loader::open_under`], given [`entailed_by`].
    pub(crate) fn open_under_symbols(
        &mut self,
        globals: &mut Globals,
        table: &mut Table,
        ((all, assumed), wanted): ((Vec<DefId>, Marks), &[DefId]),
        mut rows: Rows<'_>,
    ) -> Result<(), NotEntered> {
        #[cfg(test)]
        if NO_BODY_COMES_AHEAD.get() {
            return Ok(());
        }
        self.none_to_be_had = false;
        if let Some(why) = &self.given_up {
            return Err(why.clone());
        }
        let mut bodies = wanted.to_vec();
        // (a body that comes can name more that is sealed under the same symbols)
        loop {
            for symbol in &all {
                let Some(sealed) = self.sealed_under.get_mut(symbol) else {
                    continue;
                };
                // (one whose body comes now, or has come, is not looked at again)
                sealed.retain(|d| {
                    let open = |(_, seal): &(_, Vec<_>)| seal.iter().all(|s| assumed.has(*s));
                    let holder = seal_of(globals, *d).filter(open).map(|(holder, _)| holder);
                    bodies.extend(holder);
                    holder.is_none_or(|it| table.by_need().left_out.contains(&it))
                });
            }
            if self.for_those_above {
                let opens = |(of, seal): &(_, Vec<_>)| {
                    (seal.iter()).all(|it| assumed.has(*it) || of_two_libraries(globals, *of, *it))
                };
                for symbol in Vec::from_iter(self.sealed_under.sorted().map(|it| *it.0)) {
                    let sealed = self.sealed_under.get_mut(&symbol).expect("listed");
                    sealed.retain(|d| {
                        let holder = seal_of(globals, *d).filter(opens).map(|it| it.0);
                        let holder = holder.filter(|it| self.withheld.contains_key(it));
                        holder.map(|it| bodies.push(it)).is_none()
                    });
                }
            }
            self.none_to_be_had |= bodies.iter().any(|d| table.by_need().left_out.contains(d));
            bodies.retain(|d| self.withheld.contains_key(d));
            bodies.sort_unstable_by_key(|d| d.0);
            bodies.dedup();
            if bodies.is_empty() {
                return self.give_unless_shared(globals, table);
            }
            let rows = (rows.as_mut()).map(|(a, b, c)| (&mut **a, &mut **b, &mut **c));
            let wanted = ([], &bodies[..], Vec::new());
            self.bring(globals, table, wanted, self.by_statement, rows)?;
            bodies.clear();
        }
    }

    fn bring(
        &mut self,
        globals: &mut Globals,
        table: &mut Table,
        wanted: (impl IntoIterator<Item = (usize, u32)>, &[DefId], Vec<usize>),
        by_statement: bool,
        rows: Rows<'_>,
    ) -> Result<(), NotEntered> {
        let brought = self.bring_in(globals, table, wanted, by_statement, rows);
        self.ahead.iter().for_each(|it| it.forgets(true));
        brought
    }

    /// `to_open`: the length of the list of those still to be opened, these among them.
    fn wish(&self, modules: &[usize], to_open: usize) {
        // (one file is not worth a job)
        if let Some(ahead) = self.ahead.as_ref().filter(|_| to_open > 1) {
            let files = (modules.iter()).filter_map(|k| Some((*k, self.late.get(k)?.file())));
            ahead.wanted(files.collect(), false);
        }
    }

    fn bring_in(
        &mut self,
        globals: &mut Globals,
        table: &mut Table,
        (wanted, bodies, mut modules): (
            impl IntoIterator<Item = (usize, u32)>,
            &[DefId],
            Vec<usize>,
        ),
        by_statement: bool,
        rows: Rows<'_>,
    ) -> Result<(), NotEntered> {
        use crate::artifact::Refused;
        if let Some(why) = &self.given_up {
            return Err(why.clone());
        }
        #[cfg(test)]
        let mut rows = rows.filter(|_| !NOTHING_OPENS_LATE.get());
        #[cfg(not(test))]
        let mut rows = rows;
        let (back_to, after) = self.in_hand;
        let nodes_before = globals.terms().nodes_written();
        let lie_at: Vec<(usize, u32)> = bodies.iter().map(|d| self.withheld[d]).collect();
        let mut walk = Walk {
            todo: wanted.into_iter().collect(),
            bodies: lie_at.clone(),
            ..Walk::default()
        };
        walk.todo.retain(|it| !table.by_need().has_entered(*it));
        if walk.todo.is_empty() && bodies.is_empty() && modules.is_empty() {
            return Ok(());
        }
        let load = table.this_load();
        // (the modules that are opened on the way: their types are wanted too, and their rows come last)
        let mut opened = Vec::new();
        let mut parts: Map<usize, crate::carried::Tables> = Map::default();
        self.wish(&modules, modules.len());
        // (in the order in which they are fetched)
        let mut next = 0;
        loop {
            while let Some(&k) = modules.get(next) {
                next += 1;
                let Some((scope, ..)) = &mut rows else {
                    let why = "it was left unopened, and was needed in the middle of a declaration";
                    return Err((k, Refused::PartWay(why.into())));
                };
                if let Some(part) = self.late_parts.remove(&k) {
                    table.by_need_mut().opens(&part.name);
                    let file = (part.from.of(&part.name)).unwrap_or(Err(GONE.into()));
                    let as_stated = |file: crate::session::tree::Part| match &part.content {
                        Some(it) if *it != file.1.content => Err(ANOTHER.to_string()),
                        _ => Ok(file),
                    };
                    let nothing = |why| (k, Refused::NothingAdmitted(why));
                    let file = file.and_then(as_stated).map_err(nothing)?;
                    let (opened, tables) = crate::carried::Opened::of(
                        ((&file.0).into(), &file.1),
                        file.1.interface_once(),
                    )
                    .map_err(nothing)?;
                    self.held += file.0.len();
                    let shelf = table.shelves((file, k), scope);
                    let listed = Listed::Part(Arc::clone(&shelf));
                    (table.by_need_mut()).open_with((k, self.places[&k]), &part.name, listed);
                    walk.todo.extend(match self.holds_all_it_can {
                        true => table.by_need().all_that_is_left(|j| j == k),
                        false => table.by_need().at_opening(k, false),
                    });
                    let named = tables.rows_named();
                    modules.extend(named.filter_map(|row| table.by_need().late_owner(row)));
                    let (it, repeats) = (part, Default::default());
                    let open = OpenPart {
                        it,
                        shelf,
                        opened,
                        repeats,
                    };
                    self.parts.insert(k, Box::new(open));
                    parts.insert(k, tables);
                    continue;
                }
                let Some(late) = self.late.remove(&k) else {
                    continue;
                };
                table.by_need_mut().opens(&late.name);
                let mut half = crate::artifact::open_late(k, late, globals, table, self)?;
                let (items, had) = (half.at_opening(table), modules.len());
                walk.todo.extend(items);
                modules.extend(half.late_modules_named(table, self));
                modules.extend(
                    half.denotes()
                        .filter_map(|of| table.by_need().late.get(of).copied()),
                );
                self.wish(&modules[had..], modules.len() - next);
                if opened.len() >= KEPT_PARSED {
                    half.put_aside();
                }
                opened.push(half);
            }
            let late = (table.by_need().walk_on(&mut walk, by_statement))
                .map_err(|(k, why)| (k, Refused::PartWay(why)))?;
            match late {
                Some(k) => {
                    modules.append(&mut walk.late);
                    modules.push(k);
                    self.wish(&modules[next..], modules.len() - next);
                }
                None => break,
            }
        }
        let (shares, needs) = walk.shares();
        let all: usize = shares.iter().map(|it| it.1.len()).sum();
        let helpers = HELPERS.min(self.below.helpers);
        let is_large = all >= A_LARGE_LOAD && helpers > 0;
        let _ahead = is_large.then(|| {
            let of_parts = shares
                .iter()
                .filter_map(|(k, items)| Some((&self.parts.get(k)?.shelf, items)));
            let some = |(shelf, items): (&Arc<Shelf>, &Vec<u32>)| {
                Vec::from_iter(items.chunks(64).map(|it| (Arc::clone(shelf), it.to_vec())))
            };
            RowsAhead::begin(helpers, of_parts.flat_map(some).collect())
        });
        // (what came, to be held when all is in; `None`: a file's item, stated in `self.stated`)
        let mut to_hold: Vec<(usize, ItemRef, Option<Option<crate::carried::Rests>>)> = Vec::new();
        // (and the rows that are to stand for it from then on)
        let (mut off_shelves, mut waiting) = (Vec::new(), Vec::new());
        // (of each cluster and each file's share: what hands have given the kernel, if they have)
        let mut taken = std::collections::VecDeque::new();
        if all >= FOR_HANDS && self.has_hands && globals.publishes_at_once() {
            let what = (&shares[..], &needs[..], by_statement);
            taken = self.by_hands(what, after, globals, table).into();
        }
        let entered = (|| {
            for (k, items) in shares {
                if let Some(part) = self.parts.get_mut(&k) {
                    table.items_are(Some(k));
                    let (shelf, numbers) = (&*part.shelf, (part.it.rank, after));
                    let file = ((&shelf.part.0).into(), &shelf.part.1);
                    let (opened, mut came) = (&mut part.opened, Vec::new());
                    let entering = || {
                        items.iter().try_for_each(|&c| {
                            let its = match taken.pop_front().and_then(|it| it.1) {
                                Some(Ok(it)) => opened.note(it, &file.1.module, globals, table)?,
                                Some(Err(unwinding)) => std::panic::resume_unwind(unwinding),
                                None => opened.items_enter((file, c), numbers, globals, table)?,
                            };
                            came.extend(its.iter().map(|it| it.0));
                            let its = its.into_iter().filter(|it| !it.2);
                            to_hold.extend(its.map(|(it, then, _)| (k, it, Some(then))));
                            Ok(())
                        })
                    };
                    std::panic::catch_unwind(std::panic::AssertUnwindSafe(entering))
                        .unwrap_or_else(|unwinding| {
                            part.it.loading.unwound(&*unwinding);
                            std::panic::resume_unwind(unwinding)
                        })
                        .map_err(|why| (k, why))?;
                    table.items_are(back_to);
                    table.by_need_mut().entered(k, &items, load);
                    off_shelves.extend(items.into_iter().map(|c| (k, c)));
                    for item in came {
                        self.brought += 1;
                        let ItemRef::Def(d) = item else { continue };
                        if globals.def(d).is_some_and(|d| d.body == DefBody::Withheld) {
                            table.by_need_mut().left_out.insert(d);
                        }
                        if let Some((holder, symbols)) = seal_of(globals, d)
                            && table.by_need().left_out.contains(&holder)
                        {
                            for symbol in symbols {
                                self.sealed_under.entry(symbol).or_default().push(d);
                            }
                        }
                    }
                    continue;
                }
                let file = self.files[k].as_mut().expect("opened with its directory");
                let taken = taken.pop_front().and_then(|it| it.1);
                table.items_are(Some(k));
                let (rows, brought) = (&mut self.rows, &mut self.brought);
                let (withheld, sealed_under) = (&mut self.withheld, &mut self.sealed_under);
                let stated = self.stated.get(&k);
                // (What unwinds out of it ends the run, as where a file is loaded whole: it is caught to say which file was being loaded, and handed on.)
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    #[cfg(test)]
                    if let Some(at) = PANICS_AT.get()
                        && (items.iter()).any(|item| table.by_need().name((k, *item)) == at)
                    {
                        panic!("a test's planted panic, as {at} is loaded");
                    }
                    let taken = taken.unwrap_or_else(|| {
                        let share = (k, items.clone());
                        let which = file.which(&table.by_need(), &share, by_statement);
                        Ok(file.the_kernel_takes((&which, after), None, globals))
                    });
                    let taken = taken.unwrap_or_else(|it| std::panic::resume_unwind(it));
                    let (came, refused) = taken.note(&file.name, globals, table);
                    if let Some(e) = refused {
                        return Err((k, crate::artifact::refused_for(e, true, Refused::PartWay)));
                    }
                    table.items_are(back_to);
                    *brought += items.len();
                    table.by_need_mut().entered(k, &items, load);
                    if stated.is_some() {
                        let came = came.iter().filter(|it| !it.2);
                        to_hold.extend(came.map(|it| (k, it.0, None)));
                    }
                    for item in items {
                        let Some(ItemRef::Def(d)) = file.body.came(item as usize) else {
                            waiting.extend(rows.remove(&(k, item)).map(|n| (k, n, None)));
                            continue;
                        };
                        if globals.def(d).is_some_and(|d| d.body == DefBody::Withheld) {
                            withheld.insert(d, (k, item));
                        }
                        if let Some((holder, symbols)) = seal_of(globals, d)
                            && withheld.contains_key(&holder)
                        {
                            for symbol in symbols {
                                sealed_under.entry(symbol).or_default().push(d);
                            }
                        }
                        waiting.extend(rows.remove(&(k, item)).map(|n| (k, n, Some(d))));
                    }
                    Ok(())
                }))
                .unwrap_or_else(|unwinding| {
                    self.unwound(k, &*unwinding);
                    std::panic::resume_unwind(unwinding)
                })?;
            }
            Ok(())
        })();
        // (after a refusal: the kernel holds them, so they are listed)
        for (k, it) in taken {
            table.items_are(Some(k));
            let it = it.and_then(Result::ok);
            _ = it.map(|it| it.note(self.name_of(k), globals, table));
        }
        let held = is_large.then(|| {
            let in_a_file =
                |k, it| self.stated[&k].rests_of(crate::artifact::item_name(globals, it));
            let stated = |&(k, it, then): &(usize, ItemRef, Option<_>)| {
                (it, then.unwrap_or_else(|| in_a_file(k, it)))
            };
            let these = Vec::from_iter(to_hold.iter().map(stated));
            crate::carried::hold_ahead(globals, table, &these, helpers)
        });
        let held = held.into_iter().flatten().chain(std::iter::repeat(false));
        for ((k, it, then), _) in to_hold.into_iter().zip(held).filter(|it| !it.1) {
            let holds = || match then {
                Some(then) => crate::carried::holds_as_carried(globals, table, it, then),
                None => self.stated[&k].holds(globals, table, std::iter::once(it)),
            };
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(holds))
                .unwrap_or_else(|unwinding| {
                    self.unwound(k, &*unwinding);
                    std::panic::resume_unwind(unwinding)
                })
                .map_err(|why| (k, Refused::PartWay(why)))?;
        }
        entered?;
        for (k, c) in off_shelves {
            (table.off_the_shelf(globals, (&self.parts[&k].shelf, c)))
                .map_err(|why| (k, Refused::PartWay(format!("interface: {why}"))))?;
        }
        for &(k, n, d) in &waiting {
            (table.settle(globals, n, d)).map_err(|why| (k, Refused::PartWay(why)))?;
        }
        for (k, n, _) in waiting.into_iter().filter(|it| it.2.is_none()) {
            (table.came_whole(globals, n)).map_err(|why| (k, Refused::PartWay(why)))?;
        }
        for (&d, at) in bodies.iter().zip(lie_at) {
            self.withheld.remove(&d);
            self.due.push((d, at));
        }
        self.nodes += globals.terms().nodes_written() - nodes_before;
        if let Some((scope, index, tables)) = rows {
            let halves = opened.into_iter().map(|half| (half.module(), Some(half)));
            let mut all: Vec<_> = halves
                .chain(parts.sorted().map(|(k, _)| (*k, None)))
                .collect();
            all.sort_by_key(|(k, _)| self.places[k]);
            let aside = |(k, half): &(usize, Option<crate::artifact::HalfOpened<'_>>)| {
                Some((*k, half.as_ref()?.line_put_aside()?))
            };
            let aside = Vec::from_iter(all.iter().filter_map(aside));
            let ahead = self.ahead.as_ref().filter(|_| !aside.is_empty());
            let parsed = ahead.map(|it| it.lines());
            _ = parsed.as_ref().map(|it| it.wanted(aside, false));
            for (k, half) in all {
                let exports = match half {
                    Some(mut half) => {
                        half.take_up(parsed.as_ref().and_then(|it| it.take(&k)?));
                        let table_of = |of: &str| {
                            let had = tables.views.held().outside.get(of).cloned().flatten();
                            let opened = || tables.tables.iter().find(|it| it.1.module == of);
                            had.or_else(|| Some(tables.seen_from_outside(&opened()?.1)))
                        };
                        (half.with_its_rows(globals, table, scope, index, &table_of, self)?).exports
                    }
                    None if self.parts[&k].it.rows_wait => {
                        self.without_rows = parts.remove(&k);
                        continue;
                    }
                    None => {
                        let of = (k, parts.remove(&k).expect("listed above"));
                        let to = (&mut *table, &mut *scope, &mut *index);
                        self.enter_the_rows_of(of, globals, to, &|_| None)?
                    }
                };
                tables.views.set_down(k, &exports);
                tables.tables.push((k, exports));
            }
        }
        Ok(())
    }

    fn name_of(&self, k: usize) -> &str {
        match self.parts.get(&k) {
            Some(part) => &part.it.name,
            None => &self.files[k].as_ref().expect("opened").name,
        }
    }

    /// Gives the kernel the clusters and the files' shares by several hands, each after what it needs, and holds what can be held. One that is refused
    /// or unwinds stops the hands, and the caller meets that in its turn. For each its module, and what came; empty if no hand is free or two may declare one name.
    #[allow(clippy::type_complexity)]
    fn by_hands(
        &mut self,
        (shares, needs, by_statement): (&[Share], &[Vec<(usize, u32)>], bool),
        after: u128,
        globals: &mut Globals,
        table: &Table,
    ) -> Vec<(usize, ByHand)> {
        use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
        use std::sync::atomic::{AtomicUsize, Ordering::AcqRel};
        let Some(ahead) = self.ahead.clone() else {
            return Vec::new();
        };
        // (their stacks stand beside those of the check's threads)
        let threads = self.below.helpers;
        let room = antt_text::Pool::new(threads + HANDS).helpers();
        let hands = ahead.room_for(threads.min(room.saturating_sub(threads)));
        if hands == 0 || self.may_share_a_name(shares, &table.by_need()) {
            return Vec::new();
        }
        #[cfg(test)]
        BY_HANDS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let mut files: Map<_, _> = (self.files.iter_mut().enumerate())
            .filter_map(|(k, it)| Some((k, &mut **it.as_mut()?)))
            .collect();
        // (each with its module, how many items it has, and the type before it in its part: their constructors may share names)
        let (mut tasks, mut places): (_, Map<_, _>) = (Vec::new(), Map::default());
        for share @ (k, items) in shares {
            let Some(part) = self.parts.get(k) else {
                let file = files.remove(k).expect("opened with its directory");
                let which = file.which(&table.by_need(), share, by_statement);
                places.extend(items.iter().map(|it| ((*k, *it), tasks.len())));
                let task = Task::File(file.into(), which, self.stated.get(k).map(|it| &**it));
                tasks.push((task, *k, items.len(), None));
                continue;
            };
            let mut last = None;
            for &c in items {
                let is_a_type = part.shelf.index().holds(c as usize) == Holds::Types;
                let before = is_a_type.then(|| last.replace(tasks.len())).flatten();
                places.insert((*k, c), tasks.len());
                let task = Task::Cluster(&part.opened, &part.shelf.part, part.it.rank, c);
                tasks.push((task, *k, 1, before));
            }
        }
        // (of each: those that need it, how many it needs, and the most items on a way up from it)
        let mut above = vec![(Vec::new(), 0); tasks.len()];
        let mut waits = Vec::from_iter(tasks.iter().map(|_| AtomicUsize::new(0)));
        let mut upto = needs.len();
        for (at, (_, _, items, before)) in tasks.iter().enumerate().rev() {
            upto -= items;
            above[at].1 += *items as u32;
            let needs = needs[upto..][..*items].iter().flatten();
            for &below in needs.filter_map(|it| places.get(it)).chain(before) {
                if below < at && above[below].0.last() != Some(&at) {
                    *waits[at].get_mut() += 1;
                    above[below].1 = above[below].1.max(above[at].1);
                    above[below].0.push(at);
                }
            }
        }
        let first = (0..tasks.len()).filter(|at| *waits[*at].get_mut() == 0);
        let to_take = ToTake::new(first.map(|at| (above[at].1, at)).collect(), tasks.len());
        let (digests, known) = (table.digests(), table.rests());
        let (hashes, spared) = (self.hashes, &self.under_no_hash);
        let is_hashed = |at: usize| match tasks[at] {
            (Task::File(.., None), k, ..) => hashes && spared.get(k) != Some(&true),
            _ => true,
        };
        let work = |hand: &mut Globals| {
            let _stops = Stops(&to_take);
            let (mut came, mut held, mut ready) = (Vec::new(), 0, Vec::new());
            let hold = |hand: &Globals, these: &mut [(usize, Taken)]| {
                let ahead = digests.ahead(hand);
                let terms = ahead.terms();
                let these = these.iter_mut().filter(|it| is_hashed(it.0));
                these.for_each(|it| it.1.hold((&ahead, &terms, known)));
            };
            let mut last = None;
            while let Some(next) = to_take.next(&mut ready, held == came.len()) {
                let Some(at) = next else {
                    let upto = came.len().min(held + 8);
                    hold(hand, &mut came[held..upto]);
                    held = upto;
                    continue;
                };
                hand.discard_open_terms();
                let take = || match &tasks[at].0 {
                    Task::Cluster(opened, part, rank, c) => {
                        let of = (((&part.0).into(), &part.1), *c);
                        opened.the_kernel_takes(of, (*rank, after), hand)
                    }
                    Task::File(file, which, stated) => {
                        #[cfg(test)]
                        FILES_BY_HANDS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let mut file = file.lock().expect("it is taken once");
                        Ok(file.the_kernel_takes((which, after), *stated, hand))
                    }
                };
                match catch_unwind(AssertUnwindSafe(take)) {
                    Ok(Ok(it)) if it.is_whole() => {
                        it.keep(known);
                        came.push((at, it));
                        let now = above[at].0.iter();
                        let now = now.filter(|it| waits[**it].fetch_sub(1, AcqRel) == 1);
                        ready.extend(now.map(|it| (above[*it].1, *it)));
                    }
                    refused => {
                        // (one that left nothing is taken again in its turn)
                        let left = refused.map(|it| it.ok().filter(Taken::has_items));
                        last = left.transpose().map(|it| (at, it));
                        to_take.stop();
                    }
                }
            }
            if !matches!(last, Some((_, Err(_)))) {
                hold(hand, &mut came[held..]);
            }
            Vec::from_iter(came.into_iter().map(|(at, it)| (at, Ok(it))).chain(last))
        };
        // (This thread takes another hand too: after a panic on that one, the caller's goes on in order.)
        let (like, mut own) = (globals.limits().stack, globals.hand());
        let bytes = like.is_limited().then(|| like.bytes());
        let others = Vec::from_iter((0..hands).map(|_| globals.hand()));
        let all = std::thread::scope(|threads| {
            let begin = |mut hand: Globals| {
                let help = move || {
                    let stack = bytes.map_or(like, antt_terms::StackBudget::at_thread_entry);
                    hand.set_limits(hand.limits().with_stack(stack));
                    (work(&mut hand), hand.terms().nodes_written())
                };
                let bytes = bytes.unwrap_or(antt_terms::STACK_BYTES);
                let thread = std::thread::Builder::new().stack_size(bytes);
                thread.spawn_scoped(threads, help).ok()
            };
            let begun = Vec::from_iter(others.into_iter().filter_map(begin));
            let own = (work(&mut own), own.terms().nodes_written());
            let ended = begun.into_iter().map(|it| it.join());
            let ended = ended.map(|it| it.unwrap_or_else(|it| resume_unwind(it)));
            Vec::from_iter(ended.chain([own]))
        });
        globals.set_unfold_rank(after);
        let mut taken = Vec::from_iter(tasks.into_iter().map(|it| (it.1, None)));
        for (came, nodes) in all {
            came.into_iter().for_each(|(at, it)| taken[at].1 = Some(it));
            self.nodes += nodes;
        }
        taken
    }

    /// Whether two clusters or files may declare one name. No two modules have items of one name ([`crate::session::tree::Tree::has_no_place`]); the names of constructors and of further sorts are read.
    fn may_share_a_name(&self, shares: &[Share], by_need: &Entered) -> bool {
        let named: crate::hash::TextMap<_, _> =
            (shares.iter().map(|it| (self.name_of(it.0), it.0))).collect();
        let begin = |name: &'_ str| {
            let above = name.match_indices('.');
            Vec::from_iter(above.filter_map(|(at, _)| named.get(&name[..at]).copied()))
        };
        let has = |k, name: &str| by_need.listed(k).number(name);
        // (The types of one module enter in their order.)
        let mut declared = crate::hash::TextMap::default();
        shares.iter().any(|&(k, ref items)| {
            let mut is_taken = |name| {
                let those = begin(name);
                those.contains(&k)
                    && (those.iter().any(|j| has(*j, name).is_some())
                        || *declared.entry(name).or_insert(k) != k)
            };
            let Some(part) = self.parts.get(&k) else {
                let entry = |it: &u32| by_need.listed(k).entry(*it);
                let is_data = |it| entry(it).is_ok_and(|it| it.kind == Kind::Data);
                let names = self.files[k].iter().filter(|_| items.iter().any(is_data));
                let names = names.flat_map(|it| it.body.own_names());
                return names.filter(|it| has(k, it).is_none()).any(is_taken);
            };
            let index = part.shelf.index();
            let mut types = (items.iter()).filter(|c| index.holds(**c as usize) == Holds::Types);
            *part.repeats.get_or_init(|| index.repeats_a_name())
                || types.any(|&c| {
                    let items = index.cluster(c as usize).map(|it| it.items);
                    let Ok(Ok((names, _))) = items.map(antt_text::binary::names_in) else {
                        return true;
                    };
                    let others = names.into_iter();
                    (others.filter(|it| has(k, it) != Some(c))).any(&mut is_taken)
                })
        })
    }

    pub(crate) fn give_what_is_due(
        &mut self,
        globals: &mut Globals,
        table: &mut Table,
    ) -> Result<(), NotEntered> {
        use crate::artifact::Refused;
        let nodes_before = globals.terms().nodes_written();
        for (d, (k, item)) in std::mem::take(&mut self.due) {
            let file = self.files[k].as_mut().expect("opened with its directory");
            let body = (&mut file.body, item as usize);
            crate::artifact::give_on_trust(globals, d, body, &file.name)
                .map_err(|why| (k, Refused::PartWay(why)))?;
            self.given += 1;
            let holds = |name: &str| globals.lookup(Made::Unfolding.above(name)?);
            let sealed = globals.def(d).and_then(|def| holds(&def.name));
            table.body_came(d, sealed.expect("it enters with its holder"));
            if let Some(stated) = self.stated.get(&k) {
                (stated.holds(globals, table, std::iter::once(ItemRef::Def(d))))
                    .map_err(|why| (k, Refused::PartWay(why)))?;
            }
        }
        self.nodes += globals.terms().nodes_written() - nodes_before;
        Ok(())
    }

    fn give_unless_shared(
        &mut self,
        globals: &mut Globals,
        table: &mut Table,
    ) -> Result<(), NotEntered> {
        match self.is_shared {
            true => Ok(()),
            false => self.give_what_is_due(globals, table),
        }
    }

    /// How many modules are loaded by need.
    pub(crate) fn opened(&self) -> usize {
        self.files.iter().flatten().count() + self.parts.len()
    }

    /// The module whose turn it is.
    pub(crate) fn at_turn(&self) -> usize {
        self.in_hand.0.expect("a module's turn")
    }

    /// How many definitions are in by their statements.
    pub(crate) fn bodies_withheld(&self) -> usize {
        self.withheld.len()
    }

    /// `unwinding` has come out of the opening of the module `k`'s file, or of a load from it (`crate::session::Loading::unwound`). The caller hands it on.
    pub(crate) fn unwound(&self, k: usize, unwinding: &(dyn std::any::Any + Send)) {
        match self.parts.get(&k) {
            Some(part) => part.it.loading.unwound(unwinding),
            None => (self.files[k].as_ref().expect("opened").loading).unwound(unwinding),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn needs(session: &Entered, todo: Vec<(usize, u32)>) -> Result<Vec<Share>, (usize, String)> {
        let mut walk = Walk {
            todo,
            ..Walk::default()
        };
        session.walk_on(&mut walk, true).map(|_| walk.shares().0)
    }

    /// What enters with an item is what it needs, through other modules too, less what is in already; each module's share stands in the order
    /// of its file, the lower module first. Needs may run in a circle. A need that its owner's file lacks is an error.
    #[test]
    fn an_item_enters_with_what_it_needs() {
        let entry = |name: &str, kind, here: &[u32], outside: &[u32]| Entry {
            statement: None,
            begins: 0,
            name: name.into(),
            kind,
            here: here.to_vec(),
            outside: outside.to_vec(),
        };
        let a = Directory {
            items: vec![
                entry("A.D", Kind::Data, &[1], &[]),
                entry("A.D.rec", Kind::Definition(0), &[0], &[]),
                entry("A.x.@abbrev", Kind::Definition(1), &[3], &[]),
                entry("A.x", Kind::Definition(2), &[2], &[]),
                entry("A.lone", Kind::Definition(3), &[], &[]),
            ],
            ..Directory::default()
        };
        let b = Directory {
            items: vec![
                entry("B.f", Kind::Definition(0), &[], &[1]),
                entry("B.g", Kind::Definition(1), &[0], &[0]),
            ],
            modules: vec!["A".into()],
            outside: vec![(0, "A.D.rec".into()), (0, "A.x.@abbrev".into())],
        };
        // (the lower module has the higher number, and is opened second: the shares go by the places)
        let mut session = Entered::default();
        session.late.insert("A".into(), 5);
        session.open((2, 1), "B", b.clone());
        let mut walk = Walk {
            todo: vec![(2, 0)],
            ..Walk::default()
        };
        assert_eq!(session.walk_on(&mut walk, true), Ok(Some(5)));
        assert_eq!(session.late_owner("A.x.y"), Some(5));
        session.is_at_hand("A.x");
        assert_eq!(session.late_owner("A.x.y"), None);
        session.late.remove("A");
        session.open((5, 0), "A", a);
        assert_eq!(session.walk_on(&mut walk, true), Ok(None));
        assert_eq!(walk.shares().0, [(5, vec![2, 3]), (2, vec![0])]);
        assert_eq!(session.at_opening(5, false), [(5, 0)]);
        assert_eq!(
            needs(&session, session.at_opening(5, false)),
            Ok(vec![(5, vec![0, 1])])
        );
        session.entered(5, &[0, 1], 0);
        assert!(session.has_entered((5, 1)) && !session.has_entered((5, 2)));
        let f = session.definition("B", "B.f").expect("listed");
        assert_eq!(session.named("B.f"), Some(f));
        assert_eq!(
            needs(&session, [f].to_vec()),
            Ok(vec![(5, vec![2, 3]), (2, vec![0])])
        );
        let g = session.definition("B", "B.g").expect("listed");
        assert_eq!(
            needs(&session, [g].to_vec()),
            Ok(vec![(5, vec![2, 3]), (2, vec![0, 1])])
        );
        session.entered(5, &[2, 3], 0);
        session.entered(2, &[0], 0);
        assert_eq!(needs(&session, [g, f].to_vec()), Ok(vec![(2, vec![1])]));
        assert_eq!(session.all_that_is_left(|_| true), [(2, 1), (5, 4)]);
        assert_eq!(session.named("A.x.@abbrev"), Some((5, 2)));
        assert_eq!(session.named("A.D"), None);
        assert_eq!(session.definition("A", "A.D"), None);
        assert_eq!(session.definition("C", "C.x"), None);
        let mut stale = b;
        stale.outside[1].1 = "A.gone".into();
        session.open((3, 2), "B2", stale);
        assert!(needs(&session, [(3, 0)].to_vec()).is_err());
    }

    /// What may rest on a marked definition of another module: whoever needs it, and whoever needs one of those, round a circle of needs too; and nobody else.
    #[test]
    fn what_may_rest_on_a_marked_definition_is_what_needs_it_at_any_remove() {
        let entry = |name: &str, kind, here: &[u32], outside: &[u32]| Entry {
            statement: None,
            begins: 0,
            name: name.into(),
            kind,
            here: here.to_vec(),
            outside: outside.to_vec(),
        };
        let directory = Directory {
            items: vec![
                entry("B.lone", Kind::Definition(0), &[], &[1]),
                entry("B.f", Kind::Definition(1), &[], &[0]),
                // (a circle: a data declaration and what is derived from it)
                entry("B.D", Kind::Data, &[1, 3], &[]),
                entry("B.D.rec", Kind::Definition(2), &[2], &[]),
                entry("B.g", Kind::Definition(3), &[3], &[1]),
                entry("B.h", Kind::Definition(4), &[0], &[]),
            ],
            modules: vec!["A".into(), "C".into()],
            outside: vec![(0, "A.hole".into()), (1, "C.whole".into())],
        };
        let marked = |module: &str, name: &str| (module, name) == ("A", "A.hole");
        assert_eq!(
            directory.may_rest(&marked),
            [false, true, true, true, true, false]
        );
        assert_eq!(directory.may_rest(&|_, _| false), [false; 6]);
        // (the name alone does not mark it: it is asked of its owner)
        assert_eq!(
            directory.may_rest(&|module, name| (module, name) == ("C", "A.hole")),
            [false; 6]
        );
    }

    /// A directory reads back as it was written; and each byte taken off its end, and each number that points past its list, is refused.
    #[test]
    fn a_directory_reads_back_and_a_damaged_one_is_refused() {
        let entry = |begins, name: &str, kind, here: &[u32], outside: &[u32]| Entry {
            statement: None,
            begins,
            name: name.into(),
            kind,
            here: here.to_vec(),
            outside: outside.to_vec(),
        };
        let directory = Directory {
            items: vec![
                entry(9, "M.D", Kind::Data, &[1], &[]),
                entry(40, "M.D.rec", Kind::Definition(0), &[0], &[0, 1]),
                entry(300, "M.R", Kind::Record, &[], &[]),
                entry(301, "M.f", Kind::Definition(1), &[0, 1, 2], &[1]),
            ],
            modules: vec!["A".into(), "A.B".into()],
            outside: vec![(0, "A.x".into()), (1, "A.B.y".into())],
        };
        let bytes = directory.encode();
        assert_eq!(Directory::decode(&bytes), Ok(directory.clone()));
        assert_eq!(
            Directory::decode(&Directory::default().encode()),
            Ok(Directory::default())
        );
        for cut in 0..bytes.len() {
            assert!(Directory::decode(&bytes[..cut]).is_err(), "cut at {cut}");
        }
        let mut longer = bytes.clone();
        longer.push(0);
        assert!(Directory::decode(&longer).is_err());
        for (what, spoil) in [
            (
                "an item",
                (|d| d.items[3].here[2] = 4) as fn(&mut Directory),
            ),
            ("a definition outside", |d| d.items[1].outside[1] = 2),
            ("a module", |d| d.outside[1].0 = 2),
        ] {
            let mut spoiled = directory.clone();
            spoil(&mut spoiled);
            assert!(Directory::decode(&spoiled.encode()).is_err(), "{what}");
        }
    }
}
