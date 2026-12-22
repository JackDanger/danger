// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every item of a kernel session, in terms that antt-elab owns: what a front end reads to work out
//! for itself what rests on what, without naming a field of the kernel's own structs.

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "it answers a front end's questions about the kernel's items, between groups or after the end, never inside a group's elaboration"
)]

use std::sync::Arc;

use antt_terms::globals::{DefBody, ItemRef};
use antt_terms::syntax::{ConRef, Lit, Tm, TmId};
use antt_terms::{ErrorKind, Globals};
use antt_text::hash::Digest;
use antt_text::refusal::Refusal;

use crate::elab::Table;

/// Which kind of item ([`ItemView::kind`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ItemKind {
    /// `has_body` is false for a definition admitted by its type alone. antt makes one only under
    /// `--allow-holes`: of a declaration whose body has a hole, and of every member of its `mutual` block.
    /// (It is true for a sealed constant, spec §4.14: its body is the definition that it mentions.)
    Definition {
        has_body: bool,
    },
    /// a data declaration: all the sorts of a `mutual` block are ONE item
    Data,
    Record,
}

/// What the kernel holds of one item, in terms that antt-elab owns: a front end that reads this
/// names no field of the kernel's own structs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ItemView {
    /// THE ITEM'S IDENTITY: the kernel's name for it, which no other item of the session has. For an
    /// item of a named module it begins with the module's name and a dot: `M.good`. A data
    /// declaration's is its first sort's.
    pub name: Arc<str>,
    pub kind: ItemKind,
    /// the names of every OTHER item that its admitted type and body, or its signature, mention
    /// DIRECTLY, before any closure: the kernel's own list, fixed when the item was prepared
    pub mentions: Vec<Arc<str>>,
}

/// One node of a value ([`KernelItems::value`]). Its parts follow it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Datum {
    /// a constructor, by the kernel's name for it, with so many fields
    Constructor { name: Arc<str>, fields: u32 },
    /// a record or a tuple, with a part for each label
    Record { labels: Vec<Arc<str>> },
    /// A literal of a native extension, in the extension's own form: of `nat`, the number's bytes, the least first, with no zero at the end.
    Literal {
        extension: &'static str,
        bytes: Arc<[u8]>,
    },
}

/// The term that `data` spells, each part written once. `cons`: its constructors, in their order.
fn term_of(g: &Globals, data: &[Datum], mut cons: Vec<ConRef>) -> TmId {
    // (from the end, so that a node finds its parts made, the first one last)
    let (ts, mut made, mut once) = (g.terms(), Vec::new(), crate::hash::Map::new());
    for it in data.iter().rev() {
        let (mut con, mut labels, mut lit, mut many) = (None, Vec::new(), None, 0);
        match it {
            Datum::Constructor { fields, .. } => (con, many) = (cons.pop(), *fields as usize),
            Datum::Record { labels: all } => {
                (labels, many) = (Vec::from_iter(all.iter().map(|it| ts.name(it))), all.len())
            }
            Datum::Literal { extension, bytes } => {
                let (ext, bytes) = (g.natives().registry().get(extension), bytes.clone());
                let ext = ext.expect("enabled").0;
                lit = Some(ts.lit(Lit { ext, bytes }).0);
            }
        }
        let parts = Vec::from_iter((0..many).map(|_| made.pop().expect("its parts follow it")));
        let term = once.entry((con, lit, labels, parts));
        made.push(*term.or_insert_with_key(|(con, lit, labels, parts)| {
            ts.add(match (con, lit) {
                (Some(con), _) => Tm::Con(*con, ts.args(parts)),
                (_, Some(lit)) => Tm::Lit(*lit),
                _ => {
                    let fields = labels.iter().copied().zip(parts.iter().copied());
                    Tm::Rec(ts.fields(&Vec::from_iter(fields)))
                }
            })
        }));
    }
    assert!(made.len() == 1 && cons.is_empty(), "the data of one value");
    made[0]
}

/// EVERY item of a kernel session, whether or not a report declares it: the prelude's, an imported
/// module's, a declaration's auxiliaries, and the definitions generated under a data type's or a
/// record's name. [`crate::session::entry::Entry::kernel`] gives it at any time and
/// [`crate::session::entry::Finished::kernel`] after the module's end; [`KernelItems::of`] makes it of
/// any session's `Globals`.
#[derive(Clone, Copy)]
pub struct KernelItems<'a>(&'a Globals);

impl<'a> KernelItems<'a> {
    pub fn of(globals: &'a Globals) -> Self {
        KernelItems(globals)
    }

    /// The kernel's name for `item`: `None` if the session has no such item.
    pub(crate) fn name_of(self, item: ItemRef) -> Option<&'a Arc<str>> {
        self.0.items().name_of(item)
    }

    /// (No mention is dropped for want of a name: the kernel refuses a term that names an item which it
    /// does not hold, and a data declaration with no sort.)
    fn view(self, item: ItemRef) -> Option<ItemView> {
        let (kind, mentions) = match item {
            ItemRef::Def(id) => {
                let d = self.0.def(id)?;
                let has_body = !d.body.is_assumed();
                (ItemKind::Definition { has_body }, &d.mentions)
            }
            ItemRef::Data(id) => (ItemKind::Data, &self.0.data(id)?.mentions),
            ItemRef::Record(id) => (ItemKind::Record, &self.0.record(id)?.mentions),
        };
        Some(ItemView {
            name: self.name_of(item)?.clone(),
            kind,
            mentions: mentions
                .iter()
                .filter_map(|r| self.name_of(*r).cloned())
                .collect(),
        })
    }

    /// Every item: the definitions in the order in which the kernel took them, then the data
    /// declarations, then the records.
    pub fn all(self) -> impl Iterator<Item = ItemView> + 'a {
        self.0.item_refs().filter_map(move |r| self.view(r))
    }

    /// The item with this kernel name: a definition, a record, or the data declaration that has a
    /// sort of the name (its view's `name` is then the FIRST sort's). A constructor's name finds
    /// nothing: a constructor counts as its data declaration.
    ///
    /// It leans on the kernel's giving no name twice: a definition, a sort or a record may not take a
    /// name that any of those, or a constructor, has (`Globals::name_taken`). The name is asked of
    /// THIS session: another answers for its own item of the name.
    pub fn named(self, name: &str) -> Option<ItemView> {
        self.view(self.item(name)?)
    }

    fn item(self, name: &str) -> Option<ItemRef> {
        use antt_terms::globals::DataName;
        Some(match self.0.lookup(name) {
            Some(d) => ItemRef::Def(d),
            None => match self.0.lookup_data(name)? {
                DataName::Sort(s) => ItemRef::Data(s.data),
                DataName::Record(r) => ItemRef::Record(r),
            },
        })
    }

    /// What the definition `name` computes to, as data: each node before its parts, which stand in their order. Every definition unfolds, as for `antt nf`, whoever may unfold it in a proof.
    /// The elaborator computes it, under the session's limits, and the kernel confirms that the definition equals it; nothing is admitted by that. A native number, character or text is a literal,
    /// however it was made. Call it on the kernel's large stack.
    ///
    /// # Errors
    /// `UnknownDefinition`: there is no such definition, or it has no body. `ResourceLimit`: a limit was met, or a body that it needs was not loaded. `NotYetSupported`: a part is no data, such as a
    /// function, a type, a path, or a term that is stuck on an axiom. So a field that holds such a proof refuses the whole value. Or the session has no kernel.
    /// `Internal`: the kernel finds another value; the kind of its refusal, if it cannot type this one.
    pub fn value(self, name: &str) -> Result<Vec<Datum>, Refusal> {
        use antt_values::{Machine, Val, View};
        crate::values::has_a_kernel(self.0)?;
        let (g, stack) = (self.0, self.0.limits().stack);
        let _region = g.terms().scratch_unless_open();
        let looked_at =
            || (g.lookup(name)).and_then(|d| Some((d, crate::session::looked_at(g, d)?)));
        let not_loaded = |_| {
            let why = format!("the value of `{name}` needs a body that was not loaded");
            Refusal::new(ErrorKind::ResourceLimit, why)
        };
        let found = antt_terms::store::catch_resource_limit(looked_at).map_err(not_loaded)?;
        let Some((d, (body, _, symbols))) = found else {
            let why = format!("no admitted definition named `{name}` has a body");
            return Err(Refusal::new(ErrorKind::UnknownDefinition, why));
        };
        let walked = crate::values::over_the_items(g, g.limits(), |r| {
            let at = r.holding(&symbols);
            r.m.computes_at_length = true;
            let (mut all, mut cons) = (Vec::new(), Vec::new());
            let mut todo = vec![r.eval(at, body)];
            while let Some(v) = todo.pop() {
                r.m.meter.tick_steps(1);
                // (its entry, its place on the work list and its label: what is shared is listed at each use)
                (r.m).holds_beside(size_of::<Datum>() + size_of::<Val>() + 16);
                let v = r.datum(v)?;
                all.push(match r.m.view(v) {
                    View::Con(con, parts) => {
                        todo.extend(parts.iter().rev());
                        let (con, fields) = (r.con(con), parts.len() as u32);
                        cons.push(con);
                        let name = g.data(con.data)?.cons[con.con as usize].name.clone();
                        Datum::Constructor { name, fields }
                    }
                    View::Rec(labels, parts) => {
                        todo.extend(parts.iter().rev());
                        let labels = r.m.terms.labels(labels).iter();
                        let labels = labels.map(|&it| r.m.text_of(it).into()).collect();
                        Datum::Record { labels }
                    }
                    _ if Machine::is_literal(v) => {
                        let (extension, bytes) = r.payload(v);
                        Datum::Literal { extension, bytes }
                    }
                    _ => return None,
                });
            }
            let term = term_of(g, &all, cons);
            Some((all, term))
        });
        let at_a_limit = |met| {
            let why = Refusal::of_words(antt_terms::globals::limit_error(met));
            antt_text::session::not_computed("its value", stack, why)
        };
        let (all, term) = walked.map_err(at_a_limit)?.ok_or_else(|| {
            let why = format!("the value of `{name}` has a part that is no data");
            Refusal::new(ErrorKind::NotYetSupported, why)
        })?;
        crate::session::confirmed(g, d, term, "its value")?;
        Ok(all)
    }

    /// One hash of the item `name` ([`Self::named`]) and of all that it mentions, directly or not, types and bodies. `table` is the same
    /// session's. Within one build of antt, equal hashes mean the same terms under the same names all the way down. It is no test of conversion:
    /// a renamed binder moves it. For a body that a lower step of a build withheld, that step's hash stands.
    /// `None`: there is no such item, or a body beneath it was not loaded and nothing stands for it, as in a session over an interface.
    pub fn hash_of_all_beneath(self, table: &Table, name: &str) -> Option<Digest> {
        let of = (self.item(name)).filter(|_| !table.rests().over_interfaces())?;
        let (mut todo, mut seen) = (vec![of], crate::hash::Set::new());
        while let Some(it) = todo.pop() {
            if table.rests().get(it).is_some() || !seen.insert(it) {
                continue;
            }
            if matches!(it, ItemRef::Def(d) if self.0.def(d)?.body == DefBody::Withheld) {
                return None;
            }
            todo.extend(self.0.mentions_of(it));
        }
        Some(crate::carried::whole(self.0, table, of))
    }
}
