// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is printed of the kernel's items, as core text.

use crate::direct::All;
use crate::{counted, is_under_prim};
use antt_terms::globals::{DataName, DefBody, ItemRef};
use antt_terms::native::ExtIx;
use antt_terms::prelude::BUILT_IN;
use antt_terms::syntax::{DefId, Tm, TmId};
use antt_terms::{Globals, StackBudget};
use antt_text::digest::{Hashed, hash_term};
use antt_text::names::{one_line, text_name};
use antt_text::session;
use std::collections::BTreeSet;

/// The names as core text writes them, or `none`.
pub fn listed<'a>(names: impl IntoIterator<Item = &'a str>) -> String {
    let names = Vec::from_iter(names.into_iter().map(text_name));
    match names.is_empty() {
        true => "none".into(),
        false => names.join(", "),
    }
}

pub fn name_of(g: &Globals, it: ItemRef) -> &str {
    session::item_name(g, it).expect("held")
}

/// Items with their names and what they mention: those of a session, or those that the kernel got.
pub trait Held {
    fn name(&self, it: ItemRef) -> &str;
    fn mentions(&self, it: ItemRef) -> Vec<ItemRef>;
}

impl Held for Globals {
    fn name(&self, it: ItemRef) -> &str {
        name_of(self, it)
    }

    fn mentions(&self, it: ItemRef) -> Vec<ItemRef> {
        self.mentions_of(it).to_vec()
    }
}

/// `roots` and all that they mention, directly or not, but for the kernel's own definitions. Each stands after what it mentions, and else by name.
pub fn with_all_below(g: &dyn Held, roots: &[ItemRef]) -> Vec<ItemRef> {
    let last_first = |all: &[ItemRef]| {
        let others = |it: &&ItemRef| !matches!(**it, ItemRef::Def(d) if d.0 < BUILT_IN);
        let mut all = Vec::from_iter(all.iter().filter(others).map(|it| (*it, false)));
        all.sort_by_key(|it| std::cmp::Reverse(g.name(it.0)));
        all
    };
    let (mut work, mut met, mut all) = (last_first(roots), BTreeSet::new(), Vec::new());
    while let Some((it, after_its_mentions)) = work.pop() {
        if after_its_mentions {
            all.push(it);
        } else if met.insert(it) {
            work.push((it, true));
            work.extend(last_first(&g.mentions(it)));
        }
    }
    all
}

/// Whether `d` with this body is too large to print.
fn is_large(g: &Globals, d: DefId, body: TmId) -> bool {
    let both = [g.def(d).expect("held").ty, body];
    session::nodes_as_a_tree(g.terms(), &both) > session::MOST_NODES_AS_A_TREE
}

/// How the items are shown.
pub struct How<'a> {
    /// by their content hashes alone
    pub hashes: bool,
    /// the definitions whose large bodies no other check used
    pub unused: &'a BTreeSet<ItemRef>,
    pub stack: StackBudget,
}

/// The text of an item if it is whole. Else what there is of it, and a line with the item's content hashes; then `cut` gets the item, unless hashes were asked for.
fn or_hashes(
    g: &Globals,
    (it, text): (ItemRef, Result<String, String>),
    how: &How,
    cut: &mut BTreeSet<ItemRef>,
) -> String {
    text.unwrap_or_else(|part| {
        cut.extend((!how.hashes).then_some(it));
        let all = match it {
            ItemRef::Def(d) => vec![g.iface_hash(d), g.body_hash(d)],
            ItemRef::Data(x) => vec![g.data_hash(x)],
            ItemRef::Record(r) => vec![g.record_hash(r)],
        };
        let all = Vec::from_iter(all.iter().flatten().map(|it| it.to_hex()));
        let name = text_name(name_of(g, it));
        format!("{part}-- content hash of {name}: {}\n", all.join(" "))
    })
}

fn comment(why: String) -> String {
    format!("-- {}\n", one_line(&why))
}

/// A line with the name of `d`, its levels and this type; or with why not.
fn statement(g: &Globals, d: DefId, ty: TmId, stack: StackBudget) -> Result<String, String> {
    let def = g.def(d).expect("held");
    let what = format!("the statement of {}", text_name(&def.name));
    if let Some(no) = session::too_long_as_a_tree(g.terms(), ty, &what) {
        return Err(comment(no.message));
    }
    let ty = session::print_def_term(g, d, ty, stack)
        .map_err(|limit| comment(session::not_printed(&what, limit).message))?;
    let levels = Vec::from_iter(def.level_names.iter().map(|it| text_name(it)));
    let levels = match levels.is_empty() {
        true => String::new(),
        false => format!(" {{{}}}", levels.join(" ")),
    };
    Ok(format!("{}{levels} : {ty}\n", text_name(&def.name)))
}

/// The text of [`with_all_below`], and a line that names the kernel's own definitions that it mentions, if any. `cut`: as for [`or_hashes`].
pub fn listing(g: &Globals, roots: &[ItemRef], how: &How, cut: &mut BTreeSet<ItemRef>) -> String {
    let most = session::MOST_NODES_AS_A_TREE;
    let large = |d| {
        let body = g.def(d).and_then(|it| it.body.held());
        body.is_some_and(|it| is_large(g, d, it))
    };
    let (mut text, mut mentioned) = (String::new(), roots.to_vec());
    for it in with_all_below(g, roots) {
        if is_under_prim(name_of(g, it)) {
            text += "-- built in\n";
        }
        let its = match it {
            _ if how.hashes => Err(String::new()),
            ItemRef::Def(d) if large(d) => {
                let why = format!(
                    "-- its body is not printed: with its type it has more than {most} nodes"
                );
                match statement(g, d, g.def(d).expect("held").ty, how.stack) {
                    Ok(stated) if how.unused.contains(&it) => {
                        Ok(format!("{stated}{why}, and no other check used it\n"))
                    }
                    Ok(stated) | Err(stated) => Err(format!("{stated}{why}\n")),
                }
            }
            _ => session::print_items(g, &[it], how.stack)
                .map(|it| it.trim_end_matches('\n').to_string() + "\n")
                .map_err(|e| comment(e.message)),
        };
        text += &or_hashes(g, (it, its), how, cut);
        text += if how.hashes { "" } else { "\n" };
        mentioned.extend(g.mentions_of(it));
    }
    mentioned.retain(|it| matches!(*it, ItemRef::Def(d) if g.is_prelude(d)));
    if !mentioned.is_empty() {
        let the_kernels = BTreeSet::from_iter(mentioned.into_iter().map(|it| name_of(g, it)));
        let names = listed(the_kernels);
        text += &format!("-- also mentioned, and defined by the kernel: {names}\n");
    }
    text
}

fn type_of_literals(g: &Globals, ext: ExtIx) -> Option<ItemRef> {
    let ext = g.natives().iter().find(|it| it.0 == ext)?.1;
    match g.lookup_data(ext.scalar()?.sort())? {
        DataName::Sort(sort) => Some(ItemRef::Data(sort.data)),
        _ => None,
    }
}

/// The statement of `shown`, all that it mentions, directly or not, and what `shown` with its body rests on.
/// `here`: its id in `g`. `there`: the ids of the definitions below it that have no body in the proved kernel's own tables. `cut`: as for [`or_hashes`].
pub fn show(
    (g, held): (&Globals, &All),
    [shown, here]: [ItemRef; 2],
    there: &[u32],
    how: &How,
    cut: &mut BTreeSet<ItemRef>,
) -> String {
    let ItemRef::Def(d) = here else {
        unreachable!("a definition")
    };
    let (def, ts) = (g.def(d).expect("looked up"), g.terms());
    // (of a sealed `A [ψ ↦ u]`: `A`, the type of a reference)
    let stated = match (def.body, ts.get(def.ty)) {
        (DefBody::Sealed, Tm::SubTy(a, _, _)) => a,
        _ => def.ty,
    };
    let (mut todo, mut met, mut named) = (vec![stated], BTreeSet::new(), Vec::new());
    while let Some(t) = todo.pop() {
        if met.insert(t) {
            ts.each_child(t, &mut |child| todo.push(child));
            // (as `mentions_in` in the kernel's globals.rs)
            named.extend(match ts.get(t) {
                Tm::Def(d, _) | Tm::CofSym(d) => Some(ItemRef::Def(d)),
                Tm::DataTy(s, _) | Tm::Elim(s, _) => Some(ItemRef::Data(s.data)),
                Tm::Con(c, _) | Tm::PathCon(c, _) => Some(ItemRef::Data(c.data)),
                Tm::RecordTy(r, _) => Some(ItemRef::Record(r)),
                Tm::Lit(l) => type_of_literals(g, ts.get_lit(l).ext),
                _ => None,
            });
        }
    }
    let printed = match how.hashes {
        true => Err(String::new()),
        false => statement(g, d, stated, how.stack),
    };
    let stated = printed.unwrap_or_else(|why| {
        cut.extend((!how.hashes).then_some(ItemRef::Def(d)));
        let (name, hash) = (text_name(&def.name), hash_term(ts, g, stated).to_hex());
        let levels = counted(def.level_names.len(), "level parameter");
        format!("{why}-- content hash of the statement of {name}: {hash}; {levels}\n")
    });
    let text = listing(g, &named, how, cut);
    let all = with_all_below(held, &[shown]);
    let axioms = all.iter().filter(|&&it| held.has_no_proof(it));
    let mut axioms = Vec::from_iter(axioms.map(|&it| held.name(it)));
    let there = there.iter().map(|&d| held.name(ItemRef::Def(DefId(d))));
    axioms.extend(Vec::from_iter(there.filter(|it| !axioms.contains(it))));
    let native = all.iter().filter(|&&it| held.took_a_native_answer(it));
    format!(
        "{text}{stated}-- it rests on {}; items that took an answer from native code: {}; axioms: {}",
        counted(all.len().saturating_sub(1), "other item"),
        native.count(),
        listed(axioms)
    )
}
