// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms compared: node by node, up to the names of binders, and by the order toward which `simp` permutes.
//! Proofs are written for what that order leaves, so it goes by sizes, places and texts alone: no address, hash or order of loading enters it.
//! Terms are graphs and may be deep, so nothing here is recursive.

use super::Written;
use crate::tc::Tc;
use antt_tree::ids;
use antt_tree::rows::Kernel;
use antt_values::term::Terms;
use antt_values::{ConId, DataId, Level, Node, Set, Tm, tag};
use std::cmp::Ordering;
use std::rc::Rc;

/// A result for `t`, worked out from the leaves up, once for each node: `note` is given a node with its children's results
/// and stores the node's own, where `known` has to find it.
pub(super) fn upward<S, T: Copy>(
    s: &mut S,
    (terms, t): (&Terms, Tm),
    known: impl Fn(&S, Tm) -> Option<T>,
    mut note: impl FnMut(&mut S, Tm, &[T]),
) -> T {
    let (mut todo, mut kids) = (vec![t], Vec::new());
    while let Some(&t) = todo.last() {
        let before = todo.len();
        if known(s, t).is_none() {
            kids.clear();
            for &kid in terms.children(t) {
                match known(s, kid) {
                    Some(it) => kids.push(it),
                    None => todo.push(kid),
                }
            }
            if todo.len() > before {
                continue;
            }
            note(s, t, &kids);
        }
        todo.pop();
    }
    known(s, t).expect("noted")
}

/// The children of `t`, each with the number of variables that `t` binds over it. An application is split at its last argument: `f a b` into `f a` and `b`.
pub fn parts(tc: &mut Tc, t: Tm) -> Vec<(Tm, u32)> {
    match tc.m.node(t) {
        Node::App(f, [before @ .., last]) => vec![(tc.app(f, before), 0), (*last, 0)],
        _ => tc.m.terms.kids(t).collect(),
    }
}

/// Whether `a` and `b` are the same but for their children and the names that they bind: one tag, as many children, and the same constructor,
/// labels, number of dimensions or operation. A blank, and a leaf that has none of these, has to be one node, but for equal literals.
pub fn same_node(tc: &Tc, a: Tm, b: Tm) -> bool {
    let terms = tc.m.terms;
    let ([x, y], kids) = ([a, b].map(|t| terms.node(t)), terms.children(a).len());
    a == b
        || same_literal(x, y)
        || terms.tag(a) == terms.tag(b)
            && kids == terms.children(b).len()
            && match (x, y) {
                (Node::Blank(_), _) => false,
                (Node::Con(c, _), Node::Con(d, _)) => c == d,
                (Node::Rec(l, _), Node::Rec(m, _)) | (Node::RecTy(l, _), Node::RecTy(m, _)) => {
                    l == m
                }
                (Node::Proj(_, l), Node::Proj(_, m)) => l == m,
                (Node::Ext(n, ..), Node::Ext(m, ..)) => n == m,
                (Node::Moved(..) | Node::Prim(..), _) => terms.alike_but_children(a, b),
                _ => kids > 0,
            }
}

/// Literals are compared by kind and value, since the store may hold one of them twice.
pub fn same_literal(a: Node, b: Node) -> bool {
    match (a, b) {
        (Node::Nat(m), Node::Nat(n)) => m == n,
        (Node::Big(m), Node::Big(n)) => m == n,
        (Node::Char(c), Node::Char(d)) => c == d,
        (Node::Str(s), Node::Str(t)) => s == t,
        _ => false,
    }
}

impl Tc<'_, '_> {
    /// `t` without the names of its binders. Terms that are alike so become one node, unless they hold two nodes of one literal.
    pub fn unnamed(&mut self, t: Tm) -> Tm {
        let root = (self.m.terms, t);
        upward(
            self,
            root,
            |tc, t| tc.normals.unnamed.get(&t).copied(),
            |tc, t, kids| {
                let mut new = t;
                // (a node without names is made anew too: one that was loaded is not found by its parts)
                if !kids.is_empty() {
                    tc.m.deeper();
                    new = tc.m.out().remake(t, kids);
                    match tc.m.node(new) {
                        Node::Blank(_) => {}
                        node => new = tc.mk(node),
                    }
                }
                tc.m.holds_beside(2 * size_of::<(Tm, Tm)>());
                tc.normals.unnamed.insert(t, new);
            },
        )
    }
}

/// The kind of a node, by its tag from 0 up. Kinds are ordered as these texts, not as the tags.
const KINDS: [&str; 50] = [
    "Var", "Def", "Let", "The", "Type", "Pi", "Lam", "App", "RecTy", "Rec", "Proj", "DataTy",
    "Con", "Elim", "PathCon", "RecordTy", "IType", "I0", "I1", "CofType", "CofEq", "CofAnd",
    "CofOr", "CofTop", "CofBot", "PrfType", "Prf", "Bind", "ILam", "CLam", "LamP", "Ext",
    "ExtBody", "ExtLam", "ExtApp", "SubTy", "InS", "OutS", "Sys", "Coe", "FCoe", "TCoe", "HCom",
    "V", "VIn", "VProj", "Box", "Cap", "Lit", "CofSym",
];

/// A blank and a definition of the declaration in hand are of the kind `Meta`. The tags past the table count as `Lit`.
fn kind(tc: &Tc, t: Tm) -> &'static str {
    match tc.m.node(t) {
        Node::Blank(_) => "Meta",
        Node::Def(d, _) if tc.locals.contains(&d) => "Meta",
        _ => {
            KINDS[usize::from(
                Some(tc.m.terms.tag(t))
                    .filter(|&it| it <= tag::COFSYM)
                    .unwrap_or(tag::LIT),
            )]
        }
    }
}

/// A whole name with its library last, so that the library decides only between namesakes.
fn turned(whole: &str) -> String {
    match whole.split_once('.') {
        Some((library, rest)) => format!("{rest} {library}"),
        None => whole.into(),
    }
}

/// The whole name of a sort. A later sort of a block has its own bare name in the first one's module, or without a row the first one's name and its number.
fn sort_name(tc: &Tc, d: DataId, sort: u32) -> String {
    let (first, data) = (tc.name_of(d.0), tc.m.outer_id(d.0).1);
    if sort == 0 {
        return first.into();
    }
    let Some(row) = tc.looks.row_of(Kernel::Sort(ids::Sort { data, sort })) else {
        return format!("{first} {sort}");
    };
    let bare = |it: &str| it.rsplit('.').next().unwrap_or(it).len();
    let own = &tc.looks.row(row).name;
    let (module, own) = (
        &first[..first.len() - bare(first)],
        &own[own.len() - bare(own)..],
    );
    format!("{module}{own}")
}

/// The name of the sort, a space and the constructor's (without a row, its number), turned as one text.
fn con_name(tc: &mut Tc, c: ConId) -> String {
    let (d, _, con, _) = tc.m.con_of(c);
    let sort = sort_name(tc, d, con.sort);
    match tc.item_of(c) {
        Some(row) => turned(&format!("{sort} {}", tc.looks.row(row).name)),
        None => turned(&format!("{sort} {}", tc.m.con_ref(c).at)),
    }
}

/// The parts joined by ` ⊔ `: the constant if it exceeds the offset of every parameter, then each parameter with its offset.
fn level_text(tc: &Tc, l: Level) -> String {
    let (n, pairs) = (
        tc.m.terms.level_constant(l),
        Vec::from_iter(tc.m.terms.level_pairs(l)),
    );
    let constant = pairs.iter().all(|it| n > it.1).then(|| n.to_string());
    let several = pairs.len() + usize::from(constant.is_some()) > 1;
    let pair = |&(p, k): &(u32, u64)| match (k, several) {
        (0, _) => format!("α{p}"),
        (_, false) => format!("α{p} + {k}"),
        (_, true) => format!("(α{p} + {k})"),
    };
    Vec::from_iter(constant.into_iter().chain(pairs.iter().map(pair))).join(" ⊔ ")
}

/// The text by which nodes of one size, kind and number of parts are ordered: the turned name of what is referred to, the labels, the bytes of a literal
/// (of a number the lowest first, with no zeros at the end), the level of a universe, or nothing. The node's levels follow in braces.
fn name(tc: &mut Tc, t: Tm) -> String {
    let number = |mut bytes: Vec<u8>| {
        bytes.truncate(bytes.iter().rposition(|&it| it != 0).map_or(0, |k| k + 1));
        format!("{bytes:?}")
    };
    let own = match tc.m.node(t) {
        Node::Def(d, _) => turned(tc.local_name(d).unwrap_or_else(|| tc.name_of(d.0))),
        Node::Record(r, _) => turned(tc.name_of(r.0)),
        Node::Data(d, sort, _) | Node::Elim(d, sort, ..) => turned(&sort_name(tc, d, sort)),
        Node::Con(c, _) | Node::PathCon(c, _) => con_name(tc, c),
        Node::Proj(_, label) => tc.m.text_of(label),
        Node::Rec(labels, _) | Node::RecTy(labels, _) => {
            let labels = tc.m.terms.labels(labels).iter();
            Vec::from_iter(labels.map(|&it| tc.m.text_of(it))).join(" ")
        }
        Node::Nat(n) => number(n.to_le_bytes().into()),
        Node::Big(digits) => number(digits.iter().flat_map(|it| it.to_le_bytes()).collect()),
        Node::Char(c) => format!("{:?}", c.to_string().as_bytes()),
        Node::Str(text) => format!("{:?}", tc.m.terms.bytes(text)),
        Node::Type(l) => level_text(tc, l),
        _ => String::new(),
    };
    let levels = (tc.m.terms.levels_at(t)).map_or(&[][..], |ls| tc.m.terms.levels(ls));
    if levels.is_empty() {
        return own;
    }
    let levels = Vec::from_iter(levels.iter().map(|&l| level_text(tc, l)));
    format!("{own} {{{}}}", levels.join(" "))
}

impl Written {
    /// Whether the terms differ in the names of binders at most: [`same_node`] holds all the way down.
    pub fn alike(&mut self, tc: &mut Tc, a: Tm, b: Tm) -> bool {
        // (the pairs that have been entered, each with the number of its next child)
        let (terms, mut way, mut next) = (tc.m.terms, Vec::new(), Some((a, b)));
        loop {
            if let Some(pair @ (a, b)) = next.filter(|it| it.0 != it.1) {
                let known = self.alike.get(&pair).copied();
                if !known.unwrap_or_else(|| same_node(tc, a, b)) {
                    tc.m.holds_beside(way.len() * 2 * size_of::<(Tm, Tm, bool)>());
                    way.iter()
                        .for_each(|it: &(_, usize)| _ = self.alike.insert(it.0, false));
                    return false;
                }
                if known.is_none() && !terms.children(a).is_empty() {
                    tc.m.deeper();
                    way.push((pair, 0));
                }
            }
            let Some(((a, b), k)) = way.last_mut() else {
                return true;
            };
            next = (terms.children(*a).get(*k).copied()).zip(terms.children(*b).get(*k).copied());
            *k += 1;
            if next.is_none() {
                tc.m.holds_beside(2 * size_of::<(Tm, Tm, bool)>());
                self.alike.insert((*a, *b), true);
                way.pop();
            }
        }
    }

    /// The size of `t` as a tree: the sizes of its children, and 1 for the node itself. In place of that 1 an application counts its arguments,
    /// and an extension type its dimensions and 2. Sums saturate.
    pub fn size(&mut self, tc: &mut Tc, t: Tm) -> u64 {
        let root = (tc.m.terms, t);
        upward(
            &mut (self, tc),
            root,
            |it, t| it.0.sizes.get(&t).copied(),
            |it, t, kids| {
                if !kids.is_empty() {
                    it.1.m.deeper();
                }
                it.1.m.holds_beside(2 * size_of::<(Tm, u64)>());
                let own = match it.1.m.node(t) {
                    Node::App(_, args) => args.len() as u64,
                    Node::Ext(n, ..) => u64::from(n) + 2,
                    _ => 1,
                };
                let all = kids.iter().fold(own, |n, &it| n.saturating_add(it));
                it.0.sizes.insert(t, all);
            },
        )
    }

    fn name(&mut self, tc: &mut Tc, t: Tm) -> Rc<str> {
        let new = || {
            let it = name(tc, t);
            tc.m.holds_beside(it.len() + 2 * size_of::<(Tm, Rc<str>)>());
            it.into()
        };
        self.names.entry(t).or_insert_with(new).clone()
    }

    /// The order on terms under `depth` variables. Of two variables the one bound first is less, by its level or what `Tc::placed` puts for it.
    /// Else the first difference decides among size, kind, number of [`parts`] and name, and then among the parts from the left, each pair by this whole rule.
    /// A pair that is met again counts as equal, since a difference would have ended the comparison. Each pair costs a tick.
    pub fn order(&mut self, tc: &mut Tc, depth: u32, a: Tm, b: Tm) -> Ordering {
        // (each side has its own depth: extension types may differ in their dimensions alone)
        let (mut todo, mut seen) = (vec![((a, depth), (b, depth))], Set::default());
        while let Some(((a, above_a), (b, above_b))) = todo.pop() {
            tc.m.tick();
            if a == b || !seen.insert((a, b)) {
                continue;
            }
            let placed = |x: u32, depth: u32| {
                let level = depth - 1 - x;
                (tc.placed.iter().find(|it| it.0 == level)).map_or(level, |it| it.1)
            };
            let (mut xs, mut ys) = (Vec::new(), Vec::new());
            let found = match (tc.m.terms.var(a), tc.m.terms.var(b)) {
                (Some(x), Some(y)) => placed(x, above_a).cmp(&placed(y, above_b)),
                _ => (self.size(tc, a).cmp(&self.size(tc, b)))
                    .then_with(|| kind(tc, a).cmp(kind(tc, b)))
                    .then_with(|| {
                        (xs, ys) = (parts(tc, a), parts(tc, b));
                        xs.len().cmp(&ys.len())
                    })
                    .then_with(|| self.name(tc, a).cmp(&self.name(tc, b))),
            };
            if found.is_ne() {
                return found;
            }
            let below =
                |(x, y): (&(Tm, u32), &(Tm, u32))| ((x.0, above_a + x.1), (y.0, above_b + y.1));
            todo.extend(xs.iter().zip(&ys).rev().map(below));
        }
        Ordering::Equal
    }
}
