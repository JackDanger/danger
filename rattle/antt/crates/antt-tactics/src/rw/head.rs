// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The head of an entry's term, and which of its arguments the text writes.

use super::open::{as_a_blank, is_in_part};
use crate::Tc;
use crate::added::*;
use crate::list::Opened;
use antt_tree::rows::{Implicit, Kind};
use antt_tree::syntax::{self, ArgKind, BinderKind, DeclKind, TmId};
use antt_values::{Node, Set, Tm, View};

/// For each place of the head's telescope, the name of its binder if that is implicit; and how many places the text cannot write, since
/// blocks or clauses pass them. Only declared types have implicit binders: those of a definition, a `where` function and a field.
/// `written`: how many explicit arguments the text has, and how many arguments the term.
fn places(
    tc: &mut Tc,
    (text, head): (TmId, Tm),
    written: [usize; 2],
) -> Option<(Vec<Option<String>>, usize)> {
    let names = |all: &[Option<Implicit>]| {
        Vec::from_iter(all.iter().map(|it| Some(it.as_ref()?.name.clone())))
    };
    let tree = tc.tree;
    match (tree[text], tc.m.node(head)) {
        (syntax::Tm::Where(decl), _) => {
            let (DeclKind::Function { mut ty, .. }, mut own) = (tree[decl].kind, Vec::new()) else {
                return None;
            };
            while let syntax::Tm::Pi(binders, rest) = tree[ty] {
                for it in &tree[binders] {
                    let implicit = matches!(it.kind, BinderKind::Implicit | BinderKind::Instance);
                    let name =
                        |&x: &syntax::Var| implicit.then(|| tree.name(tree[x].name).to_string());
                    own.extend(tree[it.vars].iter().map(name));
                    own.extend(it.vars.is_empty().then_some(None));
                }
                ty = rest;
            }
            let mut explicit = (own.iter().enumerate()).filter(|it| it.1.is_none());
            let taken = explicit.nth(written[0]).map_or(own.len(), |it| it.0);
            let lifted = written[1].checked_sub(taken)?;
            Some(([vec![None; lifted], own].concat(), lifted))
        }
        (_, Node::Def(d, _)) => {
            let row = tc.row_of_def(d)?;
            let passed = row.shared_with(&tc.looks.around().blocks);
            let passed = passed.filter(|_| matches!(tree[text], syntax::Tm::Global(..)));
            Some((names(&row.telescope), passed.map_or(0, |it| it.1 as usize)))
        }
        (_, Node::Proj(of, label)) => {
            let ty = tc.type_of_lemma(tc.cx, of)?;
            let ty = tc.m.force(ty);
            let View::Record(r, _, params) = tc.m.view(ty) else {
                return None;
            };
            let labels = tc.m.labels(ty);
            let k = (tc.m.terms.labels(labels).iter()).position(|&it| it == label)?;
            let row = tc
                .looks
                .row(tc.looks.field(tc.m.outer_id(r.0).1, k as u32)?);
            matches!(row.kind, Kind::Field { .. }).then_some(())?;
            Some((names(row.telescope.get(params.len() + 1..)?), 0))
        }
        _ => None,
    }
}

/// The name of the implicit binder whose argument is number `j` of a definition's.
pub fn implicit_name<'a>(tc: &Tc<'a, '_>, head: Tm, j: usize) -> Option<&'a str> {
    let row = tc.row_of_def(tc.m.terms.def(head)?.0)?;
    Some(&row.telescope.get(j)?.as_ref()?.name)
}

/// Whether the side shows its blanks only in arguments of the head that the text leaves out or writes as `_`, and for which a comparison
/// has found a term, as in `sym (l _)`. `entry` is applied to `off` blanks that its text leaves off; `right`: the side is the right one.
pub fn shows_what_was_compared(tc: &mut Tc, entry: &Opened, off: usize, right: bool) -> bool {
    let tree = tc.tree;
    let syntax::Tm::App(text, written) = tree[entry.text] else {
        return false;
    };
    let (head, args) = tc.m.terms.applied(entry.term);
    let in_part = Vec::from_iter(args.iter().map(|&t| is_in_part(tc, t)));
    let own = args.len() - off;
    if !in_part[..own].contains(&true) {
        return false;
    }
    let is_explicit = |it: &&syntax::Arg| matches!(it.kind, ArgKind::Explicit(_));
    let explicit = tree[written].iter().filter(is_explicit).count();
    let (places, passed) = places(tc, (text, head), [explicit, own]).unwrap_or_default();
    let name = |j: usize| places.get(j).and_then(Option::as_deref);
    let open_places = Vec::from_iter((0..own).filter(|&j| name(j).is_none()));
    let mut paired = open_places[open_places.len().saturating_sub(explicit)..].iter();
    let (mut omitted, mut from) = (Vec::from_iter((0..own).map(|j| name(j).is_some())), passed);
    for it in &tree[written] {
        let (place, t) = match it.kind {
            ArgKind::Explicit(t) => (paired.next().inspect(|&&j| from = j + 1).copied(), t),
            ArgKind::Named(label, t) => {
                let so = |&j: &usize| name(j) == Some(tree.name(label.label.name));
                ((from..own).find(so), t)
            }
            ArgKind::Levels(_) => continue,
        };
        place.inspect(|&j| omitted[j] = matches!(tree[t], syntax::Tm::Blank));
    }
    let stays = |(j, &t): (usize, &Tm)| {
        (!(j < own && omitted[j] && in_part[j])).then(|| tc.m.later_in(tc.cx.env, t))
    };
    let settled = Vec::from_iter(args.iter().enumerate().map(stays));
    let ty = tc
        .type_of_lemma(tc.cx, head)
        .filter(|_| settled.contains(&None));
    let ends = ty.and_then(|ty| {
        let ty = tc.open_some(ty, &settled, args.len()).1;
        tc.ends(ty)
    });
    ends.is_some_and(|it| {
        !matches!(
            tc.m.first_open(if right { it.1 } else { it.0 }),
            Some(Ok(_))
        )
    })
}

/// The open levels at which the definition at the head of the term stands and which an explicit argument writes again. Where a comparison
/// of that argument's type waits, it settles them, so the place must not. What a comparison has found for an implicit argument does not count as written.
pub fn levels_written_again(tc: &mut Tc, mut term: Tm) -> Vec<u32> {
    while let Node::Let(.., body) = tc.m.node(term) {
        term = body;
    }
    let (terms, (head, args)) = (tc.m.terms, tc.m.terms.applied(term));
    let Some((_, own)) = terms.def(head) else {
        return Vec::new();
    };
    let explicit = |&(j, _): &(usize, &Tm)| implicit_name(tc, head, j).is_none();
    let mut todo = Vec::from_iter(args.iter().enumerate().filter(explicit).map(|it| *it.1));
    let (mut seen, mut written) = (Set::default(), Vec::new());
    while let Some(t) = todo.pop() {
        if !(terms.hole(t) && seen.insert(t)) {
            continue;
        }
        let (f, args) = terms.applied(t);
        if args.is_empty() && terms.children(t).is_empty() || as_a_blank(tc, f).is_some() {
            written.extend(tc.pattern_of(&[], t).levels);
        } else if args.is_empty() {
            todo.extend(terms.children(t));
        } else {
            let found = |j, x| implicit_name(tc, f, j).is_some() && as_a_blank(tc, x).is_none();
            let kept = args.iter().enumerate().filter(|&(j, &x)| !found(j, x));
            todo.extend(kept.map(|it| *it.1).chain([f]));
        }
    }
    let own = terms.levels(own).iter().map(|&l| tc.m.solved_level(l));
    let alone = Vec::from_iter(own)
        .into_iter()
        .filter_map(|l| terms.atom(l));
    Vec::from_iter(
        alone
            .filter(|it| it.1 == 0 && written.contains(&it.0))
            .map(|it| it.0),
    )
}
