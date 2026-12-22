// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Hovers and fillings.

use super::{Teller, span, termmap};
use crate::ast::{self, Tm as A};
use crate::elab::shows::kcx::*;
use crate::elab::shows::{At, Blank, Filled, Gather, InfoKind};
use crate::hash::{Map, Set};
use crate::token::TokIx;
use antt_terms::syntax::{Ix, RecordId, Tm};
use antt_tree::finding::parts::Sortless;
use antt_tree::finding::{BlankOrigin, Shown, Thing};
use antt_tree::made::{Hover, Hovered, Shows};
use antt_tree::syntax::{self as s, DeclId, DeclKind, Origin, TmId, Var};
use antt_tree::{Place, Tree};

/// The binders that an editor shows by their types: the others it shows by what is written at them.
fn shown_by_their_types(tree: &Tree) -> Set<Var> {
    let (mut all, mut pats) = (Set::default(), Vec::new());
    let arg = |it: &s::ArgPat| match *it {
        s::ArgPat::Explicit(p) | s::ArgPat::Named(_, p) => Some(p),
        s::ArgPat::PassedOver { .. } => None,
    };
    for e in (0..tree.tms()).map(TmId::new) {
        match tree[e] {
            s::Tm::Lam(binders, _) => (tree[binders].iter()).for_each(|b| match *b {
                s::LamBinder::Var(x) | s::LamBinder::Implicit(_, x) => _ = all.insert(x),
                s::LamBinder::Typed(..) => {}
                s::LamBinder::Pattern(p, _) => pats.push(p),
            }),
            s::Tm::Let { pat, ty, .. } if ty.is_none() || !matches!(tree[pat], s::Pat::Var(_)) => {
                pats.push(pat)
            }
            s::Tm::Elim { cases, .. } => pats.extend(tree[cases].iter().map(|it| it.pat)),
            _ => {}
        }
    }
    for d in (0..tree.decls()).map(DeclId::new) {
        if let DeclKind::Function { clauses, .. } = tree[d].kind {
            let lists = tree[clauses].iter().filter_map(|it| it.pats);
            pats.extend(lists.flat_map(|it| &tree[it]).filter_map(arg));
        }
    }
    while let Some(p) = pats.pop() {
        match tree[p] {
            s::Pat::Var(x) => _ = all.insert(x),
            s::Pat::Blank => {}
            s::Pat::Hyp(x, h) => all.extend([x, h]),
            s::Pat::Tuple(parts) => pats.extend(&tree[parts]),
            s::Pat::Record { parts, .. } => pats.extend(tree[parts].iter().map(|it| it.1)),
            s::Pat::Con(_, args) => pats.extend(tree[args].iter().filter_map(arg)),
        }
    }
    all
}

impl Teller<'_, '_, '_, '_> {
    pub(super) fn node_of(&mut self, e: TmId) -> ast::TmRef {
        let (arena, node) = self.back.nodes[e.ix()];
        self.el.in_arena(self.arena(arena));
        node
    }

    fn token(&mut self, at: Hovered, by_place: &Map<Place, TokIx>) -> Option<TokIx> {
        match at {
            Hovered::Binder(x) => Some(self.tok(x)),
            Hovered::Token(at) => by_place.get(&at).copied(),
            Hovered::LabelOf(e) => {
                let node = self.node_of(e);
                match self.el.ast.get(node) {
                    A::Proj(_, label) => Some(*label),
                    A::ProjN(_, _, label) => label.0,
                    A::OpApp { op: head, .. } | A::Head(head) => match head {
                        ast::Head::ProjOf { field, .. } => Some(*field),
                        _ => None,
                    },
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn places(&mut self, at: Hovered, by_place: &Map<Place, TokIx>) -> Vec<At> {
        match at {
            Hovered::Node(e) => {
                let node = self.node_of(e);
                vec![self.el.whole(node)]
            }
            Hovered::Head(e) => {
                let node = self.node_of(e);
                match self.el.ast.get(node) {
                    A::OpApp { parts, .. } if !parts.is_empty() => {
                        parts.iter().map(|it| self.el.head_of(node, *it)).collect()
                    }
                    A::Tactic { name_at, .. } => vec![self.el.head_of(node, *name_at)],
                    _ => vec![self.el.head_of(node, span(self.tree.at(e)))],
                }
            }
            Hovered::Formula(at) => vec![At::place(span(at))],
            _ => Vec::from_iter(self.token(at, by_place).map(|it| self.el.name_at(it))),
        }
    }

    /// It was too long to read.
    fn is_left_out(&self, it: Shown) -> bool {
        self.made.told.shown[it.0 as usize].0 == u32::MAX
    }

    /// The editor's second run tells where projections lead, and no more.
    fn records_no_types(&self) -> bool {
        self.el.record_projections && !self.el.record_info
    }

    pub(super) fn hovers(&mut self) {
        if self.made.hovers.is_empty() {
            return;
        }
        let (tree, typed) = (self.tree, shown_by_their_types(self.tree));
        let state = self.el.signature_state;
        let fields = (0..tree.decls()).flat_map(|d| match tree[DeclId::new(d)].kind {
            DeclKind::Record { fields, .. } => &tree[fields],
            _ => &[],
        });
        let its_label =
            |it: &&s::Field| it.label.at == tree[it.var].at && it.label.name == tree[it.var].name;
        let labels: Set<Var> = fields.filter(its_label).map(|it| it.var).collect();
        let is_data = |d| matches!(self.tree[DeclId::new(d)].kind, DeclKind::Data { .. });
        let data = (0..self.tree.decls()).any(is_data);
        let placed = |&t: &TokIx| (crate::trees::lower::place(self.el.toks.span(t)), t);
        let by_place = Map::from_iter(self.back.labels.iter().map(placed));
        let key = |it: &Hover| {
            let context = it
                .shown()
                .next()
                .map(|it| self.made.told.shown[it.0 as usize].1);
            let which = match it.is {
                Shows::Account(number) => (number, 0),
                Shows::Field { record, k, .. } => (record, k),
                _ => (0, 0),
            };
            (
                it.at,
                std::mem::discriminant(&it.is),
                it.copy,
                context,
                which,
            )
        };
        // (`(← m)` becomes a `>>=` call and a λ at its own place: their types are left out, so that the place shows what `m` gave)
        let an_action = |e| match tree[TmId::new(e)] {
            s::Tm::Lam(binders, _) if let [s::LamBinder::Var(x)] = tree[binders] => {
                (self.el.toks.generated(self.tok(x)))
                    .is_some_and(|it| crate::scope::nested_action_of(&it.1.by).is_some())
            }
            _ => false,
        };
        let actions = (0..tree.tms()).filter(|e| !self.el.for_a_print() && an_action(*e));
        let actions: Set<Place> = actions.map(|e| tree.at(TmId::new(e))).collect();
        let binds = |it: &Hover| matches!(it.at, Hovered::Node(e) if matches!(tree[e], s::Tm::App(..) | s::Tm::Lam(..)) && actions.contains(&tree.at(e)));
        let last: Map<_, usize> = Map::from_iter(self.made.hovers.iter().map(key).zip(0..));
        let all = !self.records_no_types();
        let counts = |&(k, it): &(usize, &Hover)| {
            last[&key(it)] == k && (all || matches!(it.is, Shows::Field { .. })) && !binds(it)
        };
        for (_, it) in Vec::from_iter(self.made.hovers.iter().enumerate().filter(counts)) {
            (self.lacks, self.el.amb.in_the_copy) = (false, it.copy);
            self.arrive_at(match it.at {
                Hovered::Node(e) | Hovered::Head(e) | Hovered::LabelOf(e) => self.tree.at(e),
                Hovered::Binder(x) => self.tree[x].at,
                Hovered::Token(at) | Hovered::Formula(at) => at,
            });
            if let (Shows::Goal(ty), Hovered::Node(e)) = (&it.is, it.at) {
                let (node, cx, ty) = (self.node_of(e), self.cx(*ty), self.val(*ty));
                let ty = self.st.through_solutions(ty).v;
                self.el.note_the_goal(&cx, self.st, node, &ty);
                continue;
            }
            // (an editor shows a binder by what is written at it, and a field by its declaration)
            if let Hovered::Binder(x) = it.at {
                let blank = self.tree[x].origin == Origin::Blank;
                let shown = typed.contains(&x) || blank || self.el.for_a_print();
                if !shown || labels.contains(&x) {
                    continue;
                }
            }
            let ats = self.places(it.at, &by_place);
            let words = match it.is {
                Shows::Account(number) => {
                    if let Some((words, run)) = self.account(number) {
                        self.el.note_words(ats[0], &words, Some(run));
                    }
                    continue;
                }
                Shows::Sortless(Sortless::Pretype) => "(a pretype)",
                Shows::Sortless(Sortless::Interval) => "(the interval: a sort, in no universe)",
                Shows::Sortless(Sortless::Cofibrations) => {
                    "(the cofibrations: a sort, in no universe)"
                }
                Shows::Sortless(Sortless::Proofs) => {
                    "(a cofibration's proofs: a sort, in no universe)"
                }
                Shows::Dimension => "𝕀",
                Shows::Cofibration => "𝔽",
                Shows::Field { record, k, given } => {
                    let (record, k) = (RecordId(record), k as usize);
                    match self.token(it.at, &by_place) {
                        Some(label) if given => self.el.note_label(label, record, k),
                        Some(label) => self.el.note_projection(label, record, k),
                        None => {}
                    }
                    continue;
                }
                Shows::Bound(at) => {
                    let (cx, Hovered::Binder(x)) = (self.cx(at), it.at) else {
                        unreachable!("a binder")
                    };
                    let tok = self.tok(x);
                    match data && cx.slot(self.el.binder_id(tok)).is_none() {
                        // (a recursive field has no type yet)
                        true => (self.el).note_node_below(
                            &cx,
                            self.st,
                            ats[0],
                            Val::NONE,
                            InfoKind::Name,
                            0,
                        ),
                        false => self.el.note_binder(&cx, self.st, tok),
                    }
                    continue;
                }
                Shows::Term(t, ty) => {
                    let (cx, t) = (self.cx(t), self.tm(t));
                    let ty = ty.map_or(Val::NONE, |ty| self.val(ty));
                    if !(self.lacks || it.shown().any(|it| self.is_left_out(it))) {
                        self.el.note_term(&cx, self.st, ats[0], (t, ty));
                    }
                    continue;
                }
                _ => {
                    let kind = match it.is {
                        Shows::Name(_) => InfoKind::Name,
                        Shows::Checked(_) => InfoKind::Checked,
                        Shows::Synthesized(_) => InfoKind::Synthesized,
                        _ => InfoKind::HeadAtItsUse,
                    };
                    let cx = self.cx(it.shown().next().expect("a type"));
                    self.lacks = false;
                    let pieces = Vec::from_iter(it.shown().map(|it| self.val(it)));
                    match self.lacks || it.shown().any(|it| self.is_left_out(it)) {
                        false => {
                            (self.el).note_the_arrows(&cx, self.st, ats, &pieces, kind, cx.lvl().0)
                        }
                        true => {
                            let run = self.el.run_in(&cx, self.st);
                            (ats.into_iter())
                                .for_each(|at| self.el.note_a_type_not_shown(at, kind, run))
                        }
                    }
                    continue;
                }
            };
            ats.into_iter()
                .for_each(|at| self.el.note_words(at, words, None));
        }
        (self.el.amb.in_the_copy, self.el.signature_state) = (0, state);
    }

    pub(super) fn fillings(&mut self) {
        let (tree, mut seen): (_, Set<_>) = (self.tree, Set::default());
        let recursive = |e: &TmId| match tree[*e] {
            s::Tm::App(h, _) => matches!(tree[h], s::Tm::Sibling(_)),
            it => matches!(it, s::Tm::Sibling(_)),
        };
        let all = (0..tree.tms())
            .map(TmId::new)
            .filter(|_| !self.made.filled.is_empty());
        let calls = Vec::from_iter(all.filter(recursive).map(|e| span(tree.at(e))));
        let all = !self.records_no_types();
        let declared = |t: &Self, it| match it {
            Thing::Item(g) | Thing::Field(g, _) => t.el.seen.row(ast::GlobalId(g.0)).name.into(),
            _ => t.declared_as(it),
        };
        for it in self.made.filled.iter().filter(|_| all) {
            let (blank, head, binder) = match it.origin {
                BlankOrigin::Implicit { head, binder, .. } => (Blank::Implicit, head, binder),
                BlankOrigin::Field { con, field } => (Blank::Field, con, field),
                _ => (Blank::Underscore, Thing::None, Thing::None),
            };
            let row = match head {
                Thing::Item(g) | Thing::Field(g, _) => Some(ast::GlobalId(g.0)),
                _ => None,
            };
            let (mut of, binder) = match blank {
                Blank::Underscore => Default::default(),
                _ => (declared(self, head), self.binder(binder)),
            };
            let site = span(it.at);
            self.arrive_at(it.at);
            if !seen.insert((blank, site, binder.clone())) {
                continue;
            }
            let named = |t: &Self, e: TmId| match t.tree[e] {
                s::Tm::App(h, _) | s::Tm::Section(h, _) => t.back.nodes[h.ix()],
                _ => t.back.nodes[e.ix()],
            };
            let there = || {
                let whole = self.placed.get(&(site.start, site.end));
                (self.beginnings.get(&it.at).copied()).or(whole.map(|k| TmId::new(*k)))
            };
            let omits = blank != Blank::Underscore;
            let node = (it.of.or_else(there).filter(|_| omits)).map(|e| named(self, e));
            let head = node.and_then(|it| self.el.head_named_at(self.arena(it.0), it.1));
            if let Some(node) =
                node.filter(|_| antt_text::names::bare(&of) == crate::scope::PARAMETERS)
            {
                of = self.el.name_in_the_text(node).unwrap_or(of);
            }
            self.lacks = false;
            let (here, t) = (self.place_of(it.term).0, self.tm(it.term));
            let (ts, cx, depth) = (self.el.terms(), &here.cx, here.cx.lvl().0);
            let open = |t| self.el.metas.undetermined_in(ts, t, true).is_some();
            self.lacks |= self.is_left_out(it.term);
            let read = it.read && !self.lacks && !open(t);
            // (it stands over the variables, the `let`s that it names, and the `where` functions)
            let wheres = (self.el).wheres_in_view(depth, &cx.reach().bound_with_no_entry());
            let more = wheres.len() as u32;
            let named_so = termmap::shift_a_graph(ts, self.st, t, more);
            let named_so = termmap::map_nodes_of_a_graph(
                ts,
                self.st,
                named_so,
                false,
                &mut |_, under, node| {
                    let is = |f: &std::rc::Rc<crate::elab::shows::lift::WhereFn>| {
                        let head = ts.add(Tm::Meta(f.lifted.meta));
                        let (mut own, mut node) =
                            (f.lifted.spine.apply(ts, head, depth + more + under), node);
                        while let (Tm::App(f, x), Tm::App(g, y)) = (ts.get(own), ts.get(node))
                            && ts.get(x) == ts.get(y)
                        {
                            (own, node) = (f, g);
                        }
                        own == head && ts.get(node) == ts.get(head)
                    };
                    let k = wheres.iter().position(is)? as u32;
                    Some(ts.add(Tm::Var(Ix(more - 1 - k + under))))
                },
            );
            let mut over = Vec::from_iter(here.variables.iter().copied().filter(|_| read));
            crate::elab::derived::free_levels(ts, named_so, depth + more, &mut |l| over.push(l));
            over.retain(|l| *l < depth);
            over.sort();
            over.dedup();
            let mut names =
                cx.writable_at_levels(ts, &Vec::from_iter(over.iter().map(|l| Some(*l))));
            // (what a recursive call writes at an argument that the clauses match on goes into the term by its value)
            if calls.iter().any(|call| call.covers(site)) {
                for (name, l) in names.iter_mut().zip(&over).filter(|it| it.0.is_none()) {
                    *name = cx.written_by_a_definition(self.st, *l);
                }
            }
            let named = |w: Option<(_, ast::BinderId)>| {
                w.and_then(|(n, id)| Some((ts.name_str(n).to_string(), id.place()?)))
            };
            let own = |f: &std::rc::Rc<crate::elab::shows::lift::WhereFn>| {
                Some((f.name.clone(), self.el.toks.span(f.at).start))
            };
            let written =
                Vec::from_iter(names.into_iter().map(named).chain(wheres.iter().map(own)));
            let bound_as = |level: &u32| {
                let entry = cx.k.lookup(self.st, depth - 1 - level).expect("an entry");
                match cx.k.value(self.st, depth - 1 - level) {
                    Val::STAR => "*".to_string(),
                    _ => ts.name_str(entry.name).to_string(),
                }
            };
            let bound_as = Vec::from_iter(over.iter().map(bound_as));
            over.extend(depth..depth + more);
            let solution = read.then(|| {
                termmap::map_vars_of_a_graph(ts, self.st, named_so, &mut |_, under, i| {
                    let level = termmap::level_if_free(depth + more, under, i)?;
                    let k = over.binary_search(&level).ok()?;
                    Some(ts.add(Tm::Var(Ix((over.len() - 1 - k) as u32 + under))))
                })
            });
            let place = self.el.place();
            let by_lines = solution.map_or(Vec::new(), |t| self.el.seen.names_by_lines(&place, t));
            let cap = crate::fillings::LONGEST;
            let shown = read.then(|| {
                // (through the `where` functions)
                let shown = match self.el.metas.holds_any_metavariable(ts, t) {
                    true => {
                        let v = cx.k.eval(self.st, t);
                        self.el.shown_val(cx, self.st, &v, false).0
                    }
                    false => cx.show_term_within(self.st, self.el, t, depth, Some(cap)),
                };
                shown.print().into_text()
            });
            self.el.filled.push(Filled {
                blank,
                of,
                head: row,
                named: head,
                blocks: self.el.modules.clone(),
                binder,
                site,
                written,
                bound_as,
                solution,
                at_a_limit: it.read && self.lacks,
                level_names: self.el.metas.level_names(&self.el.level_names),
                by_lines,
                shown,
            });
        }
        if let Gather::Fillings(_) = self.el.gathers {
            self.el.gathers = Gather::Names;
        }
    }
}
