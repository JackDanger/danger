// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! For display alone: what a leaf's goals list, and each hypothesis as the call whose value it is (matches 20.7a).

use super::calls::Member;
use super::drive::Text;
use super::{Judge, K, X};
use crate::told::sym;
use crate::{Cx, El, Named};
use antt_matches::sem::{Leaf, Sem};
use antt_matches::state::{Nodes, Part};
use antt_tree::finding::{self, Calls, Mark, Sym};
use antt_tree::syntax::{BinderKind, DeclKind, Origin, Pat, PatId};
use antt_values::hash::Set;
use antt_values::{Kind, Name, Node, Tm, Val};
use std::rc::Rc;

/// How many parts of one argument are followed.
const MOST_PARTS: usize = 64;

/// What it takes to go back to a leaf.
pub struct AtALeaf {
    /// the match's context, and the one with the leaf's names
    cx: [Cx; 2],
    base: u32,
    own: Vec<Option<X>>,
    nodes: Nodes<K>,
    live: Vec<X>,
    block: Vec<u32>,
}

impl El<'_, '_> {
    pub fn with_its_terms(&mut self, mut mark: Mark<Tm>, at: u32) -> Mark<Tm> {
        let at = &*self.matches.leaves[at as usize].clone();
        self.unless_it_stops(|el| {
            let text = Text::aside(Default::default(), at.cx[0]);
            let mut j = Judge::new(el, at.cx[0], &text);
            (j.base, j.own) = (at.base, at.own.clone());
            match &mut mark {
                Mark::Leaf(it) => it.now = j.what_has_left(at, &it.gone),
                Mark::Calls(it) => {
                    let (of, most) = ((it.function, &at.block[..]), (MOST_PARTS, true));
                    it.pairs = j.as_calls(at.cx[1], &at.nodes, of, &it.hypotheses, most);
                }
                _ => unreachable!("of a leaf"),
            }
        });
        mark
    }
}

impl Judge<'_, '_, '_> {
    /// `cx` has the leaf's names.
    pub fn as_a_goal_lists_it(&mut self, cx: Cx, leaf: &Leaf<K>) -> Cx {
        if !self.el.tells() {
            return cx;
        }
        let (lets, level) = (self.cx.depth(), |j: &Self, x: &X| j.bound(*x).level);
        let rows = Vec::from_iter(self.el.names_of(cx).map(|it| (it.0, it.1)));
        let terms = self.el.m.terms;
        let is_named = |l| (rows.iter()).any(|it| it.0.is_some() && it.1.entry(terms) == Some(l));
        let live = Vec::from_iter(leaf.live.iter().map(|x| level(self, x)));
        let unnamed = leaf.left_out.iter().filter(|x| !is_named(level(self, x)));
        let unnamed =
            Vec::from_iter(unnamed.map(|x| (level(self, x), self.whose(&leaf.nodes, *x))));
        let hypotheses = leaf.names.iter().filter(|it| it.hypothesis);
        let named = hypotheses.filter_map(|it| {
            let var = super::pats::var(self.el.tree, it.name);
            rows.iter().find_map(|row| match *row {
                (x, Named::Level(l)) if x == var && l >= lets => Some(l),
                _ => None,
            })
        });
        let tree = self.el.tree;
        let blank = |&p: &PatId| match tree[p] {
            Pat::Var(x) => tree[x].origin == Origin::Blank,
            it => matches!(it, Pat::Blank | Pat::Record { rest: true, .. }),
        };
        let written = self.el.matches.blank_patterns.get_or_insert_with(|| {
            let all = (0..tree.pats()).map(PatId::new).filter(blank);
            Rc::new(all.map(|p| tree.pat_at(p)).collect())
        });
        let (written, live) = (written.clone(), Set::from_iter(live));
        let gone = Vec::from_iter((self.base..lets).filter(|l| !live.contains(l)));
        let at = self.text.clauses[leaf.clause.0 as usize].at;
        let told = finding::Leaf {
            own: [self.base, lets],
            named: named.collect(),
            blanks: (leaf.blanks.iter().filter(|it| written.contains(&it.0)))
                .map(|(at, x)| (level(self, x), *at))
                .collect(),
            arguments: self.arguments_at(leaf),
            copy_of: (!leaf.covers.is_empty()).then_some(at),
            now: Vec::new(),
            gone,
            unnamed,
        };
        let hypotheses = Vec::from_iter(told.unnamed.iter().map(|it| it.0));
        let member = self.member_at(at).filter(|_| !hypotheses.is_empty());
        let block = self.el.functions_around(self.cx);
        let here = Rc::new(AtALeaf {
            cx: [self.cx, cx],
            base: self.base,
            own: self.own.clone(),
            nodes: super::calls::lean(&leaf.nodes, &|_| false),
            live: leaf.live.clone(),
            block: block.iter().map(|it| it.1).collect(),
        });
        // (an editor's run takes the steps of the command's)
        if self.el.tells_without_hovers() {
            self.holds(leaf.nodes.label.rows.len() * 64 + self.own.len() * 16);
        }
        self.el.matches.leaves.push(here);
        let here = self.el.matches.leaves.len() as u32 - 1;
        let cx = self.el.mark_a_leaf(cx, Mark::Leaf(Box::new(told)), here);
        let Some(function) = member.map(|it| it.level) else {
            return cx;
        };
        let pairs = Vec::new();
        let calls = Calls {
            function,
            hypotheses,
            pairs,
        };
        self.el.mark_a_leaf(cx, Mark::Calls(calls), here)
    }

    /// At an absurd clause.
    pub fn as_a_block_lists_it(&mut self, cx: Cx, live: &[X]) -> Cx {
        if !self.el.tells() {
            return cx;
        }
        let (lets, live) = (
            self.cx.depth(),
            Vec::from_iter(live.iter().map(|x| self.bound(*x).level)),
        );
        let told = finding::Leaf {
            own: [self.base, lets],
            gone: (self.base..lets).filter(|l| !live.contains(l)).collect(),
            unnamed: Vec::new(),
            named: Vec::new(),
            blanks: Vec::new(),
            arguments: None,
            copy_of: None,
            now: Vec::new(),
        };
        self.el.mark_cx(cx, Mark::Leaf(Box::new(told)))
    }

    fn whose(&self, nodes: &Nodes<K>, mut x: X) -> Option<Option<Sym>> {
        while let Some(like) = self.bound(x).like {
            x = like;
        }
        nodes.list.iter().find_map(|node| {
            let field = match node.telescope.iter().find(|row| row.was == x)?.part {
                Part::Hypothesis(k) => Part::Field(k),
                Part::Below => return Some(Some(None)),
                _ => return None,
            };
            let field = self.bound(node.telescope.iter().find(|row| row.part == field)?.was);
            Some(field.named.then_some(Some(sym(field.name))))
        })?
    }

    /// The function in whose clause the place lies.
    fn member_at(&self, at: super::At) -> Option<Member> {
        let (tree, block) = (self.el.tree, &self.el.serving(self.cx)?.block);
        let its = |it: &&Member| match tree[it.decl].kind {
            DeclKind::Function { clauses, .. } => {
                (tree[clauses].iter()).any(|c| c.at.start <= at.start && at.end <= c.at.end)
            }
            _ => false,
        };
        (block.members.iter().find(its).cloned()).filter(|_| !self.text.local)
    }

    /// The function at its arguments as they stand at the leaf, if none is a dimension.
    pub fn own_call(&mut self, cx: Cx, leaf: &Leaf<K>) -> Option<Val> {
        self.el.sketch.then_some(())?;
        let member = self.member_at(self.text.clauses[leaf.clause.0 as usize].at)?;
        let (label, f) = (
            &leaf.nodes.label,
            self.el.m.at_level(cx.k.env, member.level),
        );
        label.columns.iter().try_fold(f, |call, slot| {
            let (argument, ty) = label.row(*slot).held.as_held();
            ty.map(|_| self.el.m.app(call, argument.val))
        })
    }

    fn arguments_at(&mut self, leaf: &Leaf<K>) -> Option<Vec<(Sym, Option<u32>)>> {
        let member = self.member_at(self.text.clauses[leaf.clause.0 as usize].at)?;
        let DeclKind::Function { ty, .. } = self.el.tree[member.decl].kind else {
            unreachable!("a function")
        };
        let (label, mut all) = (&leaf.nodes.label, Vec::new());
        let mut columns = label.columns.iter();
        for (kind, x) in self.el.written_binders(ty) {
            let is = match (kind, kind != BinderKind::Cof && columns.len() > 0) {
                (_, true) => {
                    let row = label.row(*columns.next().expect("one is left"));
                    let held = row.held.as_held().0.val;
                    let bare = (self.kind(held) == Some(Kind::Var)).then(|| self.el.m.aux(held));
                    row.own.map(|x| self.bound(x).level).or(bare)
                }
                (BinderKind::Implicit | BinderKind::Instance, _) => None,
                _ => continue,
            };
            let name = x.map(|x| self.el.name(self.el.tree[x].name));
            all.extend(name.filter(|it| *it != Name(0)).map(|it| (sym(it), is)));
        }
        Some(all)
    }

    fn what_has_left(&mut self, leaf: &AtALeaf, gone: &[u32]) -> Vec<[Tm; 2]> {
        let (mut named, mut all, cx) = (Vec::new(), Vec::new(), leaf.cx[1]);
        for &x in &leaf.live {
            let ty = self.el.type_as_stated(cx.k, self.bound(x).level);
            let ty = self.el.quote(cx, ty);
            let names = |l: &&u32| {
                let index = cx.index(**l);
                self.el.m.terms.mentions(ty, index, index + 1)
            };
            named.extend(gone.iter().filter(names));
        }
        named.sort_unstable();
        named.dedup();
        for x in named
            .into_iter()
            .filter_map(|l| self.own_at(l))
            .collect::<Vec<_>>()
        {
            let it = self.bound(x);
            if it.class == antt_values::Binder::Term {
                let trail = leaf.nodes.label.trail.iter();
                let now = trail.fold(it.val, |v, rho| self.moved(v, rho));
                let mut next = all.len();
                all.push([it.val, now].map(|v| self.el.quote(cx, v)));
                // (a projection is the component)
                while let Some(&[was, now]) = all.get(next).filter(|_| next < MOST_PARTS) {
                    if let Node::Rec(labels, parts) = self.el.m.node(now) {
                        for (&label, &part) in self.el.m.terms.labels(labels).iter().zip(parts) {
                            all.push([self.el.mk(Node::Proj(was, label)), part]);
                        }
                    }
                    next += 1;
                }
            }
        }
        all
    }

    pub fn given_as_calls(
        &mut self,
        cx: Cx,
        nodes: &Nodes<K>,
        at: super::At,
        hypotheses: Vec<u32>,
    ) -> Option<Calls<Tm>> {
        let function = self.member_at(at).filter(|_| !hypotheses.is_empty())?.level;
        let block = self.el.serving(self.cx)?.block.levels.iter();
        let block = Vec::from_iter(block.map(|it| it.1));
        let mut pairs = Vec::new();
        self.apart(|j| {
            pairs = j.as_calls(
                cx,
                nodes,
                (function, &block),
                &hypotheses,
                (MOST_PARTS, true),
            )
        });
        Some(Calls {
            function,
            hypotheses,
            pairs,
        })
    }
}
