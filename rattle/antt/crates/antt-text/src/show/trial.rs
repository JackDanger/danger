// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A print as it is read back (`Copier::asking`).

use super::{
    Home, Item, Leaves, Level, NameWriter, Node, NodeId, Ref, Spelling, Syntax, Term, lay_out_once,
    layout_as,
};
use crate::copy::{Referent, Site};
use antt_terms::syntax::DefId;
use std::sync::Arc;

/// What a copier notes for [`Term::for_a_trial`].
#[derive(Default)]
pub(crate) struct ForATrial {
    /// each [`Node::Implicit`], behind the number of its first node, with its site and [`LeftOut::calls`]
    pub(crate) sites: Vec<(usize, NodeId, Site, Option<DefId>)>,
    /// the heads whose names stand for their items at the variables of the `module _` blocks around, which are not copied
    pub(crate) at_the_blocks: Vec<NodeId>,
    /// the heads whose names stand for their items at these first levels
    pub(crate) passed: Vec<(NodeId, Box<[Level]>)>,
}

/// A print as it is read back to see whether it says enough. Each name of an item or of a variable of the context is a word of its own, so that no scope is needed to read it, and
/// operators, opened names and what a short name stands for are written out. What the print leaves out is left out.
pub struct Trial {
    term: Term,
    /// what the word [`Trial::word`] of each number stands for
    pub words: Vec<Word>,
    /// each argument in braces that is left out, by the application to it or the constructor's node
    left_out: Vec<(NodeId, LeftOut)>,
    /// an argument in `⦃ ⦄` is left out
    pub looks_up: bool,
}

/// An argument in braces that a [`Trial`] leaves out.
#[derive(Clone)]
pub struct LeftOut {
    pub name: Arc<str>,
    pub site: Site,
    /// it names what no text at the place can
    pub is_hindered: bool,
    /// its head is an operator, which cannot stand between its operands if the argument is written
    pub of_an_operator: bool,
    /// of an instance: the definition at its head
    pub calls: Option<DefId>,
}

/// See [`Trial::words`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Word {
    /// a variable of the context, by its level
    Variable(u32),
    Item(Referent),
    /// a definition or a constructor at the variables of the blocks around
    AtTheBlocks(Referent),
    /// a constructor by a name that others have too
    Shared(Referent),
}

impl Trial {
    /// It begins each word, and stands in no other name of the text.
    const MARK: char = '§';

    pub fn word(k: usize) -> String {
        format!("{}{k}", Trial::MARK)
    }

    /// The text, and each argument that is left out with the byte at which its application begins. `None`: it is cut.
    pub fn text(
        &self,
        names: Option<NameWriter>,
        labels: Option<NameWriter>,
    ) -> Option<(String, Vec<(usize, &LeftOut)>)> {
        let (mut parts, leaves) = (Vec::new(), &mut Leaves::none());
        let noting = Some(&mut parts);
        let (syntax, term) = (Syntax::Surface, &self.term);
        let (text, cut) = lay_out_once(syntax, term, names, labels, None, noting, None, leaves);
        parts.sort_unstable_by_key(|it| it.0);
        let begins = |id: &NodeId| parts.binary_search_by_key(id, |it| it.0).ok();
        let left_out =
            (self.left_out.iter()).filter_map(|(id, it)| Some((parts[begins(id)?].1.start, it)));
        let left_out = left_out.collect();
        (!cut).then_some((text, left_out))
    }
}

impl Term {
    /// The levels of its variables that are the context's, once for each use.
    pub(crate) fn variables_of_the_context(&self) -> impl Iterator<Item = u32> {
        self.of_the_context.iter().map(|it| it.1)
    }

    pub(crate) fn writes_an_instance(&self) -> bool {
        (self.nodes.iter()).any(|it| matches!(it, Node::Implicit(x, _, false) if x.instance))
    }

    /// Whether the head of the application `id` is written by an operator's name.
    fn heads_an_operator(&self, mut id: NodeId) -> bool {
        while let (Node::App(f, _) | Node::Sibling(f, _), None) =
            (self.node(id), self.opened_as(Syntax::Surface, id))
        {
            id = *f;
        }
        let name = match (self.node(id), self.opened_as(Syntax::Surface, id)) {
            (_, Some(name)) => name,
            (Node::Def(Item::Known(r), _) | Node::Con(Item::Known(r), _), _) => &r.name,
            (Node::DataTy(r, _) | Node::RecordTy(r, _), _) => &r.name,
            _ => return false,
        };
        name.contains(crate::atoms::HOLE)
    }

    /// `None`: the text can't be read back. It holds a mark, a name with no referent, or a function being defined that takes implicit arguments (`in_hand`). `hidden`: no text at
    /// the place can use the variable.
    pub(crate) fn for_a_trial(
        &self,
        (referents, noted): &(Vec<(NodeId, Referent)>, ForATrial),
        [in_hand, hidden]: [&dyn Fn(u32) -> bool; 2],
    ) -> Option<Trial> {
        let shown = layout_as(Syntax::Surface, self, None, None);
        if shown.contains(['‹', '@', '…', Trial::MARK])
            || self.of_the_context.iter().any(|it| in_hand(it.1))
        {
            return None;
        }
        let mut term = Term {
            cap: None,
            plain: None,
            infix: Vec::new(),
            opened: Vec::new(),
            own_names: Vec::new(),
            values: Vec::new(),
            lent: Vec::new(),
            home: Home::default(),
            ..self.clone()
        };
        let mut heard = Vec::new();
        let mut levels_of = |term: &mut Term, head: NodeId, first: &[Level], own: NodeId| {
            let rest = match self.node(own) {
                Node::Def(_, ls) | Node::DataTy(_, ls) | Node::RecordTy(_, ls) => ls,
                _ => return,
            };
            let blank = self.is_quiet(Syntax::Surface, own);
            let rest = rest
                .iter()
                .map(|l| if blank { "_".into() } else { l.clone() });
            if let Node::Def(_, ls) | Node::DataTy(_, ls) | Node::RecordTy(_, ls) =
                &mut term.nodes[head.0 as usize]
            {
                *ls = first.iter().cloned().chain(rest).collect();
                heard.push(head);
            }
        };
        for (head, first) in &noted.passed {
            levels_of(&mut term, *head, first, *head);
        }
        let mut bare_paths = Vec::new();
        for k in 0..self.nodes.len() {
            let Node::Sibling(written, whole) = self.nodes[k] else {
                continue;
            };
            if let Node::PathCon(..) = self.node(written) {
                bare_paths.push(written);
                continue;
            }
            term.nodes[k] = Node::Sibling(whole, whole);
            let mut head = whole;
            while let Node::App(f, u) = self.nodes[head.0 as usize] {
                if let Node::Implicit(_, _, told) = &mut term.nodes[u.0 as usize] {
                    *told = false;
                }
                head = f;
            }
            if let (
                Node::Def(_, all) | Node::DataTy(_, all) | Node::RecordTy(_, all),
                Node::Def(_, own) | Node::DataTy(_, own) | Node::RecordTy(_, own),
            ) = (term.node(head).clone(), self.node(written))
            {
                let first = &all[..all.len().checked_sub(own.len())?];
                levels_of(&mut term, head, first, written);
            }
        }
        term.quiet.retain(|id| !heard.contains(id));
        let mut words = Vec::new();
        let mut named = |word: Word| {
            let known = words.iter().position(|it| *it == word);
            let k = known.unwrap_or_else(|| {
                words.push(word);
                words.len() - 1
            });
            Ref {
                name: Trial::word(k).into(),
                past: 0,
                private: false,
                rooted: false,
                written: Spelling::ByName,
                a_part: false,
            }
        };
        let mut unnamed = vec![true; self.nodes.len()];
        for &(id, level) in &self.of_the_context {
            if let Node::Var(_, r) = &mut term.nodes[id.0 as usize] {
                *r = named(Word::Variable(level));
            }
        }
        for &(id, item) in referents {
            unnamed[id.0 as usize] = false;
            let bare = self.is_quiet(Syntax::Surface, id);
            match &mut term.nodes[id.0 as usize] {
                Node::Con(it @ Item::BySort(..), _) if bare => {
                    *it = Item::Known(named(Word::Shared(item)))
                }
                Node::Def(it, _) | Node::Con(it, _) | Node::PathCon(it, _)
                    if noted.at_the_blocks.contains(&id) || bare_paths.contains(&id) =>
                {
                    *it = Item::Known(named(Word::AtTheBlocks(item)))
                }
                Node::Def(it, _) | Node::PathCon(it, _) | Node::Con(it, _) => {
                    *it = Item::Known(named(Word::Item(item)))
                }
                Node::DataTy(r, _) | Node::RecordTy(r, _) => *r = named(Word::Item(item)),
                _ => {}
            }
        }
        for (id, shape) in &mut term.elims {
            let mut head = *id;
            while let Node::App(f, _) = self.node(head) {
                head = *f;
            }
            let of = referents.iter().find(|it| it.0 == head);
            let Some((_, Referent::Sort(sort))) = of else {
                return None;
            };
            for (case, con) in Arc::make_mut(shape).cases.iter_mut().zip(0..) {
                let data = sort.data;
                let it = Referent::Con(antt_terms::syntax::ConRef { data, con });
                case.constructor = Item::Known(named(Word::Item(it)));
            }
        }
        let lost = |(node, unnamed): (&Node, &bool)| match node {
            Node::Var(..) | Node::Def(..) | Node::PathCon(..) | Node::Con(..) => *unnamed,
            Node::DataTy(..) | Node::RecordTy(..) => *unnamed,
            Node::Written(text) => &**text != "_",
            _ => false,
        };
        if self.nodes.iter().zip(&unnamed).any(lost) {
            return None;
        }
        let mut holder = vec![None; self.nodes.len()];
        for (node, k) in term.nodes.iter().zip(0..) {
            let held = match node {
                Node::App(_, u) => std::slice::from_ref(u),
                Node::Con(_, args) => args,
                _ => &[],
            };
            held.iter()
                .for_each(|u| holder[u.0 as usize] = Some(NodeId(k)));
        }
        let private = |node: &Node| match node {
            Node::Def(Item::Known(r), _) | Node::Con(Item::Known(r) | Item::BySort(r, _), _) => {
                r.private || r.written.is_out_of_reach()
            }
            Node::DataTy(r, _) | Node::RecordTy(r, _) => r.private || r.written.is_out_of_reach(),
            _ => false,
        };
        let left_out = |&(from, id, site, calls): &(usize, NodeId, _, _)| match term.node(id) {
            Node::Implicit(x, _, true) => {
                let (holder, name) = (holder[id.0 as usize]?, x.name.clone());
                let within =
                    |it: &&(NodeId, u32)| (from..id.0 as usize).contains(&(it.0.0 as usize));
                let is_hindered = (self.of_the_context.iter().filter(within))
                    .any(|it| hidden(it.1))
                    || self.nodes[from..id.0 as usize].iter().any(private);
                let of_an_operator = self.heads_an_operator(holder);
                Some((
                    holder,
                    LeftOut {
                        name,
                        site,
                        is_hindered,
                        of_an_operator,
                        calls,
                    },
                ))
            }
            _ => None,
        };
        // (`?` and `#` may be part of a name, which is a word by now)
        let marked = |text: &str| text.contains(['?', '#']);
        if marked(&shown) && marked(&layout_as(Syntax::Surface, &term, None, None)) {
            return None;
        }
        let left_out = noted.sites.iter().filter_map(left_out).collect();
        let looked_up = |it: &Node| matches!(it, Node::Implicit(x, _, true) if x.instance);
        let looks_up = term.nodes.iter().any(looked_up);
        Some(Trial {
            term,
            words,
            left_out,
            looks_up,
        })
    }
}
