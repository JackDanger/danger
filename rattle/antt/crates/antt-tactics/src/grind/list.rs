// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The call's list: which entries are lemmas, and which are facts.

use super::{ForASearch, told};
use crate::lemma::Lemma;
use crate::list::{Entry, Function, Head, Is};
use crate::written::{How, Written};
use crate::{Res, Tc};
use antt_tree::syntax::TmId;
use antt_values::{Cx, Node, Tm, Val, View};

/// The steps in which to write a type out.
const A_LOOK: u64 = 5_000;

#[derive(Clone)]
pub struct Listed {
    pub text: Option<TmId>,
    pub by_a_set: bool,
    /// a bare name, of a definition or a constructor
    pub bare: bool,
    /// a bare name of a function, which `grind` reads when it is first wanted; any other entry is a fact
    pub is_a_lemma: bool,
    /// for `Tc::lemma_term`
    pub head: Lemma,
    /// with its own levels at pattern levels
    pub function: Function,
    /// the entry at what the look-up finds for all its variables, with its type
    pub filled: Option<(Tm, Val)>,
}

impl Listed {
    /// An entry that no text has written.
    pub fn a_term(head: Lemma, function: Function) -> Listed {
        let (by_a_set, bare, is_a_lemma, text, filled) = Default::default();
        Listed {
            text,
            by_a_set,
            bare,
            is_a_lemma,
            head,
            function,
            filled,
        }
    }
}

/// Reads the entries that are not members of `arith`.
pub fn read(tc: &mut Tc, all: Vec<Entry>, ground: bool) -> Res<Vec<Listed>> {
    let (mut list, cx) = (Vec::new(), tc.cx);
    for it in all {
        if it.back {
            return Err(told::mark_on_an_entry(&it, ground));
        }
        let (at, text, by_a_set) = (it.at, Some(it.text), it.by.is_some());
        let mut read = Vec::new();
        match it.is {
            Is::Name(heads) => {
                for head in heads {
                    if let Some((d, _)) = tc.definition(&head) {
                        let function = tc
                            .named_function(&head)
                            .ok_or_else(|| told::not_admitted(at))?;
                        read.push((true, Lemma::Def(head, d), function));
                    } else if builds_a_family(tc, &head) {
                        read.extend(
                            (tc.con_function(&head)).map(|it| (true, Lemma::Con(head), it)),
                        );
                    }
                }
            }
            Is::Where(_, Some(term)) | Is::Where(term, None) | Is::Term(term) => {
                let f = tc.function(&term);
                if let Some(open) = tc.first_open(cx, f.ty).or(tc.m.first_in_term(f.term)) {
                    let it = (f.term, "this entry", at);
                    return Err(told::not_determined(tc, it, open, ground));
                }
                let (at_0, ty) = tc.at_level_0(cx, (f.term, f.ty), &f.levels);
                if tc.m.terms.var(at_0).is_none() {
                    tc.dropped_unless_kept(term.text, at_0, ty);
                }
                // (a constructor that lacks its fields is passed over, as its bare name is)
                let point = tc.a_plain_point(term.text, term.term);
                if ground || point.is_none_or(|it| it.2 == 0) {
                    read.push((false, Lemma::Term(f.term), f));
                }
            }
        }
        for (bare, head, function) in read {
            // (sets overlap)
            if bare && by_a_set && list.iter().any(|it: &Listed| it.bare && it.head == head) {
                continue;
            }
            let filled = filled(tc, cx, &function);
            let is_a_function = bare && tc.term_pi(function.ty).is_some();
            if ground && is_a_function && filled.is_none() && has_a_variable(tc, &head, function.ty)
            {
                return Err(told::lemma_in_the_list(it.whole, at));
            }
            let is_a_lemma = is_a_function && !ground;
            list.push(Listed {
                text,
                by_a_set,
                bare,
                is_a_lemma,
                head,
                function,
                filled,
            });
        }
    }
    Ok(list)
}

/// The functions of `search`'s list, for a goal of `cx`.
pub fn of_a_search(tc: &mut Tc, cx: Cx, all: &[ForASearch]) -> Vec<Listed> {
    let mut list = Vec::new();
    for (head, in_brackets, ty, levels, text) in all {
        if matches!(head, Lemma::Con(head) if !builds_a_family(tc, head)) {
            continue;
        }
        let levels = Vec::from_iter((0..*levels as u32).map(|j| tc.pattern_level(j)));
        let own = Vec::from_iter(levels.iter().map(|&p| tc.m.level_param(p)));
        let term = tc.lemma_term(head, cx.depth, &own);
        let function = Function {
            term,
            ty: *ty,
            levels,
            in_brackets: in_brackets.to_vec(),
        };
        let bare = !matches!(head, Lemma::Term(_));
        list.push(Listed {
            text: *text,
            by_a_set: false,
            bare,
            is_a_lemma: bare && tc.term_pi(*ty).is_some(),
            head: head.clone(),
            filled: filled(tc, cx, &function),
            function,
        });
    }
    list
}

/// Something depends on an argument, or a datum is named after it, though by a call that drops it.
fn has_a_variable(tc: &mut Tc, head: &Lemma, ty: Val) -> bool {
    let (cx, premises) = (tc.cx, tc.premises_of(head, ty, &[]));
    if premises.contains(&false) {
        return true;
    }
    let (mut inner, mut rest) = (cx, ty);
    for k in 0..premises.len() {
        let Some((dom, pi)) = tc.term_pi(rest) else {
            break;
        };
        let head = tc.m.force(dom);
        let data = matches!(tc.m.view(head), View::Data(d, ..) if tc.m.data(d).info().plain);
        if data && tc.mentions_its_variable(pi) && is_named_after(tc, cx, ty, k) {
            return true;
        }
        let (more, x) = tc.m.assume(inner, dom);
        (inner, rest) = (more, tc.m.pi_cod(pi, x));
    }
    false
}

/// Whether the function type names argument `k` once redexes are gone, with calls as they are written. In doubt it does.
pub fn is_named_after(tc: &mut Tc, cx: Cx, ty: Val, k: usize) -> bool {
    let written = |tc: &mut Tc| Written::default().of(tc, cx, (ty, Val::NONE), How::Folded);
    let whole = tc.a_look(A_LOOK, written);
    let end = |t| match tc.m.node(t) {
        Node::Pi(_, end) => Some(end),
        _ => None,
    };
    let after = std::iter::successors(whole, |&t| end(t)).nth(k + 1);
    after.is_none_or(|t| tc.m.terms.mentions(t, 0, 1))
}

/// A constructor of a type with indices and no path constructor.
fn builds_a_family(tc: &mut Tc, head: &Head) -> bool {
    tc.constructor(head).is_some_and(|c| {
        let data = tc.m.con_of(c).1;
        data.cons.iter().all(|it| it.dims == 0) && !data.info().plain
    })
}

/// The function at what the look-up finds, if its variables come first and all stand in `⦃ ⦄`.
fn filled(tc: &mut Tc, cx: Cx, f: &Function) -> Option<(Tm, Val)> {
    f.in_brackets.first().copied()?.then_some(())?;
    let (mut term, mut ty) = tc.at_level_0(cx, (f.term, f.ty), &f.levels);
    for _ in f.in_brackets.iter().take_while(|&&it| it) {
        let (dom, pi) = tc.term_pi(ty)?;
        let found = tc.look_up(cx, dom)?;
        let arg = tc.m.quote_at(cx, found, dom);
        (term, ty) = (tc.app(term, &[arg]), tc.m.pi_cod(pi, found));
    }
    (!tc.premises(cx, ty, &[]).contains(&false)).then_some((term, ty))
}
