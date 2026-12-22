// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `a ∷ b ∷ []` is written `[ a, b ]` (spec §7.5).

use super::binders::no_comment_between;
use crate::cst::{ConDecl, Cst, DataDecl, Decl, Expr, ExprId, Item, UseLeaf};
use crate::session::operators::{Operator, may_begin_one};
use crate::span::Span;
use crate::token::{Rw, TokIx, TokKind, Token, Tokens};
use antt_text::atoms::has_a_hole;
use antt_text::show::Assoc;

/// [`in_brackets`], for as long as it finds a chain and the result parses: the tokens and their tree. `None`: nothing changed.
pub(crate) fn all_in_brackets(
    (src, toks, cst): (&str, &Tokens, &Cst),
    brought: Option<&[Operator]>,
    stack: antt_terms::StackBudget,
) -> Option<(Tokens, Cst)> {
    let mut done: Option<(Tokens, Cst)> = None;
    loop {
        let (toks, cst) = done.as_ref().map_or((toks, cst), |it| (&it.0, &it.1));
        let next = in_brackets(src, toks, cst, brought);
        match next.and_then(|it| Some((crate::parse::parse(src, &it, stack).ok()?, it))) {
            Some((tree, next)) => done = Some((next, tree)),
            None => return done,
        }
    }
}

/// `toks` with those chains in brackets. `None`: it has none. A chain is a whole term with no other operator or section outside its brackets, with no comment or block in it, and not in
/// parentheses that would have to stay. The brackets have the spans of the two characters of the chain's `[]`, so spans are not in order, and a comma has the span and the text of a `∷`.
/// `◌∷◌` must associate to the right by each fixity line and by `brought`, which must name it if the header brings it. With `None` no fixity is checked.
fn in_brackets(
    src: &str,
    toks: &Tokens,
    cst: &Cst,
    brought: Option<&[Operator]>,
) -> Option<Tokens> {
    let text = |t: TokIx| toks.text(src, t);
    let words = super::brackets::Words::of(src, toks, cst);
    let reserved = words.reserved.as_ref()?;
    // (both names come from one place: in a pattern a `[]` that is no constructor would be a variable)
    let leaves = cst.uses();
    let brings = |it: &UseLeaf, name| text(it.local()).rsplit('.').next() == Some(name);
    let brought_from = |name: &'static str| {
        let items = leaves.iter().filter(|it| !it.groups.is_empty());
        let paths = (items.filter(move |it| brings(it, name))).map(|it| it.whole(src, toks));
        paths.map(|it| it.rsplit_once('.').expect("it has a group").0.to_string())
    };
    let declares = |data: &DataDecl, name: &str| {
        data.cons.items.iter().any(|it| match it {
            ConDecl::Con { names, .. } => names.iter().any(|t| text(*t) == name),
            ConDecl::Fixity(_) => false,
        })
    };
    let both = |d: &Decl| matches!(d, Decl::Data(it) if declares(it, "◌∷◌") && declares(it, "[]"));
    let together = cst.decls.iter().any(both)
        || brought_from("◌∷◌").any(|path| brought_from("[]").any(|it| it == path));
    let with_its_part = |name: &str| antt_text::atoms::atoms(name).any(|part| part == "∷");
    let stated = (toks.toks.windows(2).enumerate()).filter_map(|(k, it)| {
        let fixity = crate::session::operators::fixity(it[0].kind, it[1].kind)?;
        let names = (k as u32 + 2..).map(TokIx);
        let mut names = names.take_while(|t| toks.kind(*t) == TokKind::Name);
        names
            .any(|t| with_its_part(text(t)))
            .then_some(Some(fixity))
    });
    let to_the_right = brought.is_none_or(|brought| {
        let mut brought = brought.iter().filter(|it| with_its_part(&it.0)).peekable();
        let told = brought.peek().is_some() || brought_from("◌∷◌").next().is_none();
        let mut all = stated.chain(brought.map(|it| it.1)).peekable();
        told && all.peek().is_some() && all.all(|it| it.is_some_and(|it| it.assoc == Assoc::Right))
    });
    // (no other operator has the part, and neither an `open` nor a `use` line among the declarations brings one of the names: its fixity is not known here)
    let all = || (0..toks.len() as u32).map(TokIx);
    let names = all().flat_map(|t| text(t).split('.'));
    let alone = (names.filter(|it| with_its_part(it))).all(|it| ["∷", "◌∷◌"].contains(&it));
    let opened = (all().filter(|t| toks.kind(*t) == TokKind::Rw(Rw::Open))).any(|open| {
        let line = all()
            .skip(open.ix())
            .skip_while(|t| toks.kind(*t) != TokKind::Rw(Rw::Use));
        let mut list = line.take_while(|t| !toks.kind(*t).is_virtual());
        list.any(|t| text(t).ends_with("◌∷◌") || text(t).ends_with("[]"))
    });
    let late = (cst.uses_in_the_body().iter()).any(|it| brings(it, "◌∷◌") || brings(it, "[]"));
    (to_the_right && together && alone && !opened && !late).then_some(())?;
    let heads = cst.decls.iter().filter_map(|d| match d {
        Decl::Def { lhs, .. } => Some(*lhs),
        _ => None,
    });
    let heads: crate::hash::Set<ExprId> = heads.collect();
    // (what stands in parentheses, with the term around them and their place in it)
    let mut around: crate::hash::Map<ExprId, _> = Default::default();
    let whole = super::brackets::whole_terms(cst);
    let (begin_clauses, stay_last) = super::brackets::kept_in_place(cst);
    for (id, term) in (0..).map(ExprId).zip(cst.exprs()) {
        let Expr::Seq(items) = term else { continue };
        for (k, item) in items.iter().enumerate() {
            if let Item::Paren { inner, .. } = item {
                around.insert(*inner, (id, &items[..], k));
            }
        }
    }
    // (the outer first, so that its elements, by their first tokens, count as whole terms)
    let mut listed = crate::hash::Set::new();
    // (what each token becomes, and the tokens that get a `[` before them)
    let mut new = Vec::from_iter(toks.toks.iter().copied().map(Some));
    let mut opens = crate::hash::Map::<_, _>::default();
    for id in (0..cst.exprs().len() as u32).rev().map(ExprId) {
        let Expr::Seq(items) = cst.expr(id) else {
            continue;
        };
        let is =
            |it: &Item, word: &str| matches!(it, Item::Name(t) if toks.written(src, *t) == word);
        let [.., sign, nil] = &items[..] else {
            continue;
        };
        let elements = Vec::from_iter(items.split(|it| is(it, "∷")));
        let (first, last) = cst.expr_toks(id);
        // (of several pairs of parentheses the outermost)
        let mut place = around.get(&id);
        while let Some(outer) = place
            .filter(|it| it.1.len() == 1)
            .and_then(|it| around.get(&it.0))
        {
            place = Some(outer);
        }
        let stay = |&(term, items, k): &(ExprId, &[Item], usize)| {
            let (open, close) = cst.item_toks(&items[k]);
            let at = (items, k, whole.contains_key(&term));
            !(listed.contains(&open) || words.bare_list((src, toks, cst), at, elements.len() - 1))
                || begin_clauses.contains(&open)
                || stay_last.contains(&close)
        };
        let plain = |it: &Item| match it {
            Item::Name(t) => {
                let word = text(*t);
                is(it, "∷") || !(reserved.contains(word) || has_a_hole(word) || word == "←")
            }
            Item::Times(_) | Item::SigmaBinder { .. } | Item::Sys(_) | Item::CofBrack { .. } => {
                false
            }
            Item::QName(t) => {
                !may_begin_one(brought.unwrap_or_default(), text(*t))
                    || elements
                        .iter()
                        .any(|all| matches!(all, [one] if std::ptr::eq(one, it)))
            }
            _ => true,
        };
        // (behind `:` or before `→` it could be read as a face)
        let beside = |t: u32, word| toks.kind(TokIx(t)) == TokKind::Rw(word);
        let nil = super::brackets::inside(cst, nil);
        if !(is(sign, "∷") && is(nil, "[]"))
            || heads.contains(&id)
            || elements.iter().any(|it| it.is_empty())
            || !items.iter().all(plain)
            || place.is_some_and(stay)
            || beside(first.0 - 1, Rw::Colon)
            || beside(last.0 + 1, Rw::Arrow)
            || (first.0..last.0).any(|k| toks.kind(TokIx(k)).is_virtual())
            || !no_comment_between(toks, first.0, last.0)
        {
            continue;
        }
        let alone = elements.iter().filter(|it| it.len() == 1);
        listed.extend(alone.map(|it| cst.item_toks(&it[0]).0));
        for it in items.iter().filter(|it| is(it, "∷")) {
            let t = cst.item_toks(it).0;
            new[t.ix()] = Some(Token {
                kind: TokKind::Comma,
                ..*toks.get(t)
            });
        }
        let (sign, nil) = (cst.item_toks(sign).0, toks.span(cst.item_toks(nil).0));
        let between = nil.start as usize + 1;
        opens.insert(first, Span::new(nil.start as usize, between));
        new[sign.ix()..last.ix()].fill(None);
        new[last.ix()] = Some(Token {
            kind: TokKind::Rw(Rw::RBrack),
            span: Span::new(between, nil.end as usize),
            leading: (toks.get(sign).leading.0, toks.get(last).leading.1),
            ..*toks.get(last)
        });
    }
    (!opens.is_empty()).then_some(())?;
    let mut out = toks.clone();
    out.toks.clear();
    for (t, tok) in all().zip(new) {
        let Some(mut tok) = tok else { continue };
        if let Some(&span) = opens.get(&t) {
            let end = tok.leading.1;
            out.toks.push(Token {
                kind: TokKind::Rw(Rw::LBrack),
                span,
                trailing: (end, end),
                ..tok
            });
            tok.leading.0 = end;
        }
        out.toks.push(tok);
    }
    Some(out)
}
