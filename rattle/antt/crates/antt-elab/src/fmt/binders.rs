// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tokens between binders that a text does not need (spec §7.5): `(x : A) → (y : B) → C` is `(x : A) (y : B) → C`, `(x : A) (y : A)` is `(x y : A)`, and `λ x. λ y. e` is `λ x y. e`.

use crate::cst::{Binder, ConDecl, Cst, Decl, Expr, ExprId, LamBinder, TypedBinder};
use crate::hash::{Set, TextSet};
use crate::token::{Rw, TokIx, TokKind, Tokens, Trivium};

/// Whether no comment stands between the tokens `from` and `to`. (To which token in between one belongs can change with the layout.)
pub(super) fn no_comment_between(toks: &Tokens, from: u32, to: u32) -> bool {
    let behind = (from..to).flat_map(|k| toks.trailing(TokIx(k)));
    let before = (from + 1..=to).flat_map(|k| toks.leading(TokIx(k)));
    !(behind.chain(before)).any(|it| matches!(it, Trivium::Comment(_)))
}

fn parts_of(name: &str) -> impl Iterator<Item = &str> {
    name.split('.').flat_map(antt_text::atoms::atoms)
}

/// Of each token, whether it stands in the body of a clause that names its own function, or in one of a `mutual` block. What a recursive call leaves out is filled once for each written call, so one text
/// cannot serve two binders.
fn in_recursive_clauses(src: &str, toks: &Tokens, cst: &Cst) -> Vec<bool> {
    let mut marked = vec![false; toks.len()];
    let blocks = cst.decls.iter().filter_map(|d| match d {
        Decl::Mutual(block) => Some((&block.items, true)),
        Decl::Module { body, .. } | Decl::Def { wh: Some(body), .. } => Some((&body.items, false)),
        _ => None,
    });
    for (items, mutual) in blocks.chain([(&cst.file, false)]) {
        let mut name = "";
        for &d in items {
            let mut inner = cst.decl(d);
            while let Decl::Marked { inner: next, .. } = inner {
                inner = cst.decl(*next);
            }
            match inner {
                Decl::Sig { name: its, .. } => name = toks.text(src, *its),
                Decl::Def { eq, body, .. } => {
                    let (from, to) = (eq.ix(), cst.expr_toks(*body).1.ix());
                    // (a call may be written by a part, a section or a list)
                    let parts = |k| parts_of(toks.text(src, TokIx(k as u32)));
                    let names_it = |it| parts_of(name).any(|part| part == it);
                    let unseen = mutual || matches!(name, "◌∷◌" | "[]");
                    let words = (from..=to).filter(|k| toks.toks[*k].kind != TokKind::Comma);
                    if unseen || words.flat_map(parts).any(names_it) {
                        marked[from..=to].fill(true);
                    }
                }
                _ => {}
            }
        }
    }
    marked
}

/// Of each token, whether it is one of those. `tactics`: the names of tactics.
pub(super) fn needless(src: &str, toks: &Tokens, cst: &Cst, tactics: &TextSet<&str>) -> Vec<bool> {
    let mut goes = vec![false; toks.len()];
    let text = |t: TokIx| toks.text(src, t);
    let range = |(from, to): (TokIx, TokIx)| (from.0..=to.0).map(TokIx);
    let quiet = |from: TokIx, to: TokIx| no_comment_between(toks, from.0 - 1, to.0 + 1);
    let typed = |it: &'_ Binder| match it {
        Binder::Typed(it) | Binder::Implicit(it) => Some(it.clone()),
        Binder::Cof { .. } => None,
    };
    let a_dimension = |it: &TypedBinder| {
        // (or a use of syntax, which may stand for `𝕀`)
        let kinds = range(cst.expr_toks(it.ty)).map(|t| toks.kind(t));
        let mut kinds = kinds.filter(|it| !matches!(it, TokKind::LParen | TokKind::RParen));
        kinds.all(|it| {
            use TokKind::{SyntaxBody, SyntaxClose, SyntaxOpen};
            matches!(
                it,
                TokKind::Rw(Rw::I) | SyntaxOpen | SyntaxBody | SyntaxClose
            )
        })
    };
    // What a form binds, what would go between it and the next form of its kind, and its body.
    let form = |e: ExprId| match cst.expr(e) {
        Expr::Pi {
            binders,
            arrow,
            cod,
        } => {
            let names = binders.iter().filter_map(typed).flat_map(|it| it.names);
            Some((Vec::from_iter(names), *arrow, *cod))
        }
        Expr::Lam {
            binders, dot, body, ..
        } => {
            // (labels count too)
            let written = |from, to| {
                range((from, to))
                    .filter(|t| toks.kind(*t) == TokKind::Name)
                    .collect()
            };
            let names = binders.iter().flat_map(|it| match it {
                LamBinder::Name(t) | LamBinder::Underscore(t) => vec![*t],
                LamBinder::Typed(it) => it.names.clone(),
                LamBinder::Annotated {
                    open, colon: to, ..
                }
                | LamBinder::Implicit {
                    open, close: to, ..
                }
                | LamBinder::Tuple {
                    open, close: to, ..
                }
                | LamBinder::Record {
                    open, close: to, ..
                } => written(*open, *to),
            });
            Some((names.collect(), *dot, *body))
        }
        _ => None,
    };
    let mut joined = Set::<ExprId>::default();
    for first in (0..cst.exprs().len() as u32).rev().map(ExprId) {
        let Some((names, mut between, mut body)) = form(first).filter(|_| !joined.contains(&first))
        else {
            continue;
        };
        let (mut outer, mut bound): (_, TextSet<&str>) =
            (first, names.into_iter().map(text).collect());
        while let Some((names, its_end, its_body)) = form(body) {
            let also = match (cst.expr(outer), cst.expr(body)) {
                // (dimensions in one telescope make one extension type)
                (Expr::Pi { binders: these, .. }, Expr::Pi { binders: those, .. }) => {
                    match (these.last().and_then(typed), those.first().and_then(typed)) {
                        (Some(a), Some(b)) if !(a_dimension(&a) && a_dimension(&b)) => between,
                        _ => break,
                    }
                }
                (Expr::Lam { .. }, Expr::Lam { kw, .. }) => *kw,
                _ => break,
            };
            let twice = |t: &TokIx| text(*t) != "_" && bound.contains(text(*t));
            if names.iter().any(twice) || !quiet(between, also) {
                break;
            }
            (goes[between.ix()], goes[also.ix()]) = (true, true);
            bound.extend(names.into_iter().map(text));
            joined.insert(body);
            (outer, between, body) = (body, its_end, its_body);
        }
    }
    let of_declarations = cst.decls.iter().filter_map(|d| match d {
        Decl::Data(it) => Some(&it.params),
        Decl::Record(it) => Some(&it.params),
        Decl::Module { params, .. } => Some(params),
        _ => None,
    });
    let of_terms = cst.exprs().iter().filter_map(|term| match term {
        Expr::Pi { binders, .. } => Some(binders.iter().map(typed).collect()),
        // (not a λ's: a group's second name cannot wait for its type alone)
        _ => None,
    });
    let recursive = in_recursive_clauses(src, toks, cst);
    // (a section, or a block's constructor by its path, may leave its type to be found, once for each binder; only the scope tells a
    // section from an operator's name)
    let last = |t: TokIx| text(t).rsplit('.').next().expect("a name");
    let data = cst.decls.iter().flat_map(|d| match d {
        Decl::Data(it) => &it.cons.items[..],
        _ => &[],
    });
    let named = data.flat_map(|it| match it {
        ConDecl::Con { names, .. } => &names[..],
        ConDecl::Fixity(_) => &[],
    });
    let constructors: TextSet<&str> = named.map(|t| text(*t)).collect();
    let lists = of_declarations.map(|all| Vec::from_iter(all.iter().map(typed)));
    for list in lists.chain(of_terms) {
        let mut bound = TextSet::default();
        for pair in list.windows(2) {
            let [Some(a), Some(b)] = pair else {
                bound.clear();
                continue;
            };
            bound.extend(a.names.iter().map(|t| text(*t)));
            let [of_a, of_b] = [a, b].map(|it| range(cst.expr_toks(it.ty)));
            // (a tactic or an `unfold` in the second type sees the first binder)
            let plain = |t: TokIx| match toks.kind(t) {
                TokKind::Hole | TokKind::NamedHole | TokKind::HoleOpen | TokKind::SyntaxOpen => {
                    false
                }
                TokKind::Rw(Rw::Unfold) => false,
                TokKind::Name | TokKind::QName => {
                    !bound.contains(antt_text::show::first_name(text(t)))
                        && !antt_text::atoms::has_a_hole(last(t))
                        && (last(t) == text(t) || !constructors.contains(last(t)))
                        && !text(t)
                            .rsplit('.')
                            .next()
                            .is_some_and(|it| tactics.contains(it))
                }
                kind => !kind.is_virtual(),
            };
            let spelled = |t| super::in_its_one_spelling(src, toks, t);
            // (nor instance binders: a look-up in the second type may find the first)
            let joins = toks.kind(a.open) == toks.kind(b.open)
                && toks.kind(a.open) != TokKind::LInstance
                && !recursive[a.open.ix()]
                && of_a.clone().map(spelled).eq(of_b.clone().map(spelled))
                && of_b.clone().all(plain)
                // (the type could name these without writing them: by an operator's parts, or by a list)
                && !(a.names.iter()).any(|t| antt_text::atoms::has_a_hole(text(*t)) || text(*t) == "[]")
                && quiet(a.colon, b.open);
            match joins {
                true => range((a.colon, b.open)).for_each(|t| goes[t.ix()] = true),
                false => bound.clear(),
            }
        }
    }
    goes
}
