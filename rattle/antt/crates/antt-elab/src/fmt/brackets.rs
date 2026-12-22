// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tokens that a text does not need (spec §7.5): parentheses round a λ, a `let`, an `unfold` or a `do` block that ends its term, round a whole term, a list or one word, and doubled ones; and
//! what [`super::binders`] finds.

use super::binders::no_comment_between;
use crate::cst::{
    Binder, ConDecl, Cst, Decl, Expr, ExprId, FieldDecl, Item, LamBinder, Stmt, TypedBinder,
};
use crate::hash::{Map, Set, TextSet};
use crate::session::operators::{Operator, may_begin_one};
use crate::token::{Rw, TokIx, TokKind, Token, Tokens, Trivium};
use antt_text::atoms;

/// `toks` without those tokens, and its tree. `None`: nothing was removed.
pub(crate) fn without_the_needless(
    src: &str,
    toks: &Tokens,
    (cst, brought): (&Cst, &[Operator]),
    stack: antt_terms::StackBudget,
) -> Option<(Tokens, Cst)> {
    let words = Words::of(src, toks, cst);
    let mut done: Option<(Tokens, Cst)> = None;
    // (what goes can leave more to go)
    loop {
        let (toks, cst) = done.as_ref().map_or((toks, cst), |it| (&it.0, &it.1));
        let mut goes = needless(src, toks, (cst, brought), &words);
        if !goes.contains(&true) {
            goes = super::binders::needless(src, toks, cst, &words.tactics);
        }
        let fewer = goes.contains(&true).then(|| without(toks, &goes));
        // (a round whose result does not parse is dropped)
        match fewer.and_then(|it| Some((crate::parse::parse(src, &it, stack).ok()?, it))) {
            Some((tree, fewer)) => done = Some((fewer, tree)),
            None => return done,
        }
    }
}

/// What the text alone tells of a name that stands in parentheses.
pub(super) struct Words<'s> {
    /// It may be a part of an operator or a word of a tactic's call, which parentheses turn into a plain name. `None`: any name may, since a glob or an `open … use *` brings operators unseen.
    pub reserved: Option<TextSet<&'s str>>,
    /// It may be a tactic, which at the head of an application would take what follows it.
    pub imported: TextSet<&'s str>,
    /// the prelude's tactics, also under the names that the file gives them
    tactics: TextSet<&'s str>,
}

impl<'s> Words<'s> {
    pub(super) fn of(src: &'s str, toks: &'s Tokens, cst: &Cst) -> Words<'s> {
        let names = (0..toks.len() as u32).map(|k| toks.text(src, TokIx(k)));
        let names = names.chain(crate::session::PRIM_SRC.split_whitespace());
        let operators = (names.flat_map(|it| it.split('.'))).filter(|it| atoms::has_a_hole(it));
        let mut reserved: TextSet<&str> = operators.flat_map(atoms::atoms).collect();
        let mut tactics = TextSet::default();
        for (name, tactic) in crate::session::prim_tactics() {
            let places = tactic.shapes().iter().flat_map(|shape| shape.places);
            reserved.extend(places.filter_map(|place| match place {
                crate::tactic::Place::Word(word) => Some(*word),
                _ => None,
            }));
            reserved.extend(tactic.options().iter().map(|it| it.word));
            tactics.insert(name);
        }
        let leaves = [cst.uses(), cst.uses_in_the_body()].concat();
        let last = |t| toks.text(src, t).rsplit('.').next().expect("a name");
        let renamed = leaves.iter().filter(|it| tactics.contains(last(it.path)));
        let renamed = Vec::from_iter(renamed.map(|it| last(it.local())));
        tactics.extend(renamed);
        let a_star = (toks.toks.windows(2))
            .any(|it| it[0].kind == TokKind::Rw(Rw::Use) && it[1].span.text(src) == "*");
        let unseen = a_star || leaves.iter().any(|it| it.glob(src, toks));
        Words {
            reserved: (!unseen).then_some(reserved),
            imported: leaves.iter().map(|it| last(it.local())).collect(),
            tactics,
        }
    }

    /// Whether a list of so many `elements` means the same without the parentheses that are the `k`th of `items`. `whole`: those stand where the grammar reads a whole term.
    pub(super) fn bare_list(
        &self,
        (src, toks, cst): (&str, &Tokens, &Cst),
        (items, k, whole): (&[Item], usize, bool),
        elements: usize,
    ) -> bool {
        let text = |it: &Item| toks.text(src, cst.item_toks(it).0);
        let a_tactic = |it| (self.tactics).contains(text(it).rsplit('.').next().expect("a name"));
        let (open, close) = cst.item_toks(&items[k]);
        let beside = |t: u32, word| toks.kind(TokIx(t)) == TokKind::Rw(word);
        // (a list of one can be a face where a binder can stand)
        let no_face = match k {
            0 => whole && items.len() == 1 && !beside(open.0 - 1, Rw::Colon),
            _ => match (&items[0], inside(cst, &items[0])) {
                (Item::Name(_) | Item::QName(_), _) => true,
                (_, word @ Item::Name(_)) => self.may_stand_bare((word, text(word)), false, None),
                _ => false,
            },
        };
        let held = |it: &Item| matches!(it, Item::Proj(_) | Item::Levels { .. }) || text(it) == "←";
        (elements > 1 || no_face && !beside(close.0 + 1, Rw::Arrow))
            && !items.get(k + 1).is_some_and(held)
            && !items[..k].iter().any(a_tactic)
    }

    fn may_be_a_tactic(&self, name: &str) -> bool {
        let last = name.rsplit('.').next().expect("a name");
        last != name || self.imported.contains(name) || self.tactics.contains(name)
    }

    /// Whether `word` means the same without parentheses. `ends`: nothing follows that a tactic could take. `before`: the item in front of it, with its first token.
    fn may_stand_bare(
        &self,
        (word, text): (&Item, &str),
        ends: bool,
        before: Option<(&Item, &str)>,
    ) -> bool {
        let reserved = |it| (self.reserved.as_ref()).is_none_or(|set| set.contains(it));
        let plain = |name| !atoms::has_a_hole(name) && !reserved(name) && name != "←";
        let an_argument = before.is_some_and(|(it, first)| match it {
            Item::Name(_) => plain(first),
            Item::Times(_) | Item::SigmaBinder { .. } | Item::Sys(_) => false,
            _ => true,
        });
        match word {
            Item::Name(_) => {
                let takes = self.imported.contains(text) || self.tactics.contains(text);
                plain(text) && (ends || an_argument || !takes)
            }
            Item::QName(_) => (ends || an_argument) && !atoms::has_a_hole(text),
            // (behind an option's word it would be the option's number)
            Item::Numeral(_) => !before.is_some_and(|it| reserved(it.1)),
            Item::Text(_) | Item::Underscore(_) | Item::I(_) | Item::F(_) => true,
            Item::Syntax { .. } => true,
            _ => false,
        }
    }
}

/// The terms that stand where the grammar reads a whole term, each with whether it may be an arrow there. (In a pattern `(x → h)` is no arrow.)
pub(super) fn whole_terms(cst: &Cst) -> Map<ExprId, bool> {
    let mut whole = Map::default();
    let typed = |all: &mut dyn Iterator<Item = &TypedBinder>, whole: &mut Map<_, _>| {
        whole.extend(all.map(|it| (it.ty, true)));
    };
    fn of_a_telescope(it: &Binder) -> Option<&TypedBinder> {
        match it {
            Binder::Typed(it) | Binder::Implicit(it) => Some(it),
            Binder::Cof { .. } => None,
        }
    }
    for d in &cst.decls {
        match d {
            Decl::Sig { ty: it, .. } | Decl::Def { body: it, .. } => _ = whole.insert(*it, true),
            Decl::Data(data) => {
                typed(
                    &mut data.params.iter().filter_map(of_a_telescope),
                    &mut whole,
                );
                whole.extend(data.cons.items.iter().filter_map(|it| match it {
                    ConDecl::Con { ty, .. } => Some((*ty, true)),
                    ConDecl::Fixity(_) => None,
                }));
                whole.insert(data.ty, true);
            }
            Decl::Record(record) => {
                typed(
                    &mut record.params.iter().filter_map(of_a_telescope),
                    &mut whole,
                );
                whole.extend(record.fields.items.iter().filter_map(|it| match it {
                    FieldDecl::Field { ty, .. } => Some((*ty, true)),
                    FieldDecl::Fixity(_) => None,
                }));
                whole.insert(record.ty, true);
            }
            Decl::Module { params, .. } => {
                typed(&mut params.iter().filter_map(of_a_telescope), &mut whole)
            }
            _ => {}
        }
    }
    for term in cst.exprs() {
        let mut terms = Vec::new();
        match term {
            Expr::Lam { binders, body, .. } => {
                terms.push(*body);
                terms.extend(binders.iter().filter_map(|it| match it {
                    LamBinder::Typed(it) => Some(it.ty),
                    _ => None,
                }));
            }
            Expr::Let { ty, val, body, .. } => {
                terms.extend([*val, *body].into_iter().chain(ty.map(|it| it.1)))
            }
            Expr::Unfold { body, .. } | Expr::Arrow { cod: body, .. } => terms.push(*body),
            Expr::Pi { binders, cod, .. } => {
                terms.push(*cod);
                terms.extend(binders.iter().filter_map(of_a_telescope).map(|it| it.ty));
            }
            Expr::Do(block) => terms.extend(block.items.iter().flat_map(|it| match it {
                Stmt::Bind { val, .. } | Stmt::Expr(val) => vec![*val],
                Stmt::Let { ty, val, .. } => {
                    Vec::from_iter(ty.map(|it| it.1).into_iter().chain([*val]))
                }
            })),
            Expr::Seq(items) => {
                for item in items {
                    match item {
                        Item::Tuple { elems, .. } | Item::List { elems, .. } => {
                            whole.extend(elems.iter().map(|it| (*it, false)))
                        }
                        Item::NamedArg { val, .. } => _ = whole.insert(*val, false),
                        Item::RecordLit { fields, .. } | Item::RecordUpdate { fields, .. } => {
                            whole.extend(fields.iter().map(|it| (it.val, false)))
                        }
                        Item::RecTy { fields, .. } => terms.extend(fields.iter().map(|it| it.val)),
                        Item::SigmaBinder { binder, .. } => terms.push(binder.ty),
                        Item::Sys(sys) => terms.extend(sys.faces.iter().map(|it| it.body)),
                        Item::Coe { line, .. } => terms.push(line.body),
                        Item::Hcom { tubes, .. } => {
                            terms.extend(tubes.tubes.iter().map(|it| it.body))
                        }
                        Item::Com { line, tubes, .. } => {
                            terms.extend(tubes.tubes.iter().map(|it| it.body).chain([line.body]))
                        }
                        Item::Elim { cases, .. } => {
                            terms.extend(cases.cases.iter().map(|it| it.body));
                            whole.extend(cases.cases.iter().map(|it| (it.lhs, false)));
                        }
                        _ => {}
                    }
                }
            }
        }
        whole.extend(terms.into_iter().map(|it| (it, true)));
    }
    whole
}

/// The one item inside all the parentheses of `item`, or `item`.
pub(super) fn inside<'c>(cst: &'c Cst, mut item: &'c Item) -> &'c Item {
    while let Item::Paren { inner, .. } = item
        && let Expr::Seq(items) = cst.expr(*inner)
        && let [one] = &items[..]
    {
        item = one;
    }
    item
}

/// The tokens that begin a clause, and those that end what a `ruleset`, an applied `use` or an update reads: parentheses stay there.
pub(super) fn kept_in_place(cst: &Cst) -> (Set<TokIx>, Set<TokIx>) {
    let heads = cst.decls.iter().filter_map(|d| match d {
        Decl::Def { lhs, .. } => Some(cst.expr_toks(*lhs).0),
        _ => None,
    });
    let keeps_its_last = |d: &Decl| match d {
        Decl::Ruleset { list, .. } => Some(*list),
        Decl::Use(line) => Some(line.applied.as_ref()?.whole),
        _ => None,
    };
    let updated = cst.exprs().iter().flat_map(|term| match term {
        Expr::Seq(items) => &items[..],
        _ => &[],
    });
    let updated = updated.filter_map(|item| match item {
        Item::RecordUpdate { of, .. } => Some(*of),
        _ => None,
    });
    let stay = cst.decls.iter().filter_map(keeps_its_last).chain(updated);
    (heads.collect(), stay.map(|e| cst.expr_toks(e).1).collect())
}

/// Of each token, whether it is a parenthesis that can go.
fn needless(
    src: &str,
    toks: &Tokens,
    (cst, brought): (&Cst, &[Operator]),
    words: &Words<'_>,
) -> Vec<bool> {
    use TokKind::{Comma, Eof, LBrace, Semi, VClose, VSep};
    let kind = |k: usize| toks.toks[k].kind;
    let (heads, stay) = kept_in_place(cst);
    let mut needless = vec![false; toks.len()];
    // the last tokens of the statements that another follows
    let mut followed = vec![false; toks.len()];
    for term in cst.exprs() {
        if let Expr::Do(block) = term {
            let earlier = &block.items[..block.items.len() - 1];
            (earlier.iter()).for_each(|it| followed[cst.stmt_toks(it).1.ix()] = true);
        }
    }
    // the words of the blocks of several statements, and the braces of updates
    let mut marked = vec![false; toks.len()];
    let whole = whole_terms(cst);
    let quiet = |open: TokIx, close: TokIx| {
        no_comment_between(toks, open.0, open.0 + 1)
            && no_comment_between(toks, close.0 - 1, close.0)
    };
    for (id, term) in (0..).map(ExprId).zip(cst.exprs()) {
        if let Expr::Do(block) = term {
            marked[block.kw.ix()] = block.items.len() > 1;
        }
        let Expr::Seq(items) = term else { continue };
        let whole = whole.get(&id).copied();
        for (k, item) in items.iter().enumerate() {
            let &Item::Paren { open, inner, close } = item else {
                continue;
            };
            let Expr::Seq(inside) = cst.expr(inner) else {
                continue;
            };
            let text = |it: &Item| toks.text(src, cst.item_toks(it).0);
            let begins_one =
                |it: &Item| matches!(it, Item::QName(_)) && may_begin_one(brought, text(it));
            let an_option = |it: &[Item]| {
                matches!(it, [word @ Item::Name(_), Item::Numeral(_)]
                    if crate::elab::forms::is_an_options_word(text(word)))
            };
            let ends = k + 1 == items.len() && (k > 0 || whole.is_some());
            let next = items.get(k + 1);
            // (a projection and levels are read with the word before them, and an arrow would make it a statement's binder)
            let held = matches!(next, Some(Item::Proj(_) | Item::Levels { .. }))
                || next.is_some_and(|it| text(it) == "←");
            let goes = match inside[..] {
                // (of two pairs the inner one, if a projection touches the outer)
                [Item::Paren { open, close, .. }] if matches!(next, Some(Item::Proj(_))) => {
                    Some((open, close))
                }
                [Item::Paren { open: its, .. }] => {
                    (!needless[its.ix()] && !held).then_some((open, close))
                }
                [Item::List { ref elems, .. }] => {
                    let at = (&items[..], k, whole.is_some());
                    (words.bare_list((src, toks, cst), at, elems.len())).then_some((open, close))
                }
                // (bare, it could be a later part of an operator that a dotted name began)
                [Item::Name(_)] if items[..k].iter().any(begins_one) => None,
                // (bare, a tactic could be meant to have the option that follows)
                [ref word @ (Item::Name(_) | Item::QName(_))]
                    if words.may_be_a_tactic(text(word))
                        && items[k + 1..].windows(2).take(2).any(an_option) =>
                {
                    None
                }
                [ref word] if !held => {
                    let before = k.checked_sub(1).map(|k| (&items[k], text(&items[k])));
                    (words.may_stand_bare((word, text(word)), ends, before))
                        .then_some((open, close))
                }
                _ => None,
            };
            let may = |(open, close): &(TokIx, TokIx)| {
                quiet(*open, *close) && !heads.contains(open) && !stay.contains(close)
            };
            if let Some((open, close)) = goes.filter(may) {
                (needless[open.ix()], needless[close.ix()]) = (true, true);
            }
        }
        for item in items {
            if let Item::RecordUpdate { open, .. } = item {
                marked[open.ix()] = true;
            }
        }
        let Some(&Item::Paren { open, inner, close }) = items.last() else {
            continue;
        };
        let whole = whole.filter(|_| items.len() == 1 && quiet(open, close));
        let a_block = || (0..close.ix()).rfind(|&k| !needless[k]).map(kind) == Some(VClose);
        let ends = match kind(close.ix() + 1) {
            // (behind a bare block these need a line of their own)
            TokKind::Rw(Rw::In) => !a_block(),
            Semi | VSep if followed[close.ix()] => !a_block(),
            TokKind::Rw(Rw::Eq | Rw::MapsTo) => whole.is_some() && !a_block(),
            Comma | Semi | VSep | VClose | Eof | TokKind::Rw(Rw::Bar | Rw::Where) => true,
            next => next.closes_bracket(),
        };
        // (bare, it would make what stands before it a statement's binder)
        let has_an_arrow = |e| match cst.expr(e) {
            Expr::Seq(items) => (items.iter()).any(|it| toks.text(src, cst.item_toks(it).0) == "←"),
            _ => false,
        };
        let reaches_right = match cst.expr(inner) {
            // (one name goes by `words`; a bare restriction behind dimensions makes an extension type, and a bare `[ x ]` may be a face)
            Expr::Seq(inside) => {
                whole.is_some()
                    && !matches!(
                        inside[..],
                        [Item::Name(_) | Item::List { .. }] | [.., Item::Sys(_)]
                    )
                    && !has_an_arrow(inner)
            }
            Expr::Arrow { dom, .. } => whole == Some(true) && !has_an_arrow(*dom),
            Expr::Pi { .. } => whole == Some(true),
            _ => true,
        };
        // (second in a statement it would be the statement's arrow)
        let an_arrow = toks.text(src, TokIx(open.0 + 2)) == "←";
        let goes = ends && reaches_right && !an_arrow && !stay.contains(&close);
        needless[open.ix()] |= goes;
        needless[close.ix()] |= goes;
    }
    let of_a_record =
        |k: usize| marked[k] || (kind(k) == LBrace && kind(k - 1) == TokKind::Rw(Rw::Record));
    let a_comment = |all: &[Trivium]| all.iter().any(|it| matches!(it, Trivium::Comment(_)));
    // the open brackets, each with whether it, or what is around it once it goes, is a record's; and whether a comment trails the last token that stays
    let (mut around, mut trailed) = (Vec::new(), false);
    for k in (0..toks.len()).filter(|&k| !kind(k).is_virtual()) {
        let t = TokIx(k as u32);
        let trails = a_comment(toks.trailing(t));
        if kind(k).opens_bracket() {
            let outside = around.last().is_some_and(|it: &(usize, bool)| it.1);
            around.push((k, of_a_record(k) || needless[k] && outside));
        } else if kind(k).closes_bracket() {
            let (open, _) = around.pop().expect("the text has parsed");
            // (a comment could come to stand with what follows; one behind a closer is written behind its separator)
            let next = k + 1 + (k + 1..).take_while(|&k| kind(k) == VClose).count();
            let parted = matches!(kind(next), Comma | Semi);
            let behind = trails || parted && a_comment(toks.trailing(TokIx(next as u32)));
            needless[open] &= !(a_comment(toks.leading(t)) || trailed && behind);
            needless[k] = needless[open];
        } else if let Some((open, braced)) = around.last_mut().filter(|it| marked[k] && it.1) {
            // (right in a record's braces a `;` would end the block)
            *braced = !needless[*open];
            needless[*open] = false;
        }
        trailed = trails || (needless[k] && trailed);
    }
    needless
}

/// What trails a closer that goes trails the token before it. So does what trails an opener on that token's line; else it leads the next token.
fn without(toks: &Tokens, needless: &[bool]) -> Tokens {
    let mut fewer = toks.clone();
    fewer.toks.clear();
    // the last token that is written, and the opener whose trivia and place the next one takes over
    let (mut before, mut opener): (Option<usize>, Option<Token>) = (None, None);
    for (&tok, &goes) in toks.toks.iter().zip(needless) {
        let mut tok = tok;
        if goes {
            let last = before.map(|k| &mut fewer.toks[k]);
            if tok.kind == TokKind::LParen {
                let parts = |it: &Token| matches!(it.kind, TokKind::Comma | TokKind::Semi);
                let beside =
                    |it: &&mut Token| it.line == tok.line && opener.is_none() && !parts(it);
                if let Some(last) = last.filter(beside) {
                    last.trailing.1 = tok.trailing.1;
                    tok.leading.0 = tok.trailing.1;
                }
                opener = opener.or(Some(tok));
            } else if let Some(last) = last.filter(|_| tok.trailing.0 < tok.trailing.1) {
                last.trailing = tok.trailing;
            }
            continue;
        }
        if !tok.kind.is_virtual() {
            if let Some(opener) = opener.take() {
                tok.leading.0 = opener.leading.0;
                tok.col = if opener.line == tok.line {
                    opener.col
                } else {
                    tok.col
                };
            }
            before = Some(fewer.toks.len());
        }
        fewer.toks.push(tok);
    }
    fewer
}
