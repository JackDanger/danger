// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a term has at each position of a λ or an application, from antt's parser alone.

use std::collections::BTreeSet;
use std::ops::RangeInclusive;

use antt_elab::cst::Cst;
use antt_elab::cst::Decl;
use antt_elab::cst::Expr;
use antt_elab::cst::Item;
use antt_elab::cst::LamBinder;
use antt_elab::layout::layout;
use antt_elab::parse::parse;
use antt_elab::token::TokIx;
use antt_elab::token::lex;
use antt_terms::StackBudget;

use crate::outline::Names;
use crate::product::as_file;
use crate::product::may_spell;
use crate::stacks::on_large_stack;
use crate::term::Snippet;

/// The binders of a term that is one λ. A pattern or an implicit binder has the empty name, and any
/// other term has no binders.
pub fn binders(text: &str) -> Names {
    let file = as_file(text);
    on_large_stack(move |stack| {
        Names(read_binders(&file, stack).unwrap_or_default())
    })
}

/// For each use of the name `head`, the text of its argument at `index`, which is empty if it has none.
/// `a.m.f` counts as a use of `m.f`, but not of `f`. A term that doesn't parse has no uses.
/// The head `.f` stands for each name whose last part is `f`, wherever it is, and a term that doesn't
/// parse has one. A use then gives that name first, then `↦` if it ends a case's pattern or an item of
/// a tuple there. The head `f.` likewise stands for `f` and each name like `f.a` or `f-a`.
pub fn arguments(text: &str, head: &str, index: usize) -> Names {
    // This only saves parsing.
    if outer_part(head).is_none() && !may_spell(text, head) {
        return Names(Vec::new());
    }

    let (file, head) = (as_file(text), head.to_string());
    on_large_stack(move |stack| {
        let unread = || match outer_part(&head) {
            Some(part) => vec![part.to_string(), String::new(), String::new()],
            None => Vec::new(),
        };
        Names(read_arguments(&file, &head, index, stack).unwrap_or_else(unread))
    })
}

/// The `f` of `.f` or `f.`.
fn outer_part(head: &str) -> Option<&str> {
    head.strip_prefix('.').or(head.strip_suffix('.'))
}

/// Whether the left side of one of the term's cases has a `$name`, which it would then bind afresh. A term
/// that doesn't parse may have one.
pub(crate) fn has_dollar_pattern(snippet: &Snippet, stack: StackBudget) -> bool {
    let may_have = snippet.text.contains('$') && snippet.text.contains('↦');
    may_have && read_dollar_pattern(snippet, stack).unwrap_or(true)
}

fn read_dollar_pattern(snippet: &Snippet, stack: StackBudget) -> Option<bool> {
    let file = as_file(&(" ".repeat(snippet.column as usize) + &snippet.text));
    let tokens = layout(&file, lex(&file).ok()?).ok()?;
    let tree = parse(&file, &tokens, stack).ok()?;

    let in_patterns = patterns_in(&tree).into_iter().flatten();
    let mut words = in_patterns.map(|it| tokens.text(&file, TokIx(it)));
    Some(words.any(|word| word.len() > 1 && word.starts_with('$')))
}

fn read_binders(file: &str, stack: StackBudget) -> Option<Vec<String>> {
    let tokens = layout(file, lex(file).ok()?).ok()?;
    let tree = parse(file, &tokens, stack).ok()?;
    let spelling = |token: &TokIx| tokens.text(file, *token);

    let Decl::Def { body, .. } = tree.decl(*tree.file.first()?) else {
        return None;
    };
    let mut term = tree.expr(*body);
    while let Expr::Seq(items) = term
        && let [Item::Paren { inner, .. } | Item::Tail(inner)] = &items[..]
    {
        term = tree.expr(*inner);
    }

    let Expr::Lam { binders, .. } = term else {
        return None;
    };
    let names = binders.iter().flat_map(|binder| match binder {
        LamBinder::Name(name) | LamBinder::Underscore(name) => vec![spelling(name)],
        LamBinder::Typed(typed) => typed.names.iter().map(spelling).collect(),
        _ => vec![""],
    });
    Some(names.map(String::from).collect())
}

fn read_arguments(file: &str, head: &str, index: usize, stack: StackBudget) -> Option<Vec<String>> {
    let tokens = layout(file, lex(file).ok()?).ok()?;
    let tree = parse(file, &tokens, stack).ok()?;
    let span = |token: TokIx| Some(tokens.toks.get(token.0 as usize)?.span);

    // Anything but a name keeps its column, so that its lines still line up.
    let text_of = |item: &Item| {
        if let Item::Name(name) | Item::Underscore(name) = item {
            return Some(tokens.text(file, *name).to_string());
        }
        let (first, last) = tree.item_toks(item);
        let (before, text) = file
            .get(..span(last)?.end as usize)?
            .split_at_checked(span(first)?.start as usize)?;
        let column = before.chars().rev().take_while(|it| *it != '\n').count();
        Some(" ".repeat(column) + text)
    };

    let (part, longer) = (outer_part(head), format!(".{head}"));
    let is_head = |name: &str| match part {
        Some(first) if head.ends_with('.') => name.split(['.', '-']).next() == Some(first),
        Some(last) => name == last || name.ends_with(head),
        None => name == head || head.contains('.') && name.ends_with(&longer),
    };

    let patterns = patterns_in(&tree);
    let ends_a_pattern = |first: TokIx, last: TokIx| {
        let around = patterns.iter().find(|it| it.contains(&first.0));
        around.is_some_and(|pattern| {
            let mut after = (last.0 + 1..=*pattern.end()).map(|it| tokens.text(file, TokIx(it)));
            after.find(|it| *it != ")").is_none_or(|it| it == ",")
        })
    };

    let (mut found, mut heads) = (Vec::new(), BTreeSet::new());
    for expr in tree.exprs() {
        let Expr::Seq(items) = expr else { continue };
        let Some(end) = items.last().map(|it| tree.item_toks(it).1) else {
            continue;
        };

        // `f {l}` gives a level, and no argument.
        let mut rest = items
            .iter()
            .filter(|item| !matches!(item, Item::Levels { .. }));
        while let Some(item) = rest.next() {
            if let Item::Name(name) | Item::QName(name) = item
                && is_head(tokens.text(file, *name))
            {
                heads.insert(name.0);
                if part.is_some() {
                    let mark = if ends_a_pattern(*name, end) { "↦" } else { "" };
                    found.extend([tokens.text(file, *name), mark].map(String::from));
                }
                found.push(
                    rest.clone()
                        .nth(index)
                        .and_then(text_of)
                        .unwrap_or_default(),
                );
            }
        }
    }

    let all = 0..tokens.toks.len() as u32;
    let elsewhere = all.filter(|it| part.is_some() && !heads.contains(it));
    for name in elsewhere.map(|it| tokens.text(file, TokIx(it))) {
        if is_head(name) {
            found.extend([name, "", ""].map(String::from));
        }
    }
    Some(found)
}

/// The tokens of each case's left side.
fn patterns_in(tree: &Cst) -> Vec<RangeInclusive<u32>> {
    let mut found = Vec::new();
    for expr in tree.exprs() {
        let Expr::Seq(items) = expr else { continue };
        for item in items.iter() {
            if let Item::Elim { cases, .. } = item {
                let sides = cases.cases.iter().map(|it| tree.expr_toks(it.lhs));
                found.extend(sides.map(|(first, last)| first.0..=last.0));
            }
        }
    }
    found
}
