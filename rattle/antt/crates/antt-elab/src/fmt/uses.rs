// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One form for the header's `use` lines: a flat line for each path, the lines and their names sorted (spec §7.5). It is for lines whose order the checker does not go by.

use crate::cst::{Cst, Decl, FieldDecl, UseDecl, UseLeaf, UseTree, UsingItem, UsingList};
use crate::hash::{TextMap, TextSet};
use crate::span::Span;
use crate::token::{Rw, TokIx, TokKind, Token, Tokens, Trivium};
use std::collections::BTreeMap;

/// A text with some stretches written otherwise.
pub(crate) struct Rewritten {
    pub(crate) text: String,
    /// what was replaced, each with the place of what stands for it in `text`
    edits: Vec<(Span, Span)>,
}

impl Rewritten {
    /// Whether `new`, the tokens of `text`, are those of the old text where nothing was replaced, in the same blocks. (But for the empty block of a `where` that was added.)
    pub(crate) fn keeps_the_rest(&self, (src, old): (&str, &Tokens), new: &Tokens) -> bool {
        let rest = |text, toks: &Tokens, side: fn(&(Span, Span)) -> Span| {
            let replaced = |t: &Token| {
                let k = (self.edits).partition_point(|it| side(it).end <= t.span.start);
                (self.edits.get(k)).is_some_and(|it| side(it).start < t.span.end)
            };
            let added = |t: &Token| t.kind == TokKind::Rw(Rw::Where) && replaced(t);
            let stays = |&(k, t): &(usize, &Token)| match t.kind.is_virtual() {
                true => !toks.toks[k.saturating_sub(2)..k].iter().any(added),
                false => !replaced(t),
            };
            let all = toks.toks.iter().enumerate().filter(stays);
            Vec::from_iter(all.map(|(_, t)| (t.kind, t.span.text(text))))
        };
        rest(src, old, |it| it.0) == rest(&self.text, new, |it| it.1)
    }

    /// Where `at`, a place in `text`, came from.
    pub(crate) fn back(&self, at: Span) -> Span {
        let before = self.edits.partition_point(|(_, new)| new.start <= at.start);
        match before.checked_sub(1).map(|k| self.edits[k]) {
            None => at,
            Some((old, new)) if at.start < new.end => old,
            Some((old, new)) => Span {
                start: at.start - new.end + old.end,
                end: at.end - new.end + old.end,
            },
        }
    }
}

/// `src` with its imports in the forms `from a.b use c`, `use a.b t` and `open r use c`, in place, comments kept, and `mod` for `module` (on the file's own line only if `own`, the module's
/// last name, is given). A line stays if an inner group is empty or brings syntax, or its arguments need the parentheses.
// TODO: delete this once every file has the new forms
pub(crate) fn with_no_brackets(
    src: &str,
    toks: &Tokens,
    cst: &Cst,
    own: Option<&str>,
) -> Rewritten {
    let mut edits = Vec::new();
    for list in lists_of_opens(cst).filter(|it| it.open != it.kw) {
        edits.push(gone(src, toks.span(list.open)));
        edits.extend(without_the_closer(src, toks, list.close));
        let mut first =
            Vec::from_iter((list.items.iter()).map(|it| *it.under.first().unwrap_or(&it.name)));
        first.dedup();
        let stars = first.into_iter().filter(|t| toks.written(src, *t) == "*");
        edits.extend(stars.map(|t| (toks.span(t), "«*»".to_string())));
    }
    for d in &cst.decls {
        match d {
            Decl::Use(line) => edits.extend(in_its_new_form(src, toks, line).into_iter().flatten()),
            Decl::Module { kw, .. } if toks.kind(*kw) == TokKind::Rw(Rw::Mod) => {}
            Decl::Module { kw, body, .. } if d.is_the_module_line() => {
                let Some(own) = own.map(crate::names::written) else {
                    continue;
                };
                let end = toks.span(TokIx(body.kw.0 - 1)).end as usize;
                edits.push((toks.span(*kw), format!("mod {own}")));
                edits.push((Span::at(end), " where".to_string()));
            }
            Decl::Module { kw, .. } => edits.push((toks.span(*kw), "mod".to_string())),
            _ => {}
        }
    }
    edits.sort_by_key(|it| (it.0.start, it.0.end));
    let (mut text, mut made, mut from) = (String::new(), Vec::new(), 0);
    for (at, new) in edits {
        let (start, end) = (from.max(at.start as usize), from.max(at.end as usize));
        // (two brackets that touch leave one space)
        let spaced = start == from && from > 0 && text.ends_with(' ');
        text += &src[from..start];
        let begins = text.len();
        text += if new == " " && spaced { "" } else { &new };
        // (right behind a name `--` begins no comment)
        if src[end..].starts_with("--") && !text.ends_with(char::is_whitespace) {
            text.push(' ');
        }
        made.push((Span::new(start, end), Span::new(begins, text.len())));
        from = end;
    }
    text += &src[from..];
    Rewritten { text, edits: made }
}

fn lists_of_opens(cst: &Cst) -> impl Iterator<Item = &UsingList> {
    cst.decls.iter().flat_map(|d| match d {
        Decl::Open(line) => vec![&line.using],
        Decl::Record(record) => {
            Vec::from_iter(record.fields.items.iter().filter_map(|f| match f {
                FieldDecl::Field { opened, .. } => opened.as_ref()?.list.as_ref(),
                FieldDecl::Fixity(_) => None,
            }))
        }
        _ => Vec::new(),
    })
}

/// What each import brings, line by line and whatever its form, and the comments.
pub(crate) fn brought_and_comments(src: &str, toks: &Tokens, cst: &Cst) -> Vec<String> {
    let text = |t: TokIx| toks.text(src, t);
    let leaf = |it: &UseLeaf| {
        let glob = it.glob(src, toks);
        let form = (it.syntax, it.rooted(src, toks), glob, it.groups.is_empty());
        (it.whole(src, toks), it.alias.map(text), form)
    };
    let lines = cst.decls.iter().filter_map(|d| {
        let Decl::Use(line) = d else { return None };
        let given =
            (line.applied.as_ref()).map(|it| (text(cst.expr_toks(it.whole).1), it.rest.is_some()));
        let ends = [line.leaves(false, false), line.empty_groups()];
        let ends = ends.map(|all| Vec::from_iter(all.iter().map(leaf)));
        Some(format!("{given:?} {ends:?}"))
    });
    let field = |it: &UsingItem| {
        let path = it.under.iter().chain([&it.name]).map(|t| text(*t));
        (Vec::from_iter(path), text(it.local()))
    };
    let lists = lists_of_opens(cst).map(|it| Vec::from_iter(it.items.iter().map(field)));
    let comments = toks.trivia.iter().filter_map(|it| match it {
        Trivium::Comment(at) => Some(at.text(src).to_string()),
        Trivium::Blank(_) => None,
    });
    (lines
        .chain(lists.map(|it| format!("{it:?}")))
        .chain(comments))
    .collect()
}

/// The edit that removes the bracket at `at`, with the spaces or the line that it leaves over.
fn gone(src: &str, at: Span) -> (Span, String) {
    let start = src[..at.start as usize].trim_end_matches(' ').len();
    let end = src.len() - src[at.end as usize..].trim_start_matches(' ').len();
    let heads = src[..start].ends_with('\n');
    let ends = end == src.len() || src[end..].starts_with('\n');
    let (start, new) = match (heads, ends) {
        (true, true) => (start - 1, ""),
        // (a closer may stand at its block's column: a space keeps the rest a continuation line)
        (true, false) if at.text(src).ends_with([')', '}']) => (at.start as usize, " "),
        (true, false) => (at.start as usize, ""),
        (false, false) if !src[end..].starts_with('}') => (start, " "),
        (false, _) => (start, ""),
    };
    (Span::new(start, end), new.to_string())
}

/// The edits that give `line` its new form, if it has one.
fn in_its_new_form(src: &str, toks: &Tokens, line: &UseDecl) -> Option<Vec<(Span, String)>> {
    let mut edits = Vec::new();
    let (mut put, mut go) = (Vec::<(TokIx, String)>::new(), Vec::new());
    let parenthesized = |it: &&crate::cst::Applied| toks.kind(it.open) == TokKind::LParen;
    if let Some(it) = line.applied.as_ref().filter(parenthesized) {
        if !it.fits_a_from_line(toks) {
            return None;
        }
        go.extend([it.open, it.close].map(|t| toks.span(t)));
    }
    let leaves = line.leaves(false, false);
    match &line.tree {
        _ if line.from.is_some() => return None,
        UseTree::Leaf { path, .. } if line.applied.is_none() => {
            let module = toks.written(src, *path).strip_suffix(".*")?;
            put.extend([(line.kw, "from".into()), (*path, format!("{module} use *"))]);
        }
        UseTree::Leaf { .. } => {}
        UseTree::Group { dot, open, .. } => {
            let inner = |it: &UseLeaf| it.syntax && it.groups.len() > 1;
            if leaves.iter().any(inner)
                || line.empty_groups().iter().any(|it| !it.groups.is_empty())
            {
                return None;
            }
            let word = if go.is_empty() { " use" } else { "use" };
            put.extend([(line.kw, "from".into()), (*dot, word.into())]);
            go.push(toks.span(*open));
        }
    }
    for leaf in leaves.iter().filter(|it| !it.groups.is_empty()) {
        let own = match toks.written(src, leaf.path) {
            "*" => "«*»",
            own => own,
        };
        let inner = leaf.groups[1..].iter().map(|t| toks.written(src, *t));
        put.push((leaf.path, Vec::from_iter(inner.chain([own])).join(".")));
    }
    for tree in &line.below {
        if let UseTree::Group { path, open, .. } = tree {
            go.push(toks.span(*path).join(toks.span(*open)));
        }
    }
    let changes = |(t, new): &(TokIx, String)| toks.written(src, *t) != new;
    edits.extend((put.into_iter().filter(changes)).map(|(t, new)| (toks.span(t), new)));
    edits.extend(go.into_iter().map(|at| gone(src, at)));
    for tree in line.below.iter().chain([&line.tree]) {
        if let UseTree::Group { close, .. } = tree {
            edits.extend(without_the_closer(src, toks, *close));
        }
    }
    Some(edits)
}

/// The edits that remove a list's closing brace, with the comma before it, and with the line's end before it if no comment stands there.
fn without_the_closer(src: &str, toks: &Tokens, close: TokIx) -> Vec<(Span, String)> {
    let before = TokIx(close.0 - 1);
    let comma = (toks.kind(before) == TokKind::Comma).then(|| (toks.span(before), String::new()));
    let brace = match super::binders::no_comment_between(toks, before.0, close.0) {
        true => {
            let (start, end) = (toks.span(before).end, toks.span(close).end);
            (Span { start, end }, String::new())
        }
        false => gone(src, toks.span(close)),
    };
    comma.into_iter().chain([brace]).collect()
}

/// `None`: the lines have that form. A line stays as and where it is if it applies a module or begins with a name that such a line brings, if it brings syntax, or has an empty group or a comment.
/// It parts the runs that are sorted, as a `mod` or `module` line does, and a comment that stands by itself.
pub(crate) fn in_one_form(src: &str, toks: &Tokens, cst: &Cst) -> Option<Rewritten> {
    // (each leaf with whether its line begins with `from`)
    let mut runs: Vec<(TokIx, TokIx, Vec<_>)> = Vec::new();
    let applied = names_of_applied_modules(src, toks, cst);
    cst.each_header_line(|public, unfoldable, d| {
        let Decl::Use(line) = d else { return };
        let (first, last) = with_its_marks(toks, line);
        let leaves = line.leaves(public, unfoldable);
        // (`T._` and `T.?x` have no flat form)
        let odd = |leaf: &UseLeaf| {
            let name = last_name(toks.text(src, leaf.path));
            leaf.syntax || name == "_" || name.starts_with('?')
        };
        if line.applied.is_some()
            || applied.contains(first_name(src, toks, line))
            || !line.empty_groups().is_empty()
            || leaves.iter().any(odd)
            || has_a_comment(src, toks, (first, last))
        {
            return;
        }
        let leaves = Vec::from_iter(leaves.into_iter().map(|it| (it, line.from.is_some())));
        let parts = |k| toks.kind(TokIx(k)) == TokKind::VSep;
        let follows = |run: &&mut (TokIx, TokIx, _)| {
            (run.1.0 + 1..first.0).all(parts) && !toks.leading(first).iter().any(is_a_comment)
        };
        match runs.last_mut().filter(follows) {
            Some(run) => {
                run.1 = last;
                run.2.extend(leaves);
            }
            None => runs.push((first, last, leaves)),
        }
    });
    let (mut text, mut edits, mut from) = (String::new(), Vec::new(), 0);
    for (first, last, leaves) in runs {
        let old = toks.span(first).join(toks.span(last));
        let words = |text: &str| {
            text.split_whitespace()
                .collect::<String>()
                .replace(",}", "}")
        };
        let written = words(old.text(src));
        // (a long path over thousands of groups would be written out for each)
        let path = |it: &UseLeaf| {
            it.groups
                .iter()
                .map(|t| toks.written(src, *t).len())
                .sum::<usize>()
        };
        let nested = (leaves.iter().map(|it| &it.0))
            .filter(|it| it.groups.len() > 1 || toks.kind(it.path) == TokKind::QName);
        if nested.map(path).sum::<usize>() > 32 * written.len() {
            continue;
        }
        let new = sorted(src, toks, &leaves);
        let a_blank = (first.0 + 1..=last.0).any(|k| !toks.leading(TokIx(k)).is_empty());
        if !a_blank && written == words(&new.concat()) {
            continue;
        }
        text += &src[from..old.start as usize];
        let start = text.len();
        let before = src[..old.start as usize].rsplit('\n').next().unwrap_or("");
        text += &new.join(&format!("\n{}", " ".repeat(before.chars().count())));
        edits.push((old, Span::new(start, text.len())));
        from = old.end as usize;
    }
    text += &src[from..];
    (!edits.is_empty()).then_some(Rewritten { text, edits })
}

fn first_name<'s>(src: &'s str, toks: &'s Tokens, line: &UseDecl) -> &'s str {
    antt_text::show::first_name(toks.text(src, line.tree.span_tokens().0))
}

fn last_name(path: &str) -> &str {
    path.rsplit('.').next().expect("a path has a name")
}

/// The names that lines which apply a module bring, and those that lines bring which begin with one of them. The checker reads such lines in their order.
fn names_of_applied_modules<'s>(src: &'s str, toks: &'s Tokens, cst: &Cst) -> TextSet<&'s str> {
    let (mut behind, mut todo) = (TextMap::<&str, Vec<&str>>::default(), Vec::new());
    for d in &cst.decls {
        let Decl::Use(line) = d else { continue };
        let leaves = line.leaves(false, false);
        let names = leaves
            .iter()
            .map(|it| last_name(toks.text(src, it.local())));
        match line.applied {
            Some(_) => todo.extend(names),
            None => (behind.entry(first_name(src, toks, line)).or_default()).extend(names),
        }
    }
    let mut all = TextSet::default();
    while let Some(name) = todo.pop() {
        if all.insert(name) {
            todo.extend(behind.remove(name).into_iter().flatten());
        }
    }
    all
}

fn with_its_marks(toks: &Tokens, line: &UseDecl) -> (TokIx, TokIx) {
    let (mut first, last) = line.span_tokens();
    let a_mark = |k| matches!(toks.kind(TokIx(k)), TokKind::Rw(Rw::Pub | Rw::Unfoldable));
    while first.0 > 0 && a_mark(first.0 - 1) {
        first.0 -= 1;
    }
    (first, last)
}

fn is_a_comment(it: &Trivium) -> bool {
    matches!(it, Trivium::Comment(_))
}

/// Whether a comment stands in the line, behind it, indented below it, or right above it. (One that opens the file is the file's, up to a blank line.)
fn has_a_comment(src: &str, toks: &Tokens, (first, last): (TokIx, TokIx)) -> bool {
    let column = |at: u32| at as usize - src[..at as usize].rfind('\n').map_or(0, |it| it + 1);
    let next = (last.0 + 1..toks.len() as u32).map(TokIx);
    let next = next.into_iter().find(|k| !toks.kind(*k).is_virtual());
    let below = match next.and_then(|k| toks.leading(k).iter().find(|it| is_a_comment(it))) {
        Some(Trivium::Comment(at)) => column(at.start) > column(toks.span(first).start),
        _ => false,
    };
    let above = toks.leading(first);
    let opens_the_file = (0..first.0).all(|k| toks.kind(TokIx(k)).is_virtual())
        && (above.iter().skip_while(|it| !is_a_comment(it))).all(is_a_comment);
    below
        || above.last().is_some_and(is_a_comment) && !opens_the_file
        || (first.0..=last.0).map(TokIx).any(|k| {
            toks.trailing(k).iter().any(is_a_comment)
                || k > first && toks.leading(k).iter().any(is_a_comment)
        })
}

/// The lines that bring `leaves`: of one path the module's line, then its items', operators last, then its glob. They are ordered and told apart by the names as they are read, whatever escapes are written.
/// A leaf keeps the form of its line.
fn sorted(src: &str, toks: &Tokens, leaves: &[(UseLeaf, bool)]) -> Vec<String> {
    let mut lines = BTreeMap::<_, (String, bool, BTreeMap<_, String>)>::new();
    for (leaf, from) in leaves {
        let star = leaf.star_apart(src, toks);
        let parts = (leaf.groups.iter().chain([&leaf.path])).chain(&star);
        let written = Vec::from_iter(parts.map(|t| toks.written(src, *t))).join(".");
        let read = leaf.whole(src, toks);
        let alias = leaf.alias.map(|it| toks.text(src, it));
        let tail =
            (leaf.alias).map_or(String::new(), |it| format!(" as {}", toks.written(src, it)));
        let begins = [
            (leaf.unfoldable, "unfoldable "),
            (leaf.public, "pub "),
            (!from, "use "),
            (*from, "from "),
            (leaf.rooted(src, toks), "package."),
        ];
        let begins: String = begins.iter().filter(|it| it.0).map(|it| it.1).collect();
        let key = |path: &str, kind: u8, alias| {
            let names = Vec::from_iter(path.split('.').map(String::from));
            let marks = begins.len() - usize::from(*from);
            (names, kind, alias, marks, *from, begins.clone())
        };
        let above = |whole: &'_ str| whole.rsplit_once('.').map_or("", |it| it.0).to_string();
        let glob = leaf.glob(src, toks);
        if glob || leaf.groups.is_empty() {
            let key = match glob {
                true => key(&above(&read), 2, alias),
                false => key(&read, 0, alias),
            };
            let line = match from {
                true => format!("{begins}{} use *{tail}", above(&written)),
                false => format!("{begins}{written}{tail}"),
            };
            lines.entry(key).or_insert((line, *from, BTreeMap::new()));
            continue;
        }
        let name = last_name(&read);
        // (behind a dot it may have stood without the escape that it needs alone)
        let shown = match toks.written(src, leaf.path) {
            alone if !alone.contains('.') => alone.into(),
            _ if *from && name == "*" => "«*»".into(),
            _ => crate::names::written(name),
        };
        let head = format!("{begins}{}", above(&written));
        let line = lines.entry(key(&above(&read), 1, None));
        let line = line.or_insert((head, *from, BTreeMap::new()));
        let an_operator = antt_text::atoms::has_a_hole(name);
        (line.2.entry((an_operator, name.to_string(), alias))).or_insert(format!("{shown}{tail}"));
    }
    let line = |(head, from, items): (String, bool, BTreeMap<_, String>)| {
        let items = Vec::from_iter(items.into_values()).join(", ");
        match (items.is_empty(), from) {
            (true, _) => head,
            (false, true) => format!("{head} use {items}"),
            // (`{-` would open a comment)
            (false, false) => format!("{head}.{{ {items} }}"),
        }
    };
    lines.into_values().map(line).collect()
}
