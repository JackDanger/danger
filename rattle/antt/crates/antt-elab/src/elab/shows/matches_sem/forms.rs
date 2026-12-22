// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words on an `elim` expression and on a recursive call, made from the text.

use crate::ast::{GlobalId, PatHead, Tm, TmRef};
use crate::elab::shows::error::{ElabError, ElabErrorKind as EK};
use crate::elab::shows::{Elab, KernelRef};
use crate::matter::scrutinee_in_case::Case;

/// How the file can write the constructor `g` in a pattern of the declaration at `place`, if it can ([`constructor_as_written`]).
pub(crate) fn constructor_to_write(
    seen: crate::elab::shows::seen::Seen<'_>,
    place: &crate::elab::shows::Place,
    g: GlobalId,
) -> Option<String> {
    let marks = std::cell::RefCell::new(Vec::new());
    let written = constructor_as_written(seen, place, g, &marks)
        .unwrap_or_else(|| crate::names::written(seen.row(g).name).into_owned());
    marks.borrow().is_empty().then_some(written)
}

/// `refusal`, of `motive`, with an aside if it is a mismatch in a λ that binds no more names than there are `indices`. (Not where the λ holds an `elim`, whose cases may bind the rest.)
#[cold]
#[inline(never)]
pub(crate) fn with_what_a_motive_binds(
    el: &Elab<'_>,
    motive: TmRef,
    indices: usize,
    mut refusal: ElabError,
) -> ElabError {
    let (mut binds, mut body) = (0, motive);
    while let Tm::Lam(binders, under) = el.ast.get(body) {
        (binds, body) = (binds + binders.len(), *under);
    }
    if (1..=indices).contains(&binds)
        && refusal.kind == EK::TypeMismatch
        && !super::scan::holds_an_elim(el.ast, body, &[])
    {
        refusal.message.adding(
            || Some(crate::matter::Added::AMotiveBindsTheIndicesFirst { indices }),
            |message| message.add_aside(&crate::matter::a_motive_binds_the_indices_first(indices)),
        );
    }
    refusal
}

/// How the constructor `g` is written in the clauses of the declaration at `place`. What a message proposes is there to be pasted, and a pattern is read
/// under the variables of the patterns before it. So a qualifier, or a bare name, that something of the declaration's own is spelled like, or that a reader takes for something of the declaration's or of the file's, is not written: the next
/// way to write the constructor counts, and for one of this module that is `D.c`, behind its data type. And a whole name whose first segment something nearer is spelled like is written behind `package.`. (A variable that the
/// proposed line takes from a constructor's field name is not seen here.) Where the answer is a mark, which nobody can write,
/// it is put on `marks` too. One bare word that is a part of the name of an operator in scope, `x` under `◌x◌`, would be read as the part: it stands in
/// parentheses, `(x)`, as in a printed term.
fn constructor_as_written(
    seen: crate::elab::shows::seen::Seen<'_>,
    place: &crate::elab::shows::Place,
    g: GlobalId,
    marks: &std::cell::RefCell<Vec<String>>,
) -> Option<String> {
    let written = constructor_by_a_name(seen, place, g, marks);
    let word = match &written {
        Some(written) => std::borrow::Cow::Borrowed(written.as_str()),
        None => crate::names::written(seen.row(g).name),
    };
    // (No part of an operator's name holds a `.`, a `◌` or a `‹`: of a path, an operator's own name or a mark the question is not asked, which saves a read.)
    match !word.contains(['.', antt_text::atoms::HOLE, '‹']) && seen.names_a_part_at(place, &word)
    {
        true => Some(format!("({word})")),
        false => written,
    }
}

/// [`constructor_as_written`], before the parentheses. `None`: by its own bare name.
fn constructor_by_a_name(
    seen: crate::elab::shows::seen::Seen<'_>,
    place: &crate::elab::shows::Place,
    g: GlobalId,
    marks: &std::cell::RefCell<Vec<String>>,
) -> Option<String> {
    let row = seen.row(g);
    let KernelRef::Con(c) = row.kernel else {
        return None;
    };
    let whole = &seen.data_read(c.data)?.con(c).name;
    // (The prelude's names are in scope unasked; one that something nearer is spelled like is written behind `Prim`. A module below `Prim`,
    // such as `Prim.Native.Nat`, is not the prelude.)
    if let Some(bare) =
        (whole.strip_prefix(crate::session::PRIM_PREFIX)).filter(|b| !b.contains('.'))
    {
        let hidden = seen.means_something_of_the_declaration(place, bare)
            || crate::elab::shows::own_item_named(seen, bare)
            || seen.header_brings(bare);
        return hidden.then(|| {
            match seen.hides_a_library(place, crate::session::PRIM_MODULE_NAME) {
                true => crate::names::written_behind_package(whole),
                false => crate::names::written(whole).into_owned(),
            }
        });
    }
    use antt_text::{copy::Referent, show::Spelling};
    if row.name.contains('.')
        && let Some(name) = seen.by_a_line(place, Referent::Con(c))
    {
        return Some(crate::names::written(&name).into_owned());
    }
    let first = |path: &str| path.split_once('.').map(|(first, _)| first.to_string());
    // (The first name of a way, or the whole of a bare one, must not be hidden where a pattern stands. A parameter of the blocks around the declaration hides a constructor
    // of its spelling, and so does a `where`-bound function above the function in its block. Every `where`-bound function of the declaration counts here, also one that the
    // pattern cannot see, which costs a longer print.)
    let hidden = |name: &str| seen.means_something_of_the_declaration(place, name);
    let free = |path: &&str| !hidden(&first(path).unwrap_or_else(|| path.to_string()));
    // (a path that begins with a library's name)
    let from_a_library = |path: &str| {
        let path = seen.by_the_mounts(path);
        match first(&path).is_some_and(|library| seen.hides_a_library(place, &library)) {
            true => crate::names::written_behind_package(&path),
            false => crate::names::written(&path).into_owned(),
        }
    };
    // The constructor behind its data type, `M.z`, which is read wherever the type is. The type stands in the best way that nothing
    // of the declaration hides, or, where no path leads to it, through a module that passes it on. `None` if it can be written in neither way.
    let behind_its_type = || {
        let decl = seen.data_read(c.data)?;
        let sort = &decl.sorts[decl.con(c).sort as usize].name;
        let own = crate::names::written(antt_text::names::bare(row.name));
        let as_a_qualifier = |text: &&str| {
            let first = text.split('.').next().unwrap_or(text);
            !hidden(first)
        };
        if let Some(text) = seen.texts(sort).find(as_a_qualifier) {
            return Some(format!("{}.{own}", crate::names::written(text)));
        }
        match seen.out_of_reach(sort) {
            Some(Spelling::Through(path)) => Some(format!("{}.{own}", from_a_library(&path))),
            Some(way) => {
                let (data, text) = (
                    c.data,
                    seen.texts_before_a_constructor(sort).find(as_a_qualifier),
                );
                let sort = antt_terms::syntax::SortRef {
                    data,
                    sort: decl.con(c).sort,
                };
                let by_a_line = || seen.by_a_line(place, Referent::Sort(sort));
                let text = text.map(Into::into).or_else(by_a_line);
                let text = match (text, way) {
                    (Some(text), _) => crate::names::written(&text).into_owned(),
                    (None, Spelling::OutOfReach(ways)) => from_a_library(&ways.first()?.path()),
                    (None, _) => return None,
                };
                Some(format!("{text}.{own}"))
            }
            None => None,
        }
    };
    // (Two constructors of another module that share a name share their whole name. The header's texts go by that name, and so does the way through a
    // module that passes an item on: so either may be the other constructor's. Such a one is written behind its data type, as in a printed term.)
    let shared = || seen.short(whole).len() == whole.len() && seen.con_shares_its_name(c);
    let path = match seen.texts(whole).find(free) {
        Some(text) if !shared() => text,
        Some(_) => match behind_its_type() {
            Some(behind) => return Some(behind),
            None => whole,
        },
        // (A constructor of this module whose bare name is hidden or taken stands behind its type, as in a printed term. So does another module's whose name this module's own constructors share.)
        None if seen.short(whole).len() < whole.len() || seen.shares_with_the_header(whole) => {
            match behind_its_type() {
                Some(behind) => return Some(behind),
                None => whole,
            }
        }
        None => whole,
    };
    if path == &**whole {
        // (Whole where a path leads to its module: there the pattern's type tells two of one name apart. Else as a printed term writes what no path
        // leads to.)
        return Some(match seen.out_of_reach(whole) {
            None => from_a_library(whole),
            Some(Spelling::Through(path)) if !shared() => from_a_library(&path),
            _ => behind_its_type().unwrap_or_else(|| {
                let mark = seen.out_of_reach_mark(whole);
                marks.borrow_mut().push(mark.clone());
                mark
            }),
        });
    }
    (path != row.name || path.contains('.')).then(|| crate::names::written(path).into_owned())
}

/// The head of a pattern as a term writes it: by its whole path if its type takes parameters of a block around, which need not be those of the value.
/// `own`: a constructor whose type is taken to have them.
fn head_as_a_term(
    el: &Elab<'_>,
    (con, own): (&PatHead, Option<&PatHead>),
    at: crate::span::Span,
) -> String {
    let row = |it: &PatHead| match it {
        PatHead::Con(all) if all.len() == 1 => Some(el.seen.row(all[0])),
        _ => None,
    };
    let data = |it| match row(it)?.kernel {
        KernelRef::Con(c) => Some(c.data),
        _ => None,
    };
    let whole = || {
        let row = row(con).filter(|_| own.is_none_or(|own| data(own) != data(con)))?;
        let apart =
            el.module_prefix_of(&row)? != (0, 0) && !el.seen.keeps_to_the_blocks(&el.place());
        apart.then(|| el.whole_name_of(row.kernel))?
    };
    // (at an operator's place stands its first part alone)
    let written = || {
        let text = el.quoted_at(at).to_string();
        let g = match con {
            PatHead::Con(all) => all.first(),
            PatHead::Def(g) | PatHead::As(g, _) => Some(g),
            _ => None,
        };
        let (has_a_hole, name) = (
            antt_text::atoms::has_a_hole,
            g.map_or("", |g| antt_text::names::bare(el.seen.row(*g).name)),
        );
        let of_a_list = matches!(&*text, "[" | "," | "]");
        if !of_a_list && (has_a_hole(&text) || !has_a_hole(name)) {
            return text;
        }
        let brought = row(con).and_then(|_| constructor_to_write(el.seen, &el.place(), *g?));
        // (else it was brought under a plain name)
        let (path, last) = text.split_at(text.rfind('.').map_or(0, |it| it + 1));
        let a_part = of_a_list || name.split(antt_text::atoms::HOLE).any(|it| it == last);
        brought.unwrap_or_else(|| match a_part {
            true => format!("{path}{}", crate::names::written(name)),
            false => text.clone(),
        })
    };
    whole().map_or_else(written, |it| el.whole_name_said(it))
}

/// An argument pattern as the term it matches, in the user's names.
fn shown_pattern(el: &Elab<'_>, own: Option<&PatHead>, a: &crate::ast::ArgPat) -> String {
    use crate::ast::{ArgPat, Pat};
    fn pat(el: &Elab<'_>, own: Option<&PatHead>, p: &Pat, atom: bool) -> String {
        // (recurses once for each level of pattern nesting)
        el.metas.probe_stack();
        match p {
            Pat::Var(x) if el.binder_id(*x).is_inserted() => "_".to_string(),
            Pat::Var(x) | Pat::Hyp(x, _) => crate::names::shown(el.text(*x)).into_owned(),
            Pat::Anon(_) => "_".to_string(),
            Pat::Tuple(ps) if ps.is_empty() => "_".to_string(),
            Pat::Tuple(ps) => {
                let ps: Vec<String> = ps.iter().map(|p| pat(el, own, p, false)).collect();
                format!("({})", ps.join(" , "))
            }
            Pat::Record(_, labels, ps) => {
                let label = |t| el.named_at(t).spelled().to_string();
                let parts = labels.iter().zip(ps);
                let parts = parts.map(|(t, p)| (label(*t), pat(el, own, p, false)));
                crate::names::record_pattern(parts, labels.rest)
            }
            Pat::Con { con, span, pats } => {
                let con = head_as_a_term(el, (con, own), *span);
                let args: Vec<String> = match el.arguments_as_written(p) {
                    Some(args) => args.into_iter().map(|a| pat(el, own, a, true)).collect(),
                    None => (ArgPat::written_and_passed_over(pats).0.iter())
                        .map(|a| shown_pattern(el, own, a))
                        .collect(),
                };
                let s = args.iter().fold(con, |s, a| s + " " + a);
                if atom && !args.is_empty() {
                    format!("({s})")
                } else {
                    s
                }
            }
        }
    }
    match a {
        ArgPat::Explicit(p) => pat(el, own, p, true),
        ArgPat::Named(n, p) => crate::names::brackets(
            n.instance,
            format_args!(
                "{} = {}",
                crate::names::shown(el.text(n.tok)),
                pat(el, own, p, false)
            ),
        ),
    }
}

/// `case` of an `elim` on the variable `name`, as a datum of a message.
pub(crate) fn case_as_data(el: &Elab<'_>, name: &str, case: &crate::ast::Case) -> Case {
    use crate::ast::{ArgPat, Pat};
    let shown = |own| {
        let con = head_as_a_term(el, (&case.con, own), case.con_span);
        match el.patterns.is_empty() {
            _ if case.con == PatHead::Rest => con,
            true => {
                let (written, _) = ArgPat::written_and_passed_over(&case.pats);
                (written.iter()).fold(con, |s, a| s + " " + &shown_pattern(el, own, a))
            }
            false => {
                let (con, span, pats) = (case.con.clone(), case.con_span, case.pats.clone());
                let whole = shown_pattern(el, own, &ArgPat::Explicit(Pat::Con { con, span, pats }));
                let inside = whole.strip_prefix('(').and_then(|it| it.strip_suffix(')'));
                inside.map_or(whole.clone(), str::to_string)
            }
        }
    };
    let (pat, apart) = (shown(Some(&case.con)), shown(None));
    Case {
        apart: (apart != pat).then(|| el.quoted_as_kept(&apart)),
        variable: crate::elab::shows::named_bare_with_no_whole_name(name),
        has_a_blank: pat.split([' ', '(', ')']).any(|word| word == "_"),
        pattern: el.quoted_as_kept(&pat),
    }
}
