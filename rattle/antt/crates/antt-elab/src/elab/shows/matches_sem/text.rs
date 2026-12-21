// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Scoped clauses as the text that `antt-matches` reads (the matches specification, 4.1, 11.1 and 19.1), and the table that leads back from that
//! text's numbers to the elaborator's own syntax tree.

use super::Kernel;
use super::scan::{ArgSpelling, MemoPos};
use crate::ast::{self, ArgLabel, ArgPat, GlobalId, Head, ImplicitBinder, PatHead, Tm, TmRef};
use crate::directory::TableData;
use crate::elab::shows::error::{CutShort, EResult, ElabError, ElabErrorKind, Limit, refused};
use crate::elab::shows::kcx::*;
use crate::elab::shows::matches_sem::scan::{self, Walk};
use crate::elab::shows::written_out::StandsFor;
use crate::elab::shows::{Cx, Elab};
use crate::matter::unsupported;
use crate::scope::{self, ClauseLhs};
use crate::span::Span;
use crate::token::TokIx;
use antt_matches::text::{
    Body, Call, CallArg, CallId, Clause, ClauseId, FieldLabel, Function, FunctionId, Labels, Named,
    Pat, PatVar, Plicity,
};
use antt_terms::syntax::ConRef;

/// What the numbers in a [`Function`] stand for.
pub(super) struct OfAClause {
    /// for each clause, the tokens of the names that its left-hand side binds: `PatVar(n)` is the n-th
    pub(super) names: Vec<Vec<TokIx>>,
    /// for each call, by its `CallId`: the node of the whole application
    pub(super) calls: Vec<TmRef>,
    /// for each call, and each column: the node of the argument as the call writes it; none where it leaves the column out
    pub(super) written: Vec<Vec<Option<TmRef>>>,
    /// the position among the signature's binders of each column (3.8)
    pub(super) columns: Vec<usize>,
    /// the `ClauseId` of the function's first clause
    pub(super) first_clause: u32,
}

/// A clause's patterns: the explicit ones in order, and those that are written by name.
type LeftHandSide = (Vec<Pat<Kernel>>, Vec<Named<Kernel>>);

/// A function as it is written.
pub(super) struct Written<'t> {
    /// the arena that its clauses' bodies point into: each member of a `mutual` block has its own
    pub(super) ast: &'t ast::Ast,
    pub(super) clauses: &'t [scope::Clause],
    /// the signature's binders: each implicit one, none for an explicit one
    pub(super) skeleton: &'t [Option<ImplicitBinder>],
    /// which of the signature's binders are proofs `[φ]`
    pub(super) proofs: &'t [bool],
    pub(super) ty: Val,
    pub(super) name: TokIx,
    pub(super) at: Span,
}

/// What is read off a function's left-hand sides, before any body is looked at.
struct Shape {
    binders: Vec<Plicity>,
    explicit: usize,
    left: Vec<LeftHandSide>,
    table: OfAClause,
}

/// The functions of a `mutual` block as text, in the block's order (11.9); a function on its own is a block of one. A `FunctionId` is the position in the block; the
/// numbers of clauses and of calls run through the whole block.
pub(super) fn block(
    el: &Elab<'_>,
    cx: &Cx,
    st: &mut Reader<'_, '_>,
    members: &[Written<'_>],
) -> EResult<Vec<(Function<Kernel>, OfAClause)>> {
    let data = el.seen.directory();
    let mut shapes = (members.iter())
        .map(|m| shape(el, &data, m))
        .collect::<EResult<Vec<_>>>()?;
    // what a call of each member is read by
    let callees: Vec<Callee<'_>> = (members.iter().zip(&shapes))
        .map(|(m, s)| Callee {
            name: m.name,
            skeleton: m.skeleton,
            binders: s.binders.clone(),
            columns: s.table.columns.clone(),
        })
        .collect();
    let mut met = Default::default();
    let mut marked = |head: &Head, at: Span| el.what_a_call_passes(cx, st, (head, at), &mut met);
    let (mut clauses_so_far, mut calls_so_far) = (0, 0);
    let mut out = Vec::with_capacity(members.len());
    for (i, (m, shape)) in members.iter().zip(shapes.drain(..)).enumerate() {
        let Shape {
            binders,
            explicit,
            left,
            mut table,
        } = shape;
        table.first_clause = clauses_so_far;
        let mut translated = Vec::with_capacity(m.clauses.len());
        for (k, (clause, (explicit, named))) in m.clauses.iter().zip(left).enumerate() {
            let calls = calls_of(
                el,
                &data,
                m.ast,
                &mut table,
                k,
                clause,
                &callees,
                &mut calls_so_far,
                &mut marked,
            );
            translated.push(Clause {
                id: ClauseId(clauses_so_far),
                at: clause.span,
                explicit,
                named,
                body: body_of(el, m.ast, &table.names[k], clause.body),
                calls,
            });
            clauses_so_far += 1;
        }
        let function = Function {
            id: FunctionId(i as u32),
            at: m.at,
            ty: m.ty,
            binders,
            explicit,
            clauses: translated,
        };
        out.push((function, table));
    }
    Ok(out)
}

/// A refusal here says whose it is.
fn shape(el: &Elab<'_>, data: &TableData<'_>, written: &Written<'_>) -> EResult<Shape> {
    shape_of(el, data, written).map_err(|e| e.came_out_of(written.ast.tree()))
}

fn shape_of(el: &Elab<'_>, data: &TableData<'_>, written: &Written<'_>) -> EResult<Shape> {
    let Written {
        clauses,
        skeleton,
        proofs,
        ..
    } = *written;
    let binders: Vec<Plicity> = (skeleton.iter().enumerate())
        .map(|(k, name)| match (name, proofs.get(k)) {
            (_, Some(true)) => Plicity::Constraint,
            (Some(_), _) => Plicity::Implicit,
            (None, _) => Plicity::Explicit,
        })
        .collect();
    // the next explicit binder from `from` on: a proof's is never written
    let explicit_from =
        |from: usize| (from..skeleton.len()).find(|k| binders[*k] == Plicity::Explicit);
    let mut table = OfAClause {
        names: Vec::with_capacity(clauses.len()),
        calls: Vec::new(),
        written: Vec::new(),
        columns: Vec::new(),
        first_clause: 0,
    };
    let mut left: Vec<LeftHandSide> = Vec::with_capacity(clauses.len());
    for clause in clauses {
        let pats: &[ArgPat] = match &clause.lhs {
            ClauseLhs::Patterns { pats, .. } => pats,
            ClauseLhs::Alias => &[],
        };
        let mut names = Vec::new();
        let (mut explicit, mut named) = (Vec::new(), Vec::new());
        // (`{x = p}` is the next implicit binder named `x`, and none beyond the next explicit one: spec §4.11)
        let mut cursor = 0;
        for (nth, a) in pats.iter().enumerate() {
            match a {
                ArgPat::Explicit(p) => {
                    explicit.push(pattern(el, data, &mut names, p)?);
                    cursor = explicit_from(cursor).map_or(skeleton.len(), |k| k + 1);
                }
                ArgPat::Named(x, p) => {
                    let found = (cursor..skeleton.len())
                        .take_while(|k| binders[*k] != Plicity::Explicit)
                        .find(|k| skeleton[*k].as_ref().is_some_and(|b| el.fits(*x, b)));
                    let Some(position) = found else {
                        // (told as the elaborator tells it of a clause whose patterns are all names)
                        let reached = explicit_from(cursor).unwrap_or(skeleton.len());
                        let here = (cursor..skeleton.len())
                            .take_while(|k| binders[*k] != Plicity::Explicit)
                            .filter_map(|k| skeleton[k].as_ref());
                        if let Some(e) = el.in_other_brackets(*x, here.clone(), true) {
                            return Err(e);
                        }
                        let passed = &skeleton[..reached.min(skeleton.len())];
                        let again = scan::names_again(el, &pats[..nth], *x, passed);
                        let (named, of) = (el.named_label(*x), el.named_at(written.name));
                        use crate::matter::type_mismatch::Finding;
                        return Err(crate::elab::shows::error::ElabError::of(
                            el.toks.span(x.tok),
                            match again {
                                true => Finding::ImplicitNamedAgain {
                                    implicit: named,
                                    of,
                                    before_the_next_explicit: reached < skeleton.len(),
                                    in_the_match: None,
                                },
                                false => Finding::PatternNamesNoImplicit {
                                    written: named,
                                    of,
                                    nth: reached + 1,
                                    here: here.map(|b| el.named_implicit(b)).collect(),
                                },
                            },
                        ));
                    };
                    cursor = position + 1;
                    named.push(Named {
                        positions: vec![Some(position)],
                        name_at: el.toks.span(x.tok),
                        pat: pattern(el, data, &mut names, p)?,
                        after: explicit.len(),
                        passed_over: false,
                    });
                }
            }
        }
        table.names.push(names);
        left.push((explicit, named));
    }
    let explicit = left.first().map_or(0, |(explicit, _)| explicit.len());
    // 3.8: the binders up to the last explicit one that has a pattern, and those after it up to the last that some clause writes by name
    let named_until = (left.iter().flat_map(|(_, named)| named))
        .filter_map(|n| n.positions[0])
        .map(|p| p + 1)
        .max()
        .unwrap_or(0);
    let (mut taken, mut position) = (0, 0);
    while taken < explicit || position < named_until {
        match binders.get(position) {
            Some(Plicity::Constraint) => {}
            Some(Plicity::Implicit) => table.columns.push(position),
            Some(Plicity::Explicit) | None => {
                taken += 1;
                table.columns.push(position);
            }
        }
        position += 1;
    }
    Ok(Shape {
        binders,
        explicit,
        left,
        table,
    })
}

/// The number of the variable whose name is token `tok`. A variable is its BINDER, not its spelling (11.1: "only where scope checking refers it to that binder"): two tokens of
/// one binder have one number, so that the crate finds a variable that occurs twice (4.1), and two binders of one spelling are two variables. There are two kinds of those: the `_`
/// of each `(_ → h)`, which is read as a variable that no text can name (12.4 wants its number), and what a host makes through the builder, where the later hides the earlier in the
/// body. (Both sources refuse the rest: the scope checker refuses a name that a written left-hand side binds twice, and the session refuses a binder that a host's left-hand side holds twice.)
fn number(el: &Elab<'_>, names: &mut Vec<TokIx>, tok: TokIx) -> PatVar {
    let id = el.binder_id(tok);
    let n = (names.iter().position(|t| el.binder_id(*t) == id)).unwrap_or_else(|| {
        names.push(tok);
        names.len() - 1
    });
    PatVar(n as u32)
}

fn candidates(data: &TableData<'_>, cands: &[GlobalId]) -> Vec<ConRef> {
    cands.iter().filter_map(|g| data.con_ref(*g)).collect()
}

/// For each candidate, the position among its fields of the implicit field that `label` names.
fn positions(
    el: &Elab<'_>,
    data: &TableData<'_>,
    cands: &[GlobalId],
    label: ArgLabel,
) -> Vec<Option<usize>> {
    (cands.iter().filter(|g| data.con_ref(**g).is_some()))
        .map(|g| {
            if let Some((of, k)) = el.toks.field_of(label.tok) {
                return (of == g.0).then_some(k);
            }
            let fields = &data.constructors_of_any(*g)?.fields;
            (fields.iter()).position(|f| f.implicit.as_ref().is_some_and(|b| el.fits(label, b)))
        })
        .collect()
}

/// [`positions`], or the refusal of a label that names a field of no candidate but in the other brackets.
#[inline(never)]
fn positions_of_a_pattern(
    el: &Elab<'_>,
    data: &TableData<'_>,
    cands: &[GlobalId],
    label: ArgLabel,
) -> EResult<Vec<Option<usize>>> {
    let found = positions(el, data, cands, label);
    if found.iter().any(Option::is_some) || label.tok.is_inserted() {
        return Ok(found);
    }
    let fields =
        (cands.iter().filter_map(|g| data.constructors_of_any(*g))).flat_map(|c| &c.fields);
    let binders = fields.filter_map(|f| f.implicit.as_ref());
    (el.in_other_brackets(label, binders, true)).map_or(Ok(found), Err)
}

/// The label of the field called `f`.
pub(super) fn label(el: &Elab<'_>, f: antt_terms::syntax::Name) -> FieldLabel<Kernel> {
    match antt_text::atoms::as_a_place(&el.terms().name_str(f)) {
        Some(k) => FieldLabel::Place(k as usize),
        None => FieldLabel::Word(f),
    }
}

/// The labels that a record's pattern or value writes.
fn labels(el: &Elab<'_>, written: &[TokIx]) -> Labels<Kernel> {
    (written.iter())
        .map(|t| (label(el, el.name(*t)), el.toks.span(*t)))
        .collect()
}

pub(super) fn pattern(
    el: &Elab<'_>,
    data: &TableData<'_>,
    names: &mut Vec<TokIx>,
    p: &ast::Pat,
) -> EResult<Pat<Kernel>> {
    pattern_within(el, data, names, p, Span::at(0))
}

/// `within`: the place of the nearest constructor around `p`, for a blank that no text has.
fn pattern_within(
    el: &Elab<'_>,
    data: &TableData<'_>,
    names: &mut Vec<TokIx>,
    p: &ast::Pat,
    within: Span,
) -> EResult<Pat<Kernel>> {
    // (recurses once for each level at which patterns nest)
    el.metas.probe_stack();
    Ok(match p {
        ast::Pat::Var(x) => Pat::Variable {
            name: number(el, names, *x),
            at: el.toks.span(*x),
        },
        ast::Pat::Anon(t) => Pat::blank(el.toks.span(*t)),
        ast::Pat::Hyp(x, h) => Pat::WithHypothesis {
            field: std::rc::Rc::new(Pat::Variable {
                name: number(el, names, *x),
                at: el.toks.span(*x),
            }),
            hypothesis: (el.text(*h) != "_").then(|| number(el, names, *h)),
            at: el.toks.span(*h),
        },
        ast::Pat::Con {
            con: PatHead::As(_, none),
            span,
            ..
        } if none.is_empty() => pattern_within(el, data, names, p.within_its_name(), *span)?,
        ast::Pat::Con {
            con: PatHead::Con(none),
            span,
            ..
        } if none.is_empty() => Pat::Tuple {
            parts: Vec::new().into(),
            labels: Labels::places(),
            at: *span,
        },
        ast::Pat::Tuple(ps) if ps.is_empty() => Pat::Blank {
            at: within,
            determined: true,
        },
        ast::Pat::Tuple(ps) => {
            let parts = (ps.iter())
                .map(|p| pattern_within(el, data, names, p, within))
                .collect::<EResult<Vec<_>>>()?;
            let at = (parts.iter().map(Pat::at))
                .reduce(Span::join)
                .expect("a tuple pattern has parts");
            Pat::Tuple {
                parts: parts.into(),
                labels: Labels::places(),
                at,
            }
        }
        ast::Pat::Record(span, written, ps) => Pat::Tuple {
            parts: (ps.iter())
                .map(|p| pattern_within(el, data, names, p, within))
                .collect::<EResult<_>>()?,
            labels: labels(el, written).with_a_rest(written.rest),
            at: *span,
        },
        ast::Pat::Con { con, span, pats } => {
            let (PatHead::Con(cands) | PatHead::As(_, cands)) = con else {
                return refused(|| {
                    if let Some(why) = el.patterns_unwritten.clone().filter(|it| !it.at_a_limit()) {
                        return why;
                    }
                    if let PatHead::Def(_) = con {
                        // (the words have not had the steps to write it out)
                        let what =
                            "what a `pattern abbrev` stands for takes too many steps to write out";
                        let short = ElabError::new(ElabErrorKind::ResourceLimit, *span, what);
                        return short
                            .limited_by(Some(Limit::Steps))
                            .cut_short(CutShort::AtACeiling);
                    }
                    let why = unsupported::Finding::PatternOnAConstructorBeingDeclared;
                    ElabError::of(*span, why)
                });
            };
            let (mut explicit, mut named) = (Vec::new(), Vec::new());
            for a in pats {
                match a {
                    ArgPat::Explicit(p) => {
                        explicit.push(pattern_within(el, data, names, p, *span)?);
                    }
                    ArgPat::Named(x, p) => named.push(Named {
                        positions: positions_of_a_pattern(el, data, cands, *x)?,
                        name_at: el.toks.span(x.tok),
                        pat: pattern(el, data, names, p)?,
                        after: explicit.len(),
                        passed_over: x.tok.is_inserted(),
                    }),
                }
            }
            Pat::Con {
                cons: candidates(data, cands),
                explicit: explicit.into(),
                named: named.into(),
                at: *span,
            }
        }
    })
}

/// The clause's name that the local with this binder's id is, if it is one.
fn named_by(el: &Elab<'_>, names: &[TokIx], id: ast::BinderId) -> Option<PatVar> {
    let n = names.iter().position(|t| el.binder_id(*t) == id)?;
    Some(PatVar(n as u32))
}

/// 2.8: whether the WHOLE body is `elim y [ ]`, y a name of the clause.
pub(super) fn body_of(el: &Elab<'_>, ast: &ast::Ast, names: &[TokIx], body: TmRef) -> Body {
    if let Tm::Elim {
        scrut: Some(s),
        motives,
        cases,
    } = ast.get(body)
        && motives.is_empty()
        && cases.is_empty()
        && let Tm::Head(Head::Local(id)) = ast.get(*s)
        && let Some(y) = named_by(el, names, *id)
    {
        return Body::ElimOfNoCase(y);
    }
    Body::Term
}

/// What a call of a function is read by.
struct Callee<'t> {
    name: TokIx,
    skeleton: &'t [Option<ImplicitBinder>],
    binders: Vec<Plicity>,
    /// the position among the signature's binders of each column
    columns: Vec<usize>,
}

/// The calls of the block's functions in the body of clause `k` of the function whose `table` this is, in the order of the text (11.1). A `where` block does not see the
/// function that it belongs to. `marked`: what a head in the argument at that place stands for, if it is a `pattern abbrev`.
#[allow(clippy::too_many_arguments)]
fn calls_of(
    el: &Elab<'_>,
    data: &TableData<'_>,
    ast: &ast::Ast,
    table: &mut OfAClause,
    k: usize,
    clause: &scope::Clause,
    callees: &[Callee<'_>],
    calls_so_far: &mut u32,
    marked: &mut dyn FnMut(&Head, Span) -> Option<std::rc::Rc<StandsFor>>,
) -> Vec<Call<Kernel>> {
    let text = |t: TokIx| el.text(t).to_string();
    let names = table.names[k].clone();
    // what the cases of an `elim` on a variable of the clause bind, or on another such variable (12.6)
    let mut locals: crate::hash::Map<ast::BinderId, TokIx> = Default::default();
    let mut calls = Vec::new();
    Walk { ast }.go(clause.body, &mut |ast, t| {
        let mut head = t;
        while let Tm::App(f, _) = ast.get(head) {
            head = *f;
        }
        if let Tm::Elim {
            scrut: Some(x),
            cases,
            ..
        } = ast.get(head)
            && let Tm::Head(Head::Local(x)) = ast.get(*x)
            && (named_by(el, &names, *x).is_some() || locals.contains_key(x))
        {
            let mut bound = Vec::new();
            for ArgPat::Explicit(p) | ArgPat::Named(_, p) in cases.iter().flat_map(|c| &c.pats) {
                scan::binders_of(p, &mut bound);
            }
            locals.extend(bound.into_iter().map(|t| (el.binder_id(t), t)));
        }
        let binder = |id: ast::BinderId| {
            (names.iter().copied().find(|t| el.binder_id(*t) == id))
                .or_else(|| locals.get(&id).copied())
        };
        let read = (callees.iter().enumerate()).find_map(|(j, f)| {
            Some((
                j,
                f,
                scan::self_call_args(ast, &text, t, f.name, f.skeleton)?,
            ))
        });
        let Some((j, callee, written)) = read else {
            return;
        };
        let Callee {
            skeleton,
            binders,
            columns,
            ..
        } = callee;
        // a column that the call leaves out: an implicit one is a blank, an explicit one is the η-expansion's
        let mut args: Vec<CallArg<Kernel>> = (columns.iter())
            .map(|p| match skeleton.get(*p) {
                Some(Some(_)) => CallArg::Blank,
                _ => CallArg::Other,
            })
            .collect();
        let mut nodes: Vec<Option<TmRef>> = vec![None; columns.len()];
        for (at, a) in written {
            let position = match at {
                MemoPos::Explicit(n) => (0..)
                    .filter(|p| matches!(binders.get(*p), Some(Plicity::Explicit) | None))
                    .nth(n),
                MemoPos::Named(x) => {
                    (skeleton.iter()).position(|y| y.as_ref().is_some_and(|y| y.name == x))
                }
                MemoPos::Shared(p) => Some(p),
            };
            // (an argument beyond the columns is applied to the call's result, and is no part of the call's text)
            if let Some(column) = position.and_then(|p| columns.iter().position(|c| *c == p)) {
                nodes[column] = Some(a);
                let marked = &mut |h: &Head| marked(h, ast.span(a));
                let spelled = scan::spell_where(ast, a, &binder, marked);
                args[column] = argument(el, data, &names, spelled);
            }
        }
        calls.push(Call {
            id: CallId(*calls_so_far),
            at: ast.span(t),
            of: FunctionId(j as u32),
            args,
        });
        *calls_so_far += 1;
        table.calls.push(t);
        table.written.push(nodes);
    });
    calls
}

fn argument(
    el: &Elab<'_>,
    data: &TableData<'_>,
    names: &[TokIx],
    spelled: ArgSpelling,
) -> CallArg<Kernel> {
    // (recurses once for each level at which a call's argument nests constructors and tuples)
    el.metas.probe_stack();
    let each = |parts: &mut Vec<ArgSpelling>| -> Vec<CallArg<Kernel>> {
        (std::mem::take(parts).into_iter())
            .map(|a| argument(el, data, names, a))
            .collect()
    };
    // (`ArgSpelling` frees itself by a loop of its own, so its parts are taken out and not moved out)
    let mut spelled = spelled;
    match &mut spelled {
        ArgSpelling::Blank => CallArg::Blank,
        ArgSpelling::Binder(tok, applied) => match names.iter().position(|t| t == tok) {
            Some(n) => CallArg::Variable(PatVar(n as u32), *applied as usize),
            None => CallArg::Local,
        },
        ArgSpelling::Con {
            cands,
            explicit,
            named,
        } => CallArg::Con {
            cons: candidates(data, cands),
            explicit: each(explicit).into(),
            named: (std::mem::take(named).into_iter())
                .map(|(x, a)| (positions(el, data, cands, x), argument(el, data, names, a)))
                .collect(),
        },
        ArgSpelling::Tuple(parts, written) => {
            let its = (written.as_ref()).map_or(Labels::places(), |written| labels(el, written));
            CallArg::Tuple(each(parts).into(), its)
        }
        ArgSpelling::Marked(it, args) => it.spelled(&each(args)),
        ArgSpelling::Other => CallArg::Other,
    }
}
