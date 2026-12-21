// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words of matches: what the core tells of a match, in the text's names.

pub(crate) mod forms;
pub(crate) mod given;
mod local;
mod owned;
pub(crate) mod scan;
mod text;
use crate::ast::{ImplicitBinder, TmRef};
use crate::elab::shows::error::ElabError;
use crate::elab::shows::kcx::*;
use crate::elab::shows::{Cx, Elab, TypeTold};
use crate::hash::Set;
use crate::span::Span;
use crate::token::TokIx;
use antt_matches::sem::{MayWrite, Types};
use antt_matches::text::Call;
use antt_matches::why::{Failed, Undesigned, Why};
use antt_terms::syntax::{ConRef, Ix, LevelId, MetaId, Name, SortRef, Tm as K, TmId};
use std::rc::Rc;

/// A binder that the match made: its level.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MVar(pub(crate) Lvl);

/// The types of what `antt_matches` tells.
pub struct Kernel;

impl Types for Kernel {
    type V = Val;
    /// a cofibration, as a value
    type Cof = Val;
    type Sort = SortRef;
    type Con = ConRef;
    type Record = antt_terms::syntax::RecordId;
    /// a field's label
    type Field = Name;
    /// `None`: something open that is no term's metavariable (a level's, say)
    type Meta = Option<MetaId>;
    type At = Span;
    type Clo = Val;
    type Lv = LevelId;
    type Tm = ();
    type Var = MVar;
    /// (a limit unwinds)
    type Limit = std::convert::Infallible;
    type Kernel = Box<ElabError>;
}

type T = Kernel;

/// The match of which something is told.
pub(crate) struct Judge<'e, 'a, 'g, 'v> {
    el: &'e mut Elab<'a>,
    st: &'e mut Reader<'g, 'v>,
    /// the match's own binders
    made: Vec<Lvl>,
    of: Rc<Match>,
    /// the tokens of the names that left-hand sides bind (`PatVar(n)` is the n-th)
    names: Rc<Vec<Vec<TokIx>>>,
    /// of a local `elim`: its cases
    local: Option<Rc<local::Cases>>,
    /// the functions that are compiled together, in the block's order; none where a call is served, or for a local `elim`
    members: Vec<Member<'a>>,
    /// where a call is served: the function that is called
    callee: Option<TokIx>,
    /// Γ, where functions are being compiled
    gamma: Option<Cx>,
    /// the missing cases, each as the clause to write; and the variables of the next at which an absurd split was admitted
    missing: Vec<crate::matter::matches::Missing>,
    empty: Vec<MVar>,
    /// under a written motive, the constructor whose cases are being gone through
    cases_of: Option<ConRef>,
    calls_as_told: Option<given::Hypotheses>,
    /// [`AsTold::in_a_copy`]
    in_a_copy: Option<ElabError>,
}

/// A function that is being compiled, with its text.
struct Member<'a> {
    of: Rc<Match>,
    /// the arena that its bodies point into
    ast: &'a crate::ast::Ast,
    clauses: &'a [crate::scope::Clause],
    /// for each clause, the tokens of the names that it binds
    names: Rc<Vec<Vec<TokIx>>>,
    /// the `ClauseId` of its first clause
    first_clause: u32,
}

pub(crate) struct Match {
    /// the function's name
    name: TokIx,
    /// Γ's length
    gamma: Lvl,
    /// its declared type
    ty: Val,
    /// every call of the function, by its `CallId`: as the crate's text, and the node of the whole application
    calls: Vec<(Call<T>, TmRef)>,
    /// for each of them, and each column: the node of the argument as the call writes it; none where it leaves the column out
    written: Vec<Vec<Option<TmRef>>>,
    /// the position among the signature's binders of each column (3.8)
    columns: Vec<usize>,
    skeleton: Vec<Option<ImplicitBinder>>,
}

impl<'e, 'a, 'g, 'v> Judge<'e, 'a, 'g, 'v> {
    fn new(el: &'e mut Elab<'a>, st: &'e mut Reader<'g, 'v>, of: Rc<Match>) -> Self {
        Judge {
            el,
            st,
            made: Vec::new(),
            of,
            names: Rc::default(),
            local: None,
            members: Vec::new(),
            callee: None,
            gamma: None,
            missing: Vec::new(),
            empty: Vec::new(),
            cases_of: None,
            calls_as_told: None,
            in_a_copy: None,
        }
    }

    /// The values of `cx` with these put for its variables.
    fn under<const N: usize>(&mut self, cx: &Cx, puts: &[(MVar, Val)], all: [Val; N]) -> [Val; N] {
        let (mut these, mut reach) = (antt_values::Puts::default(), Default::default());
        for &(MVar(x), to) in puts {
            let x = cx.k.value(self.st, cx.lvl().0 - 1 - x.0);
            these.add(self.st.m, x, to);
        }
        all.map(|v| self.st.m.put(v, &mut these, &mut reach))
    }

    fn may_write(&mut self, record: antt_terms::syntax::RecordId, k: usize) -> MayWrite {
        if self.el.field_is_hidden(record, k) {
            MayWrite::Nothing
        } else if (self.el.binders_of_a_field(record, k).iter()).all(Option::is_none) {
            MayWrite::APattern
        } else {
            MayWrite::ABlank
        }
    }
}

/// A name of a leaf that is defined, or a projection of it, with its value.
struct Whole {
    name: Lvl,
    /// a term of the leaf's context
    written: TmId,
    value: Val,
    /// the value, as a term over the levels below the name
    term: TmId,
}

impl<'e, 'a, 'g, 'v> Judge<'e, 'a, 'g, 'v> {
    fn names_are_written_through(
        &mut self,
        cx: &Cx,
        opened: &[(Lvl, Val, [TmId; 2])],
        named_here: &[Lvl],
        copy_of: Option<Span>,
    ) {
        let wholes = self.parts_are_written_through(cx, opened, named_here);
        let (records, wholes): (Vec<_>, _) =
            (wholes.into_iter()).partition(|whole| self.fields_of(whole.value).is_some());
        self.records_are_written_by_name(cx, opened, named_here, records);
        cx.the_match_defines(copy_of, opened.iter().map(|it| (it.0, it.2)));
        if copy_of.is_some() {
            self.wholes_are_written_by_name(cx, opened, named_here, wholes);
        }
    }

    /// For display alone (20.7a, 2): in a copy, a constructor's value that holds a binder which no text can write is shown by the name that is defined as it, `t` for `t ≔ node x y`, or by the
    /// projection that has this value, `p.0` for `p ≔ (suc x, y)`. The arguments are [`Self::parts_are_written_through`]'s, and `wholes` is what it found.
    fn wholes_are_written_by_name(
        &self,
        cx: &Cx,
        defined: &[(Lvl, Val, [TmId; 2])],
        named: &[Lvl],
        wholes: Vec<Whole>,
    ) {
        let ts = self.el.terms();
        let cannot_be_written =
            |l: Lvl| !named.contains(&l) && self.made.contains(&l) && !cx.is_shown_as_a_part(l);
        let mut through = Vec::new();
        for whole in wholes {
            let mut wanted = false;
            crate::elab::shows::derived::free_levels(ts, whole.term, whole.name.0, &mut |l| {
                wanted |= cannot_be_written(Lvl(l));
            });
            if wanted {
                let told = match self.has_one_type(whole.value) {
                    true => TypeTold::ByTheValue,
                    false => TypeTold::ByThePlace,
                };
                cx.is_written_for_its_value((whole.name, whole.written), whole.value, told);
                through.push(whole.name);
            }
        }
        for &(name, _, [_, definition]) in defined {
            if through.contains(&name) {
                cx.defines(ts, name, definition);
            }
        }
    }

    /// For display alone (20.7a, 2): no text can write the value of a record of which it may not name every field. So each of `records` is shown by its name, or its projection, where the place
    /// has its type. A value with no variable in it is left as it is, since a print finds a value by the variables that it holds. The arguments are [`Self::wholes_are_written_by_name`]'s.
    fn records_are_written_by_name(
        &self,
        cx: &Cx,
        defined: &[(Lvl, Val, [TmId; 2])],
        named: &[Lvl],
        mut records: Vec<Whole>,
    ) {
        let ts = self.el.terms();
        records.retain(|record| !antt_text::print::free_indices(ts, record.term).0.is_empty());
        for record in &records {
            let (K::Rec(fields), Some(values)) =
                (ts.get(record.term), self.fields_of(record.value))
            else {
                continue;
            };
            let private = (0..fields.len()).filter_map(|k| {
                let (label, term) = ts.field(fields, k);
                let K::Var(Ix(i)) = ts.get(term) else {
                    return None;
                };
                let l = Lvl(record.name.0 - 1 - i);
                (!named.contains(&l) && self.made.contains(&l) && !cx.is_shown_as_a_part(l))
                    .then(|| (l, values[k], ts.add(K::Proj(record.written, label))))
            });
            cx.holds_in_private((record.name, record.written), record.value, private);
        }
        for &(name, _, [_, definition]) in defined {
            if records.iter().any(|record| record.name == name) {
                cx.defines(ts, name, definition);
            }
        }
    }

    /// Of `record`, a value of the type `ty`: the type of each field, none where the text may not name the field. `None` if `ty` computes to no record type.
    fn fields_by_the_type(&mut self, (record, ty): (Val, Val)) -> Option<Vec<Option<Val>>> {
        let fields = self.fields_of(record)?;
        let (mut tele, declared) = match view(self.st, ty) {
            View::RecTy(tele) | View::Labeled(tele) => (tele, None),
            View::Record { id, app } => (Tele::of(app.whole), Some(id)),
            _ => return None,
        };
        (fields.into_iter().enumerate())
            .map(|(k, field)| {
                let ty = tele.next_type(self.st)?;
                tele = tele.advance(field);
                let hidden = |id| self.el.seen.field_is_hidden(id, k);
                Some((!declared.is_some_and(hidden)).then_some(ty))
            })
            .collect()
    }

    /// Of a record's value, as it stands.
    fn fields_of(&self, v: Val) -> Option<Vec<Val>> {
        match self.st.m.view(self.st.peek(v)) {
            Form::Rec(_, fields) => Some(fields.to_vec()),
            _ => None,
        }
    }

    /// Whether a constructor's value tells its type's parameters: a path constructor states them, and another's fields may fix them.
    fn has_one_type(&self, value: Val) -> bool {
        let (st, whole) = (&*self.st, self.st.peek(value));
        let is_one = |v| matches!(st.m.view(v), Form::Con(..));
        if !is_one(whole) {
            return true;
        }
        let parts = |c| match st.m.view(c) {
            Form::Con(con, run) => (
                st.con(con),
                Vec::from_iter(run.iter().map(|it| st.peek(it))),
            ),
            _ => unreachable!("a constructor's value"),
        };
        // the constructors' values within it, the outer first
        let (mut within, mut next) = (vec![whole], 0);
        let mut met: Set<_> = within.iter().copied().collect();
        while let Some(&c) = within.get(next) {
            within.extend((parts(c).1.into_iter()).filter(|&it| is_one(it) && met.insert(it)));
            next += 1;
        }
        let mut typed: Set<_> = Set::default();
        for c in within.into_iter().rev() {
            let (con, fields) = parts(c);
            let known = |k: usize| match st.m.view(fields[k]) {
                Form::Con(..) => typed.contains(&fields[k]),
                Form::PathCon(..) => true,
                _ => fields[k].stuck(),
            };
            if (self.el.data_read(con.data))
                .is_some_and(|data| data.fields_fix_the_type(self.el.terms(), con, known))
            {
                typed.insert(c);
            }
        }
        typed.contains(&whole)
    }

    /// For display alone (20.7a, 2): where a name of the leaf is defined as a binder of the match's own with no name, that binder is shown by the name. And where one is defined as a record, since the match has opened its variable, a component that is a binder of the match's own with no
    /// name is shown as the projection, `p.1`. `defined`: those names' levels and values, and their types and values as terms. `named`: the binders that have a name here. Whether a field is private is read. Which record type a value is of is computed only where the text has a hole, so that no step of a finished text moves.
    /// It hands back the names and projections whose value is a constructor's, or a record of which the text may not name every field.
    fn parts_are_written_through(
        &mut self,
        cx: &Cx,
        defined: &[(Lvl, Val, [TmId; 2])],
        named: &[Lvl],
    ) -> Vec<Whole> {
        let ts = self.el.terms();
        let whole = |level: Lvl| ts.add(K::Var(Ix(cx.lvl().0 - 1 - level.0)));
        let mut told: Vec<Lvl> = named.to_vec();
        let mut untold = |of: &Self, value: Val| {
            let level =
                (of.st.var_lvl(value)).filter(|l| !told.contains(l) && of.made.contains(l))?;
            told.push(level);
            Some(level)
        };
        for &(name, value, _) in defined {
            if let Some(level) = untold(self, value) {
                cx.is_written_by_the_name(ts, (level, value), name);
            }
        }
        let form = |v| self.st.m.view(self.st.peek(v));
        let is_built = |v| matches!(form(v), Form::Rec(..) | Form::Con(..) | Form::PathCon(..));
        let its_type = |name: Lvl| Some(cx.k.lookup(self.st, cx.lvl().0 - 1 - name.0)?.ty);
        let mut todo: Vec<(Whole, Option<TmId>, Option<Val>)> = (defined.iter())
            .filter(|(_, value, _)| is_built(*value))
            .map(|&(name, value, [ty, term])| {
                let written = whole(name);
                let itself = Whole {
                    name,
                    written,
                    value,
                    term,
                };
                (
                    itself,
                    Some(ty),
                    its_type(name).filter(|_| self.el.a_hole_in_the_group),
                )
            })
            .collect();
        let mut wholes = Vec::new();
        while let Some((part, ty, typed)) = todo.pop() {
            let (value, written) = (part.value, part.written);
            match self.st.m.view(self.st.peek(value)) {
                Form::Con(..) | Form::PathCon(..) => wholes.push(part),
                Form::Rec(labels, fields) => {
                    let computed = typed.and_then(|ty| self.fields_by_the_type((value, ty)));
                    let seen = ty.and_then(|ty| self.el.fields_that_can_be_named(ty));
                    let mut shut = false;
                    for (k, field) in fields.iter().enumerate() {
                        let label = self.st.name(self.st.m.terms.labels(labels)[k]);
                        // (Where looking does not show the type, a component is written only if its label is a tuple's number, which is never private.)
                        let named = || ts.name_str(label).parse::<u32>().is_ok();
                        let of_the_field = match (&computed, &seen) {
                            (Some(types), _) => types[k].map(|ty| (None, Some(ty))),
                            (_, Some(seen)) => {
                                (seen.get(k).copied().flatten()).map(|ty| (Some(ty), None))
                            }
                            _ => named().then_some((None, None)),
                        };
                        shut |= of_the_field.is_none();
                        if let (Some((ty, typed)), K::Rec(terms)) =
                            (of_the_field, ts.get(part.term))
                        {
                            let component = Whole {
                                name: part.name,
                                written: ts.add(K::Proj(written, label)),
                                value: field,
                                term: ts.field(terms, k).1,
                            };
                            todo.push((component, ty, typed));
                        }
                    }
                    wholes.extend(shut.then_some(part));
                }
                _ => {
                    if let Some(level) = untold(self, value) {
                        cx.is_written_as_a_part((level, value), written);
                    }
                }
            }
        }
        wholes
    }
}

/// Whether the place of a blank in a pattern is a record's pattern: its `..` stands for the blank.
pub(crate) fn a_records_pattern_is_at(el: &Elab<'_>, at: Span) -> bool {
    let text = el.src.get(at.start as usize..at.end as usize);
    text.is_some_and(|it| it.starts_with("record") && it.ends_with('}'))
}

/// A function by clauses as the elaborator hands it over.
pub(crate) struct ByClauses<'a, 's> {
    /// the arena that its clauses' bodies point into
    pub(crate) ast: &'a crate::ast::Ast,
    pub(crate) clauses: &'a [crate::scope::Clause],
    /// the signature's
    pub(crate) skeleton: &'s [Option<ImplicitBinder>],
    pub(crate) ty: Val,
    pub(crate) name: TokIx,
    pub(crate) at: Span,
}

/// Which of a signature's binders are proofs `[φ]`, up to the first that is: the skeleton, which is read off the text, does not tell one from an explicit binder.
fn proofs_of(
    cx: &Cx,
    st: &mut Reader<'_, '_>,
    skeleton: &[Option<ImplicitBinder>],
    ty: Val,
) -> Vec<bool> {
    let mut proofs = Vec::with_capacity(skeleton.len());
    let (mut under, mut rest) = (cx.clone(), ty);
    for _ in skeleton {
        let View::Pi { name, dom, cod } = view(st, rest) else {
            break;
        };
        let proof = matches!(view(st, dom), View::PrfType(_));
        proofs.push(proof);
        // Nothing is looked at beyond the first. A match that would bring a hypothesis `[φ]` in is refused whatever follows it (3.8; 21.2.52), and 3.8's rider comes to every binder of
        // a type that has one. And what stands under a face was admitted under it, and may be evaluated only where it is assumed: beneath `[ j = 0 ] → [ j = 1 ] →` stands the
        // system with no clause, which the kernel's evaluator takes for a broken invariant anywhere else.
        if proof {
            break;
        }
        under = under.bind_hidden(st, name, dom);
        let value = under.k.value(st, 0);
        rest = st.inst(cod, value);
    }
    proofs
}

/// What a leaf's names let a print write, where the core has bound them. `own`: the match's binders; `defined`: the names that are `let`s, with their terms.
pub(crate) fn names_as_told(
    el: &mut Elab<'_>,
    st: &mut Reader<'_, '_>,
    cx: &Cx,
    (own, named): (Vec<Lvl>, &[Lvl]),
    defined: &[(Lvl, Val, [TmId; 2])],
    copy_of: Option<Span>,
) {
    let of = Rc::new(Match::aside(TokIx(u32::MAX), cx, Val::NONE, Vec::new()));
    let mut judge = Judge::new(el, st, of);
    judge.made = own;
    judge.names_are_written_through(cx, defined, named, copy_of);
}

impl Match {
    fn aside(name: TokIx, cx: &Cx, ty: Val, columns: Vec<usize>) -> Match {
        Match {
            name,
            gamma: cx.lvl(),
            ty,
            calls: Vec::new(),
            written: Vec::new(),
            columns,
            skeleton: Vec::new(),
        }
    }
}

/// What the core tells of the match in which it made a refusal.
pub(crate) struct AsTold<'a, 's> {
    pub outer: Cx,
    /// for an `elim`: `Err`, with its node
    pub of: Result<Vec<ByClauses<'a, 's>>, TmRef>,
    pub cases_of: Option<ConRef>,
    /// where a call was being served: its place, and the number of the function that it calls
    pub serving: Option<(Span, u32)>,
    /// the token of each `PatVar`
    pub names: Vec<TokIx>,
    pub missing: Vec<(Failed<Kernel, Cx>, Vec<MVar>)>,
    pub calls: Option<given::Hypotheses>,
    /// the refusal of a body, of whose case this tells
    pub in_a_copy: Option<ElabError>,
}

/// The words of `failed`.
pub(crate) fn as_told<'a>(
    el: &mut Elab<'a>,
    st: &mut Reader<'_, '_>,
    told: AsTold<'a, '_>,
    failed: Failed<Kernel, Cx>,
) -> ElabError {
    let (cx, names) = (&told.outer, Rc::new(vec![told.names]));
    let of = |name, ty, columns| Match::aside(name, cx, ty, columns);
    let (mut members, mut local) = (Vec::new(), None);
    match &told.of {
        Err(node) => local = Some(Rc::new(local::cases_as_told(el, *node))),
        Ok(declared) => {
            let proofs =
                Vec::from_iter(declared.iter().map(|d| proofs_of(cx, st, d.skeleton, d.ty)));
            let written = (declared.iter().zip(&proofs)).map(|(d, proofs)| text::Written {
                ast: d.ast,
                clauses: d.clauses,
                skeleton: d.skeleton,
                proofs,
                ty: d.ty,
                name: d.name,
                at: d.at,
            });
            let texts = match text::block(el, cx, st, &Vec::from_iter(written)) {
                Ok(texts) => texts,
                // (patterns that are written for proofs cannot be laid on the arguments)
                Err(refusal) => {
                    use crate::matter::{matches as m, not_yet_supported::Finding};
                    let (
                        Why::NotDesigned {
                            what: Undesigned::Proof,
                            ..
                        },
                        _,
                        at,
                        _,
                    ) = failed.into_parts()
                    else {
                        return refusal;
                    };
                    let head = Some(el.named_bare(el.text(declared[0].name), None));
                    let label = m::Skeleton {
                        head,
                        operator: false,
                        arguments: 0,
                        places: Vec::new(),
                    };
                    let of = Box::new(m::Of {
                        label,
                        written_as: m::Form::Clauses,
                    });
                    return ElabError::of(at, Finding::MatchProofAmongTheArguments { of });
                }
            };
            for (d, (function, table)) in declared.iter().zip(texts) {
                let calls = function
                    .clauses
                    .iter()
                    .flat_map(|c| c.calls.iter().cloned());
                let of = Match {
                    calls: calls.zip(table.calls.iter().copied()).collect(),
                    written: table.written,
                    skeleton: d.skeleton.to_vec(),
                    ..of(d.name, d.ty, table.columns)
                };
                members.push(Member {
                    of: Rc::new(of),
                    ast: d.ast,
                    clauses: d.clauses,
                    names: names.clone(),
                    first_clause: table.first_clause,
                });
            }
        }
    }
    let first = members.first().map(|m: &Member<'_>| m.of.clone());
    let first = first.unwrap_or_else(|| Rc::new(of(TokIx(u32::MAX), Val::NONE, vec![0])));
    let mut judge = Judge::new(el, st, first);
    judge.gamma = (!members.is_empty()).then(|| cx.clone());
    (judge.members, judge.local, judge.names) = (members, local, names);
    judge.cases_of = told.cases_of;
    if let Some((at, callee)) = told.serving {
        let all = std::mem::take(&mut judge.members);
        let caller = |m: &&Member<'_>| m.clauses.iter().any(|c| c.span.covers(at));
        judge.of = all.iter().find(caller).map_or(judge.of, |m| m.of.clone());
        judge.callee = all.get(callee as usize).map(|m| m.of.name);
    }
    for (case, empty) in told.missing {
        judge.empty = empty;
        owned::a_missing_case(&mut judge, case);
    }
    (judge.calls_as_told, judge.in_a_copy) = (told.calls, told.in_a_copy);
    owned::owned(&mut judge, failed)
}
