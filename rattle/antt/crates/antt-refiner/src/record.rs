// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tuples, records, projections and updates (s4 §4.5, §4.6).

use crate::call::Infers;
use crate::hover::Noted;
use crate::lam::Part;
use crate::wait::{On, Role, Speaks, Until};
use crate::{Called, Cx, El, Goal, Out, Res, told};
use antt_tree::finding::parts::FieldNamedBy;
use antt_tree::finding::{
    BlankOrigin, ExpectedRecord, Kind as Refused, Scope as OutOfScope, Shown, Thing, TypeMismatch,
};
use antt_tree::made::Hovered;
use antt_tree::rows::{Fixity, Kernel};
use antt_tree::syntax::{Label, List, Pat, Tm as Text, TmId};
use antt_tree::{Finding, Place};
use antt_values::{BlankId, ConId, Kind, Labels, Name, Node, RecId, Tm, Val, View};

#[derive(Default)]
pub struct State {
    /// the data declarations that have literals (literal.rs)
    pub bound: [Option<Option<u32>>; 3],
    /// the numerals that are written out in constructors, by the successor (literal.rs)
    pub unary: antt_values::hash::Map<ConId, Vec<Tm>>,
    /// the types of binder groups, each in its context (former.rs)
    pub groups: Vec<(Out, crate::Sort, Cx)>,
    /// of a declared record's field: whether it is hidden here, and its skeleton
    fields: antt_values::hash::Map<(RecId, usize), (bool, u32)>,
}

/// A record type in head form.
#[derive(Clone, Copy)]
struct Shape<'h> {
    ty: Val,
    tele: &'h [Tm],
    labels: Labels,
    names: &'h [Name],
    declared: Option<RecId>,
}

/// A field that an update gives: the labels that lead to it, and where they are written.
type Given = (Vec<Name>, Label, TmId);

fn bare(name: Name) -> Thing {
    Thing::Bare(told::sym(name))
}

fn not_a_field(
    label: Thing,
    of: Shown,
    declared: Option<RecId>,
    updated: Option<Shown>,
) -> TypeMismatch {
    match declared {
        Some(_) => TypeMismatch::NotAFieldOfTheRecord {
            label,
            expected: of,
            updated,
        },
        None => TypeMismatch::NotAField { label, of },
    }
}

type Way = (Vec<Name>, Option<Fixity>);

impl<'h> El<'_, 'h> {
    /// The label that is this number.
    fn number(&mut self, k: usize) -> Name {
        self.m.out().position(k)
    }

    pub fn product_labels(&mut self, n: usize) -> Labels {
        self.m.out().positions(n)
    }

    fn shape(&mut self, ty: Val) -> Option<Shape<'h>> {
        let (declared, labels, tele) = match self.m.view(ty) {
            View::RecTy(labels, tele) => (None, labels, tele),
            View::Record(r, ..) => {
                let it = self.m.record(r);
                (Some(r), it.labels, &*it.fields)
            }
            _ => return None,
        };
        let names = self.m.terms.labels(labels);
        Some(Shape {
            ty,
            tele,
            labels,
            names,
            declared,
        })
    }

    fn is_product(&mut self, s: Shape) -> bool {
        s.declared.is_none() && s.tele.len() >= 2 && s.labels == self.product_labels(s.tele.len())
    }

    /// How a finding names a declared record or data type.
    pub fn thing_of_type(&mut self, ty: Val) -> Thing {
        let it = match self.m.view(ty) {
            View::Data(d, sort, ..) => {
                let data = self.m.outer_id(d.0).1;
                Kernel::Sort(antt_tree::ids::Sort { data, sort })
            }
            View::Record(r, ..) => Kernel::Record(self.m.outer_id(r.0).1),
            _ => return Thing::None,
        };
        self.looks.row_of(it).map_or(Thing::None, Thing::Item)
    }

    fn field_row(&mut self, s: Shape, k: usize) -> (bool, u32) {
        let Some(r) = s.declared else {
            return (false, 0);
        };
        if let Some(&known) = self.records.fields.get(&(r, k)) {
            return known;
        }
        let (wire, params) = (self.m.outer_id(r.0).1, self.m.record(r).params.len() as u32);
        let row = self.looks.field(wire, k as u32);
        let skeleton = row.map_or(0, |row| self.skeleton_of_row(row, params + 1));
        let found = (self.looks.field_is_hidden(wire, k as u32), skeleton);
        self.records.fields.insert((r, k), found);
        found
    }

    fn has_private(&mut self, s: Shape) -> bool {
        s.declared.is_some() && (0..s.tele.len()).any(|k| self.field_row(s, k).0)
    }

    /// Field `k` of a record in hand, and its type.
    fn field(&mut self, cx: Cx, s: Shape, record: Out, k: usize) -> (Out, Val) {
        let named = self.m.names_inner(s.tele[k], k);
        let record = if named {
            self.valued(cx, record)
        } else {
            record
        };
        let (tm, ty) = (
            self.mk(Node::Proj(record.tm, s.names[k])),
            self.m.field_type(s.ty, record.val, k),
        );
        let val = (record.val.some()).map_or(Val::NONE, |r| self.m.proj(r, s.names[k]));
        (Out { tm, val }, ty)
    }

    /// The labels that lead to what `record.wanted` means, through the fields that a declared record opens; and the fixity that the line which lists it gives.
    fn way(&mut self, cx: Cx, s: Shape, record: Out, wanted: Name) -> Option<Way> {
        if s.names.contains(&wanted) {
            return Some((vec![wanted], None));
        }
        self.m.deeper();
        let (wire, text) = (self.m.outer_id(s.declared?.0).1, self.m.text_of(wanted));
        (0..s.tele.len()).find_map(|k| {
            let opened = self.looks.field_is_opened(wire, k as u32) == Some(true);
            let lends = &self
                .looks
                .row(self.looks.field(wire, k as u32).filter(|_| opened)?)
                .lends;
            let (rest, fixity) = if lends.is_empty() {
                let record = self.valued(cx, record);
                let (inner, ty) = self.field(cx, s, record, k);
                let ty = self.m.former(ty);
                let further = self.shape(ty)?;
                self.way(cx, further, inner, wanted)?
            } else {
                let lent = lends.iter().find(|it| it.name == text)?;
                (
                    lent.way.iter().map(|l| self.m.name(l)).collect(),
                    lent.fixity,
                )
            };
            Some(([vec![s.names[k]], rest].concat(), fixity))
        })
    }

    /// The projection `e` from a term in hand (s4 §4.5): the term, its type, and its skeleton. It does not wait.
    pub fn project(&mut self, cx: Cx, e: TmId, out: Out, ty: Val) -> Res<(Out, Val, u32)> {
        let at = self.tree.at(e);
        let (label, asked, written) = match self.tree[e] {
            Text::Proj(_, label) => (self.name(label.name), None, label.at),
            Text::ProjN(_, k, written) => (self.number(k as usize), Some(k), written),
            _ => unreachable!(),
        };
        let (by, noted) = (FieldNamedBy::Projection, self.told.hovers.len());
        let found = self.project_label(cx, (at, written), (out, ty), (label, asked), by);
        self.the_last_field_counts(noted, Some(e));
        found
    }

    /// Projects by a label, which may be a number; the places are those of the whole and of the label.
    pub fn project_label(
        &mut self,
        cx: Cx,
        (at, written): (Place, Place),
        (out, ty): (Out, Val),
        (label, asked): (Name, Option<u32>),
        named_by: FieldNamedBy,
    ) -> Res<(Out, Val, u32)> {
        self.m.meter.probe();
        let (out, ty) = self.unwrapped(cx, at, out, ty)?;
        let (head, field) = (self.m.former(ty), bare(label));
        let Some(s) = self.shape(head) else {
            use ExpectedRecord::*;
            let (open, actual) = (self.m.blocker(head), self.show(cx, ty));
            return Err(match (open.map(told::blank), asked) {
                (Some(undetermined), Some(asked)) => PositionAtAnOpenType {
                    asked,
                    undetermined,
                },
                (Some(undetermined), None) => ProjectionAtAnOpenType {
                    field,
                    undetermined,
                },
                (None, Some(asked)) => PositionAtNoProduct { asked, actual },
                (None, None) => ProjectionAtNoRecord { field, actual },
            }
            .at(at));
        };
        if let Some(k) = s.names.iter().position(|&l| l == label) {
            let (hidden, skeleton) = self.field_row(s, k);
            if hidden {
                let record = self.thing_of_type(head);
                return Err(OutOfScope::PrivateField { field, record }.at(written));
            }
            self.told.field = (s.declared)
                .filter(|_| skeleton != 0 || self.wording)
                .and_then(|r| self.looks.field(self.m.outer_id(r.0).1, k as u32));
            self.hover_field(cx, Hovered::Token(written), s.declared, k, false);
            if let Some(steps) = &mut self.lifts.steps {
                let row = |r: RecId| self.looks.field(self.m.outer_id(r.0).1, k as u32);
                steps.push((label, s.declared.and_then(row), None));
            }
            let (out, ty) = self.field(cx, s, out, k);
            return Ok((out, ty, skeleton));
        }
        if let Some((way, fixity)) = s.declared.and_then(|_| self.way(cx, s, out, label)) {
            let step = |(out, ty, _), &l| {
                self.project_label(cx, (at, written), (out, ty), (l, None), named_by)
            };
            let found = way.iter().try_fold((out, ty, 0), step)?;
            if let Some(last) = self.lifts.steps.as_mut().and_then(|it| it.last_mut()) {
                last.2 = fixity.or(last.2);
            }
            return Ok(found);
        }
        let of = self.show(cx, ty);
        Err(match (s.declared, self.is_product(s), asked) {
            (Some(_), ..) => {
                let (term, ty) = (self.show_tm(cx, out.tm), self.show(cx, head));
                TypeMismatch::RecordHasNoField { field, term, ty }.at(written)
            }
            (_, true, Some(asked)) => TypeMismatch::ProductHasFewerComponents { asked, of }.at(at),
            (_, true, None) if named_by != FieldNamedBy::Open => {
                TypeMismatch::FieldNameAtAProduct { field, of }.at(written)
            }
            _ => TypeMismatch::HasNoField {
                of,
                label: field,
                named_by,
            }
            .at(written),
        })
    }

    /// The parts of a tuple's or a record's pattern, at a type that is not open.
    pub fn parts_of(&mut self, cx: Cx, pat: Pat, whole: Out, ty: Val, at: Place) -> Res<Vec<Part>> {
        let head = self.m.former(ty);
        let shape = self.shape(head);
        let part = |el: &mut Self, s, pat, k| {
            let (whole, ty) = el.field(cx, s, whole, k);
            Part { pat, whole, cx, ty }
        };
        match (pat, shape) {
            (Pat::Tuple(parts), Some(s)) if self.is_product(s) && s.tele.len() == parts.len() => {
                let tree = self.tree;
                let each = |(k, &pat)| part(self, s, pat, k);
                Ok(tree[parts].iter().enumerate().map(each).collect())
            }
            (Pat::Tuple(parts), _) => {
                let expected = self.show(cx, ty);
                Err(match shape {
                    Some(s) if s.declared.is_some() => {
                        let record = self.thing_of_type(head);
                        TypeMismatch::TuplePatternAtADeclaredRecord { record }.at(at)
                    }
                    Some(s) if self.is_product(s) => TypeMismatch::TuplePatternOfAnotherLength {
                        written: parts.len() as u32,
                        expected,
                        wanted: s.tele.len() as u32,
                    }
                    .at(at),
                    Some(_) => ExpectedRecord::TuplePatternAtALabeledRecord { expected }.at(at),
                    None => ExpectedRecord::TuplePatternAtNoProduct { expected }.at(at),
                })
            }
            (Pat::Record { parts, rest }, Some(s)) => {
                if !rest && self.has_private(s) {
                    let record = self.thing_of_type(head);
                    return Err(OutOfScope::PatternOfARecordWithPrivateFields { record }.at(at));
                }
                let (mut found, mut met) = (Vec::new(), vec![false; s.tele.len()]);
                let mut binds = None;
                for &(label, pat) in &self.tree[parts] {
                    let (name, field) = (self.name(label.name), Thing::Text(label.name));
                    let Some(k) = s.names.iter().position(|&l| l == name) else {
                        return Err(TypeMismatch::HasNoField {
                            of: self.show(cx, ty),
                            label: field,
                            named_by: FieldNamedBy::PatternOfARecord,
                        }
                        .at(label.at));
                    };
                    let (hidden, skeleton) = self.field_row(s, k);
                    if skeleton != 0 && !matches!(self.tree[pat], Pat::Blank) {
                        binds = binds.or(Some(label));
                    }
                    if std::mem::replace(&mut met[k], true) {
                        return Err(TypeMismatch::FieldTwiceInAPattern { field }.at(label.at));
                    }
                    if hidden {
                        let record = self.thing_of_type(head);
                        return Err(OutOfScope::PrivateField { field, record }.at(label.at));
                    }
                    self.hover_field(cx, Hovered::Token(label.at), s.declared, k, false);
                    found.push(part(self, s, pat, k));
                }
                let Some(k) = met.iter().position(|&it| !it && !rest) else {
                    let refuse = |it: Label| {
                        let field = Thing::Text(it.name);
                        Err(TypeMismatch::PatternBindsAFieldWithImplicits { field }.at(it.at))
                    };
                    return binds.map_or(Ok(found), refuse);
                };
                Err(TypeMismatch::PatternOfARecordLeavesOutAField {
                    of: self.show(cx, ty),
                    field: bare(s.names[k]),
                }
                .at(at))
            }
            (Pat::Record { .. }, None) => {
                let expected = self.show(cx, ty);
                Err(ExpectedRecord::PatternOfARecordAtNoRecord { expected }.at(at))
            }
            _ => Err(Finding::internal(
                at,
                "a binder has a pattern that can fail; match on the variable in the body",
            )),
        }
    }

    /// Builds the fields in the type's order, field k by `one`. A run that words a refusal reads on past a wrong part
    /// (s4 §4.6); an outer `Err` ends it.
    fn fields(
        &mut self,
        (cx, e): (Cx, TmId),
        s: Shape<'h>,
        mut one: impl FnMut(&mut Self, usize, Goal) -> Res<Res<Out>>,
    ) -> Res<Res<Out>> {
        let named = self.m.named_later(s.tele);
        let mut at = self.m.record_fields(s.ty).expect("a record type").0;
        let mut terms = Vec::with_capacity(s.tele.len());
        let mut wrong = Vec::new();
        for (k, (&a, want)) in s.tele.iter().zip(named).enumerate() {
            let (ty, ahead) = (self.m.eval_in(at, a), self.field_row(s, k).1);
            let read = wrong.is_empty() || self.first_open(ty).is_none();
            let found = match read {
                true => Some(one(
                    self,
                    k,
                    Goal {
                        want,
                        ahead,
                        ..Goal::part(ty)
                    },
                )?),
                false => None,
            };
            let out = match found {
                Some(Ok(out)) => out,
                Some(Err(no)) if !self.wording || no.is_declined() => return Ok(Err(no)),
                // (what names an item that is not admitted is no fault of the text)
                Some(Err(no)) if no.kind() == Refused::DependsOnUnadmitted => {
                    wrong.extend(wrong.is_empty().then_some(no));
                    break;
                }
                no => {
                    wrong.extend(no.and_then(Result::err));
                    self.blank(cx, ty, self.tree.at(e), BlankOrigin::StandIn, Role::StandIn)
                        .1
                }
            };
            at = self.m.push_on(at, if want { out.val } else { Val::DEAD });
            terms.push(out.tm);
        }
        let mut wrong = wrong.into_iter();
        Ok(match wrong.next() {
            Some(first) => Err(first.and_also(wrong)),
            None => Ok(Out::term(self.mk(Node::Rec(s.labels, &terms)))),
        })
    }

    /// A tuple against a type (s4 §4.6).
    pub fn check_tuple(&mut self, cx: Cx, e: TmId, parts: List<TmId>, goal: Goal) -> Res<Out> {
        self.at_its_head(cx, e, goal.ty, move |el| el.tuple(cx, e, parts, goal))
    }

    fn tuple(&mut self, cx: Cx, e: TmId, parts: List<TmId>, goal: Goal) -> Res<Out> {
        let (at, head) = (self.tree.at(e), self.m.former(goal.ty));
        let Some(s) = self.shape(head) else {
            if self.m.kind_of(head) == Some(Kind::HComType) {
                return self.check_box(cx, e, parts, head);
            }
            return Err(match self.open_or_shown(cx, goal.ty) {
                Ok(undetermined) => ExpectedRecord::TupleAtAnOpenType { undetermined }.at(at),
                Err(expected) => ExpectedRecord::TupleAtNoProduct { expected }.at(at),
            });
        };
        let labels = self.product_labels(parts.len());
        let numbered = self.m.terms.labels(labels);
        let place = |l| numbered.iter().position(|it| it == l);
        let order = match s.labels == labels {
            true => Some(Vec::from_iter(0..parts.len())),
            false => s.declared.and_then(|_| s.names.iter().map(place).collect()),
        };
        match order.filter(|it| it.len() == parts.len()) {
            Some(order) => {
                self.may_be_built(s, at)?;
                self.fields((cx, e), s, |el, k, goal| {
                    Ok(el.check(cx, el.tree[parts][order[k]], goal))
                })?
            }
            _ => {
                let expected = self.show(cx, goal.ty);
                let all = self.product_labels(s.tele.len());
                let numbers = self.m.terms.labels(all);
                let numbered = s.tele.len() >= 2 && s.names.iter().all(|l| numbers.contains(l));
                Err(if self.is_product(s) || s.declared.is_some() && numbered {
                    let (written, wanted) = (parts.len() as u32, s.tele.len() as u32);
                    TypeMismatch::TupleOfAnotherLength {
                        written,
                        wanted,
                        expected,
                    }
                    .at(at)
                } else if s.declared.is_some() {
                    ExpectedRecord::TupleAtADeclaredRecord { expected }.at(at)
                } else {
                    ExpectedRecord::TupleAtALabeledRecord { expected }.at(at)
                })
            }
        }
    }

    fn may_be_built(&mut self, s: Shape, at: Place) -> Res {
        if !self.has_private(s) {
            return Ok(());
        }
        let record = self.thing_of_type(s.ty);
        Err(OutOfScope::RecordValueWithPrivateFields { record }.at(at))
    }

    /// A record value against a type (s4 §4.6).
    pub fn check_record(
        &mut self,
        cx: Cx,
        e: TmId,
        fields: List<(Label, TmId)>,
        goal: Goal,
    ) -> Res<Out> {
        self.at_its_head(cx, e, goal.ty, move |el| {
            el.record_value(cx, e, fields, goal)
        })
    }

    fn no_record_type(&mut self, cx: Cx, at: Place, ty: Val) -> Finding {
        match self.open_or_shown(cx, ty) {
            Ok(undetermined) => ExpectedRecord::RecordValueAtAnOpenType { undetermined }.at(at),
            Err(expected) => ExpectedRecord::RecordValueAtNoRecordType { expected }.at(at),
        }
    }

    fn record_value(
        &mut self,
        cx: Cx,
        e: TmId,
        fields: List<(Label, TmId)>,
        goal: Goal,
    ) -> Res<Out> {
        let (at, head) = (self.tree.at(e), self.m.former(goal.ty));
        let Some(s) = self.shape(head) else {
            if fields.is_empty() && matches!(self.m.view(head), View::Type(_)) {
                let (out, ty) = self.synth_former(cx, e)?;
                return self.meet(cx, e, out, ty, goal);
            }
            return Err(self.no_record_type(cx, at, goal.ty));
        };
        self.may_be_built(s, at)?;
        let (mut given, mut extra) = (vec![None; s.tele.len()], None);
        for (j, &(label, text)) in self.tree[fields].iter().enumerate() {
            let name = self.name(label.name);
            let k = match s.names.get(j) {
                Some(&l) if l == name => Some(j),
                _ => s.names.iter().position(|&l| l == name),
            };
            match k {
                Some(k) if given[k].replace((label.at, text)).is_some() => {
                    let field = Thing::Text(label.name);
                    return Err(TypeMismatch::FieldGivenTwice { field }.at(label.at));
                }
                Some(k) => self.hover_field(cx, Hovered::Token(label.at), s.declared, k, true),
                None => extra = extra.or(Some(label)),
            }
        }
        let wrong = |el: &mut Self, missing: Option<usize>| {
            Some(match (extra, missing, s.declared) {
                (Some(written), _, declared) => {
                    let (label, of) = (Thing::Text(written.name), el.show(cx, goal.ty));
                    not_a_field(label, of, declared, None).at(written.at)
                }
                (None, Some(_), Some(_)) => {
                    let left = s.names.iter().zip(&given).filter(|it| it.1.is_none());
                    let (record, fields) = (el.thing_of_type(head), left.map(|it| bare(*it.0)));
                    TypeMismatch::MissingFieldsOfARecord {
                        record,
                        fields: fields.collect(),
                    }
                    .at(at)
                }
                (None, Some(k), None) => {
                    let (field, of) = (bare(s.names[k]), el.show(cx, goal.ty));
                    TypeMismatch::MissingField { field, of }.at(at)
                }
                (None, None, _) => return None,
            })
        };
        let missing = given.iter().position(Option::is_none);
        if let Some(refusal) = s.declared.and_then(|_| wrong(self, missing)) {
            return Err(refusal);
        }
        let out = self.fields((cx, e), s, |el, k, goal| match given[k] {
            Some((label, text)) => {
                el.hover(cx, || Noted::Label(label, goal.ty));
                Ok(el.check(cx, text, goal))
            }
            None => Err(wrong(el, Some(k)).expect("a refusal")),
        })?;
        wrong(self, None).map_or(out, Err)
    }

    /// `record r { f = e }` against a type (s4 §4.6).
    pub fn check_update(
        &mut self,
        cx: Cx,
        e: TmId,
        r: TmId,
        fields: List<(Label, TmId)>,
        goal: Goal,
    ) -> Res<Out> {
        let (head, ty) = (self.m.former(goal.ty), goal.ty);
        let go = move |el: &mut El| {
            let old = el.check(cx, r, Goal::wanted(ty))?;
            el.update(cx, e, (old, ty), fields)
        };
        match self.headed_by_a_blank(head) {
            true if self.infers(r) != Infers::No => {
                let (out, found) = self.synth_update(cx, e, r, fields, false)?;
                self.meet(cx, e, out, found, goal)
            }
            true => self.at_its_head(cx, e, ty, go),
            false => go(self),
        }
    }

    /// An update and the type of `r`; `states`: no type is expected, so the term states it.
    pub fn synth_update(
        &mut self,
        cx: Cx,
        e: TmId,
        r: TmId,
        fields: List<(Label, TmId)>,
        states: bool,
    ) -> Res<(Out, Val)> {
        let (old, ty) = self.synth(cx, r, true)?;
        let (old, ty) = self.unwrapped(cx, self.tree.at(r), old, ty)?;
        let out = self.at_its_head(cx, e, ty, move |el| {
            let new = el.update(cx, e, (old, ty), fields)?;
            if !states {
                return Ok(new);
            }
            let stated = el.quote(cx, ty);
            Ok(Out::term(el.mk(Node::The(stated, new.tm))))
        })?;
        Ok((out, ty))
    }

    fn update(
        &mut self,
        cx: Cx,
        e: TmId,
        (old, ty): (Out, Val),
        fields: List<(Label, TmId)>,
    ) -> Res<Out> {
        let open = move |el: &mut El| {
            let noted = el.told.hovers.len();
            let open = el.paths_lead((cx, old, ty), fields);
            el.told.hovers.truncate(noted);
            open.ok()?.map(On::Blank)
        };
        let (at, until) = (self.tree.at(e), Until::Asked(Box::new(open)));
        self.wait(cx, ty, at, until, Speaks::Refuses, move |el, _| {
            el.update_now(cx, e, (old, ty), fields)
        })
    }

    /// The blank on which the type of a field is stuck, through which a label leads.
    fn paths_lead(
        &mut self,
        (cx, old, ty): (Cx, Out, Val),
        fields: List<(Label, TmId)>,
    ) -> Res<Option<BlankId>> {
        for &(label, _) in &self.tree[fields] {
            let (mut at, by) = ((old, ty), FieldNamedBy::Projection);
            for step in self.tree.name(label.name).split('.') {
                let head = self.m.former(at.1);
                if let open @ Some(_) = self.m.blocker(head) {
                    return Ok(open);
                }
                let step = (self.m.name(step), None);
                let (out, ty, _) = self.project_label(cx, (label.at, label.at), at, step, by)?;
                at = (out, ty);
            }
        }
        Ok(None)
    }

    fn update_now(
        &mut self,
        cx: Cx,
        e: TmId,
        (old, ty): (Out, Val),
        fields: List<(Label, TmId)>,
    ) -> Res<Out> {
        let each = |&(label, text): &(Label, TmId)| {
            let way = self
                .tree
                .name(label.name)
                .split('.')
                .map(|l| self.m.name(l));
            (way.collect(), label, text)
        };
        let given: Vec<Given> = self.tree[fields].iter().map(each).collect();
        // a path is one that can be projected
        let noted = self.told.hovers.len();
        for (way, label, _) in given.iter().filter(|it| it.0.len() > 1) {
            let (by, text) = (FieldNamedBy::Projection, self.tree.name(label.name));
            let plain = label.at.end.checked_sub(label.at.start) == Some(text.len() as u32);
            let mut next = label.at.start;
            let mut steps = way.iter().zip(text.split('.'));
            steps.try_fold((old, ty, 0), |(out, ty, _), (&l, step)| {
                let (start, end) = (next, next.wrapping_add(step.len() as u32));
                next = end.wrapping_add(1);
                let at = match plain {
                    true => (Place { end, ..label.at }, Place { start, end }),
                    false => (label.at, label.at),
                };
                self.project_label(cx, at, (out, ty), (l, None), by)
            })?;
        }
        self.told.hovers.truncate(noted);
        let mut root = old.tm;
        while let Node::Proj(inner, _) = self.m.node(root) {
            root = inner;
        }
        if let Node::Var(_) = self.m.node(root) {
            return self.given_anew((cx, e), (old, ty), given, "");
        }
        let (name, stated) = (Name(0), self.quote(cx, ty));
        let inner = self.define(cx, Called::Hint(name), ty, old.val);
        let x = Out {
            tm: self.m.out().var(0),
            ..old
        };
        let new = self.given_anew((inner, e), (x, ty), given, "")?;
        Ok(Out::term(self.m.out().let_in(name, stated, old.tm, new.tm)))
    }

    /// `under`: the labels on the way here, each with its dot.
    fn given_anew(
        &mut self,
        (cx, e): (Cx, TmId),
        (old, ty): (Out, Val),
        given: Vec<Given>,
        under: &str,
    ) -> Res<Out> {
        self.m.meter.probe();
        let (at, head) = (self.tree.at(e), self.m.former(ty));
        let Some(s) = self.shape(head) else {
            return Err(self.no_record_type(cx, at, ty));
        };
        self.may_be_built(s, at)?;
        let mut each: Vec<Vec<Given>> = vec![Vec::new(); s.tele.len()];
        for (way, label, text) in given {
            let field = Thing::Text(label.name);
            let Some((first, _)) = self.way(cx, s, old, way[0]) else {
                let (of, updated) = (self.show(cx, ty), self.show_tm(cx, old.tm));
                return Err(not_a_field(field, of, s.declared, Some(updated)).at(label.at));
            };
            let k = s
                .names
                .iter()
                .position(|&l| l == first[0])
                .expect("a field of the record");
            let rest = [&first[1..], &way[1..]].concat();
            if let Some(other) = each[k].iter().find(|it| it.0.is_empty() != rest.is_empty()) {
                let part = if rest.is_empty() { other.1 } else { label };
                let field = format!("{under}{}", self.m.text_of(first[0]));
                let (field, part) = (bare(self.m.name(&field)), Thing::Text(part.name));
                return Err(TypeMismatch::FieldGivenWholeAndInPart { field, part }.at(label.at));
            }
            each[k].push((rest, label, text));
        }
        let again = |all: &Vec<Given>| Some(all.get(1).filter(|it| it.0.is_empty())?.1);
        if let Some(it) = each.iter().find_map(again) {
            let field = Thing::Text(it.name);
            return Err(TypeMismatch::FieldGivenTwice { field }.at(it.at));
        }
        let changed = Vec::from_iter(each.iter().map(|it| !it.is_empty()));
        self.fields((cx, e), s, |el, k, goal| {
            let inside = std::mem::take(&mut each[k]);
            if let [(way, label, text)] = &inside[..]
                && way.is_empty()
            {
                el.hover_field(cx, Hovered::Token(label.at), s.declared, k, true);
                el.hover(cx, || Noted::Label(label.at, goal.ty));
                return Ok(el.check(cx, *text, goal));
            }
            let ((kept, was), in_part) = (el.field(cx, s, old, k), !inside.is_empty());
            let names = |&j: &usize| {
                let ix = (k - 1 - j) as u32;
                changed[j] && el.m.terms.mentions(s.tele[k], ix, ix + 1)
            };
            let names = (0..k).find(names);
            let build = |el: &mut Self| {
                let path = |el: &Self, k| format!("{under}{}", el.m.text_of(s.names[k]));
                let new = if in_part {
                    let under = path(el, k) + ".";
                    el.given_anew((cx, e), (kept, was), inside, &under)?
                } else {
                    kept
                };
                let Some(j) = names else {
                    return Ok(new);
                };
                let [field, names] = [k, j].map(|it| path(el, it));
                let [field, names] = [field, names].map(|it| bare(el.m.name(&it)));
                let kept = |expected, actual, reason| TypeMismatch::KeptFieldHasAnotherType {
                    field,
                    names,
                    expected,
                    actual,
                    reason,
                    in_part,
                };
                el.same_types(cx, at, [was, goal.ty], !in_part, kept)
                    .map(|()| new)
            };
            Ok(if goal.want || el.each_part_is_read() {
                el.guarded(cx, goal.ty, at, build)
            } else {
                build(el)
            })
        })?
    }
}
