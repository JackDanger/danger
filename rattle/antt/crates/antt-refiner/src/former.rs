// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types, their formers, and written levels (s4 §4.2, §4.3).

use crate::face::Meeting;
use crate::wait::{Ends, On, Role, Speaks, Until, When};
use crate::{Called, Cx, El, Goal, Out, Res, Sort};
use antt_tree::Place;
use antt_tree::finding::parts::{BinderSort, Former, Sortless};
use antt_tree::finding::{
    BlankOrigin, CannotInfer, ExpectedType, KernelRejected, LevelOrigin, LevelTooLarge, Shown,
    Thing, TypeMismatch, Unsupported,
};
use antt_tree::made::Dead;
use antt_tree::syntax::{
    Binder, BinderKind, Face, Level as Written, LevelId, List, Tm as Text, TmId, Var,
};
use antt_values::level::MAX_WRITTEN;
use antt_values::{BlankId, Labels, Level, Name, Node, Tm, Val, View};

impl Sort {
    pub fn binder(self) -> Option<BinderSort> {
        match self {
            Sort::Interval => Some(BinderSort::Interval),
            Sort::Cof => Some(BinderSort::Cofibrations),
            Sort::Proof => Some(BinderSort::Proofs),
            _ => None,
        }
    }

    /// The level, or what stands there in no universe.
    pub fn kan(self) -> Result<Level, Sortless> {
        match self {
            Sort::Kan(l) => Ok(l),
            Sort::Pre => Err(Sortless::Pretype),
            Sort::Interval => Err(Sortless::Interval),
            Sort::Cof => Err(Sortless::Cofibrations),
            Sort::Proof => Err(Sortless::Proofs),
        }
    }
}

/// What the reading of a group's type for an earlier name has left: the number of the type, if nothing was open in it;
/// the reading; the depth before the group.
pub type Known = Option<(Option<u32>, crate::seal::First, u32)>;

#[derive(Clone, Copy)]
struct Telescope {
    e: TmId,
    binders: List<Binder>,
    /// of the first binder's names
    var: usize,
    known: Known,
    cod: TmId,
    /// the leading Πs of a declared type
    declared: bool,
}

#[derive(Default)]
struct Summands {
    number: u64,
    /// each with its highest offset
    params: Vec<(u32, u64)>,
    blanks: Vec<u64>,
    joined: bool,
}

impl El<'_, '_> {
    /// `e type`, by its form; rules call [`El::ty`].
    pub fn type_form(&mut self, cx: Cx, e: TmId) -> Res<(Out, Sort)> {
        self.type_within(cx, e, false)
    }

    /// A declared type, with its value: its leading Πs may be implicit.
    pub fn ty_declared(&mut self, cx: Cx, e: TmId) -> Res<(Out, Sort)> {
        let outer = std::mem::replace(&mut self.now.in_a_type, true);
        let read = self.until_it_ends(|el| el.part_by_part(|el| el.type_within(cx, e, true)));
        self.now.in_a_type = outer;
        let (out, sort) = read?;
        Ok((self.valued(cx, out), sort))
    }

    #[inline]
    fn type_within(&mut self, cx: Cx, e: TmId, declared: bool) -> Res<(Out, Sort)> {
        let (cx, outer) = (self.arrived(cx, e), self.told.in_hand.replace(e));
        let found = self.type_by_its_form(cx, e, declared);
        self.told.in_hand = outer;
        let (out, sort) = found?;
        self.mark_read(e);
        self.hover_type(cx, e, out.tm, sort);
        Ok((out, sort))
    }

    fn type_by_its_form(&mut self, cx: Cx, e: TmId, declared: bool) -> Res<(Out, Sort)> {
        self.m.a_rule();
        let at = self.tree.at(e);
        let (tm, sort) = match self.tree[e] {
            Text::Type(l) => {
                let l = self.level(cx, l, at)?;
                let (tm, val) = (self.mk(Node::Type(l)), self.m.universe_at(l));
                if !self.m.terms.has_blank(l) {
                    self.mark_read_as(e, tm);
                }
                return Ok((Out { tm, val }, Sort::Kan(self.m.level_succ(l))));
            }
            Text::Pi(binders, cod) => {
                let implicit =
                    |b: &&Binder| matches!(b.kind, BinderKind::Implicit | BinderKind::Instance);
                if !declared && let Some(b) = self.tree[binders].iter().find(implicit) {
                    let instance = b.kind == BinderKind::Instance;
                    let named = |&x: &Var| Thing::Label(self.tree[x].name, instance);
                    let (binder, at) = (self.tree[b.vars].first().map(named), self.tree.at(b.ty));
                    return Err(Unsupported::ImplicitBinderInsideAType { binder }.at(at));
                }
                let (var, known) = (0, None);
                self.pi(
                    cx,
                    Telescope {
                        e,
                        binders,
                        var,
                        known,
                        cod,
                        declared,
                    },
                )?
            }
            Text::I => (self.mk(Node::Interval), Sort::Interval),
            Text::F => (self.mk(Node::CofSort), Sort::Cof),
            Text::Prf(phi) => {
                let phi = self.cof(cx, phi, at)?;
                (self.mk(Node::PrfSort(phi.tm)), Sort::Proof)
            }
            Text::Ext(dims, family, faces) => self.extension_type(cx, at, dims, family, faces)?,
            Text::Sub(base, faces) => (self.subtype(cx, base, faces)?, Sort::Pre),
            Text::Times(parts) => {
                let each = self.tree[parts].iter().flat_map(|b| {
                    let vars = &self.tree[b.vars];
                    (0..b.positions()).map(|k| (vars.get(k).copied(), b.ty))
                });
                let parts = Vec::from_iter(each);
                let labels = self.product_labels(parts.len());
                self.record_type(cx, labels, &parts, false)?
            }
            Text::RecTy(fields) => {
                let fields = &self.tree[fields];
                let names = Vec::from_iter(fields.iter().map(|f| self.name(f.label.name)));
                let parts = Vec::from_iter(fields.iter().map(|f| (Some(f.var), f.ty)));
                let labels = self.m.out().labels(&names);
                self.record_type(cx, labels, &parts, true)?
            }
            Text::RecordLit(fields) if fields.is_empty() => {
                let labels = self.m.out().labels(&[]);
                self.record_type(cx, labels, &[], true)?
            }
            Text::Let { .. } => return self.type_let(cx, e),
            Text::Sys(faces) if faces.is_empty() => {
                return Err(CannotInfer::EmptySystemAsAType.at(at));
            }
            Text::Sys(faces) if self.a_face_is_a_pretype(cx, faces)? => {
                (self.system_of_pretypes(cx, e, faces)?, Sort::Pre)
            }
            Text::Blank => {
                let (_, out, l) = self.type_blank(cx, at, BlankOrigin::Written, Role::Free);
                self.hover(cx, || crate::hover::Noted::Written(at, out.tm));
                return Ok((out, Sort::Kan(l)));
            }
            Text::Hole { .. } => return Ok(self.type_hole(cx, e)),
            Text::Unfold(names, body) => return self.unfold_type(cx, e, names, body),
            text => {
                let form = match text {
                    Text::Sys(_) => "system",
                    Text::Hcom { .. } => "composition",
                    _ if self.is_plain_elim(e) => "`elim`",
                    _ if self.is_printed_blank(e) => "blank",
                    _ => return self.term_as_type(cx, e),
                };
                let level = self.level_blank(at, LevelOrigin::OfAForm(form));
                let out = self.check(cx, e, Goal::part(self.m.universe_at(level)))?;
                return Ok((out, Sort::Kan(level)));
            }
        };
        Ok((Out::term(tm), sort))
    }

    /// `elim e [ … ]`
    fn is_plain_elim(&self, e: TmId) -> bool {
        matches!(self.tree[e], Text::Elim { subject: Some(_), motives, .. } if motives.is_empty())
    }

    /// A term that is no type former, as a type (s4 §4.1).
    fn term_as_type(&mut self, cx: Cx, e: TmId) -> Res<(Out, Sort)> {
        let mark = self.mark();
        let (at, (out, of)) = (self.tree.at(e), self.synth(cx, e, false)?);
        let (out, of) = self.unwrapped(cx, at, out, of)?;
        let head = self.m.former(of);
        if let View::Type(l) = self.m.view(head) {
            return Ok((out, Sort::Kan(l)));
        }
        let level = self.level_blank(at, LevelOrigin::OfAForm("term"));
        let universe = self.m.universe_at(level);
        let open = self.m.blocker(head);
        let of_a_step = BlankOrigin::TypeOfBinder {
            binder: Thing::None,
        };
        let taken = |b: BlankId| match self.role(b) {
            Role::Hole => false,
            Role::Free if self.origin(b).what == of_a_step => true,
            _ if self.in_an_entry(cx) => false,
            // (a form is a text around the term, and solves nothing older)
            _ if self.now.began.is_none() => match self.ambient(cx).in_a_form {
                true => !self.born_before(mark, On::Blank(b)),
                false => self.now.in_a_let,
            },
            _ => self.no_check_can_wait(b),
        };
        if open.is_some_and(taken) {
            let out = self.meet(cx, e, out, of, Goal::part(universe))?;
            return Ok((out, Sort::Kan(level)));
        }
        let go = move |el: &mut El, _| {
            let head = el.m.former(of);
            if let View::Type(_) = el.m.view(head) {
                return el.meet(cx, e, out, of, Goal::part(universe));
            }
            let term = el.show_tm(cx, out.tm);
            Err(match el.stuck_on(head) {
                Some(sort) => CannotInfer::WhetherItIsAType { term, sort }.at(at),
                None => ExpectedType::NotAType {
                    term,
                    actual: el.show(cx, of),
                }
                .at(at),
            })
        };
        let out = match self.now.began {
            None => (self.horizon(mark, Ends::TheText)).and_then(|()| go(self, When::Last)),
            Some(_) => self.wait(cx, universe, at, Until::Head(head), Speaks::Refuses, go),
        }?;
        Ok((out, Sort::Kan(level)))
    }

    /// The type of a group's names: read again for each, unless the first reading serves (s4 §4.3).
    pub fn type_of_group(&mut self, cx: Cx, e: TmId, known: &mut Known) -> Res<(Out, Sort)> {
        let mut earlier = None;
        if let Some((Some(k), first, _)) = *known {
            let (out, sort, from) = self.records.groups[k as usize];
            // (a face may have been assumed between the names, under which a call sees other types)
            let there = self.ambient(from).assumed == self.ambient(cx).assumed;
            let tm = self.weaken(out.tm, from, cx);
            let val = if there { out.val } else { self.eval(cx, tm) };
            if there || !self.has_calls_alone(e)? {
                self.serves_another(first);
                return Ok((Out { tm, val }, sort));
            }
            earlier = Some(val);
        }
        let before = known.map_or(cx.depth(), |it| it.2);
        let blind = known.map_or(cx, |_| self.blind_from(cx, before));
        let (reading, mark) = (self.once_more(blind, known.map(|it| it.1))?, self.mark());
        let (out, sort) = self.ty(reading, e, true)?;
        self.type_ends(reading, mark)?;
        self.part_ends(mark, false)?;
        if let Some(earlier) = earlier.filter(|_| self.group_holds(crate::text::UNFOLD)) {
            self.calls_give_one_type(cx, e, [earlier, out.val])?;
        }
        let first = self.first_reading(e, reading, &[out.tm], mark);
        let kept = first.serves.then(|| {
            self.records.groups.push((out, sort, cx));
            self.records.groups.len() as u32 - 1
        });
        *known = Some((kept, first, before));
        Ok((out, sort))
    }

    fn pi(&mut self, cx: Cx, mut t: Telescope) -> Res<(Tm, Sort)> {
        self.m.meter.probe();
        let Some(&b) = self.tree[t.binders].first() else {
            let (cod, sort) = self.type_within(cx, t.cod, t.declared)?;
            return match sort.binder() {
                None => Ok((cod.tm, sort)),
                Some(codomain_is) => {
                    Err(ExpectedType::CodomainOfAFunctionType { codomain_is }
                        .at(self.tree.at(t.cod)))
                }
            };
        };
        let (dom, sort) = self.type_of_group(cx, b.ty, &mut t.known)?;
        let x = self.tree[b.vars].get(t.var).copied();
        t.var += 1;
        if t.var == b.positions() {
            (t.binders, t.var, t.known) = (t.binders.skip(1), 0, None);
        }
        let called = x.map_or(Called::Hint(Name(0)), Called::Var);
        let (name, (inner, _)) = (self.binder_name(called), self.bind(cx, called, dom.val));
        let (cod, whole) = if sort == Sort::Proof {
            if let Some(x) = x {
                let (name, domain) = (Thing::Var(x), self.tree.at(b.ty));
                return Err(
                    TypeMismatch::ProofOfACofibrationNamed { name, domain }.at(self.tree[x].at)
                );
            }
            let rest = self.tree[t.binders].first().map_or(t.cod, |b| b.ty);
            let (phi, at) = (self.m.part(dom.val, 0), self.tree.at(t.e));
            if !t.binders.is_empty() {
                let parts = self.tree[t.binders].iter().map(|b| b.ty).chain([t.cod]);
                self.binders_passed_over(inner, phi, [rest, t.e], Dead::Telescope, parts);
            }
            let cod = self.type_under(inner, phi, (rest, at), true, &mut |el, cx| {
                Ok(el.pi(cx, t)?.0)
            })?;
            (cod, Sort::Pre)
        } else {
            match (sort, self.pi(inner, t)?) {
                (Sort::Kan(a), (cod, Sort::Kan(b))) => (cod, Sort::Kan(self.m.level_max(a, b))),
                (_, (cod, _)) => (cod, Sort::Pre),
            }
        };
        Ok((self.m.out().pi(name, dom.tm, cod), whole))
    }

    /// A type in a universe, with its value if that is wanted; `refuse` says what else stands there.
    pub fn kan_type(
        &mut self,
        cx: Cx,
        e: TmId,
        want: bool,
        refuse: impl FnOnce(Sortless, Shown) -> ExpectedType,
    ) -> Res<(Out, Level)> {
        let (out, sort) = self.ty(cx, e, want)?;
        match sort.kan() {
            Ok(l) => Ok((out, l)),
            Err(it) => Err(refuse(it, self.show_tm(cx, out.tm)).at(self.tree.at(e))),
        }
    }

    fn record_type(
        &mut self,
        mut cx: Cx,
        labels: Labels,
        parts: &[(Option<Var>, TmId)],
        labeled: bool,
    ) -> Res<(Tm, Sort)> {
        let (mut fields, mut level) = (Vec::with_capacity(parts.len()), self.m.level_nat(0));
        let mut known = None;
        for (k, &(x, e)) in parts.iter().enumerate() {
            if k > 0 && parts[k - 1].1 != e {
                known = None;
            }
            let (a, sort) = self.type_of_group(cx, e, &mut known)?;
            let l = sort.kan().map_err(|component_is| {
                let ty = self.show_tm(cx, a.tm);
                ExpectedType::ComponentInNoUniverse {
                    labeled,
                    component_is,
                    ty,
                }
                .at(self.tree.at(e))
            })?;
            level = self.m.level_max(level, l);
            fields.push(a.tm);
            cx = self
                .bind(cx, x.map_or(Called::Hint(Name(0)), Called::Var), a.val)
                .0;
        }
        Ok((self.mk(Node::RecTy(labels, &fields)), Sort::Kan(level)))
    }

    fn extension_type(
        &mut self,
        cx: Cx,
        at: Place,
        dims: List<Var>,
        family: TmId,
        faces: List<Face>,
    ) -> Res<(Tm, Sort)> {
        let tree = self.tree;
        let bind = |cx, &i| self.bind(cx, Called::Var(i), Val::INTERVAL).0;
        let (inner, mark) = (tree[dims].iter().fold(cx, bind), self.mark());
        let (a, level) = self.kan_type(inner, family, true, |family_is, ty| {
            ExpectedType::FamilyOfAnExtensionTypeInNoUniverse { family_is, ty }
        })?;
        self.part_ends(mark, true)?;
        let (ty, goal) = (|el: &mut El, s| el.m.subst(a.val, s), Goal::part(a.val));
        let (rows, _) = self.faces_of_a_type(|el| {
            el.faces(
                inner,
                faces,
                Former::ExtensionType,
                Val::TOP,
                &ty,
                goal,
                &mut |el, face| el.own_face(inner, (at, dims.len() as u32, a.tm), face),
            )
        })?;
        let names = Vec::from_iter(tree[dims].iter().map(|&i| self.name(tree[i].name)));
        let tm = (self.m.out()).named(Node::Ext(dims.len() as u32, a.tm, &rows), &names);
        Ok((tm, Sort::Kan(level)))
    }

    /// A face of an extension type names the type's dimensions alone, and can hold.
    fn own_face(&mut self, cx: Cx, (of, n, family): (Place, u32, Tm), face: Face) -> Res<Out> {
        use KernelRejected::*;
        let phi = self.cof(cx, face.cof, face.at)?;
        let (loose, at) = (self.m.terms.loose(phi.tm), face.at);
        if loose <= n && !self.branches(phi.val).is_empty() {
            return Ok(phi);
        }
        let (face, family) = (self.show_tm(cx, phi.tm), self.show_tm(cx, family));
        let cof = |ix| {
            self.m.terms.mentions(phi.tm, ix, ix + 1)
                && self.m.type_at(cx.k, cx.index(ix)) == Val::COF_SORT
        };
        Err(match () {
            _ if loose <= n => DeadFaceOfAnExtensionType { face },
            _ if (n..loose).any(cof) => FaceMentionsACofibrationVariable { of, face, family },
            _ => FaceMentionsAnOuterDimension { of, face, family },
        }
        .at(at))
    }

    fn subtype(&mut self, cx: Cx, base: TmId, faces: List<Face>) -> Res<Tm> {
        let mark = self.mark();
        let (a, sort) = self.ty(cx, base, true)?;
        self.part_ends(mark, false)?;
        if let Some(base_is) = sort.binder() {
            return Err(ExpectedType::BaseOfASubtype { base_is }.at(self.tree.at(base)));
        }
        let (ty, goal) = (|el: &mut El, s| el.m.subst(a.val, s), Goal::part(a.val));
        let (rows, _) = self.faces_of_a_type(|el| {
            el.faces(
                cx,
                faces,
                Former::Subtype,
                Val::TOP,
                &ty,
                goal,
                &mut |el, face| el.cof(cx, face.cof, face.at),
            )
        })?;
        let or = |phi, psi| self.mk(Node::Or(phi, psi));
        let any = rows.iter().map(|row| row[0]).reduce(or);
        let (phi, u) = (
            any.unwrap_or_else(|| self.mk(Node::Bot)),
            self.mk(Node::Sys(&rows)),
        );
        Ok(self.mk(Node::Sub(a.tm, phi, u)))
    }

    fn is_written_as_a_pretype(&mut self, e: TmId) -> bool {
        self.m.meter.probe();
        match self.tree[e] {
            Text::Sub(..) => true,
            Text::Pi(binders, cod) => {
                let dom = |el: &mut Self, a| {
                    matches!(el.tree[a], Text::I | Text::F | Text::Prf(_))
                        || el.is_written_as_a_pretype(a)
                };
                self.tree[binders].iter().any(|b| dom(self, b.ty))
                    || self.is_written_as_a_pretype(cod)
            }
            Text::Let { body, .. } | Text::Unfold(_, body) => self.is_written_as_a_pretype(body),
            Text::Sys(faces) => {
                (self.tree[faces].iter()).any(|f| self.is_written_as_a_pretype(f.body))
            }
            _ => false,
        }
    }

    fn a_face_is_a_pretype(&mut self, cx: Cx, faces: List<Face>) -> Res<bool> {
        for face in &self.tree[faces] {
            if self.is_written_as_a_pretype(face.body) {
                let phi = self.cof(cx, face.cof, face.at)?;
                if !self.branches(phi.val).is_empty() {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// A system of pretypes (s4 §4.3).
    fn system_of_pretypes(&mut self, cx: Cx, e: TmId, faces: List<Face>) -> Res<Tm> {
        let mut pieces = Vec::new();
        self.faces_of_a_type(|el| {
            for face in &el.tree[faces] {
                let (phi, at) = (el.cof(cx, face.cof, face.at)?, el.tree.at(face.body));
                let a = el.type_under(cx, phi.val, (face.body, at), false, &mut |el, cx| {
                    Ok(el.type_or_pretype(cx, face.body)?.0.tm)
                })?;
                let (what, row) = (|it| Meeting::Parts(Former::System, it), [phi, Out::term(a)]);
                let none = |_: &mut El, _| Val::NONE;
                el.meets_earlier((cx, at, Val::TOP), &mut pieces, row, (&what, true), &none)?;
            }
            Ok(())
        })?;
        let (rows, phis): (Vec<_>, Vec<_>) = pieces.iter().map(|it| (it.row, it.face)).collect();
        self.covered(cx, e, &phis)?;
        Ok(self.mk(Node::Sys(&rows)))
    }

    /// A type that is no binder sort.
    pub fn type_or_pretype(&mut self, cx: Cx, e: TmId) -> Res<(Out, Sort)> {
        let (out, sort) = self.ty(cx, e, false)?;
        match sort.binder() {
            None => Ok((out, sort)),
            Some(written) => Err(ExpectedType::BinderSortAsATerm { written }.at(self.tree.at(e))),
        }
    }

    /// A type former as a term, and its universe.
    pub fn synth_former(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
        let at = self.tree.at(e);
        if let Text::Cof(_) = self.tree[e] {
            return Err(ExpectedType::CofibrationAsATerm.at(at));
        }
        let (out, sort) = self.ty(cx, e, false)?;
        match (sort, sort.binder()) {
            (Sort::Kan(l), _) => Ok((out, self.m.universe_at(l))),
            (_, Some(written)) => Err(ExpectedType::BinderSortAsATerm { written }.at(at)),
            _ => {
                let ty = self.show_tm(cx, out.tm);
                Err(TypeMismatch::PretypeAsATerm { ty }.at(at))
            }
        }
    }

    fn summands(&mut self, l: LevelId, plus: u64, all: &mut Summands) {
        self.m.deeper();
        match self.tree[l] {
            Written::Num(n) => all.number = all.number.max(plus.saturating_add(n.into())),
            Written::Param(p) => match all.params.iter_mut().find(|it| it.0 == p) {
                Some(it) => it.1 = it.1.max(plus),
                None => all.params.push((p, plus)),
            },
            Written::Plus(l, n) => self.summands(l, plus.saturating_add(n), all),
            Written::Max(a, b) => {
                all.joined = true;
                self.summands(a, plus, all);
                self.summands(b, plus, all);
            }
            Written::Blank => all.blanks.push(plus),
        }
    }

    /// A written level (s4 §4.2).
    pub fn level(&mut self, cx: Cx, l: LevelId, at: Place) -> Res<Level> {
        self.level_over(cx, l, at, None)
    }

    /// A written level; with `one`, all its blanks are one blank, which is made for the first.
    pub fn level_over(
        &mut self,
        cx: Cx,
        l: LevelId,
        at: Place,
        one: Option<&mut Option<u32>>,
    ) -> Res<Level> {
        if let Written::Num(n @ ..=64) = self.tree[l] {
            return Ok(self.m.level_nat(n));
        }
        let mut all = Summands::default();
        self.summands(l, 0, &mut all);
        // (a bound names earlier parameters alone)
        for &(p, bound) in self.tree[self.tree[self.has_the_levels(cx)].bounds]
            .iter()
            .rev()
        {
            if let Some(&(_, plus)) = all.params.iter().find(|it| it.0 == p) {
                self.summands(bound, plus, &mut all);
            }
        }
        let offsets = all
            .params
            .iter()
            .map(|x| x.1)
            .chain(all.blanks.iter().copied());
        let (least, most) = (offsets.fold(all.number, u64::max), MAX_WRITTEN);
        if least > most {
            return Err(LevelTooLarge::BeyondTheBoundForWrittenLevels { most }.at(at));
        }
        let blank = |el: &mut Self, k| {
            let l = el.level_blank(at, LevelOrigin::Written);
            (el.m.terms.level_scope(l) - 1, k)
        };
        if let (Some(one), false) = (one, all.blanks.is_empty()) {
            let one = *one.get_or_insert_with(|| blank(self, 0).0);
            all.params.extend(all.blanks.drain(..).map(|k| (one, k)));
        }
        match all.blanks.iter().min() {
            Some(&k) if all.joined && all.params.iter().all(|x| x.1 >= k) => {
                let one = blank(self, k);
                let (l, least) = (self.m.level(0, vec![one]), self.m.level(least, all.params));
                self.hold_written_level(l, Some(least), at);
                Ok(l)
            }
            _ => {
                all.params
                    .extend(all.blanks.iter().map(|&k| blank(self, k)));
                let l = self.m.level(all.number, all.params);
                if !all.blanks.is_empty() {
                    self.hold_written_level(l, None, at);
                }
                Ok(l)
            }
        }
    }
}
