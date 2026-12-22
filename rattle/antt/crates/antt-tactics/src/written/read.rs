// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes a value as a term in one of the forms: its head is computed as far as the form asks, and then its parts are written, each at its type.
//! Which bounded readings succeed turns on the steps charged here: beside what computing costs, one for each value that is new.

use super::{How, Written, bare};
use crate::tc::Tc;
use antt_values::cube::INDICES;
use antt_values::{
    Binder, Cx, DataId, FIELDS, Held, Kind, Machine, Name, Node, Ren, Run, Tag, Tm, Val, View,
};
use std::cell::Cell;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Form {
    As(How),
    /// [`Tc::evaluated`]
    Evaluated,
    /// the same, with every call unfolded
    Whole,
}

/// What a reading depends on: the value, its type if it is an introduction, the form and the place. How a blank is written depends on the values
/// of the context (`env`); for anything else the depth and the symbols that hold are enough.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Key {
    v: Val,
    ty: Val,
    env: Val,
    depth: u32,
    held: Held,
    form: Form,
}

/// Its reading may turn on its type.
fn wants_a_type(m: &Machine, v: Val) -> bool {
    use Kind::{Box, ExtLam, InS, VIn};
    matches!(v.tag(), Tag::Lam | Tag::Rec | Tag::Con)
        || matches!(m.kind_of(v), Some(ExtLam | InS | VIn | Box))
}

pub(super) struct Reader<'r, 'a, 'h> {
    tc: &'r mut Tc<'a, 'h>,
    /// where readings are kept; if none, in `tc.normals`
    own: Option<&'r mut Written>,
    /// of a bounded reading: the count of steps past which it gives up
    until: Option<u64>,
    /// the renaming for what is left to the machine's read-back
    by: Ren,
}

impl<'r, 'a, 'h> Reader<'r, 'a, 'h> {
    /// None if some part has no reading, or if `until` has passed.
    pub fn read(
        tc: &'r mut Tc<'a, 'h>,
        (own, until): (Option<&'r mut Written>, Option<u64>),
        cx: Cx,
        (v, ty): (Val, Val),
        form: Form,
    ) -> Option<Tm> {
        let by = Ren {
            calls: !matches!(form, Form::As(How::Letter | How::Ordered | How::Computed)),
            ..Ren::own(bare(cx))
        };
        let (moves, mut it) = (tc.m.moves(), Reader { tc, own, until, by });
        if std::mem::replace(&mut it.kept().moves, moves) != moves {
            it.kept().terms.clear();
        }
        it.term(cx.depth, v, ty, form)
    }

    fn kept(&mut self) -> &mut Written {
        self.own.as_deref_mut().unwrap_or(&mut self.tc.normals)
    }

    /// For a type, or a value that tells its own.
    fn untyped(&mut self, d: u32, v: Val, form: Form) -> Option<Tm> {
        self.term(d, v, Val::NONE, form)
    }

    /// `v` under `d` variables, those of the context and those that the reading has bound.
    fn term(&mut self, d: u32, v: Val, ty: Val, form: Form) -> Option<Tm> {
        self.tc.m.meter.probe();
        if let Form::As(How::From(level)) = form
            && let v = self.tc.fold(v)
            && v.tag() != Tag::Lam
            && !self.may_name(v, level)
        {
            return match level {
                0 => self.term(d, v, ty, Form::As(How::Folded)),
                _ => Some(self.tc.mk(Node::Star)),
            };
        }
        let v = self.head(v, form);
        if self.tc.m.kind_of(v).is_none_or(|it| it == Kind::Var) {
            return self.as_it_stands(d, v, Val::NONE);
        }
        let ty = match wants_a_type(self.tc.m, v) {
            true => self.tc.m.force(ty),
            false => Val::NONE,
        };
        let key = Key {
            v,
            ty,
            env: if v.meta() || ty.meta() {
                self.by.env
            } else {
                Val::NONE
            },
            depth: d,
            held: self.by.home.held(),
            form,
        };
        if let Some(&known) = self.kept().terms.get(&key) {
            return Some(known);
        }
        self.tc.m.deeper();
        if self.until.is_some() {
            self.tc.spend(1);
        }
        self.in_time()?;
        self.tc.m.meter.enters();
        let t = self.anew(d, v, ty, form);
        self.tc.m.meter.leaves();
        if let (Some(t), Some(())) = (t, self.in_time()) {
            self.kept().terms.insert(key, t);
            self.tc.m.holds_beside(2 * size_of::<(Key, Tm)>());
        }
        t
    }

    fn in_time(&self) -> Option<()> {
        (self.until.is_none_or(|it| self.tc.steps() <= it)).then_some(())
    }

    fn may_name(&mut self, v: Val, level: u32) -> bool {
        let own = self.own.as_deref_mut();
        own.is_none_or(|it| it.may_name(self.tc, v, level))
    }

    fn head(&mut self, v: Val, form: Form) -> Val {
        match form {
            Form::As(How::Folded | How::Letter | How::Ordered) => self.tc.fold(v),
            Form::As(How::Computed) => self.functions_unfolded(v),
            Form::Evaluated => self.tc.fold_calls(v),
            Form::As(How::From(_)) | Form::Whole => {
                let v = self.tc.fold(v);
                self.tc.m.force(v)
            }
        }
    }

    /// The head of `How::Computed`.
    fn functions_unfolded(&mut self, v: Val) -> Val {
        let tc = &mut *self.tc;
        let (mut v, mut unfolded) = (tc.fold(v), false);
        while let Some(d) = tc.called(v) {
            let ty = tc.m.type_text(d);
            v = match tc.m.node(ty) {
                Node::Pi(..) => tc.unfolding(v),
                _ if unfolded && tc.m.is_eliminated(v) => {
                    let whole = tc.m.force(v);
                    return if whole.neutral() { v } else { whole };
                }
                _ => break,
            };
            tc.m.tick();
            unfolded = true;
        }
        v
    }

    /// By the machine's read-back.
    fn as_it_stands(&mut self, d: u32, v: Val, ty: Val) -> Option<Tm> {
        self.tc.m.read_at(&self.by, v, ty, d).ok()
    }

    /// Each of `all`, at the type that `ty` gives for its number.
    fn each(
        &mut self,
        d: u32,
        all: Run<'h>,
        ty: &dyn Fn(&mut Machine<'h>, usize) -> Val,
        form: Form,
    ) -> Option<Vec<Tm>> {
        let one = |(k, x)| {
            let mut x = self.tc.fold(x);
            if form == Form::Whole {
                x = self.tc.m.force(x);
            }
            let m = &mut *self.tc.m;
            let ty = if wants_a_type(m, x) {
                ty(m, k)
            } else {
                Val::NONE
            };
            self.term(d, x, ty, form)
        };
        all.iter().enumerate().map(one).collect()
    }

    /// `v` is an application, or a constant at arguments.
    fn applied(&mut self, d: u32, v: Val, head: Tm, args: Run<'h>, form: Form) -> Option<Tm> {
        let at = |m: &mut Machine<'h>, k| {
            let ty = m.function(v).0;
            m.along(ty, args.to(k), true)
        };
        let args = self.each(d, args, &at, form)?;
        Some(self.tc.app(head, &args))
    }

    /// A constant at its arguments, which follow the first `front` parts of `v`.
    fn constant(&mut self, d: u32, v: Val, front: usize, form: Form) -> Option<Tm> {
        let (head, args) = (self.tc.m.constant_node(v), self.tc.m.parts(v).from(front));
        self.applied(d, v, head, args, form)
    }

    /// An eliminator at all its arguments: parameters, motives and cases, then indices and what it eliminates.
    fn eliminated(&mut self, d: u32, v: Val, form: Form) -> Option<Tm> {
        let m = &mut *self.tc.m;
        let View::Elim(sort, on, cases, indices) = m.view(v) else {
            unreachable!("an eliminator")
        };
        let part = m.elim_part(cases, Some(sort));
        let (head, (ty, shared)) = (m.constant_node(part), m.function(part));
        let data = m.data(DataId(m.aux(part)));
        let (computed, methods) = match form {
            Form::As(How::Folded | How::Letter) => {
                let first = data.params.len() + data.sorts.len();
                (shared.to(first), shared.from(first))
            }
            _ => (shared, Run::EMPTY),
        };
        // (the arguments are many, so their types are found in one pass: how many are passed, and the type that is left)
        let passed = Cell::new((0, ty));
        let at = |m: &mut Machine<'h>, k| {
            let (from, ty) = passed.get();
            let ty = m.along(ty, shared.to(k).from(from), false);
            passed.set((k, ty));
            m.along(ty, Run::EMPTY, true)
        };
        let mut shared = self.each(d, computed, &at, form)?;
        for method in methods.iter() {
            shared.push(self.as_it_stands(d, method, Val::NONE)?);
        }
        let head = self.tc.app(head, &shared);
        let at = |m: &mut Machine<'h>, k| {
            let ty = m.type_of(on);
            let ty = m.force(ty);
            match m.view(ty) {
                View::Data(..) => m.entry_type(ty, INDICES, k, |_, j| indices.get(j)),
                _ => Val::NONE,
            }
        };
        let mut args = self.each(d, indices, &at, form)?;
        args.push(self.untyped(d, on, form)?);
        Some(self.tc.app(head, &args))
    }

    /// The parts of `v`, whose head has been computed, under its former.
    fn anew(&mut self, d: u32, v: Val, ty: Val, form: Form) -> Option<Tm> {
        let moves_terms = matches!(form, Form::Evaluated | Form::Whole);
        let node = match self.tc.m.view(v) {
            View::Pi(..) => return self.pi(d, v, form),
            View::RecTy(labels, fields) => {
                let (at, mut earlier, mut all) = (self.tc.m.scope_of(v), Vec::new(), Vec::new());
                for (&field, d) in fields.iter().zip(d..) {
                    let field = self.tc.m.eval_with(at, &earlier, field);
                    all.push(self.untyped(d, field, form)?);
                    earlier.push(self.tc.m.read_var(d, field));
                }
                return Some(self.tc.mk(Node::RecTy(labels, &all)));
            }
            View::Ext(..) => return self.extension_type(d, v, form),
            View::Lam(binder @ (Binder::Term | Binder::Dim), _)
                if !self.tc.m.is_of_a_rule(self.tc.m.text_in(v)) =>
            {
                return self.function(d, v, binder, ty, form);
            }
            View::Lam(..) | View::InS(_) | View::Cube(Kind::VIn | Kind::Box) => {
                return self.as_it_stands(d, v, ty);
            }
            View::Function => match self.tc.m.kind(v) {
                Kind::Cases => {
                    let part = self.tc.m.elim_part(v, None);
                    return self.constant(d, part, 2, form);
                }
                Kind::ElimPart | Kind::DataPart => return self.constant(d, v, 2, form),
                Kind::RecordPart => return self.constant(d, v, 1, form),
                _ => return self.as_it_stands(d, v, ty),
            },
            View::Data(..) => return self.constant(d, v, 2, form),
            View::Record(..) | View::PathCon(..) | View::Rigid(..) | View::Call(..) => {
                return self.constant(d, v, 1, form);
            }
            View::Con(c, fields) => {
                let con = self.tc.m.con_ref(c);
                let at = |m: &mut Machine<'h>, k| match ty {
                    ty if matches!(m.view(ty), View::Data(d, ..) if d == con.data) => {
                        m.entry_type(ty, con.at, k, |_, j| fields.get(j))
                    }
                    _ => Val::NONE,
                };
                let all = self.each(d, fields, &at, form)?;
                return Some(self.tc.mk(Node::Con(c, &all)));
            }
            View::Rec(labels, fields) => {
                let at = |m: &mut Machine<'h>, k| match ty {
                    ty if matches!(m.view(ty), View::RecTy(..) | View::Record(..)) => {
                        m.entry_type(ty, FIELDS, k, |_, j| fields.get(j))
                    }
                    _ => Val::NONE,
                };
                let all = self.each(d, fields, &at, form)?;
                return Some(self.tc.mk(Node::Rec(labels, &all)));
            }
            View::ExtLam(line) => return self.path(d, v, line, ty, form),
            View::App(f, args) => {
                let head = self.untyped(d, f, form)?;
                return self.applied(d, v, head, args, form);
            }
            View::Proj(of, label) => Node::Proj(self.untyped(d, of, form)?, label),
            View::OutS(of) => Node::OutS(self.untyped(d, of, form)?),
            View::ExtApp(of, dims) => {
                let head = self.untyped(d, of, form)?;
                let dims = self.each(d, dims, &|_, _| Val::NONE, form)?;
                return Some(self.tc.mk(Node::ExtApp(head, &dims)));
            }
            View::Elim(..) => return self.eliminated(d, v, form),
            View::Kan(Kind::Coe | Kind::StuckCoe) if moves_terms => {
                return self.coercion(d, v, form);
            }
            View::Kan(Kind::HCom | Kind::StuckHCom | Kind::TCoe | Kind::StuckTCoe)
            | View::Cube(Kind::FHCom | Kind::FCoe)
                if moves_terms =>
            {
                return self.moved(d, v, form);
            }
            _ => return self.as_it_stands(d, v, Val::NONE),
        };
        Some(self.tc.mk(node))
    }

    fn pi(&mut self, d: u32, v: Val, form: Form) -> Option<Tm> {
        let m = &mut *self.tc.m;
        let dom = m.pi_dom(v);
        let dom = m.open(dom);
        if let View::ProofSort(_) = m.view(dom) {
            return self.as_it_stands(d, v, Val::NONE);
        }
        let x = m.read_variable(d, dom).1;
        let (name, cod) = (m.terms.binder(m.text_in(v)), m.pi_cod(v, x));
        let (a, b) = (self.untyped(d, dom, form)?, self.untyped(d + 1, cod, form)?);
        Some(self.tc.m.out().pi(name, a, b))
    }

    /// A λ as it was written, over a term or a dimension.
    fn function(&mut self, d: u32, v: Val, binder: Binder, ty: Val, form: Form) -> Option<Tm> {
        let m = &mut *self.tc.m;
        let pi = Some(ty).filter(|it| it.tag() == Tag::Pi);
        let x = match binder {
            Binder::Dim => Val::dim(d),
            _ => {
                let dom = pi.map_or(Val::NONE, |pi| m.pi_dom(pi));
                m.read_var(d, dom)
            }
        };
        let (name, body) = (m.terms.binder(m.text_in(v)), m.app(v, x));
        let cod = pi.map_or(Val::NONE, |pi| m.pi_cod(pi, x));
        let body = self.term(d + 1, body, cod, form)?;
        Some(self.tc.m.out().lam(name, binder, body))
    }

    /// Each boundary term is read under its face, which has to be one clause; else the whole stays as it stands.
    fn extension_type(&mut self, d: u32, v: Val, form: Form) -> Option<Tm> {
        let View::Ext(n, family, faces) = self.tc.m.view(v) else {
            unreachable!("an extension type")
        };
        let (m, inner) = (&mut *self.tc.m, d + n);
        let at = m.push_all(m.scope_of(v), (d..inner).map(Val::dim));
        let family = m.eval_in(at, family);
        let (written, mut rows) = (self.untyped(inner, family, form)?, Vec::new());
        for &[face, u] in faces {
            let face = self.tc.m.atomic_in(at, face);
            let mut clauses = self.tc.m.clauses(face);
            let (Some(s), 0) = (clauses.next(), clauses.len()) else {
                return self.as_it_stands(d, v, Val::NONE);
            };
            let face = self.as_it_stands(inner, face, Val::NONE)?;
            let m = &mut *self.tc.m;
            let there = m.subst_scope(at, s);
            let u = m.eval_in(there, u);
            rows.push([face, self.untyped(inner, u, form)?]);
        }
        let names = self.tc.m.terms.dimensions(self.tc.m.text_in(v));
        Some((self.tc.m.out()).named(Node::Ext(n, written, &rows), names))
    }

    /// A path abstraction, at its first dimension. The type of its body is known only if `ty` has one dimension.
    fn path(&mut self, d: u32, v: Val, line: Val, ty: Val, form: Form) -> Option<Tm> {
        let m = &mut *self.tc.m;
        let (name, body) = (Name(m.aux(v)), m.app(line, Val::dim(d)));
        let family = match m.view(ty) {
            View::Ext(1, ..) => {
                let dims = m.new_dims(d, ty);
                m.family(ty, dims)
            }
            _ => Val::NONE,
        };
        let body = self.term(d + 1, body, family, form)?;
        Some(self.tc.m.out().named(Node::ExtLam(body), &[name]))
    }

    fn coercion(&mut self, d: u32, v: Val, form: Form) -> Option<Tm> {
        let p = self.tc.m.parts(v);
        let ends = self.each(d, p.to(2), &|_, _| Val::NONE, form)?;
        let line = self.tc.m.app(p.get(2), Val::dim(d));
        let line = self.untyped(d + 1, line, form)?;
        let start = self.tc.m.app(p.get(2), p.get(0));
        let moved = self.term(d, p.get(3), start, form)?;
        let (node, i) = (
            Node::Coe([ends[0], ends[1], line, moved]),
            self.tc.m.name("i"),
        );
        Some(self.tc.m.out().named(node, &[i]))
    }

    /// A Kan operation as it stands, but for the term that it moves.
    fn moved(&mut self, d: u32, v: Val, form: Form) -> Option<Tm> {
        let (p, kind) = (self.tc.m.parts(v), self.tc.m.kind(v));
        let whole = self.as_it_stands(d, v, Val::NONE)?;
        let m = &mut *self.tc.m;
        let start = match kind {
            Kind::FCoe => m.app(p.get(2), p.get(0)),
            Kind::TCoe | Kind::StuckTCoe => m.tcoe_type(p.get(0), p.get(0), p.get(2), p.from(4)),
            _ => p.get(2),
        };
        let moved = self.term(d, p.get(3), start, form)?;
        let mut kids = self.tc.m.terms.children(whole).to_vec();
        match self.tc.m.node(whole) {
            Node::HCom(..) | Node::TCoe(..) | Node::FCoe(..) => kids[3] = moved,
            _ => return Some(whole),
        }
        Some(self.tc.m.out().remake(whole, &kids))
    }
}
