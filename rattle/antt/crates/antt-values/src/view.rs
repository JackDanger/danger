// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the core matches on, and what it builds values and terms with.

use crate::data::ConInfo;
use crate::globals::*;
use crate::held::Held;
use crate::limit::Limit;
use crate::machine::Machine;
use crate::scope::{Entry, Scope};
use crate::term::{self, Binder, BlankId, Builder, Labels, Level, Levels, Name, Node, Terms, Tm};
use crate::value::*;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

/// The outermost form of a value as it stands: nothing is computed to give it. Where no parts are given, `Kind` lays them out.
#[derive(Clone, Copy, Debug)]
pub enum View<'h> {
    /// `NONE` or `DEAD`
    Nothing,
    Nat(u64),
    Big,
    Char(u32),
    Str,
    Zero,
    One,
    Dim(Atom),
    Star,
    Interval,
    CofSort,
    Top,
    Bot,
    CofVar(Atom),
    Symbol(SymId),
    Eq(Val, Val),
    And(Val, Val),
    Or(Val, Val),
    ProofSort(Val),
    /// not read through solutions: `solved_level`
    Type(Level),
    /// closures: `scope_of` has their environment
    Pi(Tm, Tm),
    RecTy(Labels, &'h [Tm]),
    Ext(u32, Tm, &'h [[Tm; 2]]),
    /// a λ as it was written
    Lam(Binder, Tm),
    /// any other function that is no neutral: a line, a partial element, cases, a constant short of arguments
    Function,
    /// parameters, then indices
    Data(DataId, u32, Lenv, Run<'h>),
    Record(RecId, Lenv, Run<'h>),
    Con(ConId, Run<'h>),
    /// parameters, fields, dimensions
    PathCon(ConId, Lenv, Run<'h>),
    Rec(Labels, Run<'h>),
    /// a function of the dimension
    ExtLam(Val),
    /// A, φ, a partial element
    Sub(Val, Val, Val),
    InS(Val),
    /// V, VIn, Box, HComType, FHCom, FCoe
    Cube(Kind),
    Var(u32),
    Blank(BlankId, Scope),
    /// an axiom, or a sealed constant outside its face
    Rigid(DefId, Lenv, Run<'h>),
    /// a definition, folded
    Call(DefId, Lenv, Run<'h>),
    // Eliminations, stuck (`Val::stuck`) or waiting (`Val::waits`).
    App(Val, Run<'h>),
    Proj(Val, Name),
    ExtApp(Val, Run<'h>),
    OutS(Val),
    /// sort, scrutinee, cases (`elim_part` spells them out), indices
    Elim(u32, Val, Val, Run<'h>),
    /// VProj, Cap, and coercions and compositions that are stuck or put off
    Kan(Kind),
    /// a computation put off: `open`
    Lazy,
}

/// What a type is a type of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sort {
    Kan(Level),
    Pre,
    /// 𝕀, 𝔽 or a sort of proofs
    Binder,
    /// not known yet
    Open(Option<BlankId>),
}

impl Sort {
    /// Err: it hangs on this blank; or there is none.
    pub fn level(self) -> Result<Level, Option<BlankId>> {
        match self {
            Sort::Kan(l) => Ok(l),
            Sort::Open(on) => Err(on),
            Sort::Pre | Sort::Binder => Err(None),
        }
    }
}

/// How a piece of work ended short of its result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stopped {
    Limit(Limit),
    /// an ill-typed value was met, or the code is wrong
    Broke,
}

impl Stopped {
    /// Unwinds further.
    pub fn go_on(self) -> ! {
        match self {
            Stopped::Limit(it) => crate::limit::limit(it),
            Stopped::Broke => resume_unwind(Box::new(())),
        }
    }
}

impl Terms {
    /// Of a reference: its levels.
    pub fn levels_at(&self, t: Tm) -> Option<Levels> {
        match self.node(t) {
            Node::Def(_, ls) | Node::Record(_, ls) | Node::PathCon(_, ls) => Some(ls),
            Node::Data(_, _, ls) | Node::Elim(_, _, ls, ..) => Some(ls),
            _ => None,
        }
    }

    /// What an application, projection, path application or `out` eliminates.
    #[inline]
    pub fn eliminated(&self, t: Tm) -> Option<Tm> {
        match self.node(t) {
            Node::App(it, _) | Node::Proj(it, _) | Node::ExtApp(it, _) | Node::OutS(it) => Some(it),
            _ => None,
        }
    }

    /// The head under all applications.
    pub fn head_of(&self, mut t: Tm) -> Tm {
        while let Some((f, _)) = self.app(t) {
            t = f;
        }
        t
    }
}

impl<'h> Machine<'h> {
    #[inline]
    pub fn view(&self, v: Val) -> View<'h> {
        use View::*;
        let p = |k| self.part(v, k);
        let from = |k| self.words_of(v).from(k);
        let lv = || Lenv::of(self.part(v, 0));
        let n = v.number();
        match v.tag() {
            Tag::Nat => return Nat(v.0 >> 1),
            Tag::Dim => {
                return v
                    .atom()
                    .map_or(if v == Val::ZERO { Zero } else { One }, Dim);
            }
            Tag::Con0 => return Con(ConId(v.payload() as u32), Run::EMPTY),
            Tag::Imm => {
                return match v.payload() & 15 {
                    1 => Star,
                    2 => Interval,
                    3 => CofSort,
                    4 => Top,
                    5 => Bot,
                    6 => Type(Level(n)),
                    7 => CofVar(n),
                    8 => Symbol(SymId(n)),
                    9 => Char(n),
                    _ => Nothing,
                };
            }
            _ => {}
        }
        let header = self.header(v);
        let aux = header.aux();
        match header.kind() {
            Kind::Var => Var(aux),
            Kind::Blank => Blank(BlankId(aux), self.place_of(v)),
            Kind::Rigid => Rigid(DefId(aux), lv(), from(1)),
            Kind::Call | Kind::Op => Call(DefId(aux), lv(), from(1)),
            Kind::App => App(p(0), from(1)),
            Kind::Proj => Proj(p(0), Name(aux)),
            Kind::ExtApp => ExtApp(p(0), from(1)),
            Kind::OutS => OutS(p(0)),
            Kind::Elim => Elim(aux, p(0), p(1), from(2)),
            Kind::Con => Con(ConId(aux), from(0)),
            Kind::Rec => Rec(Labels(aux), from(0)),
            Kind::Data => Data(DataId(aux), (p(1).0 >> 1) as u32, lv(), from(2)),
            Kind::Record => Record(RecId(aux), lv(), from(1)),
            Kind::PathCon => PathCon(ConId(aux), lv(), from(1)),
            Kind::Pi | Kind::RecTy | Kind::Ext | Kind::Clo => match self.terms.node(Tm(aux)) {
                Node::Pi(a, b) => Pi(a, b),
                Node::RecTy(labels, fields) => RecTy(labels, fields),
                Node::Ext(n, family, faces) => Ext(n, family, faces),
                Node::Lam(binder, body) => Lam(binder, body),
                _ => unreachable!(),
            },
            Kind::Thunk | Kind::Moved | Kind::Put => Lazy,
            Kind::Big => Big,
            Kind::Str => Str,
            Kind::ExtLam => ExtLam(p(0)),
            Kind::Sub => Sub(p(0), p(1), p(2)),
            Kind::InS => InS(p(0)),
            Kind::ProofSort => ProofSort(p(0)),
            Kind::CofEq => Eq(p(0), p(1)),
            Kind::CofAnd => And(p(0), p(1)),
            Kind::CofOr => Or(p(0), p(1)),
            kind if v.tag() == Tag::Lam => {
                _ = kind;
                Function
            }
            kind if v.neutral() => Kan(kind),
            kind => Cube(kind),
        }
    }

    /// Panics unless `v` is an object of such a kind.
    #[inline(always)]
    #[track_caller]
    pub(crate) fn assert_kind(&self, v: Val, is: impl FnOnce(Kind) -> bool) {
        let kind = self.kind_of(v);
        assert!(kind.is_some_and(is), "a value of another kind: {kind:?}");
    }

    /// `assert_kind` in test builds alone, for places where it would cost too much.
    #[inline(always)]
    #[track_caller]
    pub(crate) fn assert_kind_in_tests(&self, v: Val, is: impl FnOnce(Kind) -> bool) {
        if crate::hold::HOLDS {
            self.assert_kind(v, is)
        }
    }

    /// The text of a closure.
    #[inline]
    #[track_caller]
    pub fn text_in(&self, v: Val) -> Tm {
        self.assert_kind(v, Kind::is_closure);
        Tm(self.aux(v))
    }

    /// Its text is `aux`, and `scope_of` has its environment.
    pub fn is_closure(&self, v: Val) -> bool {
        self.kind(v).is_closure()
    }

    /// Its part 0 is levels and symbols.
    pub fn has_lenv(&self, v: Val) -> bool {
        use Kind::*;
        self.is_closure(v)
            || matches!(
                self.kind(v),
                ElimPart | DataPart | RecordPart | PathConPart | Data | Record | PathCon
            )
            || matches!(self.kind(v), Rigid | Call | Op)
    }

    /// An elimination of part 0.
    #[inline]
    pub fn is_frame(&self, v: Val) -> bool {
        v.neutral() && self.kind(v).tag() == Tag::Flex
    }

    /// What the frames of a neutral stand on.
    pub fn principal_of(&mut self, start: Val) -> Val {
        let (mut v, mut walked) = (start, 0);
        while self.is_frame(v) {
            walked += 1;
            let known = (walked > 4).then(|| self.conv.heads.get(v, v));
            // (on a blank that has moved on it may compute)
            let known = known.flatten().filter(|&head| self.peek(head) == head);
            v = known.unwrap_or_else(|| self.open(self.part(v, 0)));
        }
        self.meter.tick(walked / 4);
        // (a pile grows by a few frames at a time, and is read from the top down)
        let (head, mut v) = (v, start);
        for k in 1..if walked > 32 { walked } else { 0 } {
            if k <= 8 || k % 8 == 0 {
                self.conv.heads.put(v, v, head);
            }
            v = self.open(self.part(v, 0));
        }
        head
    }

    /// Through what waits, up to a folded call (perhaps under frames) or a head form.
    pub fn to_call(&mut self, mut v: Val) -> Val {
        loop {
            v = self.open(v);
            let folded = |m: &mut Self| m.principal_of(v).tag() == Tag::Call;
            if !v.waits() || v.tag() != Tag::Cell && folded(self) {
                return v;
            }
            v = self.step(v);
        }
    }

    /// The sort of a type whose variables are below `depth`.
    pub fn sort_of(&mut self, depth: u32, ty: Val) -> Sort {
        let ty = if self.kind_of(ty) == Some(Kind::Thunk) {
            self.uncover(ty)
        } else {
            ty
        };
        let stated = match self.as_applied(ty) {
            Some((f, args)) => self.along(self.part(f, 1), args, false),
            None if self.away(ty).is_some() => self.blank_type(ty),
            None => Val::NONE,
        };
        if let Some(l) = self.force(stated).as_universe() {
            return Sort::Kan(self.solved_level(l));
        }
        let ty = self.open(ty);
        if !matches!(ty.tag(), Tag::Pi | Tag::Obj) {
            return self.sort_anew(depth, ty);
        }
        // (what turns on a blank holds until one is solved)
        let (lasting, now) = ([ty.0, 0], [ty.0, u64::from(self.moves()) + 1]);
        let known = match self.blanks.sorts.get(lasting) {
            0 if ty.meta() => self.blanks.sorts.get(now),
            known => known,
        };
        match known {
            0 => {}
            1 => return Sort::Pre,
            2 => return Sort::Open(None),
            l if l >> 32 == 0 => return Sort::Kan(Level(l as u32)),
            b => return Sort::Open(Some(BlankId(b as u32))),
        }
        let sort = self.sort_anew(depth, ty);
        let kept = match sort {
            Sort::Binder => 0,
            Sort::Pre => 1,
            Sort::Open(None) => 2,
            Sort::Kan(l) => l.0.into(),
            Sort::Open(Some(b)) => 1 << 32 | u64::from(b.0),
        };
        let lasts = match sort {
            Sort::Kan(l) => !self.terms.has_blank(l),
            Sort::Open(_) => false,
            _ => true,
        };
        (self.blanks.sorts).put(if lasts || !ty.meta() { lasting } else { now }, kept);
        sort
    }

    /// A subtype, or a Π with one, or over 𝕀, 𝔽 or a proof.
    pub fn is_pretype(&mut self, depth: u32, ty: Val) -> bool {
        let ty = self.open(ty);
        if ty.tag() != Tag::Pi {
            return self.kind_of(ty) == Some(Kind::Sub);
        }
        let key = [
            ty.0,
            1 << 32 | u64::from(if ty.meta() { self.moves() } else { 0 }),
        ];
        if let known @ 1.. = self.blanks.sorts.get(key) {
            return known == 1;
        }
        self.deeper();
        let dom = self.pi_dom(ty);
        let dom = self.open(dom);
        let (class, x) = self.variable(depth, dom);
        let is = class != Entry::Var || self.is_pretype(depth, dom) || {
            let cod = self.pi_cod(ty, x);
            self.is_pretype(depth + 1, cod)
        };
        self.blanks.sorts.put(key, 2 - u64::from(is));
        is
    }

    /// The element, which is closed, of a record type all of whose fields have just one, or of a function type into such.
    pub fn only_element(&mut self, depth: u32, ty: Val) -> Option<Tm> {
        self.meter.probe();
        let ty = self.force(ty);
        if !matches!(
            self.kind_of(ty),
            Some(Kind::Pi | Kind::Record | Kind::RecTy)
        ) {
            return None;
        }
        let key = [
            ty.0,
            2 << 32 | u64::from(if ty.meta() { self.moves() } else { 0 }),
        ];
        if let known @ 1.. = self.blanks.sorts.get(key) {
            return (known > 1).then_some(Tm(known as u32));
        }
        self.deeper();
        let one = self.element_anew(depth, ty);
        self.blanks.sorts.put(key, one.map_or(1, |t| t.0.into()));
        one
    }

    fn element_anew(&mut self, depth: u32, ty: Val) -> Option<Tm> {
        if ty.tag() == Tag::Pi {
            let dom = self.pi_dom(ty);
            let (class, x) = self.variable(depth, dom);
            let binder = match class {
                Entry::Var => Binder::Term,
                Entry::Dim => Binder::Dim,
                Entry::Cof => Binder::Cof,
                _ => return None,
            };
            let cod = self.pi_cod(ty, x);
            let body = self.only_element(depth + 1, cod)?;
            return Some(self.out().mk(Node::Lam(binder, body)));
        }
        let (mut terms, mut values) = (Vec::new(), Vec::new());
        for k in 0..self.tele(ty, crate::cube::FIELDS).len() {
            let field = self.entry_type(ty, crate::cube::FIELDS, k, |_, j| values[j]);
            terms.push(self.only_element(depth, field)?);
            values.push(self.closed(Lenv::NONE, terms[k]));
        }
        let labels = self.labels(ty);
        Some(self.out().mk(Node::Rec(labels, &terms)))
    }

    /// A number that equal values share, of a value that is made of declared types, constructors and variables that are read.
    pub fn print_of(&mut self, v: Val) -> Option<u64> {
        let v = self.open(v);
        let front = match self.view(v) {
            _ if matches!(v.tag(), Tag::Nat | Tag::Con0) => return Some(v.0),
            View::Var(l) => {
                let ty = self.open(self.part(v, 0));
                return (ty.tag() == Tag::Data || ty.as_universe().is_some()).then_some(l.into());
            }
            View::Con(c, x) if c.0 == self.zero.0 + 1 && self.open(x.get(0)).tag() == Tag::Nat => {
                return None;
            }
            View::Con(..) => 0,
            View::Data(..) | View::Record(..) => 1,
            _ => return None,
        };
        let key = [
            v.0,
            3 << 32 | u64::from(if v.meta() { self.moves() } else { 0 }),
        ];
        if let known @ 1.. = self.blanks.sorts.get(key) {
            return (known > 1).then_some(known);
        }
        self.deeper();
        let (mut parts, first) = (self.parts(v).from(front).iter(), self.header(v).0);
        let mix = |h: u64, x| {
            Some((h.rotate_left(23) ^ self.print_of(x)?).wrapping_mul(0x9E37_79B9_7F4A_7C15))
        };
        let it = parts.try_fold(first, mix).map(|h| h.max(2));
        self.blanks.sorts.put(key, it.unwrap_or(1));
        it
    }

    fn sort_anew(&mut self, depth: u32, ty: Val) -> Sort {
        self.deeper();
        let universe = |m: &mut Self, u: Val| match m.force(u) {
            u if let View::Type(l) = m.view(u) => Sort::Kan(m.solved_level(l)),
            u => Sort::Open(m.blocker(u)),
        };
        let both = |m: &mut Self, a: Sort, b: Sort| match (a, b) {
            (Sort::Kan(k), Sort::Kan(l)) => Sort::Kan(m.level_max(k, l)),
            (Sort::Pre | Sort::Binder, _) | (_, Sort::Pre | Sort::Binder) => Sort::Pre,
            (open @ Sort::Open(_), _) | (_, open) => open,
        };
        match self.view(ty) {
            View::Interval | View::CofSort | View::ProofSort(_) => Sort::Binder,
            View::Sub(..) => Sort::Pre,
            View::Type(l) => {
                let l = self.solved_level(l);
                Sort::Kan(self.level_succ(l))
            }
            View::Data(d, _, lv, _) => {
                let l = self.data(d).universe;
                let l = self.level_in(lv, l);
                Sort::Kan(self.solved_level(l))
            }
            View::Record(r, lv, _) => {
                let l = self.record(r).universe;
                let l = self.level_in(lv, l);
                Sort::Kan(self.solved_level(l))
            }
            View::Pi(..) => {
                let dom = self.pi_dom(ty);
                match self.sort_of(depth, dom) {
                    Sort::Pre | Sort::Binder => Sort::Pre,
                    first => {
                        let x = self.var(depth as usize, dom);
                        let cod = self.pi_cod(ty, x);
                        let rest = self.sort_of(depth + 1, cod);
                        both(self, first, rest)
                    }
                }
            }
            View::RecTy(_, fields) => {
                let (at, mut earlier) = (self.scope_of(ty), Vec::new());
                let mut all = Sort::Kan(self.level_nat(0));
                for (&field, d) in fields.iter().zip(depth..) {
                    let field = self.eval_with(at, &earlier, field);
                    let own = self.sort_of(d, field);
                    all = both(self, all, own);
                    earlier.push(self.var(d as usize, field));
                }
                all
            }
            View::Ext(n, family, _) => {
                let dims = Vec::from_iter((depth..depth + n).map(Val::dim));
                let family = self.eval_with(self.scope_of(ty), &dims, family);
                self.sort_of(depth + n, family)
            }
            View::Cube(Kind::V) => self.sort_of(depth, self.part(ty, 2)),
            View::Cube(Kind::HComType) => self.sort_of(depth, self.part(ty, 3)),
            _ if !ty.neutral() => Sort::Open(None),
            _ => match self.type_of(ty) {
                Val::NONE => Sort::Open(self.blocker(ty)),
                u => universe(self, u),
            },
        }
    }

    /// How many variables a Π or an extension type binds.
    pub fn binds(&self, former: Val) -> usize {
        match self.view(former) {
            View::Ext(n, ..) => n as usize,
            _ => 1,
        }
    }

    /// A declared constant like `v`, with these parts.
    pub fn like(&mut self, v: Val, parts: impl IntoIterator<Item = Val>) -> Val {
        let (kind, own) = (self.kind(v), v.flags() & (SYM | META));
        self.make(kind, kind.tag(), self.aux(v), own, parts)
    }

    /// Values side by side, until the task ends.
    pub fn run_of(&mut self, vs: &[Val]) -> Run<'h> {
        let all = self.mk_tuple(vs.iter().copied());
        self.parts(all)
    }

    pub fn record_value(&mut self, labels: Labels, fields: &[Val]) -> Val {
        self.mk(Kind::Rec, labels.0, fields.iter().copied())
    }

    fn on_stack(&mut self, vs: &[Val], f: impl FnOnce(&mut Self, Run<'h>) -> Val) -> Val {
        let mark = self.sp;
        self.frame(Lenv::NONE, vs.iter().copied());
        let v = f(self, self.pushed(mark));
        self.sp = mark;
        v
    }

    pub fn con_value(&mut self, c: ConId, fields: &[Val]) -> Val {
        self.on_stack(fields, |m, fields| m.con(c, fields))
    }

    /// A definition at arguments, folded.
    pub fn call_value(&mut self, d: DefId, lv: Lenv, args: &[Val]) -> Val {
        self.on_stack(args, |m, args| m.call(d, lv, args))
    }

    /// `e @ r̄`.
    pub fn ext_at(&mut self, e: Val, dims: &[Val]) -> Val {
        self.on_stack(dims, |m, dims| m.ext_app(e, dims, Val::NONE))
    }

    /// A sort at all its parameters and indices.
    pub fn data_value(&mut self, d: DataId, sort: u32, lv: Lenv, args: &[Val]) -> Val {
        let (own, lv) = self.constant_flags(d.0, lv);
        let front = [lv.word(), Val::nat(sort.into())];
        let parts = front.into_iter().chain(args.iter().copied());
        self.make(Kind::Data, Tag::Data, d.0, own, parts)
    }

    /// A declared record type at all its parameters.
    pub fn record_type(&mut self, r: RecId, lv: Lenv, args: &[Val]) -> Val {
        let (own, lv) = self.constant_flags(r.0, lv);
        let parts = [lv.word()].into_iter().chain(args.iter().copied());
        self.make(Kind::Record, Tag::Obj, r.0, own, parts)
    }

    fn constant_flags(&self, item: u32, lv: Lenv) -> (u64, Lenv) {
        match self.sym(item) {
            0 => (self.lv_bit(lv), Lenv::new(lv.levels(), Held::NONE)),
            _ => (self.lv_bit(lv) | SYM, lv),
        }
    }

    /// Of a record type in head form: the environment and telescope of its fields, and their labels.
    pub fn record_fields(&mut self, ty: Val) -> Option<(Scope, &'h [Tm], Labels)> {
        let at = match self.view(ty) {
            View::RecTy(..) => self.scope_of(ty),
            View::Record(_, lv, params) => self.push_all(Scope::empty(lv), params.iter()),
            _ => return None,
        };
        Some((at, self.tele(ty, crate::cube::FIELDS), self.labels(ty)))
    }

    /// The type of `record.label`, where `ty` is in head form.
    pub fn field_by_name(&mut self, ty: Val, record: Val, label: Name) -> Option<Val> {
        matches!(self.kind_of(ty), Some(Kind::RecTy | Kind::Record)).then_some(())?;
        let labels = self.terms.labels(self.labels(ty));
        let k = labels.iter().position(|&l| l == label)?;
        Some(self.field_type(ty, record, k))
    }

    /// The text that it unfolds to where these symbols hold; read.
    pub fn body_text(&mut self, d: DefId, held: Held) -> Option<Tm> {
        let row = self.def_row(d);
        self.open_body(row, held)
    }

    /// A constructor's declaration, its row there, and what is derived from it.
    pub fn con_of(&mut self, c: ConId) -> (DataId, &'h Data, &'h Con, &'h ConInfo) {
        let it = self.con_ref(c);
        let data = self.data(it.data);
        let at = it.at as usize;
        (it.data, data, &data.cons[at], &data.info().cons[at])
    }

    /// The text of the type of the former of a data or record type.
    pub fn former_text(&mut self, ty: Val) -> Tm {
        match self.view(ty) {
            View::Data(d, s, ..) => self.data(d).info().sorts[s as usize].former_ty,
            View::Record(r, ..) => self.record(r).derived.get().expect("installed").former_ty,
            _ => unreachable!("a declared type"),
        }
    }

    /// New variables, from this level on, for the dimensions of an extension type.
    pub fn new_dims(&mut self, depth: u32, ext: Val) -> Run<'h> {
        let View::Ext(n, ..) = self.view(ext) else {
            unreachable!("an extension type")
        };
        self.run_of(&Vec::from_iter((depth..depth + n).map(Val::dim)))
    }

    /// The text of a reference's type, closed under its levels.
    pub fn type_of_reference(&mut self, t: Tm) -> Option<Tm> {
        Some(match self.terms.node(t) {
            Node::Def(d, _) => self.type_text(d),
            Node::Data(d, s, _) => self.data(d).info().sorts[s as usize].former_ty,
            Node::Elim(d, s, ..) => {
                self.data(d);
                self.elim_type(d, s)
            }
            Node::Record(r, _) => self.record(r).derived.get()?.former_ty,
            Node::PathCon(c, _) => self.con_of(c).3.path.as_ref()?.ty,
            _ => return None,
        })
    }

    #[inline(always)]
    pub fn node(&self, t: Tm) -> Node<'h> {
        self.terms.node(t)
    }

    /// The builder of the task's terms, for one expression. References are made by `reference`.
    #[inline(always)]
    pub fn out(&mut self) -> Builder<'_> {
        self.terms.build(&mut self.pen)
    }

    /// The same reference at other levels.
    pub fn at_levels(&mut self, t: Tm, ls: Levels) -> Tm {
        self.reference(match self.node(t) {
            Node::Def(d, _) => Node::Def(d, ls),
            Node::Data(d, s, _) => Node::Data(d, s, ls),
            Node::Elim(d, s, _, a, b) => Node::Elim(d, s, ls, a, b),
            Node::Record(r, _) => Node::Record(r, ls),
            Node::PathCon(c, _) => Node::PathCon(c, ls),
            _ => unreachable!("a reference"),
        })
    }

    pub fn name(&mut self, text: &str) -> Name {
        match text {
            "_" => Name(0),
            _ => self.out().name(text.as_bytes()),
        }
    }

    pub fn text_of(&self, n: Name) -> String {
        match n {
            Name(0) => "_".into(),
            _ => String::from_utf8_lossy(&self.terms.bytes(n)).into(),
        }
    }

    pub fn nat_node(&mut self, n: u64) -> Tm {
        match n {
            ..term::SMALL => self.out().mk(Node::Nat(n)),
            _ => self.out().mk(Node::Big(&[n as u32, (n >> 32) as u32])),
        }
    }

    /// Of decimal digits.
    pub fn numeral_node(&mut self, digits: &str) -> Tm {
        if let Ok(n) = digits.parse() {
            return self.nat_node(n);
        }
        self.meter.charge((digits.len() as u64 / 64 + 1).pow(2));
        self.meter.look();
        let wide = num_bigint::BigUint::parse_bytes(digits.as_bytes(), 10)
            .expect("a numeral is decimal digits");
        self.out().mk(Node::Big(&wide.to_u32_digits()))
    }

    /// Asked by whatever recurses: a step, and a look at the stack.
    #[inline(always)]
    pub fn deeper(&mut self) {
        self.meter.walk(1);
        self.meter.charge(1 + self.pen.price());
        if self.meter.is_due() {
            self.weigh();
        }
        self.meter.look();
        self.meter.probe();
    }

    /// The nodes that `work` makes are not priced.
    pub fn with_terms_for_nothing<S, T>(
        holder: &mut S,
        machine: impl Fn(&mut S) -> &mut Self,
        work: impl FnOnce(&mut S) -> T,
    ) -> T {
        let asked = machine(holder).pen.asked_so_far();
        let done = work(holder);
        machine(holder).pen.asked_no_more(asked);
        done
    }

    /// Asked by each rule of the core.
    #[inline(always)]
    pub fn a_rule(&mut self) {
        self.meter.charge(4 + self.pen.price());
        self.meter.look();
        self.meter.probe();
    }

    fn marks(&self) -> Marks {
        Marks {
            frames: [self.sp, self.base, self.floor, self.outer_calls, self.older],
            unrolling: (self.unrolling, self.conv.grounding),
            lists: [self.pending.len(), self.calls.len()],
            conv: self.conv.mark(),
            reading: self.reading.mark(),
            ring: self.ring_mark(),
            meter: self.meter.mark(),
            frozen: self.frozen_below(),
            lazily: [
                self.lazily,
                self.audit.busy,
                self.audit.finishing,
                self.leaves_matches,
                self.reads_empty_types,
                self.forgets_late,
            ],
        }
    }

    fn stopped(&mut self, at: Marks, payload: Box<dyn std::any::Any + Send>) -> Stopped {
        [self.sp, self.base, self.floor, self.outer_calls, self.older] = at.frames;
        (self.unrolling, self.conv.grounding) = at.unrolling;
        if payload.downcast_ref() == Some(&Limit::Nesting) {
            self.recurring = self.under_way(at.lists).or(self.recurring);
        }
        self.pending.truncate(at.lists[0]);
        self.calls.truncate(at.lists[1]);
        if payload.downcast_ref() == Some(&Limit::Steps) {
            self.note_the_unfinished();
        }
        self.conv.cut_to(at.conv);
        self.reading.stopped(at.reading);
        self.ring_back_to(at.ring);
        self.meter.back_to(at.meter);
        self.freeze_below(at.frozen);
        [
            self.lazily,
            self.audit.busy,
            self.audit.finishing,
            self.leaves_matches,
            self.reads_empty_types,
            self.forgets_late,
        ] = at.lazily;
        let said = (payload.downcast_ref::<&str>().copied())
            .or(payload.downcast_ref().map(String::as_str));
        self.broke.extend(said.map(String::from));
        let met = payload.downcast_ref().copied();
        let own = |it: &Limit| matches!(it, Limit::Steps | Limit::Nesting | Limit::Body);
        let (felt, new) = (self.need.felt, met.filter(|it| !own(it)));
        self.need.felt = felt.filter(|&it| it != Limit::Steps).or(new).or(felt);
        met.map_or(Stopped::Broke, Stopped::Limit)
    }

    /// What `work` gives, or how it stopped; the machine may be used again, and what was finished stays.
    pub fn catch<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Result<T, Stopped> {
        catch(self, |m| m, work)
    }

    /// What `work` gives, if it takes no more than so many units of work.
    pub fn within<T>(&mut self, units: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        within(self, |m| m, units, work)
    }
}

struct Marks {
    frozen: [u32; 2],
    frames: [usize; 5],
    unrolling: (u32, bool),
    lists: [usize; 2],
    conv: crate::conv::Mark,
    reading: crate::read::Mark,
    ring: (usize, u32),
    meter: (u64, u32),
    lazily: [bool; 6],
}

/// `Machine::catch` for whoever holds the machine.
pub fn catch<'h, S, T>(
    holder: &mut S,
    machine: impl Fn(&mut S) -> &mut Machine<'h>,
    work: impl FnOnce(&mut S) -> T,
) -> Result<T, Stopped> {
    let at = machine(holder).marks();
    let result = catch_unwind(AssertUnwindSafe(|| work(holder)));
    result.map_err(|payload| machine(holder).stopped(at, payload))
}

/// Work for a reader alone. It has the step limit to itself, and where it meets a limit the task goes on; what it holds stays the task's.
/// Once it has met one, no more of it is begun. For want of a body the task ends, to be made again with it.
pub fn for_a_reader<'h, S, T>(
    holder: &mut S,
    machine: impl Fn(&mut S) -> &mut Machine<'h>,
    work: impl FnOnce(&mut S) -> T,
) -> Result<T, Limit> {
    if let Some(it) = machine(holder).meter.reader_met {
        return Err(it);
    }
    let before = machine(holder).meter.apart();
    let done = catch(holder, &machine, work);
    machine(holder).meter.back(before);
    done.map_err(|stopped| match stopped {
        Stopped::Broke | Stopped::Limit(Limit::Body) => stopped.go_on(),
        Stopped::Limit(it) => *machine(holder).meter.reader_met.insert(it),
    })
}

/// The same of `Machine::within`.
pub fn within<'h, S, T>(
    holder: &mut S,
    machine: impl Fn(&mut S) -> &mut Machine<'h>,
    units: u64,
    work: impl FnOnce(&mut S) -> T,
) -> Option<T> {
    let narrowed = machine(holder).narrow(units);
    let result = catch_unwind(AssertUnwindSafe(|| work(holder)));
    machine(holder).widen(narrowed, result)
}

/// What `narrow` hands to `widen`.
pub struct Narrowed(crate::limit::Allowance, Marks);

impl Machine<'_> {
    /// The two halves of `within`, around a `catch_unwind` of the work.
    pub fn narrow(&mut self, units: u64) -> Narrowed {
        Narrowed(self.meter.narrow(units), self.marks())
    }

    pub fn widen<T>(&mut self, it: Narrowed, result: std::thread::Result<T>) -> Option<T> {
        let result = result.map_err(|payload| self.stopped(it.1, payload));
        let own = self.meter.widen(it.0);
        match result {
            Ok(it) => Some(it),
            Err(Stopped::Limit(Limit::Steps)) if own => {
                self.meter.look();
                None
            }
            Err(stopped) => stopped.go_on(),
        }
    }
}
