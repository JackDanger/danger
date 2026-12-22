// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The Kan operations at each type former.
//!
//! A rule's right side is a text (text.rs), after cubical.md, universe.md and kan-data.md. In the texts a line is a
//! function of the dimension; a composition's tubes are one cofibration φ and one function N, which gives at j the
//! first tube whose face holds; A and e of a V type are functions of `*`; dimensions, fields and indices come as tuples.

use crate::cof::Subst;
use crate::cube::{FIELDS, INDICES, SORTS};
use crate::globals::{ConId, DataId, DefId, Globals};
use crate::held::Held;
use crate::machine::Machine;
use crate::term::{DIM, Level, Levels, Name, Node, Pen, Tm, tag};
use crate::value::*;

macro_rules! rules {
    ($($name:ident $params:literal $text:literal)*) => {
        #[derive(Clone, Copy)]
        pub enum Rule { $($name),* }
        const TEXTS: &[[&str; 2]] = &[$([$params, $text]),*];
    };
}

rules! {
    CoePi "r s P f A"
        "(λ [x (coe r s [z:P (cod (P z) (coe s z [w:A (A w)] x))] (f (coe s r [w:A (A w)] x)))])"
    CoeArrow "r s B f A"
        "(λ [x (coe r s [z:B (B z)] (f (coe s r [w:A (A w)] x)))])"
    HComPi "r s T φ N f"
        "(λ [x (hcom r s (cod T x) (f x) φ [j:N (N j x)])])"
    CoeExtFree "r s L e"
        "(λ [i (coe r s [w:L (fam (L w) i)] (at (L r) e i))])"
    CoeExt "r s L e"
        "(λ [i (hcom r s (fam (L s) i) (coe r s [w:L (fam (L w) i)] (at (L r) e i))
                 (face (L r) i) [z:L (coe z s [w:L (fam (L w) i)] (bdry (L z) i))])])"
    HComExt "r s T φ N e"
        "(λ [i (hcom r s (fam T i) (at T e i) (face T i) [_ (bdry T i)] φ [z:N (at T (N z) i)])])"
    CoeVAlong "r s A B e u"
        "(let (coe r s [z (B z)] (vproj r (A r *) (B r) (e r *) u)) [N
          (let (λ [_ (hcom 1 0 (× (A s *) [a (Path (B s) (app (.0 (e s *)) a) N)]) (.0 (app (.1 (e s *)) N))
                       (= r 0) [y (@ (app (.1 (app (.1 (e s *)) N)) (, u (⟨⟩ [_ N]))) y)]
                       (= r 1) [y (.0 (app (.1 (e s *)) N))])]) [O
           (vin s (A s *) (B s) (e s *) (.0 (O *))
             (hcom 1 s (B s) N (= r 0) [y N] (= r s) [y N] (= s 0) [y (@ (.1 (O *)) y)]))])])"
    // what CoeVAlong gives at s = 1
    CoeVToOne "r s A B e u"
        "(coe r s [z (B z)] (vproj r (A r *) (B r) (e r *) u))"
    CoeVAcross "r s j A B e u"
        "(vin j (A s *) (B s) (e s *) (coe r s [z (A z *)] u)
           (hcom r s (B s) (coe r s [z (B z)] (vproj j (A r *) (B r) (e r *) u))
             (= j 0) [z (coe z s [w (B w)] (app (.0 (e z *)) (coe r z [w (A w *)] u)))]
             (= j 1) [z (coe z s [w (B w)] (coe r z [w (B w)] u))]))"
    HComV "r s i A B e φ N b"
        "(vin i (A *) B (e *) (hcom r s (A *) b φ [z (N z)])
           (hcom r s B (vproj i (A *) B (e *) b)
             φ [y (vproj i (A *) B (e *) (N y))]
             (= i 0) [y (app (.0 (e *)) (hcom r y (A *) b φ [z (N z)]))]
             (= i 1) [y (hcom r y B b φ [z (N z)])]))"
    HComComposite "r r' s s' A φ B ψ N b"
        "(box s s' A
           (hcom r r' A (cap s s' A b φ [z (B z)])
             ψ [y (cap s s' A (N y) φ [z (B z)])]
             φ [y (coe s' s [z (B z)] (hcom r y (B s') b ψ [w (N w)]))]
             (= s s') [y (hcom r y A b ψ [w (N w)])])
           φ [z:B (B z)] (hcom r r' (B s') b ψ [w (N w)]))"
    // ∀φ is ∀x.φ(x), and δ is ∀x.(S x = S' x)
    // s, s', φ and C are the ends, faces and tubes at r; t, t', ψ and D those at r'
    CoeComposite "r r' S S' A B ∀φ δ M s s' φ C t t' ψ D"
        "(let (λ [z (hcom s' z (A r) (cap s s' (A r) M φ [z:C (C z)]) φ [v=z (coe v s [z:C (C z)] (coe s' v [z:C (C z)] M))])]) [O
          (let (hcom r r' (A r') (coe r r' [y:A (A y)] (O s))
                  ∀φ [x:A (coe x r' [y:A (A y)] (let (B x) [E (coe (S' x) (S x) [v:E (E v)] (coe r x [y:B (B y (S' y))] M))]))]
                  δ [x:A (coe x r' [y:A (A y)] (coe r x [y:A (A y)] M))]) [P
          (let (λ [z (hcom t z (D z) (coe t z [y:D (D y)] P)
                       ∀φ [v=z (coe v z [y:D (D y)] (coe t' v [y:D (D y)] (coe r r' [x:B (B x (S' x))] M)))]
                       (= r r') [v=z (coe v z [y:D (D y)] (coe t' v [y:D (D y)] M))])]) [Q
           (box t t' (A r') (hcom t t' (A r') P ψ [v=z (coe v t [y:D (D y)] (Q v))] (= r r') [v=z (O v)]) ψ [y:D (D y)] (Q t'))])])])"
    // entry k of a tuple in the telescope T: A is its type at the fillers of the earlier entries
    FillHCom "r z φ N b A T k"
        "(hcom r z (A z) (entry T k b) φ [j:N (entry T k (N j))])"
    FillCom "r z φ N b A T k"
        "(hcom r z (A z) (coe r z [w:A (A w)] (entry T k b)) φ [j:N (coe j z [w:A (A w)] (entry T k (N j)))])"
    CoeData "r s D v"
        "(fcoe r s [z:D (land D z s (indices (D z)))] (tcoe r s D (indices (D r)) v))"
    TCoeFHCom "r s L e u v φ N w"
        "(hcom u v (land L r s e) (tcoe r s L e w) φ [j:N (tcoe r s L e (N j))])"
    TCoeFCoe "r s L u v F w"
        "(fcoe u v [y:F (land L r s (indices (F y)))] (tcoe r s L (indices (F u)) w))"
    // (stage L r x y): the constructor x, given at r, at the parameters and the fields' fillers at y
    TCoePoint "r s L x"
        "(fcoe s r [z:L (land L z s (target L r x z))] (stage L r x s))"
    TCoePath "r s L e x ξ"
        "(hcom s r (land L r s e) (fcoe s r [z:L (land L z s (target L r x z))] (stage L r x s))
           ξ [y (fcoe y r [z:L (land L z s (target L r x z))] (tcoe y s L (target L r x y) (stage L r x y)))])"
    TCoePathFree "r s L e x ξ"
        "(hcom s r (land L r s e) (stage L r x s) ξ [y (tcoe y s L e (stage L r x y))])"
    ElimFHCom "r s E T φ N b"
        "(hcom r s (motive E T (hcom r s T b φ [k:N (N k)]))
           (coe r s [l=j (motive E T (hcom r l T b φ [k:N (N k)]))] (elim E T b))
           φ [j:N (coe j s [l=j (motive E T (hcom r l T b φ [k:N (N k)]))] (elim E T (N j)))])"
    // the same where the motive does not read the scrutinee: P is the constant line
    RecFHCom "r s E T φ N b P"
        "(hcom r s (P s) (coe r s [l=j (P l)] (elim E T b)) φ [j:N (coe j s [l=j (P l)] (elim E T (N j)))])"
    ElimFCoe "r s E L v"
        "(coe r s [z=w (motive E (L z) (fcoe r z [w:L (L w)] v))] (elim E (L r) v))"
}

macro_rules! prims {
    ($($name:ident $word:literal)*) => {
        /// The operations that a text may name.
        #[derive(Clone, Copy)]
        pub enum Prim { $($name),* }
        impl Prim {
            const ALL: &[Prim] = &[$(Prim::$name),*];
            pub const WORDS: &[&str] = &[$($word),*];
        }
    };
}

prims! {
    Cod "cod" Fam "fam" Face "face" Bdry "bdry" At "at" Entry "entry" Indices "indices" Motive "motive"
    Elim "elim" Land "land" TCoe "tcoe" Target "target" Stage "stage"
}

// The functions of a dimension that are no text.
/// (φ, tube)…
const TUBES: u32 = 0;
/// [function of the tuple, how many dimensions are to come], or [the one before, how many, the last dimension]
const CUBE: u32 = 1;
/// [line of types, telescope, entry, start, tuple]: the entry's type along the coercion of the tuple
const MOVING: u32 = 2;
/// [type, telescope, entry, r, φ, N, b]: the entry's type along the composition
const FILLING: u32 = 3;
/// [line, name]
const CALLED: u32 = 4;

pub struct Rules {
    texts: Vec<Tm>,
    /// what the built-in definitions are made of lies below
    from: Tm,
    pub first: Name,
    zero: Levels,
}

/// Puts the three built-in items into the table and makes the rules' terms.
pub(crate) fn start(g: &Globals, pen: &mut Pen) -> Rules {
    crate::text::put_built_in(g, pen);
    let from = Tm(g.terms.build(pen).name(b"the rules").0);
    let texts = TEXTS
        .iter()
        .map(|[params, text]| crate::text::read(g, pen, params, text))
        .collect();
    let mut b = g.terms.build(pen);
    let zero = b.level_nat(0);
    Rules {
        texts,
        from,
        first: b.name(b"0"),
        zero: b.levels(&[zero]),
    }
}

fn number(v: Val) -> u32 {
    v.as_nat().expect("a number") as u32
}

impl<'h> Machine<'h> {
    pub fn rules(&self) -> &'h Rules {
        self.g.rules.get().expect("the rules")
    }

    /// It is part of a rule's text.
    pub fn is_of_a_rule(&self, t: Tm) -> bool {
        self.rules().texts.last().is_some_and(|last| t <= *last)
    }

    /// Such a part that is no term of the theory as it stands: its lets have no types, its λs no classes, its faces may be ⊥.
    pub(crate) fn is_run_alone(&self, t: Tm) -> bool {
        let face = matches!(self.terms.tag(t), tag::ITYPE..=tag::PRF);
        self.terms.flags(t) & DIM != 0 && self.is_of_a_rule(t) && t > self.rules().from && !face
    }

    /// Of the function that a Kan operation at a Π has come to: its domain.
    pub(crate) fn domain_by_rule(&mut self, f: Val) -> Option<Val> {
        let t = self.text_in(f);
        let is = |rule: Rule| self.rules().texts[rule as usize] == t;
        if is(Rule::HComPi) {
            let pi = self.force(self.held_at(f, 3));
            return Some(self.pi_dom(pi));
        }
        (is(Rule::CoePi) || is(Rule::CoeArrow)).then_some(())?;
        Some(self.app(self.held_at(f, 0), self.held_at(f, 3)))
    }

    /// The line, with a name for its dimension if names are kept: a number, or a line that has it.
    pub(crate) fn called(&mut self, line: Val, name: Val) -> Val {
        match self.names_lines && line != name {
            true => self.mk(Kind::Native, CALLED, [line, name]),
            false => line,
        }
    }

    /// Of the function under a `⟨i⟩` that a Kan operation has made: how many dimensions it takes.
    pub fn dimensions_to_come(&self, f: Val) -> Option<u32> {
        (self.kind(f) == Kind::Native && self.aux(f) == CUBE).then(|| number(self.part(f, 1)))
    }

    pub fn line_name(&mut self, mut line: Val) -> Name {
        while let opened = self.open(line)
            && self.kind_of(opened) == Some(Kind::Native)
        {
            let parts = self.parts(opened);
            line = match self.aux(opened) {
                TUBES if !parts.is_empty() => Self::live(parts).unwrap_or(parts.get(1)),
                MOVING => parts.get(0),
                FILLING if parts.get(4) == Val::BOT => {
                    return self.name(if number(parts.get(1)) == FIELDS {
                        "z"
                    } else {
                        "j"
                    });
                }
                FILLING => parts.get(5),
                CALLED => parts.get(1),
                _ => break,
            };
        }
        let written = || {
            self.written_lines
                .get(&self.line_key(line))
                .copied()
                .unwrap_or_default()
        };
        line.as_nat().map_or_else(written, |n| Name(n as u32))
    }

    pub fn rule(&mut self, rule: Rule, args: &[Val]) -> Val {
        let mark = self.sp;
        let env = self.frame(Lenv::NONE, args.iter().copied());
        let v = self.eval(env, self.rules().texts[rule as usize]);
        self.sp = mark;
        v
    }

    /// The same as it is written, for types of this level.
    pub fn equiv_at(&mut self, level: Level, a: Val, b: Val) -> Val {
        let levels = self.levels(&[level]);
        self.call_value(DefId(2), Lenv::new(levels, Held::NONE), &[a, b])
    }

    pub fn equiv_type(&mut self, a: Val, b: Val) -> Val {
        let lv = Lenv::new(self.rules().zero, Held::NONE);
        let args = self.raw([a, b]);
        self.call(DefId(2), lv, args)
    }

    pub fn mk_tuple(&mut self, entries: impl IntoIterator<Item = Val>) -> Val {
        self.mk(Kind::Rec, 0, entries)
    }

    /// φ and N of these tubes.
    pub fn phi_n(&mut self, tubes: Run<'h>) -> [Val; 2] {
        match tubes.len() {
            2 => [tubes.get(0), tubes.get(1)],
            _ => [
                self.cof_any(tubes.iter().step_by(2)),
                self.mk(Kind::Native, TUBES, tubes.iter()),
            ],
        }
    }

    fn at(&mut self, line: Val, r: Val) -> Val {
        let v = self.app(line, r);
        self.force(v)
    }

    /// ⟨ī⟩ f ī, for the extension type `ty`.
    fn cube(&mut self, ty: Val, f: Val) -> Val {
        let Node::Ext(n, ..) = self.terms.node(self.text_in(ty)) else {
            unreachable!()
        };
        let f = self.mk(Kind::Native, CUBE, [f, Val::nat(n.into())]);
        self.mk(Kind::ExtLam, 0, [f])
    }

    /// A native function may be given a dimension where it stands.
    pub fn takes_a_dimension(&self, f: Val) -> bool {
        self.aux(f) != TUBES || Self::live(self.parts(f)).is_some()
    }

    pub fn inst_native(&mut self, f: Val, r: Val) -> Val {
        let parts = self.parts(f);
        let p = |k| parts.get(k);
        match self.aux(f) {
            TUBES => self.app(Self::live(parts).expect("a face holds"), r),
            CUBE if number(p(1)) == 1 => {
                let (mut dims, mut first) = (vec![r], f);
                while self.header(first).len() == 3 {
                    self.tick();
                    dims.push(self.part(first, 2));
                    first = self.open(self.part(first, 0));
                }
                let dims = self.mk_tuple(dims.into_iter().rev());
                self.app(self.part(first, 0), dims)
            }
            CUBE => {
                let left = Val::nat(u64::from(number(p(1))) - 1);
                let f = self.mk(Kind::Native, CUBE, [f, left, r]);
                self.mk(Kind::ExtLam, 0, [f])
            }
            CALLED => self.app(p(0), r),
            MOVING => {
                let (ty, which, tuple) = (self.at(p(0), r), number(p(1)), self.open(p(4)));
                let filler = |m: &mut Self, j| m.moved_entry(p(0), which, j, p(3), r, tuple);
                self.entry_type(ty, which, number(p(2)) as usize, filler)
            }
            _ => {
                let (ty, which) = (self.force(p(0)), number(p(1)));
                let filler = |m: &mut Self, j| m.filler(ty, which, j, [p(3), r, p(4), p(5), p(6)]);
                self.entry_type(ty, which, number(p(2)) as usize, filler)
            }
        }
    }

    pub fn prim(&mut self, op: u32, args: Run<'h>) -> Val {
        let op = Prim::ALL[op as usize];
        let a = |k| args.get(k);
        let (first, last) = (self.force(a(0)), a(args.len() - 1));
        match op {
            Prim::Cod => self.pi_cod(first, last),
            Prim::Fam | Prim::Face | Prim::Bdry | Prim::At => {
                let dims = self.force(last);
                let dims = self.as_kind(dims, &[Kind::Rec]);
                match op {
                    Prim::Fam => self.family(first, dims),
                    Prim::Face => {
                        let boundary = self.boundary(first, dims);
                        self.cof_any(boundary.iter().step_by(2))
                    }
                    Prim::Bdry => self.on_a_face(first, dims).expect("a face holds"),
                    _ => self.ext_app(a(1), dims, first),
                }
            }
            Prim::Entry if first.tag() == Tag::Data => {
                let con = self.force(last);
                self.as_con(con)
                    .expect("a constructor")
                    .1
                    .get(number(a(1)) as usize)
            }
            Prim::Entry => self.proj(
                last,
                self.terms.labels(self.labels(first))[number(a(1)) as usize],
            ),
            Prim::Indices => self.mk_tuple(self.indices(first).iter()),
            Prim::Motive | Prim::Elim => {
                let ty = self.force(a(1));
                self.as_kind(ty, SORTS);
                let (sort, indices) = (
                    number(self.as_kind(first, &[Kind::ElimPart]).get(1)),
                    self.indices(ty),
                );
                match op {
                    Prim::Motive => self.motive(first, sort, indices, last),
                    _ => self.elim(sort, first, indices, last),
                }
            }
            Prim::Land => {
                let (r, s, indices) = (self.force(a(1)), self.force(a(2)), self.force(last));
                self.tcoe_type(r, s, first, self.as_kind(indices, &[Kind::Rec]))
            }
            Prim::TCoe => {
                let (s, indices) = (self.force(a(1)), self.force(a(3)));
                self.tcoe(first, s, a(2), self.as_kind(indices, &[Kind::Rec]), last)
            }
            Prim::Target | Prim::Stage => {
                let (r, x, y) = (self.force(a(1)), self.force(a(2)), self.force(last));
                self.stage(first, r, x, y, matches!(op, Prim::Target))
            }
        }
    }

    /// An extension type's faces at these dimensions, each with its partial element.
    pub fn boundary(&mut self, ty: Val, dims: Run<'h>) -> Run<'h> {
        let mark = self.sp;
        let (env, _, faces) = self.enter_ext(ty, dims);
        let from = self.sp;
        for &[face, body] in faces {
            let (face, body) = (self.atomic(env, face), self.delay(env, body));
            self.push(face);
            self.push(body);
        }
        let all = self.mk_tuple(self.pushed(from).iter());
        self.sp = mark;
        self.parts(all)
    }

    /// Entry k of the coercion of a tuple along a line of telescopes (Cavallo and Harper's mcoe).
    fn moved_entry(
        &mut self,
        line: Val,
        which: u32,
        k: usize,
        from: Val,
        to: Val,
        tuple: Val,
    ) -> Val {
        // (the first entry's type reads nothing of the others)
        let (start, all) = if k == 0 {
            (Val::NONE, Val::NONE)
        } else {
            (from, tuple)
        };
        let parts = [line, Val::nat(which.into()), Val::nat(k as u64), start, all];
        let types = self.mk(Kind::Native, MOVING, parts);
        self.coe(from, to, types, self.part(tuple, k))
    }

    fn push_moved(&mut self, line: Val, which: u32, from: Val, to: Val, entries: Run<'h>) {
        let tuple = self.mk_tuple(entries.iter());
        for k in 0..entries.len() {
            self.tick();
            let entry = self.moved_entry(line, which, k, from, to, tuple);
            self.push(entry);
        }
    }

    /// Entry k of the composition of a tuple in a telescope, at [r, z, φ, N, b].
    fn filler(&mut self, ty: Val, which: u32, k: usize, [r, z, phi, n, b]: [Val; 5]) -> Val {
        let by_com = match which {
            FIELDS => k > 0,
            _ => {
                self.as_kind(ty, SORTS);
                self.data(DataId(self.aux(ty))).info().cons[which as usize].dependent[k]
            }
        };
        let k = Val::nat(k as u64);
        let types = self.mk(
            Kind::Native,
            FILLING,
            [ty, Val::nat(which.into()), k, r, phi, n, b],
        );
        let rule = if by_com {
            Rule::FillCom
        } else {
            Rule::FillHCom
        };
        self.rule(rule, &[r, z, phi, n, b, types, ty, k])
    }

    #[inline(never)]
    pub fn compute_coe(&mut self, cell: Val) -> Val {
        let parts = self.parts(cell);
        let [r, s, line, arg] = [0, 1, 2, 3].map(|k| parts.get(k));
        let z = self.fresh_for(line);
        let ty = self.at(line, Val::dim(z));
        let along = |m: &mut Self, v: Val| {
            let part = m.dim_clo(z, v, Subst::ID);
            if v.tag() == Tag::Dim || m.is_cof(v) {
                part
            } else {
                m.called(part, line)
            }
        };
        match self.kind_of(ty) {
            None => {
                assert!(matches!(ty.as_imm(), Some((Imm::Type, _))));
                arg
            }
            Some(Kind::Data) if self.data(DataId(self.aux(ty))).info().closed => arg,
            Some(Kind::Pi) => {
                let dom = self.pi_dom(ty);
                let dom = along(self, dom);
                let (rule, rest) = match self.terms.node(self.text_in(ty)) {
                    Node::Pi(_, b) if !self.names_inner(b, 1) => {
                        (Rule::CoeArrow, self.pi_cod(ty, Val::NONE))
                    }
                    _ => (Rule::CoePi, ty),
                };
                let rest = along(self, rest);
                self.rule(rule, &[r, s, rest, arg, dom])
            }
            Some(kind @ (Kind::Ext | Kind::Data)) => {
                let args = [r, s, along(self, ty), arg];
                match kind {
                    Kind::Ext => {
                        let free = matches!(self.terms.node(self.text_in(ty)), Node::Ext(_, _, []));
                        let rule = if free { Rule::CoeExtFree } else { Rule::CoeExt };
                        let f = self.rule(rule, &args);
                        self.cube(ty, f)
                    }
                    _ if self.indices(ty).is_empty() => {
                        self.compute_tcoe(r, s, args[2], Run::EMPTY, arg)
                    }
                    _ => self.rule(Rule::CoeData, &args),
                }
            }
            Some(Kind::RecTy | Kind::Record) => {
                let (line, labels, mark) = (along(self, ty), self.labels(ty), self.sp);
                for &label in self.terms.labels(labels) {
                    let field = self.proj(arg, label);
                    self.push(field);
                }
                let (fields, from) = (self.pushed(mark), self.sp);
                self.push_moved(line, FIELDS, r, s, fields);
                self.mk(Kind::Rec, labels.0, self.pushed(from).iter())
            }
            Some(Kind::V) => {
                let [a, b, e] = [1, 2, 3].map(|k| along(self, self.part(ty, k)));
                match self.part(ty, 0) {
                    j if j == Val::dim(z) => {
                        let rule = if s == Val::ONE {
                            Rule::CoeVToOne
                        } else {
                            Rule::CoeVAlong
                        };
                        self.rule(rule, &[r, s, a, b, e, arg])
                    }
                    j => self.rule(Rule::CoeVAcross, &[r, s, j, a, b, e, arg]),
                }
            }
            Some(Kind::HComType) => {
                let c = self.parts(ty);
                let [phi, b] = self.phi_n(c.from(4));
                let constant = c.get(0) != Val::dim(z) && c.get(1) != Val::dim(z);
                let meet = if constant {
                    self.cof_eq(c.get(0), c.get(1))
                } else {
                    Val::BOT
                };
                let always = self.for_all(z, phi);
                let [from, to, a, phi, b] =
                    [c.get(0), c.get(1), c.get(3), phi, b].map(|v| along(self, v));
                let at = [r, s].map(|end| [from, to, phi, b].map(|line| self.app(line, end)));
                let args = [
                    &[r, s, from, to, a, b, always, meet, arg],
                    at.as_flattened(),
                ]
                .concat();
                self.rule(Rule::CoeComposite, &args)
            }
            _ => {
                assert!(ty.stuck(), "a line of Kan types");
                self.mk(Kind::StuckCoe, 0, parts.iter())
            }
        }
    }

    #[inline(never)]
    pub fn compute_hcom(&mut self, cell: Val) -> Val {
        let parts = self.parts(cell);
        let (r, s, ty, cap) = (
            parts.get(0),
            parts.get(1),
            self.force(parts.get(2)),
            parts.get(3),
        );
        let formal = |m: &mut Self, kind| m.mk(kind, 0, parts.iter());
        let Some(kind) = self.kind_of(ty) else {
            assert!(matches!(ty.as_imm(), Some((Imm::Type, _))));
            return formal(self, Kind::HComType);
        };
        if ty.stuck() {
            return formal(self, Kind::StuckHCom);
        }
        if kind == Kind::Data {
            return match self.data(DataId(self.aux(ty))).info().plain {
                true => self
                    .hcom_plain(cell, ty)
                    .unwrap_or_else(|| formal(self, Kind::StuckHCom)),
                false => formal(self, Kind::FHCom),
            };
        }
        let [phi, n] = self.phi_n(parts.from(4));
        let p = |m: &Self, k| m.part(ty, k);
        match kind {
            Kind::Pi => self.rule(Rule::HComPi, &[r, s, ty, phi, n, cap]),
            Kind::Ext => {
                let f = self.rule(Rule::HComExt, &[r, s, ty, phi, n, cap]);
                self.cube(ty, f)
            }
            Kind::V => {
                let args = [
                    r,
                    s,
                    p(self, 0),
                    p(self, 1),
                    p(self, 2),
                    p(self, 3),
                    phi,
                    n,
                    cap,
                ];
                self.rule(Rule::HComV, &args)
            }
            Kind::HComType => {
                let [faces, lines] = self.phi_n(self.parts(ty).from(4));
                let args = [
                    r,
                    s,
                    p(self, 0),
                    p(self, 1),
                    p(self, 3),
                    faces,
                    lines,
                    phi,
                    n,
                    cap,
                ];
                self.rule(Rule::HComComposite, &args)
            }
            _ => {
                let mark = self.sp;
                for k in 0..self.tele(ty, FIELDS).len() {
                    let entry = self.filler(ty, FIELDS, k, [r, s, phi, n, cap]);
                    self.push(entry);
                }
                self.mk(Kind::Rec, self.labels(ty).0, self.pushed(mark).iter())
            }
        }
    }

    /// The value as a tree of literals and constructors of plain declarations, if that shows within so many new nodes.
    fn ground(&mut self, mut v: Val, nodes: &mut u32) -> Option<Val> {
        self.meter.probe();
        if self.conv.grounding {
            v = self.force(v);
        }
        while v.waits() {
            v = self.cell(v);
        }
        let plain = |m: &Self, c| m.data(m.con_ref(ConId(c)).data).info().plain;
        let c = match v.tag() {
            Tag::Con0 => return plain(self, v.payload() as u32).then_some(v),
            Tag::Con => self.aux(v),
            _ => return Self::is_literal(v).then_some(v),
        };
        if let Some(known) = self.conv.grounds.get(v, v) {
            return Some(known);
        }
        self.tick();
        *nodes = nodes.checked_sub(1)?;
        if !plain(self, c) {
            return None;
        }
        let mark = self.sp;
        for field in self.parts(v).iter() {
            let field = self.ground(field, nodes)?;
            self.push(field);
        }
        let tree = self.con(ConId(c), self.pushed(mark));
        self.sp = mark;
        self.conv.grounds.put(v, v, tree);
        Some(tree)
    }

    /// The same of a closed value, computed all the way down within an allowance. After a trial that was cut short
    /// as much other work is done first, and the next may take twice as much.
    fn computed_tree(&mut self, v: Val) -> Option<Val> {
        self.meter.probe();
        let (from, worth) = self.conv.trees;
        if self.conv.grounding || self.meter.spent() < from {
            return None;
        }
        let worth = worth.max(1 << 12);
        self.conv.grounding = true;
        let tree = self.trial(worth, |m| m.ground(v, &mut { u32::MAX }));
        self.conv.grounding = false;
        if tree.is_none() {
            self.conv.trees = (self.meter.spent() + worth, (2 * worth).min(1 << 50));
        }
        tree?
    }

    /// At a plain declaration, where one constructor heads the cap and every tube wherever its face can hold.
    fn hcom_plain(&mut self, cell: Val, ty: Val) -> Option<Val> {
        let parts = self.parts(cell);
        let (r, s, cap, tubes) = (
            parts.get(0),
            parts.get(1),
            self.force(parts.get(3)),
            parts.from(4),
        );
        let ((c, fields), j) = (self.as_con(cap)?, self.fresh_for(cell));
        assert!(self.con_ref(c).data.0 == self.aux(ty));
        // a ground tree that the cap and all tubes are is what the rule gives in the end
        let mut nodes = match self.conv.grounding {
            true => u32::MAX,
            false => 512,
        };
        let mut tree = self.ground(cap, &mut nodes);
        if tree.is_none() && tubes.is_empty() && cap.flags() & (OPEN | ATOMS) == 0 {
            tree = self.computed_tree(cap);
        }
        let (mut found, mut gains) = (Vec::new(), false);
        for k in (0..tubes.len()).step_by(2) {
            for clause in self.clauses(tubes.get(k)) {
                let line = self.subst(tubes.get(k + 1), clause);
                let tube = self.at(line, Val::dim(j));
                gains |= line != tubes.get(k + 1) && tube.flags() & (OPEN | clause.dom & SYM) != 0;
                tree = tree.filter(|&tree| {
                    self.ground(tube, &mut nodes)
                        .is_some_and(|it| self.same_literal(it, tree))
                });
                found.push((
                    clause,
                    tube,
                    self.as_con(tube).filter(|it| it.0 == c)?.1,
                    line,
                ));
            }
        }
        if tree.is_some() {
            return tree;
        }
        let (which, mark) = (self.con_ref(c).at, self.sp);
        // (under its clause a tube may name variables at other types, or more symbols: then it stays as it is written)
        if gains {
            let [phi, n] = self.phi_n(tubes);
            for k in 0..fields.len() {
                let field = self.filler(ty, which, k, [r, s, phi, n, cap]);
                self.push(field);
            }
            return Some(self.con(c, self.pushed(mark)));
        }
        let faces = Vec::from_iter(found.iter().map(|it| self.clause(it.0)));
        let lines = |m: &mut Self, of: &dyn Fn(usize) -> Val| {
            let from = m.sp;
            for (k, &face) in faces.iter().enumerate() {
                let line = m.dim_clo(j, of(k), Subst::ID);
                let line = m.called(line, found[k].3);
                m.frame(Lenv::NONE, [face, line]);
            }
            m.pushed(from)
        };
        for (k, &dependent) in self.data(DataId(self.aux(ty))).info().cons[which as usize]
            .dependent
            .iter()
            .enumerate()
        {
            let field = if dependent {
                let tubes = lines(self, &|at| found[at].1);
                let [phi, n] = self.phi_n(tubes);
                self.filler(ty, which, k, [r, s, phi, n, cap])
            } else {
                let entry = self.entry_type(ty, which, k, |_, _| Val::NONE);
                let tubes = lines(self, &|at| found[at].2.get(k));
                self.hcom(r, s, entry, fields.get(k), tubes)
            };
            self.sp = mark + k;
            self.push(field);
        }
        Some(self.con(c, self.pushed(mark)))
    }

    /// The type of `tcoe r s (z. X (ps z)) ⟨ē⟩ t`: X (ps s) (mcoe r s ē). The line may give the sort with indices too.
    pub fn tcoe_type(&mut self, r: Val, s: Val, line: Val, indices: Run<'h>) -> Val {
        let (end, mark) = (self.at(line, s), self.sp);
        let front = self.as_kind(end, SORTS).to(2 + self.params(end).len());
        self.frame(Lenv::NONE, front.iter());
        self.push_moved(line, INDICES, r, s, indices);
        let own = end.flags() & (SYM | META);
        let ty = self.make(
            Kind::Data,
            Tag::Data,
            self.aux(end),
            own,
            self.pushed(mark).iter(),
        );
        self.sp = mark;
        ty
    }

    /// The constructor x = [its number, fields at r…, dimensions…] at the parameters and the fillers of its fields at y; or its
    /// target's indices there.
    fn stage(&mut self, line: Val, r: Val, x: Val, y: Val, target: bool) -> Val {
        let (ty, mark) = (self.at(line, y), self.sp);
        self.as_kind(ty, SORTS);
        let data = self.data(DataId(self.aux(ty)));
        let x = self.as_kind(x, &[Kind::Rec]);
        let (c, rest) = (ConId(number(x.get(0))), x.from(1));
        let at = self.con_ref(c).at;
        assert!(self.con_ref(c).data.0 == self.aux(ty));
        let count = data.cons[at as usize].fields.len();
        let (fields, dims) = (rest.to(count), rest.from(count));
        let lv = Lenv::of(self.part(ty, 0));
        self.frame(lv, self.params(ty).iter());
        self.push_moved(line, at, r, y, fields);
        let v = if target {
            let env = Env { top: self.sp, lv };
            let indices = self.values(crate::eval::Args::Terms(
                env,
                &data.info().cons[at as usize].target,
            ));
            self.mk_tuple(indices.iter())
        } else if dims.is_empty() {
            self.con(c, self.pushed(mark + data.params.len()))
        } else {
            self.frame(lv, dims.iter());
            self.path_con(c, lv, self.pushed(mark))
        };
        self.sp = mark;
        v
    }

    /// Total-space coercion (kan-data.md, "Coercion"), put off.
    pub fn tcoe(&mut self, r: Val, s: Val, line: Val, indices: Run<'h>, arg: Val) -> Val {
        if r == s || indices.is_empty() {
            return self.coe(r, s, line, arg);
        }
        let parts = [r, s, line, arg].into_iter().chain(indices.iter());
        self.mk(Kind::TCoe, 0, parts)
    }

    pub fn compute_tcoe(&mut self, r: Val, s: Val, line: Val, indices: Run<'h>, arg: Val) -> Val {
        let x = self.force(arg);
        if x.stuck() {
            let kind = if indices.is_empty() {
                Kind::StuckCoe
            } else {
                Kind::StuckTCoe
            };
            // (a reader is shown the call)
            let x = if self.names_lines { arg } else { x };
            return self.mk(kind, 0, [r, s, line, x].into_iter().chain(indices.iter()));
        }
        let e = self.mk_tuple(indices.iter());
        match self.kind_of(x) {
            Some(Kind::FHCom) => {
                let c = self.parts(x);
                let [phi, n] = self.phi_n(c.from(4));
                self.rule(
                    Rule::TCoeFHCom,
                    &[r, s, line, e, c.get(0), c.get(1), phi, n, c.get(3)],
                )
            }
            Some(Kind::FCoe) => {
                let f = self.parts(x);
                self.rule(
                    Rule::TCoeFCoe,
                    &[r, s, line, f.get(0), f.get(1), f.get(2), f.get(3)],
                )
            }
            _ => {
                let (mut cofs, mark) = (Vec::new(), self.sp);
                let (c, fields, dims) = match self.as_con(x) {
                    Some((c, fields)) => (c.0, fields, Run::EMPTY),
                    None => {
                        self.as_kind(x, &[Kind::PathCon]);
                        let con = self.con_ref(ConId(self.aux(x)));
                        let env =
                            self.frame(Lenv::of(self.part(x, 0)), self.parts(x).from(1).iter());
                        let faces = &self.data(con.data).cons[con.at as usize].boundary;
                        cofs.extend(faces.iter().map(|f| self.atomic(env, f[0])));
                        let (_, fields, dims) = self.path_parts(x);
                        (self.aux(x), fields, dims)
                    }
                };
                self.sp = mark;
                let x = self.mk_tuple(
                    [Val::nat(c.into())]
                        .into_iter()
                        .chain(fields.iter())
                        .chain(dims.iter()),
                );
                let (point, xi) = (cofs.is_empty(), self.cof_any(cofs));
                match (point, indices.is_empty()) {
                    (true, true) => self.stage(line, r, x, s, false),
                    (true, false) => self.rule(Rule::TCoePoint, &[r, s, line, x]),
                    (false, true) => self.rule(Rule::TCoePathFree, &[r, s, line, e, x, xi]),
                    (false, false) => self.rule(Rule::TCoePath, &[r, s, line, e, x, xi]),
                }
            }
        }
    }
}
