// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms: Agda reflected syntax to antt expressions.

use super::Emitter;
use super::cubical::{I0, I1, IMAX, IMIN, INEG, vis};
use super::cx::{Cx, LocalKind};
use super::sig::{INTERVAL, ISONE, LEVEL, Slot, imp_name, is_def};
use crate::antt::{Dim, EArg, Ex, LamB, Lvl, PiB};
use crate::syntax::{Arg, Defn, Literal, QName, Sort, Term, Visibility, db};
use std::collections::BTreeMap;
use std::rc::Rc;

pub const PATHP: &str = "Agda.Primitive.Cubical.PathP";
pub const PATH_EQ: &str = "Agda.Builtin.Cubical.Path._≡_";
pub const CORE_PATH: &str = "Cubical.Core.Primitives.Path";
pub const CORE_PATHP: &str = "Cubical.Core.Primitives._[_≡_]";
pub const SUB: &str = "Agda.Builtin.Cubical.Sub.Sub";
pub const CORE_SUB: &str = "Cubical.Core.Primitives._[_↦_]";
pub const INS: &str = "Agda.Builtin.Cubical.Sub.inS";
pub const OUTS: &str = "Agda.Builtin.Cubical.Sub.primSubOut";
pub const PARTIAL: &str = "Agda.Primitive.Cubical.Partial";
pub const PARTIALP: &str = "Agda.Primitive.Cubical.PartialP";
pub const HCOMP: &str = "Agda.Primitive.Cubical.primHComp";
pub const COMP: &str = "Agda.Primitive.Cubical.primComp";
pub const TRANSP: &str = "Agda.Primitive.Cubical.primTransp";
pub const HFILL: &str = "Cubical.Core.Primitives.hfill";
pub const FILL: &str = "Cubical.Core.Primitives.fill";
pub const HFILL2: &str = "Agda.Builtin.Cubical.HCompU.Helpers.hfill";
pub const FILL2: &str = "Agda.Builtin.Cubical.HCompU.Helpers.fill";
pub const SIGMA_SYNTAX: &str = "Cubical.Core.Primitives.Σ-syntax";
pub const LZERO: &str = "Agda.Primitive.lzero";
pub const LSUC: &str = "Agda.Primitive.lsuc";
pub const LMAX: &str = "Agda.Primitive._⊔_";
pub const ITISONE: &str = "Agda.Primitive.Cubical.itIsOne";
pub const ISONE1: &str = "Agda.Primitive.Cubical.IsOne1";
pub const ISONE2: &str = "Agda.Primitive.Cubical.IsOne2";
pub const GLUE: &str = "Cubical.Core.Glue.Glue";
pub const UNGLUE: &str = "Cubical.Core.Glue.unglue";
pub const PRIM_GLUE: &str = "Agda.Builtin.Cubical.Glue.primGlue";
pub const PRIM_GLUE_IN: &str = "Agda.Builtin.Cubical.Glue.prim^glue";
pub const PRIM_UNGLUE: &str = "Agda.Builtin.Cubical.Glue.prim^unglue";
pub const UNIT: &str = "Agda.Builtin.Unit.⊤";
pub const TT: &str = "Agda.Builtin.Unit.tt";

/// Names handled by the emitter itself: never emitted as declarations, never imported.
pub const BUILTINS: &[&str] = &[
    PATHP,
    PATH_EQ,
    CORE_PATH,
    CORE_PATHP,
    SUB,
    CORE_SUB,
    INS,
    OUTS,
    PARTIAL,
    PARTIALP,
    HCOMP,
    COMP,
    TRANSP,
    HFILL,
    FILL,
    HFILL2,
    FILL2,
    super::SIGMA,
    SIGMA_SYNTAX,
    "Agda.Builtin.Sigma._,_",
    "Agda.Builtin.Sigma.Σ.fst",
    "Agda.Builtin.Sigma.Σ.snd",
    LZERO,
    LSUC,
    LMAX,
    LEVEL,
    ITISONE,
    ISONE1,
    ISONE2,
    ISONE,
    INTERVAL,
    I0,
    I1,
    IMIN,
    IMAX,
    INEG,
    super::cubical::POR,
    super::cubical::EMPTY,
    UNIT,
    TT,
    "Agda.Primitive.Cubical.IUniv",
    "Agda.Primitive.SSet",
    "Agda.Primitive.Set",
    "Agda.Primitive.Setω",
    "Agda.Primitive.LevelUniv",
];

pub fn is_builtin(q: &QName) -> bool {
    BUILTINS.contains(&&*q.text) && q.genuine()
}

/// Clears Emitter::expected for the duration of a scope and restores it on drop (the stated
/// type belongs to the term at hand, never to its subterms).
struct ExpectGuard<'e> {
    cell: &'e std::cell::RefCell<Option<(Rc<Term>, usize)>>,
    saved: Option<(Rc<Term>, usize)>,
}

impl<'e> ExpectGuard<'e> {
    fn clear(cell: &'e std::cell::RefCell<Option<(Rc<Term>, usize)>>) -> ExpectGuard<'e> {
        let saved = cell.borrow_mut().take();
        ExpectGuard { cell, saved }
    }
}

impl Drop for ExpectGuard<'_> {
    fn drop(&mut self) {
        *self.cell.borrow_mut() = self.saved.take();
    }
}

impl Emitter<'_> {
    /// Is 'g gargs' — g the copattern definition currently emitted as a record literal over
    /// where-bound fields (Emitter::self_record) — applied to exactly its own left-hand side, so
    /// that a projection of it is a field being defined rather than a recursive reference? The
    /// visible arguments are compared with the left-hand side's printed patterns as printed
    /// text (both sides render in the clause's context, so a variable prints alike), up to one
    /// layer of parentheses (a tuple pattern prints '(a , b)', the argument may print either
    /// way); level arguments are not compared (the left-hand side binds them as the prenex
    /// level parameters, and a level has no term rendering).
    fn is_self_application(
        &self,
        selfrec: &super::SelfRecord,
        gargs: &[Arg<Rc<Term>>],
        cx: &mut Cx,
        m: &str,
    ) -> bool {
        fn norm(s: &str) -> &str {
            let s = s.trim();
            s.strip_prefix('(')
                .and_then(|r| r.strip_suffix(')'))
                .map(str::trim)
                .unwrap_or(s)
        }
        let visible: Vec<&Arg<Rc<Term>>> = gargs
            .iter()
            .filter(|a| a.info.visibility == Visibility::Visible)
            .collect();
        visible.len() == selfrec.args.len()
            && visible
                .iter()
                .zip(&selfrec.args)
                .all(|(a, want)| match want {
                    None => true,
                    Some(text) => {
                        norm(&crate::antt::show(&self.term(&a.value, cx, m))) == norm(text)
                    }
                })
    }

    /// A Level-typed term as a level expression.
    pub fn level(&self, t: &Term, cx: &Cx) -> Option<Lvl> {
        match t {
            Term::Var(x, args) if args.is_empty() => match cx.lookup(*x)? {
                l if matches!(l.kind, LocalKind::Level) => Some(Lvl::Var(l.name.clone())),
                _ => None,
            },
            Term::Def(f, args) if f.is(LZERO) && args.is_empty() => Some(Lvl::Lit(0)),
            Term::Def(f, args) if f.is(LSUC) && args.len() == 1 => {
                match self.level(&args[0].value, cx)? {
                    Lvl::Lit(n) => Some(Lvl::Lit(n + 1)),
                    Lvl::Plus(l, n) => Some(Lvl::Plus(l, n + 1)),
                    l => Some(Lvl::Plus(Box::new(l), 1)),
                }
            }
            Term::Def(f, args) if f.is(LMAX) && args.len() == 2 => Some(Lvl::Max(
                Box::new(self.level(&args[0].value, cx)?),
                Box::new(self.level(&args[1].value, cx)?),
            )),
            // transp/comp take ℓ : I → Level; the library only ever passes a constant
            Term::Lam(_, _, body) if !body.mentions(0) => {
                let lowered = db::subst(body, 0, &[Rc::new(Term::Unknown)]);
                self.level(&lowered, cx)
            }
            // a level the library NAMES by a definition — 'ℓ' : Level ; ℓ' = _' in a where
            // block (Homotopy.Connected), solved by Agda to 'ℓX ⊔ ℓY' over the block's telescope,
            // or Pushout.Properties' 'ℓ* = ℓ-maxList (ℓ₁ ∷ ℓ₂ ∷ … ∷ [])': unfold it (one
            // all-variable clause, or ℓ-maxList's two constructor clauses by matching) and read
            // the result. antt has no Level-valued definitions, so there is nothing else such a
            // name could become; left unread, the whole level group of the application would
            // be dropped and the level left for antt to infer, which a where-helper's own
            // signature typically does not determine.
            Term::Def(f, args) if self.is_level_function(f) => {
                let t = self
                    .unfold_once(f, args)
                    .or_else(|| self.unfold_match(f, args))?;
                self.level(&t, cx)
            }
            _ => None,
        }
    }

    fn sort(&self, s: &Sort, cx: &Cx) -> Ex {
        match s {
            Sort::Set(t) => match self.level(t, cx) {
                Some(l) => Ex::Type(l),
                None => self.hole("a universe whose level is not a level expression"),
            },
            Sort::Lit(n) => Ex::Type(Lvl::Lit(*n)),
            Sort::Prop(_) | Sort::PropLit(_) => self.hole("Prop (antt has no Prop)"),
            Sort::Inf(_) => self.hole("Setω (antt has no Typeω)"),
            Sort::Unknown => Ex::Under,
        }
    }

    /// Translate a term in context.
    pub fn term(&self, t: &Term, cx: &mut Cx, m: &str) -> Ex {
        match t {
            Term::Var(x, args) => {
                let Some(local) = cx.lookup(*x).cloned() else {
                    return self.hole(format!("unbound de Bruijn index {x}"));
                };
                let head = match &local.kind {
                    LocalKind::Proof => return Ex::Under,
                    LocalKind::Level => {
                        return self.hole(format!("the level {} used as a term", local.name));
                    }
                    LocalKind::Dim => Ex::Dim(Dim::Var(local.name.clone())),
                    LocalKind::RecordSelf(r) | LocalKind::RecordSelfAs(r, _) => {
                        // projections of the record value under construction are handled at
                        // the Def; a bare use is not expressible
                        let _ = r;
                        return self.hole("the record value itself inside its declaration");
                    }
                    LocalKind::Term(_) => Ex::name(local.name.clone()),
                };
                // the stored type lives in the context where the variable was bound
                let ty = match &local.kind {
                    LocalKind::Term(Some(ty)) => Some(Rc::new(db::shift(ty, (*x + 1) as isize, 0))),
                    _ => None,
                };
                self.apply_plain(head, ty, args, cx, m)
            }
            Term::Def(f, args) => self.apply_def(f, args, cx, m),
            Term::Con(c, args) => self.apply_con(c, args, cx, m),
            Term::Lam(_, x, body) => {
                let name = cx.bind(x, LocalKind::Term(None));
                let b = self.term(body, cx, m);
                cx.pop(1);
                Ex::lam(vec![LamB::Plain(name)], b)
            }
            Term::PatLam(clauses, args) => {
                // applied to constructor-headed arguments on which a clause matches
                // syntactically, the pattern λ ι-reduces; at a RECORD pattern it reduces on any
                // argument, through the projections (Agda's record-pattern
                // translation: the normal forms Agda stores elsewhere in the same declaration
                // — a 'refl' at 'g (f x)' — have already taken that step, so the unreduced λ
                // would not even agree with them). antt refuses the applied-λ shape: it does
                // not infer a λ in head position.
                let reducible = |a: &Arg<Rc<Term>>, p: Option<&Arg<crate::syntax::Pattern>>| {
                    matches!(&*a.value, Term::Con(..) | Term::Lit(Literal::Nat(_)))
                        || matches!(p, Some(p) if self.is_record_pattern(&p.value))
                };
                if let Some(c0) = clauses.iter().find(|c| c.body.is_some())
                    && args
                        .iter()
                        .enumerate()
                        .any(|(k, a)| reducible(a, c0.pats.get(k)))
                    && let Some(t) = self.match_clauses(clauses, args)
                {
                    return self.term(&t, cx, m);
                }
                // one already folded behind a private definition of this declaration (fold.rs):
                // that definition, applied
                if let Some((head, _)) = self.fold_pat_lam(None, clauses, cx, m) {
                    return self.apply_plain(head, None, args, cx, m);
                }
                // applied to plain names/dimensions (the common case: Agda applies the lifted
                // λ to variables), the cases can mention those directly — an applied
                // unannotated λ would not be inferable
                // (the live clauses' least arity: pat_lam evens longer ones down to it)
                let arity = clauses
                    .iter()
                    .filter(|c| c.body.is_some())
                    .map(|c| c.pats.len())
                    .min()
                    // an all-absurd pattern λ applied to names is
                    // 'elim x [ ]' on one of them, not an applied λ
                    .or_else(|| clauses.first().map(|c| c.pats.len()))
                    .unwrap_or(0);
                let visible: Vec<&Arg<Rc<Term>>> = args
                    .iter()
                    .filter(|a| a.info.visibility == Visibility::Visible)
                    .collect();
                if arity > 0 && visible.len() >= arity && visible.len() == args.len() {
                    let rendered: Vec<Ex> = {
                        // the λ's arguments are not at the stated type
                        let _restore = ExpectGuard::clear(&self.expected);
                        visible[..arity]
                            .iter()
                            .map(|a| self.term(&a.value, cx, m))
                            .collect()
                    };
                    let plain = |e: &Ex| {
                        matches!(e, Ex::Name(n) if !n.contains(' ')) || matches!(e, Ex::Dim(_))
                    };
                    // an argument that is not a plain name is bound by an untyped 'let' first
                    // — antt infers a let's subject, and applications of definitions and
                    // variables are inferable (constructors and λs are not: those keep the
                    // applied-λ shape, which antt will refuse with a located message)
                    let inferable = |t: &Term| matches!(t, Term::Var(..) | Term::Def(..));
                    if rendered
                        .iter()
                        .zip(&visible[..arity])
                        .all(|(e, a)| plain(e) || inferable(&a.value))
                    {
                        let mut lets: Vec<(String, Ex)> = Vec::new();
                        let mut names: Vec<String> = Vec::new();
                        for (e, a) in rendered.iter().zip(&visible[..arity]) {
                            if plain(e) {
                                names.push(crate::antt::show(e));
                            } else {
                                // a name reserved, not bound: the clauses' indices continue
                                // straight into the enclosing context; an imported definition
                                // spelled alike is written qualified under it (cx.reserved) —
                                // also in a later subject, which stands under this let: hence
                                // rendered again now that the earlier names are reserved
                                let subject = if lets.is_empty() {
                                    e.clone()
                                } else {
                                    let _restore = ExpectGuard::clear(&self.expected);
                                    self.term(&a.value, cx, m)
                                };
                                // (the plain arguments were rendered before any reservation: an
                                // imported name among them that is spelled like the let's
                                // name would be captured by it, so the let is primed past them)
                                let y = loop {
                                    let y = cx.reserve("e");
                                    if !rendered
                                        .iter()
                                        .any(|r| plain(r) && crate::antt::show(r) == y)
                                    {
                                        break y;
                                    }
                                };
                                names.push(y.clone());
                                lets.push((y, subject));
                            }
                        }
                        let (e, consumed) = self.pat_lam(clauses, Some(names), cx, m);
                        let e = if consumed {
                            self.apply_plain(e, None, &args[arity..], cx, m)
                        } else {
                            self.apply_plain(e, None, args, cx, m)
                        };
                        // (a let whose name the result never mentions — the λ fallback, which
                        // re-renders the arguments itself — is dropped)
                        return lets.into_iter().rev().fold(e, |body, (y, subject)| {
                            if !body.mentions(&y) {
                                return body;
                            }
                            Ex::name(format!(
                                "(let {y} = {} in {})",
                                crate::antt::show(&subject),
                                crate::antt::show(&body)
                            ))
                        });
                    }
                }
                let (e, _) = self.pat_lam(clauses, None, cx, m);
                self.apply_plain(e, None, args, cx, m)
            }
            Term::Pi(a, x, b) => self.pi(a, x, b, cx, m),
            Term::Sort(s) => self.sort(s, cx),
            Term::Lit(l) => self.literal(l, cx, m),
            // (fold.rs) the emitter's own mark for a folded λ applied: levels, then arguments
            Term::Meta(s, args) if let Some((nlev, name)) = super::fold::marked(s) => {
                let nlev = nlev.min(args.len());
                let levels: Option<Vec<Lvl>> = args[..nlev]
                    .iter()
                    .map(|a| self.level(&a.value, cx))
                    .collect();
                let mut head = vec![];
                if let Some(lv) = levels
                    && !lv.is_empty()
                {
                    head.push(EArg::Lvls(lv));
                }
                let head = Ex::app(Ex::name(name.to_string()), head);
                self.apply_plain(head, None, &args[nlev..], cx, m)
            }
            Term::Meta(..) | Term::Unknown => Ex::Under,
        }
    }

    fn literal(&self, l: &Literal, cx: &Cx, m: &str) -> Ex {
        match l {
            Literal::Nat(n) if *n <= 64 => {
                let find = |t: &str| self.lib.order.iter().find(|q| q.is(t)).cloned();
                match (
                    find("Agda.Builtin.Nat.Nat.zero"),
                    find("Agda.Builtin.Nat.Nat.suc"),
                ) {
                    (Some(z), Some(s)) => {
                        let mut e = Ex::name(self.refer_in(&z, m, cx));
                        for _ in 0..*n {
                            e = Ex::apply(Ex::name(self.refer_in(&s, m, cx)), [e]);
                        }
                        e
                    }
                    _ => self.hole(format!("the literal {n} (ℕ is not in the dump)")),
                }
            }
            other => self.hole(format!("the literal {other:?}")),
        }
    }

    fn pi(&self, a: &Arg<Rc<Term>>, x: &str, b: &Rc<Term>, cx: &mut Cx, m: &str) -> Ex {
        if is_def(&a.value, LEVEL) {
            return self.hole("a Level quantifier inside a type (levels are prenex in antt)");
        }
        if let Term::Def(f, fargs) = &*a.value
            && f.is(ISONE)
            && fargs.len() == 1
        {
            // (o : IsOne φ) → B  is the partial type  [φ] → B
            let Some(c) = self.cof(&fargs[0].value, cx) else {
                return self.hole("IsOne of a non-cofibration");
            };
            cx.push("o".into(), LocalKind::Proof);
            let body = self.term(b, cx, m);
            cx.pop(1);
            return Ex::Partial(c, Box::new(body));
        }
        if let Some(mark) = a.info.mark() {
            return self.marked(mark);
        }
        if is_def(&a.value, INTERVAL) {
            // (i : 𝕀) → B; if B is a cubical subtype it must be parenthesized, which the
            // printer does for a Sub under a Π (Sub prints at application level… no: force it)
            let name = cx.bind(if x == "_" { "i" } else { x }, LocalKind::Dim);
            let body = self.term(b, cx, m);
            cx.pop(1);
            // a Π over 𝕀 directly into 'A [sys]' would read as an extension type: antt wants
            // the subtype parenthesized, and our Pi printer prints the codomain at binder
            // level, so wrap a Sub codomain in a trivial let-free paren via Tuple of one? No —
            // use the printer's rule: Ex::Sub prints with its head at ATOM and the whole at
            // APP; as a Π codomain it is printed bare. Mark it so decl printing parenthesizes.
            let body = match body {
                Ex::Sub(..) => Ex::Tuple(vec![body]),
                other => other,
            };
            return Ex::pi(
                vec![PiB {
                    names: vec![name],
                    ty: Ex::I,
                    implicit: false,
                }],
                body,
            );
        }
        let dom = self.term(&a.value, cx, m);
        let mentioned = b.mentions(0);
        let name = cx.bind(x, LocalKind::Term(Some(a.value.clone())));
        let body = self.term(b, cx, m);
        cx.pop(1);
        let names = if mentioned || a.info.visibility != Visibility::Visible {
            vec![name]
        } else {
            vec![]
        };
        // nested implicit Πs are not allowed in antt: explicit here; declaration signatures
        // are built by decl.rs from the Sig, not through this path
        Ex::pi(
            vec![PiB {
                names,
                ty: dom,
                implicit: false,
            }],
            body,
        )
    }

    /// Apply a head whose Agda type may be known (variables): hidden arguments become
    /// explicit, interval expressions go through the fillers.
    pub fn apply_plain(
        &self,
        head: Ex,
        ty: Option<Rc<Term>>,
        args: &[Arg<Rc<Term>>],
        cx: &mut Cx,
        m: &str,
    ) -> Ex {
        let mut e = head;
        let mut ty = ty;
        // arguments are not at the stated type (only when there are any: with none, the head
        // IS the term at hand)
        let _restore = (!args.is_empty()).then(|| ExpectGuard::clear(&self.expected));
        for a in args {
            // A proof of IsOne is never written. The head's type says where one stands: a Π over IsOne,
            // or a partial element's type.
            let wants_proof = match ty.as_deref() {
                Some(Term::Pi(dom, _, _)) => is_def(&dom.value, ISONE),
                Some(Term::Def(f, _)) => f.is(PARTIAL) || f.is(PARTIALP),
                _ => false,
            };
            // Where the type does not say, a proof is known by what it is: a proof variable, or one of
            // Agda's three proofs. Any other irrelevant argument is printed, as it is at a definition
            // or a constructor. (The mark is a hole where the head's type is stated.)
            let is_proof = match &*a.value {
                Term::Var(x, on) => {
                    on.is_empty()
                        && matches!(cx.lookup(*x).map(|l| &l.kind), Some(LocalKind::Proof))
                }
                Term::Def(f, _) => f.is(ITISONE) || f.is(ISONE1) || f.is(ISONE2),
                _ => false,
            };
            if wants_proof || (!a.info.relevant && is_proof) {
                ty = pi_body(&ty, &a.value);
                continue;
            }
            // the argument as the rest of the type sees it: a folded λ by its name (fold.rs)
            let mut inst = a.value.clone();
            e = match &ty {
                // the domain is known: a partial-element argument ('[φ] → A', Agda's λ over
                // the IsOne proof) becomes a system or, on ⊤, its bare body — as for
                // definition heads. (A bare variable is read as an interval atom by
                // 'interval' and so stays on the plain path: no η-expansion here.)
                Some(t)
                    if let Term::Pi(dom, _, _) = &**t
                        && self.interval(&a.value, cx).is_none() =>
                {
                    let (arg, rep) = self.eta_arg_f(&dom.value, &a.value, cx, m, true);
                    if let Some(r) = rep {
                        inst = r;
                    }
                    Ex::app(e, vec![EArg::Ex(arg)])
                }
                _ => self.apply_one(e, &ty, &a.value, cx, m),
            };
            ty = if self
                .interval(&a.value, cx)
                .is_some_and(|it| it.atomic().is_none())
            {
                None
            } else {
                result_body(&ty, &inst)
            };
        }
        self.eta_lines(e, ty, cx)
    }

    /// A head whose remaining type starts with Π binders over 𝕀 stands, in Agda, equally for
    /// a path; antt keeps the two apart but checks a λ against either, so η-expand those
    /// binders: 'f' becomes 'λ i j. f i j'. (No-op when the type is unknown or not a line.)
    pub fn eta_lines(&self, e: Ex, ty: Option<Rc<Term>>, cx: &mut Cx) -> Ex {
        let mut names = Vec::new();
        let mut cur = ty;
        while let Some(t) = cur.clone()
            && let Term::Pi(a, x, b) = &*t
            && is_def(&a.value, INTERVAL)
        {
            names.push(cx.bind(if x == "_" { "i" } else { x }, LocalKind::Dim));
            cur = Some(b.clone());
        }
        if names.is_empty() {
            return e;
        }
        let body = Ex::apply(e, names.iter().map(|n| Ex::Dim(Dim::Var(n.clone()))));
        cx.pop(names.len());
        Ex::lam(names.into_iter().map(LamB::Plain).collect(), body)
    }

    /// One explicit application, routing interval expressions through the fillers (the
    /// dependent ones when the head's type says its codomain varies with the dimension).
    fn apply_one(
        &self,
        head: Ex,
        head_ty: &Option<Rc<Term>>,
        arg: &Term,
        cx: &mut Cx,
        m: &str,
    ) -> Ex {
        if let Some(it) = self.interval(arg, cx) {
            if it.atomic().is_none()
                && let Some(fam) = self.line_family(head_ty, cx, m)
            {
                return self.at_interval_dep(head, fam, &it, cx);
            }
            // a line whose type is known and constant: the fillers get their '{A = …}' — left
            // implicit it is a metavariable antt solves, but a solved-and-glued meta against its
            // inlined solution sends the clause compiler's confirmation into full normalization
            // (measured: Cubical.HITs.S1.Base.intLoop-hom 5.8 M steps unannotated, 53 k annotated)
            let ann = if it.atomic().is_none() {
                self.line_const(head_ty)
                    .and_then(|t| self.annotation_of(&t, cx, m))
            } else {
                None
            };
            return self.at_interval_ann(head, ann.as_ref(), &it, cx);
        }
        let a = self.term(arg, cx, m);
        Ex::app(head, vec![EArg::Ex(a)])
    }

    /// If a head of this type, applied to a dimension, has a codomain that does NOT depend on
    /// it: that codomain as an antt type. None = dependent or unknown. (The complement of
    /// 'line_family'.)
    fn line_const(&self, ty: &Option<Rc<Term>>) -> Option<Rc<Term>> {
        let ty = ty.as_ref()?;
        match &**ty {
            Term::Pi(a, _, body) if is_def(&a.value, INTERVAL) && !body.mentions(0) => {
                // instantiate the (unused) binder away
                Some(Rc::new(db::inst(body, &Rc::new(Term::Unknown))))
            }
            Term::Def(f, args) if (f.is(PATHP) || f.is(CORE_PATHP)) && args.len() >= 2 => {
                match &*args[1].value {
                    Term::Lam(_, _, body) if !body.mentions(0) => {
                        Some(Rc::new(db::inst(body, &Rc::new(Term::Unknown))))
                    }
                    _ => None,
                }
            }
            Term::Def(f, args) if (f.is(PATH_EQ) || f.is(CORE_PATH)) && args.len() >= 2 => {
                Some(args[1].value.clone())
            }
            _ => None,
        }
    }

    /// A filler's '{A = T}' from the line's point type: a partial or subtype codomain is read
    /// through to its underlying type (under its cofibration antt checks the element at that
    /// type; the pretype itself is not a 'Type ℓ'); a type that would print a placeholder '_'
    /// (an argument Agda erased from the stored type) or a translator hole '?' is no annotation
    /// — antt cannot type a bare '_' there, and a hole would only block — and rendering it then
    /// leaves no trace in the declaration's holes or references.
    fn annotation_of(&self, ty: &Rc<Term>, cx: &mut Cx, m: &str) -> Option<Ex> {
        let mut t = ty.clone();
        loop {
            let next = match &*t {
                Term::Def(f, a) if f.is(PARTIAL) && a.len() == 3 => a[2].value.clone(),
                // PartialP's family is a λ over the proof, which the type cannot use
                Term::Def(f, a) if f.is(PARTIALP) && a.len() == 3 => match &*a[2].value {
                    Term::Lam(_, _, body) => Rc::new(db::inst(body, &Rc::new(Term::Unknown))),
                    _ => return None,
                },
                Term::Def(f, a) if (f.is(SUB) || f.is(CORE_SUB)) && a.len() >= 2 => {
                    a[1].value.clone()
                }
                Term::Pi(d, _, b) if matches!(&*d.value, Term::Def(f, _) if f.is(ISONE)) => {
                    Rc::new(db::inst(b, &Rc::new(Term::Unknown)))
                }
                _ => break,
            };
            t = next;
        }
        let snap = self.snapshot();
        let e = self.term(&t, cx, m);
        let bad = crate::antt::show(&e)
            .split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
            .any(|tok| tok == "_" || tok == "?");
        if bad {
            self.restore(&snap);
            return None;
        }
        Some(e)
    }

    /// If a head of this type, applied to a dimension, has a codomain that depends on it: the
    /// family as an antt expression of type 𝕀 → Type. None = constant or unknown.
    fn line_family(&self, ty: &Option<Rc<Term>>, cx: &mut Cx, m: &str) -> Option<Ex> {
        let ty = ty.as_ref()?;
        match &**ty {
            Term::Pi(a, x, body) if is_def(&a.value, INTERVAL) => {
                if !body.mentions(0) {
                    return None;
                }
                let i = cx.bind(if x == "_" { "i" } else { x }, LocalKind::Dim);
                let b = self.term(body, cx, m);
                cx.pop(1);
                Some(Ex::lam(vec![LamB::Plain(i)], b))
            }
            Term::Def(f, args) if (f.is(PATHP) || f.is(CORE_PATHP)) && args.len() >= 2 => {
                match &*args[1].value {
                    Term::Lam(_, _, body) if !body.mentions(0) => None,
                    fam => Some(self.term(fam, cx, m)),
                }
            }
            _ => None,
        }
    }

    /// Install 't' (rendered later, under whatever binders intervene) as the expected type;
    /// returns the previous one for the caller to restore.
    /// Render under 't' as the expected type (restored afterward, whatever 'f' does).
    pub(super) fn with_expected<R>(
        &self,
        t: Option<Rc<Term>>,
        cx: &mut Cx,
        f: impl FnOnce(&Self, &mut Cx) -> R,
    ) -> R {
        let saved = self.expect(t, cx);
        let out = f(self, cx);
        *self.expected.borrow_mut() = saved;
        out
    }

    fn expect(&self, t: Option<Rc<Term>>, cx: &Cx) -> Option<(Rc<Term>, usize)> {
        let prev = self.expected.borrow().clone();
        *self.expected.borrow_mut() = t.map(|t| (t, cx.locals.len()));
        prev
    }

    /// The expected type, shifted into the current context.
    fn expected_at(&self, cx: &Cx) -> Option<Rc<Term>> {
        let (t, depth) = self.expected.borrow().clone()?;
        let delta = cx.locals.len().checked_sub(depth)?;
        Some(Rc::new(crate::syntax::db::shift(&t, delta as isize, 0)))
    }

    /// A constructor's or a record literal's field. With its type 'ty' (the stated type gave the
    /// parameters) it is rendered at that type, so that a literal inside it has its type in
    /// turn, and a lemma given η-contracted is expanded (eta_hidden), under the λs of a λ value
    /// too. Without 'ty' only a value that is no λ is expanded, by the binders' 'shape' (the
    /// field's declared type, uninstantiated).
    fn field_value(
        &self,
        ty: Option<Rc<Term>>,
        shape: Option<&Term>,
        value: &Term,
        cx: &mut Cx,
        m: &str,
    ) -> Ex {
        match (&ty, value) {
            (Some(t), Term::Lam(..)) => {
                let t = t.clone();
                self.with_expected(ty, cx, |em, cx| em.eta_arg(&t, value, cx, m))
            }
            _ => {
                let expanded = ty
                    .as_deref()
                    .or(shape)
                    .and_then(|t| eta_hidden(self, t, value));
                let value = expanded.as_ref().unwrap_or(value);
                self.with_expected(ty, cx, |em, cx| em.term(value, cx, m))
            }
        }
    }

    fn apply_con(&self, c: &QName, args: &[Arg<Rc<Term>>], cx: &mut Cx, m: &str) -> Ex {
        // the stated type is this constructor term's, not its arguments': read it, then clear
        // it for everything rendered below (restored on return)
        let stated_ty = self.expected_at(cx);
        let _restore = ExpectGuard::clear(&self.expected);
        if c.is(I0) {
            return Ex::Dim(Dim::Zero);
        }
        if c.is(I1) {
            return Ex::Dim(Dim::One);
        }
        if c.is(TT) {
            return self.prim_ex("tt", cx);
        }
        let Some((owner, npars)) = self.ctors.get(c).cloned() else {
            return self.hole(format!("constructor {} of an undumped type", c.text));
        };
        let fields = if args.len() >= npars {
            &args[npars..]
        } else {
            &[][..]
        };
        // the enclosing construct's stated type, when it is this data or record type applied
        // (possibly behind a definition that unfolds to it, four δ-steps at most: an alias and a
        // module-application copy or two), carries the type's parameters, which Agda's
        // constructor terms do not store: each field is then rendered at its declared type
        // under them, so that a constructor or a constructor line inside it ('inl (merid x i)',
        // 'merid (push a b (~ k)) j') has its type in turn, and a constructor LINE takes its
        // filler's annotation from it (below)
        let stated_def: Option<Term> = stated_ty.as_ref().and_then(|t| {
            let mut t = (**t).clone();
            for unfolded in 0..=4 {
                match &t {
                    Term::Def(d, dargs) if *d == owner && dargs.len() >= npars => return Some(t),
                    Term::Def(d, dargs) if unfolded < 4 => t = self.unfold_once(d, dargs)?,
                    _ => return None,
                }
            }
            None
        });
        let params: Option<Vec<Arg<Rc<Term>>>> = stated_def.as_ref().and_then(|t| match t {
            Term::Def(_, dargs) => Some(dargs[..npars].to_vec()),
            _ => None,
        });
        if let Some(rec) = self.records.get(&owner) {
            // a record constructor: tuple for Σ, literal otherwise; short of its fields,
            // η-expanded over the missing ones (below)
            let explicit: Vec<&Arg<Rc<Term>>> = fields.iter().collect();
            if explicit.len() > rec.fields.len() {
                return self.hole(format!("record constructor {} over-applied", c.text));
            }
            // under-applied ('lift' passed as a function, 'isOfHLevelRetract n lower lift …'):
            // η-expanded over the missing fields, 'λ lower. record { lower = lower }' — antt
            // has no constructor function for a record. The binders are reserved before the
            // given arguments are rendered, so that a reference in them spelled alike is
            // qualified (refer_in) rather than captured
            let missing: Vec<String> = rec.fields[explicit.len()..]
                .iter()
                .map(|f| {
                    // the field's own last name segment ('snd', 'lower'), not its antt
                    // spelling ('1' for a Σ component)
                    let seg = f.text.rsplit('.').next().unwrap_or("x");
                    cx.reserve(&crate::names::sanitize(seg))
                })
                .collect();
            // each field at its declared type under the stated parameters and the fields before it
            // (the constructor's own signature: parameters, then fields), so that a literal
            // inside it has its type in turn and a field given η-contracted is expanded
            // (field_value)
            let con_sig = self.sig(c);
            let mut xs: Vec<Ex> = explicit
                .iter()
                .zip(&rec.fields)
                .enumerate()
                .map(|(k, (a, f))| {
                    let ty: Option<Rc<Term>> = params.as_ref().and_then(|ps| {
                        let b = con_sig.as_ref()?.binders.get(npars + k)?;
                        let mut pre = ps.clone();
                        pre.extend(fields[..k].iter().cloned());
                        Some(inst_binder(&b.ty, 0, &pre))
                    });
                    // (the projection's own type, past its parameter binders and its record
                    // binder, for its binders' shape only)
                    let shape = self.entry(f).and_then(|e| {
                        let mut shape = &*e.ty;
                        for _ in 0..=npars {
                            let Term::Pi(_, _, b) = shape else {
                                return None;
                            };
                            shape = b;
                        }
                        Some(shape.clone())
                    });
                    self.field_value(ty, shape.as_ref(), &a.value, cx, m)
                })
                .collect();
            xs.extend(missing.iter().map(|x| Ex::name(x.clone())));
            let lit = if self.is_sigma(&owner) {
                Ex::Tuple(xs)
            } else {
                // (noted for the import lists only: a record literal prints no record name)
                self.refer(&owner, m);
                Ex::Record(
                    rec.fields
                        .iter()
                        .zip(xs)
                        .map(|(f, e)| (self.field_local(f), e))
                        .collect(),
                )
            };
            if missing.is_empty() {
                return lit;
            }
            return Ex::lam(missing.into_iter().map(LamB::Plain).collect(), lit);
        }
        // a data constructor: its own fields, hidden ones by name from its signature
        let name = self.refer_in(c, m, cx);
        let Some(sig) = self.sig(c) else {
            return self.hole(format!("no type for {}", c.text));
        };
        let field_ty = |k: usize| -> Option<Rc<Term>> {
            let b = sig.binders.get(npars + k)?;
            let mut pre = params.clone()?;
            pre.extend(fields[..k].iter().cloned());
            Some(inst_binder(&b.ty, 0, &pre))
        };
        let mut out = Vec::new();
        for (k, a) in fields.iter().enumerate() {
            match sig.binders.get(npars + k) {
                Some(b) if b.slot == Slot::Implicit => {
                    if !matches!(&*a.value, Term::Unknown) {
                        out.push(EArg::Imp(imp_name(&b.name), self.term(&a.value, cx, m)));
                    }
                }
                Some(b) if b.slot == Slot::Dropped => {}
                _ => {
                    if let Some(it) = self.interval(&a.value, cx) {
                        if let Some(d) = it.atomic() {
                            out.push(EArg::Ex(Ex::Dim(d)));
                            continue;
                        }
                        let head = Ex::app(Ex::name(name.clone()), std::mem::take(&mut out));
                        let rest = &fields[k + 1..];
                        // a path dimension short of the constructor's LAST ('sym (δ a b p)' is
                        // 'λ i → δ a b p (~ i)' on rec→Gpd's two-dimensional δ): the line's
                        // points are themselves lines in the later dimensions, so the filler
                        // acts at THEIR type — the constructor's declared type past this
                        // dimension, a path type whose endpoints are the constructor's own
                        // faces in the later dimensions ('η a ≡ η b'), instantiated at the
                        // arguments written (the parameters, which the term does not store,
                        // print as '_' as below) — and never at the data type: a composition
                        // of lines in 'H' does not hold their endpoints fixed, one in 'η a ≡ η b'
                        // does, and antt types 'δ a b p k' as a function of its last dimension,
                        // which it checks against that path type by η-expansion but not against
                        // 'H'. The dimensions are the declared type's literal PathP/≡ nesting,
                        // as decl.rs path_target reads them for the declaration; the type is
                        // then used as a variable's line type is (apply_one): a family when the
                        // later endpoints mention this dimension — rev_p, whose formal composite
                        // type antt cannot yet apply further —, else rev's '{A = …}'
                        let line_ty = self.entry(c).and_then(|e| {
                            args[..npars + k]
                                .iter()
                                .try_fold(e.ty.clone(), |t, a| result_body(&Some(t), &a.value))
                        });
                        let later_dims = matches!(
                            result_body(&line_ty, &a.value).as_deref(),
                            Some(Term::Def(f, _))
                                if f.is(PATHP) || f.is(CORE_PATHP) || f.is(PATH_EQ) || f.is(CORE_PATH)
                        );
                        if later_dims {
                            if let Some(fam) = self.line_family(&line_ty, cx, m) {
                                let e = self.at_interval_dep(head, fam, &it, cx);
                                return self.apply_plain(e, None, rest, cx, m);
                            }
                            if let Some(point) = self.line_const(&line_ty) {
                                // (rendered on trial like annotation_of's: a later endpoint the
                                // translator cannot spell would put a hole inside '{A = …}' —
                                // rolled back, leaving no trace, and the term to the old path;
                                // the parameters' '_' are wanted here, unlike there)
                                let snap = self.snapshot();
                                let ann = self.term(&point, cx, m);
                                let holed = crate::antt::show(&ann)
                                    .split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
                                    .any(|tok| tok == "?");
                                if holed {
                                    self.restore(&snap);
                                } else {
                                    let e = self.at_interval_ann(head, Some(&ann), &it, cx);
                                    return self.apply_plain(e, None, rest, cx, m);
                                }
                            }
                        }
                        // the fillers cannot infer their type from a constructor line: give it —
                        // the data type at its parameters, which Agda's constructor terms do
                        // not store, so they print as '_' for antt to solve from the line's
                        // endpoints ('rev {A = Susp _} (λ k. merid a k) i' checks; the bare
                        // filler does not); an indexed family's indices are not recoverable
                        // here, those keep the bare filler
                        let indexed = self.sig(&owner).is_none_or(|s| s.binders.len() > npars);
                        // the stated type carries the real parameters; otherwise the
                        // constructor's own, unknown ones (a stated type that would print a
                        // placeholder or a hole is not used: rendered on trial, rolled back like
                        // annotation_of's)
                        let stated = stated_def.clone().and_then(|t| {
                            let snap = self.snapshot();
                            let e = self.term(&t, cx, m);
                            let bad = crate::antt::show(&e)
                                .split(|c: char| c.is_whitespace() || "(){}[],".contains(c))
                                .any(|tok| tok == "_" || tok == "?");
                            if bad {
                                self.restore(&snap);
                                None
                            } else {
                                Some(e)
                            }
                        });
                        // (four δ-steps above: an alias and a module-application copy or two
                        // is the realistic distance to the data type)
                        let ann = match stated {
                            Some(e) => Some(e),
                            None => (args.len() >= npars && !indexed).then(|| {
                                self.term(&Term::Def(owner.clone(), args[..npars].to_vec()), cx, m)
                            }),
                        };
                        let e = self.at_interval_ann(head, ann.as_ref(), &it, cx);
                        return self.apply_plain(e, None, rest, cx, m);
                    }
                    let shape = sig.binders.get(npars + k).map(|b| (*b.ty).clone());
                    let ex = self.field_value(field_ty(k), shape.as_ref(), &a.value, cx, m);
                    out.push(EArg::Ex(ex));
                }
            }
        }
        Ex::app(Ex::name(name), out)
    }

    /// Prelude's p ∙ q is DEFINED as refl ∙∙ p ∙∙ q and compPath-filler p q as
    /// doubleCompPath-filler refl p q, and Agda uses those equations silently: with refl as its
    /// first line the double composite's i = 0 tube, refl (~ k), reduces to x. antt cannot follow
    /// — the generated _∙∙_∙∙_ renders that tube for a VARIABLE p, as rev (λ k'. p k') k, which
    /// at a constant line is a stuck composite (no regularity) — so wherever Agda's elaborated
    /// term has the double form at a syntactically constant first line ('λ _ → x', or Prelude's
    /// refl short of a dimension) it is printed FOLDED, by those equations read right to left:
    /// '_∙∙_∙∙_ {ℓ} {A} {x} {y} {z} {w} refl q r …' ↦ '_∙_ {ℓ} {A} {y} {z} {w} q r …', and
    /// likewise doubleCompPath-filler ↦ compPath-filler. Inside _∙_ and compPath-filler
    /// themselves the fold would be a self-reference; there the double form is δ-UNFOLDED one
    /// step instead (η-expanded over its dimension when Agda's clause left it short), which
    /// makes their generated bodies Agda's normal forms at refl — the constant line then meets
    /// the fillers' own "a constant line at a filler is its point" rule. Ok(Some(the rewritten
    /// term)) in either case, Ok(None) for anything else, Err(why) for a translator hole (the
    /// home definition's clause no longer unfolds).
    fn fold_refl_composite(
        &self,
        f: &QName,
        args: &[Arg<Rc<Term>>],
    ) -> Result<Option<Term>, String> {
        const DCOMP: &str = "Cubical.Foundations.Prelude._∙∙_∙∙_";
        const DCOMP_FILLER: &str = "Cubical.Foundations.Prelude.doubleCompPath-filler";
        const COMP: &str = "Cubical.Foundations.Prelude._∙_";
        const COMP_FILLER: &str = "Cubical.Foundations.Prelude.compPath-filler";
        let (target, arity) = if f.is(DCOMP) {
            (COMP, 10) // ℓ A x y z w p q r i
        } else if f.is(DCOMP_FILLER) {
            (COMP_FILLER, 11) // ℓ A x y z w p q r j i
        } else {
            return Ok(None);
        };
        // ℓ A x y z w p …: p must be there and be a constant line
        let Some(p) = args.get(6) else {
            return Ok(None);
        };
        // ('mentions' counts a reflected 'unknown' as mentioning nothing; Agda dumps 'unknown' only
        // for irrelevant arguments and dropped projection-like parameters, neither of which can
        // carry an endpoint of the line)
        let constant = match &*p.value {
            Term::Lam(_, _, body) => !body.mentions(0),
            Term::Def(g, gargs) => g.is("Cubical.Foundations.Prelude.refl") && gargs.len() <= 3,
            _ => false,
        };
        if !constant {
            return Ok(None);
        }
        let home = self
            .current_def
            .borrow()
            .as_ref()
            .is_some_and(|c| c.is(COMP) || c.is(COMP_FILLER));
        if home {
            // δ: one step of the double form's own clause, over its full arity
            let stuck = || {
                format!(
                    "{} inside its own single form did not unfold (its clause shape changed?)",
                    f.text
                )
            };
            if args.len() >= arity {
                return self.unfold_once(f, args).map(Some).ok_or_else(stuck);
            }
            let short = arity - args.len();
            let mut full: Vec<Arg<Rc<Term>>> = args
                .iter()
                .map(|a| Arg {
                    info: a.info,
                    value: Rc::new(db::shift(&a.value, short as isize, 0)),
                })
                .collect();
            for k in (0..short).rev() {
                full.push(vis(Rc::new(Term::Var(k, vec![]))));
            }
            let Some(mut t) = self.unfold_once(f, &full) else {
                return Err(stuck());
            };
            // innermost binder first: i, then j outside it
            for k in 0..short {
                let name = if k == 0 { "i" } else { "j" };
                t = Term::Lam(Visibility::Visible, name.into(), Rc::new(t));
            }
            return Ok(Some(t));
        }
        let Some(g) = self.lib.order.iter().find(|x| x.is(target)).cloned() else {
            return Ok(None); // a dump without Prelude's single forms: leave the double one
        };
        let mut out: Vec<Arg<Rc<Term>>> = Vec::with_capacity(args.len() - 2);
        out.extend_from_slice(&args[..2]); // ℓ, A
        out.extend_from_slice(&args[3..6]); // y, z, w become _∙_'s x, y, z
        out.extend_from_slice(&args[7..]); // q, r and whatever the composite is applied to
        Ok(Some(Term::Def(g, out)))
    }

    /// One warning line for each label that --qualified-labels gives to two or more fields (a file
    /// 'A/B.agda' beside a module B of 'A.agda'; a '-' inside an Agda name). None without the flag.
    pub fn labels_written_alike(&self) -> Vec<String> {
        if !self.qualified_labels {
            return Vec::new();
        }
        let mut by_spelling: BTreeMap<String, Vec<&QName>> = BTreeMap::new();
        for (f, fi) in &self.fields {
            if !self.is_sigma(&fi.record) {
                by_spelling.entry(self.field_local(f)).or_default().push(f);
            }
        }
        by_spelling
            .into_iter()
            .filter(|(_, fs)| fs.len() > 1)
            .map(|(spelling, mut fs)| {
                fs.sort_by(|a, b| (&a.text, a.module_hash).cmp(&(&b.text, b.module_hash)));
                // (the two Agda names may read alike too: the file's module tells them apart)
                let names: Vec<String> = fs
                    .iter()
                    .map(|f| match self.names.get(&self.fields[*f].record) {
                        Some(n) => format!("{} declared in the file of module {}", f.text, n.file),
                        None => format!("{} of a record that has no emitted name", f.text),
                    })
                    .collect();
                format!(
                    "--qualified-labels: warning: {} different fields are written '{spelling}', so this label alone does not say which record is meant: {}. Every module is still emitted. Either rename one of these Agda modules or records, or have each tool that reads labels without types treat this label as ambiguous.",
                    fs.len(),
                    names.join(", ")
                )
            })
            .collect()
    }

    /// The antt spelling of a record field (Σ's are positional). With --qualified-labels the
    /// record's module and name come first, parts joined by '-' ('Data-Pair-Pair-fst'): a label
    /// then says which record it belongs to, except those that 'labels_written_alike' reports.
    pub fn field_local(&self, f: &QName) -> String {
        let last = f.text.rsplit('.').next().unwrap_or(&f.text);
        let label = || self.names.spellings.name(crate::names::sanitize(last));
        match self.fields.get(f) {
            Some(fi) if self.is_sigma(&fi.record) => fi.index.to_string(),
            Some(fi) if self.qualified_labels => {
                let record = match self.names.get(&fi.record) {
                    Some(n) => format!("{}-{}", n.found_in.replace('.', "-"), n.local),
                    None => fi
                        .record
                        .text
                        .split('.')
                        .map(crate::names::sanitize)
                        .collect::<Vec<_>>()
                        .join("-"),
                };
                format!("{record}-{}", label())
            }
            _ => label(),
        }
    }

    fn apply_def(&self, f: &QName, args: &[Arg<Rc<Term>>], cx: &mut Cx, m: &str) -> Ex {
        // an application's arguments are not at the stated type
        let _restore = ExpectGuard::clear(&self.expected);
        // inside a case of a function rewritten to one 'elim' (decl.rs trunc_elim): a recursive
        // call through a recursive field of the case's constructor, every other argument the
        // clause's own variable, is that field's induction hypothesis applied to the field's own
        // arguments ('rec₊ hB g (f x)' ↦ 'fᴰ x'); any other self-call stays as written (and
        // is then antt's to refuse: inside an 'elim' expression it is not structural)
        let hyp = {
            let guard = self.rec_hyps.borrow();
            match guard.as_ref() {
                Some(rh)
                    if *f == rh.f
                        && args.len() == rh.expect.len()
                        && let Term::Var(y, us) = &*args[rh.k].value
                        && let Some(l) = cx.lookup(*y)
                        && let Some(h) = rh.hyps.get(&l.name)
                        && args.iter().enumerate().all(|(j, a)| {
                            j == rh.k
                                || (rh.later && j > rh.k)
                                || match (&rh.expect[j], &*a.value) {
                                    (None, _) => true,
                                    (Some(n), Term::Var(x, xs)) => {
                                        xs.is_empty() && cx.lookup(*x).is_some_and(|l| l.name == *n)
                                    }
                                    _ => false,
                                }
                        }) =>
                {
                    let mut us = us.clone();
                    if rh.later {
                        us.extend(args[rh.k + 1..].iter().cloned());
                    }
                    Some((h.clone(), us))
                }
                _ => None,
            }
        };
        if let Some((h, us)) = hyp {
            if let Some(rh) = self.rec_hyps.borrow_mut().as_mut() {
                rh.used.insert(h.clone());
            }
            return self.apply_plain(Ex::name(h), None, &us, cx, m);
        }
        if let Some(e) = self.builtin(f, args, cx, m) {
            return e;
        }
        // p ∙ q IS refl ∙∙ p ∙∙ q, and compPath-filler p q IS doubleCompPath-filler refl p q
        // (Prelude's definitions): a double composite or its filler at a syntactically constant
        // first line is printed folded (fold_refl_composite), or, inside _∙_ / compPath-filler
        // themselves, unfolded
        match self.fold_refl_composite(f, args) {
            Ok(Some(t)) => return self.term(&t, cx, m),
            Err(why) => return self.hole(why),
            Ok(None) => {}
        }
        // refl {ℓ} {A} {x} applied to a dimension is x (Agda reduces it; a translated 'refl … r'
        // would be right too, but under rev/meet/join the constant must be visible)
        if f.is("Cubical.Foundations.Prelude.refl") && args.len() >= 4 {
            let x = self.term(&args[2].value, cx, m);
            return self.apply_plain(x, None, &args[4..], cx, m);
        }
        // a record projection applied: e .f
        if let Some(fi) = self.fields.get(f).cloned() {
            let npars = self.records.get(&fi.record).map(|r| r.npars).unwrap_or(0);
            if args.len() > npars {
                let recv = &args[npars].value;
                let rest = &args[npars + 1..];
                let proj = self.field_local(f);
                // a projection of the very definition being built as a record literal
                // — 'g' applied to exactly the left-hand side's own visible arguments (compared
                // as printed text); any other application of g is a genuine recursive reference
                let selfrec = self.self_record.borrow().clone();
                if let Term::Def(g, gargs) = &**recv
                    && let Some(selfrec) = selfrec
                    && *g == selfrec.g
                    && self.is_self_application(&selfrec, gargs, cx, m)
                {
                    let fty = self.entry(f).map(|e| e.ty.clone());
                    let rest_ty = nth_pi_body(fty, npars + 1);
                    return self.apply_plain(
                        Ex::name(format!("{}{proj}", selfrec.prefix)),
                        rest_ty,
                        rest,
                        cx,
                        m,
                    );
                }
                // inside a record declaration, a projection of the record itself is the field
                if let Term::Var(x, vargs) = &**recv
                    && vargs.is_empty()
                    && let Some(l) = cx.lookup(*x)
                    && matches!(
                        l.kind,
                        LocalKind::RecordSelf(_) | LocalKind::RecordSelfAs(..)
                    )
                {
                    let head = match &l.kind {
                        LocalKind::RecordSelfAs(_, pre) => Ex::name(format!("{pre}{proj}")),
                        _ => Ex::name(proj),
                    };
                    return self.apply_plain(head, None, rest, cx, m);
                }
                // a projection of a constructor term is its field (ι): Agda keeps such redexes
                // in stored types ('fst (a , b)'), and antt cannot project a bare tuple literal
                if let Term::Con(c, cargs) = &**recv
                    && let Some((owner, cnpars)) = self.ctors.get(c)
                    && *owner == fi.record
                    && let Some(field) = cargs.get(cnpars + fi.index)
                {
                    let reduced = db::apply(&field.value, rest);
                    return self.term(&reduced, cx, m);
                }
                let r = self.term(recv, cx, m);
                let head = Ex::app(r, vec![EArg::Proj(proj)]);
                let fty = self.entry(f).map(|e| e.ty.clone());
                let rest_ty = nth_pi_body(fty, npars + 1);
                return self.apply_plain(head, rest_ty, rest, cx, m);
            }
            // unapplied projection: λ r. r .f
            let r = cx.bind("r", LocalKind::Term(None));
            let body = Ex::app(Ex::name(r.clone()), vec![EArg::Proj(self.field_local(f))]);
            cx.pop(1);
            return Ex::lam(vec![LamB::Plain(r)], body);
        }
        if matches!(self.entry(f).map(|e| &e.defn), Some(Defn::DataCons { .. })) {
            return self.apply_con(f, args, cx, m);
        }
        if !self.emitted.contains(f) {
            let why = match self.entry(f).map(|e| &e.defn) {
                Some(Defn::Prim) => {
                    format!("the Agda primitive {} (no antt counterpart yet)", f.text)
                }
                Some(_) if self.is_face_function(f) => {
                    format!("the system {} used other than at a composition", f.text)
                }
                Some(_) => format!("{} (not translated)", f.text),
                None => format!("{} (not in the dump)", f.text),
            };
            return self.hole(why);
        }
        let name = self.refer_in(f, m, cx);
        let Some(sig) = self.sig(f) else {
            return self.apply_plain(Ex::name(name), None, args, cx, m);
        };
        if self.current_data.borrow().as_ref() == Some(f) {
            // inside its own declaration the sort takes no level arguments: each must be the
            // declaration's own level parameter (the parameters are the first locals there).
            // (Left out, 'd : D lzero → D ℓ' would be 'd : D → D'.)
            // (A level that is an index is a hole in the declaration's head: decl.rs data_decl.)
            let pars = match self.entry(f).map(|e| &e.defn) {
                Some(Defn::Data { pars, .. }) => *pars,
                _ => usize::MAX,
            };
            let mut s = (*sig).clone();
            for (k, b) in s.binders.iter_mut().enumerate() {
                if b.slot == Slot::Level {
                    let own = matches!(args.get(k).map(|a| &*a.value),
                        Some(Term::Var(x, on)) if on.is_empty() && x + k + 1 == cx.locals.len());
                    if k < pars && !own {
                        return self.hole(format!(
                            "{} stands inside its own declaration at other universe levels than its own level parameters in their order: antt's data types take no level argument there",
                            f.text
                        ));
                    }
                    b.slot = Slot::Dropped;
                }
            }
            return self.apply_sig(Ex::name(name), &s, 0, args, cx, m);
        }
        self.apply_sig(Ex::name(name), &sig, 0, args, cx, m)
    }

    /// Apply according to a signature, starting at binder 'from' (data constructors skip
    /// their parameters).
    pub fn apply_sig(
        &self,
        head: Ex,
        sig: &super::sig::Sig,
        from: usize,
        args: &[Arg<Rc<Term>>],
        cx: &mut Cx,
        m: &str,
    ) -> Ex {
        let nlev = sig
            .binders
            .iter()
            .skip(from)
            .filter(|b| b.slot == Slot::Level)
            .count();
        let mut levels: Vec<Lvl> = Vec::new();
        let mut level_fail = false;
        let mut rest: Vec<EArg> = Vec::new();
        let mut e: Option<Ex> = None; // set once an interval filler has been applied
        let mut k = from;
        let mut i = 0;
        // the arguments as later binders' types see them: a folded λ by its name (fold.rs)
        let mut iargs: Vec<Arg<Rc<Term>>> = args.to_vec();
        while i < args.len() {
            let a = &args[i];
            if let Some(cur) = e.take() {
                // past a filler: no signature information any more
                let tail = self.apply_plain(cur, None, &args[i..], cx, m);
                return finish(head_unused(), tail);
            }
            match sig.binders.get(k) {
                Some(b) => match b.slot {
                    Slot::Level => match self.level(&a.value, cx) {
                        Some(l) => levels.push(l),
                        None => level_fail = true,
                    },
                    Slot::Dropped => {}
                    Slot::Implicit => {
                        if !matches!(&*a.value, Term::Unknown) {
                            let bty = inst_binder(&b.ty, from, &iargs[..i]);
                            let (ex, rep) = self.eta_arg_f(&bty, &a.value, cx, m, from == 0);
                            if let Some(r) = rep {
                                iargs[i].value = r;
                            }
                            rest.push(EArg::Imp(imp_name(&b.name), ex));
                        }
                    }
                    Slot::Explicit => {
                        if let Some(it) = self.interval(&a.value, cx)
                            && it.atomic().is_none()
                        {
                            let partial = assemble(
                                &head,
                                nlev,
                                &mut levels,
                                level_fail,
                                std::mem::take(&mut rest),
                            );
                            // dependent iff a later binder or the result mentions this one
                            let n = sig.binders.len();
                            let dep = sig
                                .binders
                                .iter()
                                .enumerate()
                                .skip(k + 1)
                                .any(|(j, bj)| bj.ty.mentions(j - 1 - k))
                                || sig.result.mentions(n - 1 - k);
                            e = Some(if dep {
                                match self.dep_filler_of_def(
                                    partial,
                                    sig,
                                    k,
                                    from,
                                    &iargs[..i],
                                    &args[i + 1..],
                                    &it,
                                    cx,
                                    m,
                                ) {
                                    Ok(filled) => return finish(head_unused(), filled),
                                    Err(why) => self.hole(format!(
                                        "a definition applied at an interval expression on which its type depends, {why}"
                                    )),
                                }
                            } else {
                                // the filler's type: the signature's result under the arguments
                                // so far, when this dimension is the last binder (the common
                                // shape: a definition into a path applied at '~ i'); the same
                                // placeholder and pretype rules as for variable heads
                                let ann = (k + 1 == n && from == 0)
                                    .then(|| {
                                        let mut sigma: Vec<Rc<Term>> = vec![Rc::new(Term::Unknown)];
                                        sigma.extend(
                                            iargs[..i].iter().rev().map(|a| a.value.clone()),
                                        );
                                        Rc::new(db::subst(&sig.result, 0, &sigma))
                                    })
                                    .and_then(|t| self.annotation_of(&t, cx, m));
                                self.at_interval_ann(partial, ann.as_ref(), &it, cx)
                            });
                        } else {
                            let bty = inst_binder(&b.ty, from, &iargs[..i]);
                            let (ex, rep) = self.eta_arg_f(&bty, &a.value, cx, m, from == 0);
                            if let Some(r) = rep {
                                iargs[i].value = r;
                            }
                            rest.push(EArg::Ex(ex));
                        }
                    }
                },
                None => {
                    // beyond the syntactic Π-spine: explicit, fillers for interval shapes; the
                    // type there is the result instantiated at the arguments so far
                    let partial = assemble(
                        &head,
                        nlev,
                        &mut levels,
                        level_fail,
                        std::mem::take(&mut rest),
                    );
                    let ty = if k == sig.binders.len() && from == 0 {
                        let sigma: Vec<Rc<Term>> =
                            iargs[..i].iter().rev().map(|a| a.value.clone()).collect();
                        Some(Rc::new(db::subst(&sig.result, 0, &sigma)))
                    } else {
                        None
                    };
                    let tail = self.apply_plain(partial, ty, &args[i..], cx, m);
                    return tail;
                }
            }
            k += 1;
            i += 1;
        }
        if let Some(cur) = e {
            return cur;
        }
        let out = assemble(&head, nlev, &mut levels, level_fail, rest);
        // under-applied: the remaining type, for η-expansion of leading interval binders
        if k < sig.binders.len()
            && sig.binders[k].slot == Slot::Explicit
            && is_def(&sig.binders[k].ty, INTERVAL)
        {
            let mut ty: Term = (*sig.result).clone();
            for b in sig.binders[k..].iter().rev() {
                ty = Term::Pi(vis(b.ty.clone()), b.name.clone(), Rc::new(ty));
            }
            // instantiate the consumed binders
            let sigma: Vec<Rc<Term>> = args.iter().rev().map(|a| a.value.clone()).collect();
            let ty = if sigma.len() == k - from && from == 0 {
                db::subst(&ty, 0, &sigma)
            } else {
                return out;
            };
            return self.eta_lines(out, Some(Rc::new(ty)), cx);
        }
        out
    }

    /// An inline pattern-matching λ (Agda's λ { p̄ → e }) over data: with one clause of
    /// irrefutable patterns it is a λ with tuple binders (a declared record's pattern is one plain
    /// binder, its variables read by projection); with several clauses splitting exactly
    /// one position by constructors with variable arguments it is 'λ x̄. elim xₖ [ c ȳ ↦ e | … ]'
    /// ('λ x̄. elim [ c ȳ ↦ e | … ]', antt's λ form, where that position is the last);
    /// anything else is a hole. The clause telescopes bind only the patterns' variables; indices
    /// past them continue into the enclosing context.
    fn pat_lam(
        &self,
        clauses: &[crate::syntax::Clause],
        preset: Option<Vec<String>>,
        cx: &mut Cx,
        m: &str,
    ) -> (Ex, bool) {
        let had_preset = preset.is_some();
        let (e, consumed) = self.pat_lam_inner(clauses, preset, cx, m);
        (e, had_preset && consumed)
    }

    /// (fold.rs) pat_lam with no preset names.
    pub(super) fn pat_lam_open(
        &self,
        clauses: &[crate::syntax::Clause],
        cx: &mut Cx,
        m: &str,
    ) -> (Ex, bool) {
        self.pat_lam_inner(clauses, None, cx, m)
    }

    /// A pattern that binds without splitting: a variable, a dot, Agda's unit pattern, a Σ
    /// constructor over such, or a declared record's constructor pattern that record_pattern_vars
    /// accepts (one binder; its fields are read by projections).
    pub(super) fn irrefutable_pat(&self, p: &crate::syntax::Pattern) -> bool {
        use crate::syntax::Pattern;
        match p {
            Pattern::Var(_) | Pattern::Dot(_) => true,
            // Agda's unit pattern: Prim's `Unit` is the record with no fields (η), written `_`
            Pattern::Con(c, ps) if c.is(TT) && ps.is_empty() => true,
            Pattern::Con(c, ps) => {
                (self.ctors.get(c).is_some_and(|(o, _)| self.is_sigma(o))
                    && ps.iter().all(|a| self.irrefutable_pat(&a.value)))
                    || super::decl::record_pattern_vars(self, p).is_some()
            }
            _ => false,
        }
    }

    /// (the expression, and whether the preset names — if any — were consumed, i.e. the
    /// result is NOT a λ over the patterns still expecting those arguments)
    fn pat_lam_inner(
        &self,
        clauses: &[crate::syntax::Clause],
        preset: Option<Vec<String>>,
        cx: &mut Cx,
        m: &str,
    ) -> (Ex, bool) {
        use crate::syntax::Pattern;
        let live: Vec<&crate::syntax::Clause> =
            clauses.iter().filter(|c| c.body.is_some()).collect();
        if live.is_empty() {
            // 'λ ()' / 'λ { (()) }' — only absurd clauses: bind the
            // arguments and eliminate the absurd one with no cases, as decl.rs does for a
            // definition with only absurd clauses (antt discharges the empty coverage)
            if let Some(c) = clauses.first()
                && let Some(k) = c
                    .pats
                    .iter()
                    .position(|p| matches!(p.value, Pattern::Absurd(_)))
                && c.pats
                    .iter()
                    .all(|p| matches!(p.value, Pattern::Absurd(_) | Pattern::Var(_)))
                && let Pattern::Absurd(x) = c.pats[k].value
                && let Some(b) = c.tel.len().checked_sub(1 + x).and_then(|i| c.tel.get(i))
            {
                let arity = c.pats.len();
                let names: Vec<String> = match &preset {
                    Some(ns) if ns.len() >= arity => ns[..arity].to_vec(),
                    _ => (0..arity)
                        .map(|j| cx.reserve(if j == k { "x" } else { "y" }))
                        .collect(),
                };
                let scrut = super::decl::absurd_scrutinee(self, &names[k], &b.ty);
                let elim = Ex::name(format!("(elim {scrut} [ ])"));
                return match &preset {
                    Some(ns) if ns.len() >= arity => (elim, true),
                    _ => (
                        Ex::lam(names.into_iter().map(LamB::Plain).collect(), elim),
                        false,
                    ),
                };
            }
            return (
                self.hole("an inline pattern-matching λ with only absurd clauses"),
                true,
            );
        }
        // a copattern λ ('λ where .fst → a ; .snd x y → e'): the record (or pair) it builds,
        // each field given by exactly one clause whose arguments are plain variables — that
        // clause's right-hand side under λs
        if live
            .iter()
            .all(|c| matches!(c.pats.first().map(|p| &p.value), Some(Pattern::Proj(_))))
        {
            if preset.is_some() {
                return (self.hole("a copattern λ applied to arguments"), true);
            }
            let Some(Pattern::Proj(f0)) = live[0].pats.first().map(|p| &p.value) else {
                unreachable!()
            };
            let Some(rec) = self.fields.get(f0).map(|fi| fi.record.clone()) else {
                return (self.hole("a copattern λ over an undumped record"), true);
            };
            let Some(ri) = self.records.get(&rec) else {
                return (self.hole("a copattern λ over an undumped record"), true);
            };
            // the fields are not at the λ's stated type
            let _restore = ExpectGuard::clear(&self.expected);
            let mut items: Vec<(String, Ex)> = Vec::new();
            for f in &ri.fields {
                let cls: Vec<&&crate::syntax::Clause> = live
                    .iter()
                    .filter(|c| matches!(&c.pats[0].value, Pattern::Proj(g) if g == f))
                    .collect();
                let [c] = cls.as_slice() else {
                    return (
                        self.hole("a copattern λ with a field missing, absurd, or given by several clauses"),
                        true,
                    );
                };
                let n = c.tel.len();
                let rest = &c.pats[1..];
                if rest.len() != n
                    || !rest
                        .iter()
                        .enumerate()
                        .all(|(j, p)| matches!(p.value, Pattern::Var(v) if v == n - 1 - j))
                {
                    return (
                        self.hole("a copattern λ whose field clause matches on, or projects from, its arguments"),
                        true,
                    );
                }
                let mut body = c.body.clone().unwrap();
                for (b, p) in c.tel.iter().zip(rest).rev() {
                    body = Rc::new(Term::Lam(p.info.visibility, b.name.clone(), body));
                }
                items.push((self.field_local(f), self.term(&body, cx, m)));
            }
            let e = if self.is_sigma(&rec) {
                Ex::Tuple(items.into_iter().map(|(_, e)| e).collect())
            } else {
                // the record's module is a reference of this declaration, as for a
                // constructor application
                self.refer(&rec, m);
                Ex::Record(items)
            };
            return (e, true);
        }
        // clauses may take different numbers of arguments ('λ { (inl x) → … ; (push a i) j →
        // … }', the path case binding the dimension its type opens): a longer clause's extra
        // trailing variable patterns move into λs on its right-hand side — exactly when they
        // bind the innermost telescope entries in order, so that the body's indices stand (the
        // λs take the dropped entries' places) and the kept patterns' indices, counted from the
        // telescope's end, drop by that many
        let arity = live.iter().map(|c| c.pats.len()).min().unwrap_or(0);
        let mut evened: Vec<crate::syntax::Clause> = Vec::new();
        for c in &live {
            let extra = c.pats.len() - arity;
            if extra == 0 {
                evened.push((*c).clone());
                continue;
            }
            let innermost = c.pats[arity..]
                .iter()
                .enumerate()
                .all(|(j, p)| matches!(p.value, Pattern::Var(v) if v == extra - 1 - j));
            if !innermost || c.tel.len() < extra {
                return (self.hole(
                    "an inline pattern-matching λ whose clauses take different numbers of arguments (the extra ones not plain trailing variables)",
                ), true);
            }
            let keep = c.tel.len() - extra;
            let mut body = c.body.clone().unwrap();
            for (b, p) in c.tel[keep..].iter().zip(&c.pats[arity..]).rev() {
                body = Rc::new(Term::Lam(p.info.visibility, b.name.clone(), body));
            }
            // a kept pattern reindexed past the dropped entries; a dot pattern that mentions
            // one of them cannot move (None)
            fn lower(p: &Pattern, by: usize) -> Option<Pattern> {
                Some(match p {
                    Pattern::Var(v) => Pattern::Var(v.checked_sub(by)?),
                    Pattern::Absurd(v) => Pattern::Absurd(v.checked_sub(by)?),
                    Pattern::Dot(t) => {
                        if (0..by).any(|i| t.mentions(i)) {
                            return None;
                        }
                        Pattern::Dot(Rc::new(db::shift(t, -(by as isize), 0)))
                    }
                    Pattern::Con(c, ps) => Pattern::Con(
                        c.clone(),
                        ps.iter()
                            .map(|a| {
                                Some(Arg {
                                    info: a.info,
                                    value: lower(&a.value, by)?,
                                })
                            })
                            .collect::<Option<Vec<_>>>()?,
                    ),
                    other => other.clone(),
                })
            }
            let Some(pats) = c.pats[..arity]
                .iter()
                .map(|a| {
                    Some(Arg {
                        info: a.info,
                        value: lower(&a.value, extra)?,
                    })
                })
                .collect::<Option<Vec<_>>>()
            else {
                return (
                    self.hole("an inline pattern-matching λ whose longer clause's forced pattern mentions its extra arguments"),
                    true,
                );
            };
            evened.push(crate::syntax::Clause {
                tel: c.tel[..keep].to_vec(),
                pats,
                body: Some(body),
            });
        }
        let live: Vec<&crate::syntax::Clause> = evened.iter().collect();
        let c0 = live[0];
        // name a clause's telescope in cx and render a pattern
        let irrefutable = |em: &Emitter<'_>, p: &Pattern| em.irrefutable_pat(p);
        let push_tel = |cx: &mut Cx, cl: &crate::syntax::Clause| {
            for b in &cl.tel {
                let kind = if is_def(&b.ty, INTERVAL) {
                    LocalKind::Dim
                } else {
                    LocalKind::Term(Some(b.ty.clone()))
                };
                cx.bind(&b.name, kind);
            }
        };
        // a declared record's pattern that record_pattern_vars accepts binds one name, and its
        // variables are renamed '(r).f', '(r).f.g' as clause_cx_ps does for a clause, once
        // c0's telescope is pushed; 'render' reads the binder back off the first variable's
        // name, as decl.rs 'pattern' does.
        let name_record_patterns = |em: &Self, cl: &crate::syntax::Clause, cx: &mut Cx| {
            fn visit(em: &Emitter<'_>, p: &Pattern, cx: &mut Cx) {
                let Pattern::Con(_, ps) = p else { return };
                match super::decl::record_pattern_vars(em, p) {
                    // (a record pattern that binds nothing, 'lift tt', needs no name)
                    Some(vars) if vars.is_empty() => {}
                    Some(vars) => {
                        // (fresh keeps off every enclosing record binder: the locals are
                        // spelled '(r).f', so it sees 'r' only in cx.taboo (a clause's:
                        // clause_cx_ps, open_sig) or cx.reserved (an enclosing λ's))
                        let r = cx.reserve("r");
                        for (path, x) in vars {
                            if let Some(pos) = cx.locals.len().checked_sub(1 + x) {
                                let fields: Vec<String> = path
                                    .iter()
                                    .map(|f| format!(".{}", em.field_local(f)))
                                    .collect();
                                cx.locals[pos].name = format!("({r}){}", fields.concat());
                            }
                        }
                    }
                    None => ps.iter().for_each(|a| visit(em, &a.value, cx)),
                }
            }
            for p in &cl.pats {
                visit(em, &p.value, cx);
            }
        };
        // ('named': name_record_patterns has run on this clause, which the single-clause path
        // does. The several-clause path names no record pattern, so there a declared record's
        // pattern is given no spelling: a limit of that path, not of antt's 'elim' cases)
        let render = |em: &Self, p: &Pattern, cx: &Cx, named: bool| -> Option<String> {
            fn go(em: &Emitter<'_>, p: &Pattern, cx: &Cx, m: &str, named: bool) -> Option<String> {
                // Agda's unit pattern binds and splits nothing (Prim's 'Unit' has η): '_' on
                // either path. (⊤ is a declared record with no fields, so record_pattern_vars
                // would take it; it is asked after, as in decl.rs 'pattern'.)
                if matches!(p, Pattern::Con(c, ps) if c.is(TT) && ps.is_empty()) {
                    return Some("_".into());
                }
                if let Some(vars) = super::decl::record_pattern_vars(em, p) {
                    if !named {
                        return None;
                    }
                    return match vars.first() {
                        None => Some("_".into()),
                        Some((_, x)) => {
                            super::decl::record_binder_of(&cx.lookup(*x)?.name).map(str::to_string)
                        }
                    };
                }
                match p {
                    Pattern::Var(x) => {
                        let name = cx.lookup(*x)?.name.clone();
                        em.pattern_vars.borrow_mut().insert(name.clone());
                        Some(name)
                    }
                    Pattern::Dot(_) => Some("_".into()),
                    Pattern::Con(c, ps) => {
                        let (owner, npars) = em.ctors.get(c)?.clone();
                        let _ = npars;
                        if em.records.contains_key(&owner) {
                            if !em.is_sigma(&owner) {
                                return None;
                            }
                            let parts: Option<Vec<String>> =
                                ps.iter().map(|a| go(em, &a.value, cx, m, named)).collect();
                            return Some(format!("({})", parts?.join(" , ")));
                        }
                        let mut parts = vec![em.refer_in(c, m, cx)];
                        let sig = em.sig(c)?;
                        for (k, a) in ps.iter().enumerate() {
                            match sig.binders.get(npars + k).map(|b| &b.slot) {
                                // (as decl.rs 'pattern' does at a hidden field)
                                Some(Slot::Implicit) => match &a.value {
                                    Pattern::Var(_) | Pattern::Con(..) => {
                                        parts.push(crate::antt::braced(&format!(
                                            "{} = {}",
                                            imp_name(&sig.binders[npars + k].name),
                                            go(em, &a.value, cx, m, named)?
                                        )))
                                    }
                                    Pattern::Dot(_) => {}
                                    _ => return None,
                                },
                                Some(Slot::Dropped) | Some(Slot::Level) => {}
                                _ => parts.push(go(em, &a.value, cx, m, named)?),
                            }
                        }
                        Some(if parts.len() == 1 {
                            parts.pop().unwrap()
                        } else {
                            format!("({})", parts.join(" "))
                        })
                    }
                    _ => None,
                }
            }
            go(em, p, cx, m, named)
        };
        if live.len() == 1 && c0.pats.iter().all(|p| irrefutable(self, &p.value)) {
            let depth = cx.locals.len();
            push_tel(cx, c0);
            name_record_patterns(self, c0, cx);
            // applied to names and every pattern a variable: just rename and return the body
            if let Some(names) = &preset
                && c0.pats.iter().all(|p| matches!(p.value, Pattern::Var(_)))
            {
                for (j, p) in c0.pats.iter().enumerate() {
                    if let Pattern::Var(x) = p.value
                        && let Some(pos) = cx.locals.len().checked_sub(1 + x)
                    {
                        cx.locals[pos].name = names[j].clone();
                    }
                }
                let body = self.term(c0.body.as_ref().unwrap(), cx, m);
                cx.pop(cx.locals.len() - depth);
                return (body, true);
            }
            if preset.is_some() {
                // tuple patterns against plain names: fall back to the λ (applied by the caller)
            }
            let binders: Option<Vec<String>> = c0
                .pats
                .iter()
                .map(|p| render(self, &p.value, cx, true))
                .collect();
            let body = self.term(c0.body.as_ref().unwrap(), cx, m);
            let n = cx.locals.len() - depth;
            cx.pop(n);
            return match binders {
                Some(bs) => (
                    Ex::lam(bs.into_iter().map(LamB::Plain).collect(), body),
                    false,
                ),
                None => (
                    self.hole(
                        "an inline pattern-matching λ with a pattern that has no antt spelling",
                    ),
                    true,
                ),
            };
        }
        // several clauses: exactly one split position, variables elsewhere
        let split: Vec<usize> = (0..arity)
            .filter(|k| {
                live.iter().any(|c| {
                    matches!(c.pats[*k].value, Pattern::Con(..))
                        && !irrefutable(self, &c.pats[*k].value)
                })
            })
            .collect();
        if split.len() != 1
            || live.iter().any(|c| {
                c.pats.iter().enumerate().any(|(j, p)| {
                    j != split[0]
                        && !matches!(&p.value, Pattern::Var(_))
                        && !matches!(&p.value, Pattern::Con(c, ps) if c.is(TT) && ps.is_empty())
                })
            })
        {
            return (self.hole("an inline pattern-matching λ splitting more than one argument (or with nested patterns)"), true);
        }
        let k = split[0];
        // outer binders x̄ (fresh), then per clause: its tel pushed, its other variables renamed
        // to the outer binders by textual substitution is not possible — instead bind the outer
        // names and, per clause, name the clause's variable at position j with the outer name
        // the outer names must not be reused by any clause variable: reserve them (cx.reserved)
        // rather than keep them in scope, since the clause bodies' indices continue straight
        // into the enclosing context
        let applied = preset.is_some();
        let outer: Vec<String> = match preset {
            Some(names) => names,
            None => (0..arity)
                .map(|j| cx.reserve(if j == k { "x" } else { "y" }))
                .collect(),
        };
        for o in &outer {
            // (preset names that are plain locals are already in scope; reserving them too is
            // harmless and keeps clause binders off them)
            cx.reserved.insert(o.clone());
        }
        let mut cases = Vec::new();
        for cl in &live {
            let depth = cx.locals.len();
            // push the clause telescope, then rename position-j variables to the outer names
            push_tel(cx, cl);
            for (j, p) in cl.pats.iter().enumerate() {
                if j != k
                    && let Pattern::Var(x) = p.value
                    && let Some(pos) = cx.locals.len().checked_sub(1 + x)
                {
                    cx.locals[pos].name = outer[j].clone();
                }
            }
            let Some(pat) = render(self, &cl.pats[k].value, cx, false) else {
                cx.pop(cx.locals.len() - depth);
                return (
                    self.hole(
                        "an inline pattern-matching λ with a pattern that has no antt spelling",
                    ),
                    true,
                );
            };
            let pat = pat
                .strip_prefix('(')
                .and_then(|s| s.strip_suffix(')'))
                .map(str::to_string)
                .unwrap_or(pat);
            let body = self.term(cl.body.as_ref().unwrap(), cx, m);
            cx.pop(cx.locals.len() - depth);
            cases.push(format!("{pat} ↦ {}", crate::antt::show(&body)));
        }
        if applied {
            let elim = Ex::name(format!("(elim {} [ {} ])", outer[k], cases.join(" | ")));
            return (elim, true);
        }
        // Where the split argument is the λ's last, 'λ x̄ x. elim x [ … ]' is written in antt's λ form,
        // 'λ x̄. elim [ … ]', which is checked against the function type
        let mut binders = outer;
        let elim = if k + 1 == binders.len() {
            binders.pop();
            Ex::name(format!("(elim [ {} ])", cases.join(" | ")))
        } else {
            Ex::name(format!("(elim {} [ {} ])", binders[k], cases.join(" | ")))
        };
        (
            Ex::lam(binders.into_iter().map(LamB::Plain).collect(), elim),
            false,
        )
    }

    /// An argument against an expected type: a variable of line type (𝕀 → A) passed where a
    /// path type is expected, or a path variable where a line is expected, is η-expanded
    /// ('λ i. x i') — Agda identifies the two, antt keeps extension types and Π apart; a lemma
    /// given short of hidden binders the type leads with gets its λs back (eta_hidden); and a
    /// constructor term or record literal takes the type as its stated type.
    fn eta_arg(&self, expected: &Rc<Term>, arg: &Term, cx: &mut Cx, m: &str) -> Ex {
        self.eta_arg_f(expected, arg, cx, m, true).0
    }

    /// 'head' is a definition applied up to (not including) its explicit 𝕀 binder k, at a
    /// non-atomic interval expression 'it' on which a later binder's type or the result
    /// depends ('ua-gluePt e (~ j) y', ua-gluePt : … (i : I) → A → ua e i). The dependent
    /// filler acts at the type of the WHOLE application, with the later arguments (which
    /// cannot mention the filler's fresh dimension) taken inside the line — 'rev_p (λ k. ua e
    /// k) (λ k. ua-gluePt e k y) j' — not over a line of function types then applied to y, a
    /// formal composite of Π types antt does not apply through (an hcom at a Π type computes
    /// pointwise to exactly this). Binders Agda η-contracted away ('λ j → ua-gluePt e (~ j)')
    /// are bound afresh around the filler. Err names what is not handled: the residue reads it.
    fn dep_filler_of_def(
        &self,
        head: Ex,
        sig: &super::sig::Sig,
        k: usize,
        from: usize,
        before: &[Arg<Rc<Term>>],
        later_args: &[Arg<Rc<Term>>],
        it: &super::cubical::ITm,
        cx: &mut Cx,
        m: &str,
    ) -> Result<Ex, &'static str> {
        let later = &sig.binders[k + 1..];
        if from != 0 {
            return Err("on a constructor");
        }
        if later_args.len() > later.len() {
            return Err("then applied past its signature (a path's dimension)");
        }
        if later.iter().any(|b| b.slot != Slot::Explicit) {
            return Err("with a later binder implicit");
        }
        // binder k is Var(j) in later[j]'s type: a later DOMAIN varying with the dimension
        // would take the later argument at the wrong instance inside the line
        if later.iter().enumerate().any(|(j, b)| b.ty.mentions(j)) {
            return Err("with a later binder whose own type depends on it");
        }
        let miss = later.len() - later_args.len();
        let fresh: Vec<String> = later[later_args.len()..]
            .iter()
            .map(|b| {
                let n = if b.name == "_" { "y" } else { b.name.as_str() };
                let kind = if is_def(&b.ty, INTERVAL) {
                    LocalKind::Dim
                } else {
                    LocalKind::Term(None)
                };
                cx.bind(n, kind)
            })
            .collect();
        // every argument as a term under the fresh binders
        let sh = |t: &Rc<Term>, by: usize| Rc::new(db::shift(t, by as isize, 0));
        let before: Vec<Rc<Term>> = before.iter().map(|a| sh(&a.value, miss)).collect();
        let mut all_later: Vec<Rc<Term>> = later_args.iter().map(|a| sh(&a.value, miss)).collect();
        for j in 0..miss {
            all_later.push(Rc::new(Term::Var(miss - 1 - j, vec![])));
        }
        // (x_k : 𝕀) → … → result under the arguments before k; its codomain is then
        // instantiated at the later arguments (shifted under x_k), giving the family
        // (x_k : 𝕀) → T[x_k] and, on the way, each later argument's expected type
        let mut ty: Term = (*sig.result).clone();
        for b in sig.binders[k..].iter().rev() {
            ty = Term::Pi(vis(b.ty.clone()), b.name.clone(), Rc::new(ty));
        }
        let sigma: Vec<Rc<Term>> = before.iter().rev().cloned().collect();
        let Term::Pi(dom, x, body) = db::subst(&ty, 0, &sigma) else {
            cx.pop(miss);
            return Err("whose signature is not a Π there");
        };
        // under x_k from here on
        let xk = cx.bind(if x == "_" { "k" } else { &x }, LocalKind::Dim);
        let mut cod: Rc<Term> = body;
        let mut line_args = vec![EArg::Ex(Ex::Dim(Dim::Var(xk.clone())))];
        for a in &all_later {
            let a1 = sh(a, 1);
            let Term::Pi(bdom, _, bbody) = &*cod else {
                cx.pop(1 + miss);
                return Err("whose signature is not a Π there");
            };
            let (ex, rep) = self.eta_arg_f(&bdom.value, &a1, cx, m, true);
            line_args.push(EArg::Ex(ex));
            let inst = rep.unwrap_or(a1);
            cod = Rc::new(db::inst(bbody, &inst));
        }
        let line_body = Ex::app(head, line_args);
        cx.pop(1);
        let family_ty = Rc::new(Term::Pi(dom, x, cod));
        let Some(fam) = self.line_family(&Some(family_ty), cx, m) else {
            cx.pop(miss);
            return Err("whose type is constant there once the later arguments are in");
        };
        let line = Ex::lam(vec![LamB::Plain(xk)], line_body);
        let filled = self.at_interval_dep(line, fam, it, cx);
        cx.pop(miss);
        Ok(if fresh.is_empty() {
            filled
        } else {
            Ex::lam(fresh.into_iter().map(LamB::Plain).collect(), filled)
        })
    }

    /// As eta_arg; and, when the argument was folded behind a private definition (fold.rs), the
    /// folded application as an Agda term, to instantiate the types of later arguments with —
    /// so that they mention the definition, not the λ. 'framed': 'expected' is in cx's de
    /// Bruijn frame (it is not on apply_sig's partial path, where only its head shape may be
    /// read).
    fn eta_arg_f(
        &self,
        expected: &Rc<Term>,
        arg: &Term,
        cx: &mut Cx,
        m: &str,
        framed: bool,
    ) -> (Ex, Option<Rc<Term>>) {
        let plain = |e: Ex| (e, None);
        // a partial element expected (Partial φ A, or (o : IsOne φ) → A): a λ over the proof
        // or an opaque term becomes a system on φ's faces
        let phi: Option<Rc<Term>> = match &**expected {
            Term::Def(f, a) if (f.is(PARTIAL) || f.is(PARTIALP)) && a.len() == 3 => {
                Some(a[1].value.clone())
            }
            Term::Pi(d, _, _) => match &*d.value {
                Term::Def(f, a) if f.is(ISONE) && a.len() == 1 => Some(a[0].value.clone()),
                _ => None,
            },
            _ => None,
        };
        let partial = phi.is_some();
        if let Some(phi) = phi
            && matches!(arg, Term::Lam(..) | Term::Def(..) | Term::PatLam(..))
        {
            let c = self.cof(&phi, cx);
            if let Some(fs) = self.faces(arg, c, cx, m) {
                // a single face that is just a variable of partial type stays as it is
                if let [(_, Ex::Name(_))] = fs.as_slice()
                    && matches!(arg, Term::Def(..) | Term::Var(..))
                {
                } else if let [(c, _)] = fs.as_slice()
                    && c.is_top()
                {
                    // defined everywhere ('[φ] → A' at φ = 1): antt wants the bare element
                    return plain(fs.into_iter().next().unwrap().1);
                } else {
                    return plain(Ex::Sys(fs));
                }
            }
        }
        // a pattern λ whose type is known here: folded behind a private definition while a
        // function declaration is being rendered (fold.rs), else inline
        if framed
            && !partial
            && let Term::PatLam(clauses, pargs) = arg
            && let Some((head, marker)) =
                self.fold_pat_lam(pargs.is_empty().then_some(expected), clauses, cx, m)
        {
            return (
                self.apply_plain(head, None, pargs, cx, m),
                Some(Rc::new(db::apply(&marker, pargs))),
            );
        }
        // a λ against a Π: the binder takes the domain's type, so that a pattern λ folded
        // beneath it can abstract over the binder, and the body meets the codomain — not for
        // dimension binders (Dim locals, eta_lines), IsOne proofs (systems, above) or levels
        // (no term-level Π over Level); only inside function declarations, so that data and
        // record signatures are untouched by it
        if framed
            && let Term::Lam(v, x, body) = arg
            && let Term::Pi(dom, _, cod) = &**expected
            && *v == dom.info.visibility
            && !is_def(&dom.value, INTERVAL)
            && !is_def(&dom.value, ISONE)
            && !is_def(&dom.value, LEVEL)
            && self.fold.borrow().has_frame()
        {
            let name = cx.bind(x, LocalKind::Term(Some(dom.value.clone())));
            // (a body that is no λ may still be a lemma given short of hidden binders)
            let b = self.eta_arg(cod, body, cx, m);
            cx.pop(1);
            return plain(Ex::lam(vec![LamB::Plain(name)], b));
        }
        if !partial && let Some(expanded) = eta_hidden(self, expected, arg) {
            return self.eta_arg_f(expected, &expanded, cx, m, framed);
        }
        let pathlike = |t: &Term| matches!(t, Term::Def(f, a) if (f.is(PATHP) || f.is(CORE_PATHP) || f.is(PATH_EQ) || f.is(CORE_PATH)) && a.len() == 4);
        let linelike = |t: &Term| matches!(t, Term::Pi(d, _, _) if is_def(&d.value, INTERVAL));
        if let Term::Var(x, vargs) = arg
            && vargs.is_empty()
            && let Some(l) = cx.lookup(*x)
            && let LocalKind::Term(Some(t)) = &l.kind
            && let t = db::shift(t, (*x + 1) as isize, 0)
            && ((pathlike(expected) && linelike(&t)) || (linelike(expected) && pathlike(&t)))
        {
            let name = l.name.clone();
            let i = cx.bind("i", LocalKind::Dim);
            let body = Ex::apply(Ex::name(name), [Ex::Dim(Dim::Var(i.clone()))]);
            cx.pop(1);
            return plain(Ex::lam(vec![LamB::Plain(i)], body));
        }
        // a constructor term or a record literal takes the binder's type as its stated type
        // (apply_con reads it for its fields' types)
        if framed && matches!(arg, Term::Con(..)) {
            let stated = Some(expected.clone());
            return plain(self.with_expected(stated, cx, |em, cx| em.term(arg, cx, m)));
        }
        plain(self.term(arg, cx, m))
    }
}

/// Agda stores 'λ {x} → f {x}' as 'f'. Where 't' is a definition or constructor applied short of
/// binders that its signature keeps implicit (Slot::Implicit: a hidden or instance binder that
/// sig::compute found determined) and 'expected' leads with hidden or instance binders, the λs
/// are given back, one for each binder both have: the converter prints a nested Π's binder
/// explicit (Emitter::pi) while antt inserts a bare name's leading implicits. 'expected' is
/// unfolded up to four δ-steps to find the binders; only its shape is read, so its frame need
/// not be the term's. None: nothing to expand (a variable's and a field projection's own types
/// were printed with explicit binders), and the value is printed as Agda has it.
fn eta_hidden(em: &Emitter<'_>, expected: &Term, t: &Term) -> Option<Term> {
    let (Term::Def(f, given) | Term::Con(f, given)) = t else {
        return None;
    };
    if em.fields.contains_key(f) && !em.ctors.contains_key(f) {
        return None;
    }
    let sig = em.sig(f)?;
    let kept_hidden = sig.binders[given.len().min(sig.binders.len())..]
        .iter()
        .take_while(|b| b.slot == Slot::Implicit)
        .count();
    let mut binders: Vec<(crate::syntax::ArgInfo, String)> = Vec::new();
    let mut ty: Term = expected.clone();
    let mut unfolded = 0;
    while binders.len() < kept_hidden {
        match &ty {
            Term::Pi(dom, x, cod)
                if dom.info.visibility != Visibility::Visible
                    && !is_def(&dom.value, LEVEL)
                    && !is_def(&dom.value, INTERVAL)
                    && !is_def(&dom.value, ISONE) =>
            {
                binders.push((dom.info, x.clone()));
                ty = (**cod).clone();
            }
            // (the binders may stand behind a definition: 'AllRefl = {n : ℕ} → n ≡ n')
            Term::Def(d, dargs) if unfolded < 4 => match em.unfold_once(d, dargs) {
                Some(next) => {
                    unfolded += 1;
                    ty = next;
                }
                None => break,
            },
            _ => break,
        }
    }
    if binders.is_empty() {
        return None;
    }
    let k = binders.len();
    let vars: Vec<Arg<Rc<Term>>> = binders
        .iter()
        .enumerate()
        .map(|(j, (info, _))| Arg {
            info: *info,
            value: Rc::new(Term::Var(k - 1 - j, Vec::new())),
        })
        .collect();
    let body = db::apply(&db::shift(t, k as isize, 0), &vars);
    Some(binders.into_iter().rev().fold(body, |body, (info, x)| {
        Term::Lam(info.visibility, x, Rc::new(body))
    }))
}

fn head_unused() -> Ex {
    Ex::Under
}

fn finish(_marker: Ex, e: Ex) -> Ex {
    e
}

/// Build 'head {levels} args' — the level group only when every level was read and the count
/// is complete.
fn assemble(
    head: &Ex,
    nlev: usize,
    levels: &mut Vec<Lvl>,
    level_fail: bool,
    rest: Vec<EArg>,
) -> Ex {
    let mut args = Vec::new();
    if nlev > 0 && !level_fail && levels.len() == nlev {
        args.push(EArg::Lvls(std::mem::take(levels)));
    } else {
        levels.clear();
    }
    args.extend(rest);
    Ex::app(head.clone(), args)
}

/// A signature binder's type under the arguments given so far — only from the first binder:
/// from another 'from' (apply_sig's partial path, which no caller takes today) the RAW type is
/// returned, its indices in the signature's frame and not the caller's, good for reading its head
/// shape and nothing else.
fn inst_binder(ty: &Rc<Term>, from: usize, args: &[Arg<Rc<Term>>]) -> Rc<Term> {
    if from != 0 || args.is_empty() {
        return ty.clone();
    }
    let sigma: Vec<Rc<Term>> = args.iter().rev().map(|a| a.value.clone()).collect();
    Rc::new(db::subst(ty, 0, &sigma))
}

/// The codomain of a Π type instantiated at an argument.
pub fn pi_body(ty: &Option<Rc<Term>>, arg: &Rc<Term>) -> Option<Rc<Term>> {
    match ty.as_deref() {
        Some(Term::Pi(_, _, b)) => Some(Rc::new(db::inst(b, arg))),
        _ => None,
    }
}

/// The type of 'h a' from the type of h: through a Π, or through a path type applied at a
/// dimension (its family instantiated).
pub fn result_body(ty: &Option<Rc<Term>>, arg: &Rc<Term>) -> Option<Rc<Term>> {
    match ty.as_deref() {
        Some(Term::Pi(..)) => pi_body(ty, arg),
        Some(Term::Def(f, args)) if (f.is(PATHP) || f.is(CORE_PATHP)) && args.len() >= 2 => {
            Some(Rc::new(db::apply(&args[1].value, &[vis(arg.clone())])))
        }
        Some(Term::Def(f, args)) if (f.is(PATH_EQ)) && args.len() >= 2 => {
            Some(args[1].value.clone())
        }
        Some(Term::Def(f, args)) if (f.is(CORE_PATH)) && args.len() >= 2 => {
            Some(args[1].value.clone())
        }
        _ => None,
    }
}

fn nth_pi_body(ty: Option<Rc<Term>>, n: usize) -> Option<Rc<Term>> {
    let mut t = ty;
    for _ in 0..n {
        t = pi_body(&t, &Rc::new(Term::Unknown));
    }
    t
}

impl Emitter<'_> {
    /// '◌≡◌ {ℓ} {A = a} x y' — the one spelling of the homogeneous path type (see 'builtin');
    /// 'rest' are the endpoints written (two, one or none), at 'rest_ty' when the head's Agda
    /// type past ℓ and A is known.
    fn homogeneous_path(
        &self,
        level: Option<Rc<Term>>,
        a: &Rc<Term>,
        rest_ty: Option<Rc<Term>>,
        rest: &[Arg<Rc<Term>>],
        cx: &mut Cx,
        m: &str,
    ) -> Ex {
        let mut v = Vec::new();
        if let Some(l) = level.and_then(|l| self.level(&l, cx)) {
            v.push(EArg::Lvls(vec![l]));
        }
        if !matches!(&**a, Term::Unknown) {
            v.push(EArg::Imp("A".into(), self.term(a, cx, m)));
        }
        let e = Ex::app(self.support_ex("◌≡◌", cx), v);
        self.apply_plain(e, rest_ty, rest, cx, m)
    }

    /// The builtin heads. None = not a builtin (fall through to the generic rule).
    fn builtin(&self, f: &QName, args: &[Arg<Rc<Term>>], cx: &mut Cx, m: &str) -> Option<Ex> {
        // (a name that only reads like a built-in's is none: QName::genuine)
        if !f.genuine() {
            return None;
        }
        let t = &*f.text;
        let arg = |i: usize| args.get(i).map(|a| a.value.clone());
        let need = |n: usize| args.len() >= n;
        Some(match t {
            // The homogeneous path type has ONE spelling in generated code, '◌≡◌ {ℓ} {A = T} x y',
            // whichever of Agda's three the term uses — 'x ≡ y', the library's 'Path T x y'
            // (below), or 'PathP (λ _ → T) x y', which is how Agda stores '≡' once elaborated
            // (the hidden type argument of an outer '≡'; a solved family). A family that
            // mentions its dimension, or is not a literal λ, keeps PathP.
            PATHP | CORE_PATHP
                if let Some(fam) = arg(1)
                    && let Term::Lam(_, _, body) = &*fam
                    && !body.mentions(0) =>
            {
                let a = Rc::new(db::inst(body, &Rc::new(Term::Unknown)));
                // the endpoints are typed as before: PathP's 'A i0 → A i1 → …' at THIS family
                let rest_ty = pi_body(&nth_pi_body(self.entry(f).map(|e| e.ty.clone()), 1), &fam);
                self.homogeneous_path(arg(0), &a, rest_ty, &args[2..], cx, m)
            }
            PATHP | CORE_PATHP => {
                // PathP {ℓ} A a b, A a line of types that varies
                let mut e = self.support_ex("PathP", cx);
                let mut v = Vec::new();
                if let Some(l) = arg(0).and_then(|l| self.level(&l, cx)) {
                    v.push(EArg::Lvls(vec![l]));
                }
                e = Ex::app(e, v);
                self.apply_plain(
                    e,
                    nth_pi_body(self.entry(f).map(|e| e.ty.clone()), 1),
                    &args[args.len().min(1)..],
                    cx,
                    m,
                )
            }
            // Agda's 'x ≡ y' and the library's 'Path T x y' (and the constant PathP above) are
            // one type and get ONE spelling, '◌≡◌ {ℓ} {A = T} x y': the support module defines
            // PathP, Path and _≡_ as three definitions with one body, so to antt's conversion two
            // spellings are different heads, and where they meet beneath a shared head — 'isSet
            // (… → Path H x y)' against 'isSet (… → x ≡ y)' in rec→Gpd's Q→≡, the first being how
            // the library states isGroupoid — its same-head comparison fails and both sides are
            // normalized in full, past the step limit when a stuck eliminator sits inside.
            PATH_EQ | CORE_PATH if let Some(a) = arg(1) => {
                self.homogeneous_path(arg(0), &a, None, &args[2..], cx, m)
            }
            PATH_EQ => {
                // '_≡_' itself, at most its level given
                let mut v = Vec::new();
                if let Some(l) = arg(0).and_then(|l| self.level(&l, cx)) {
                    v.push(EArg::Lvls(vec![l]));
                }
                Ex::app(self.support_ex("◌≡◌", cx), v)
            }
            CORE_PATH => {
                // 'Path' itself, unapplied past its level (its type argument is explicit)
                let mut v = Vec::new();
                if let Some(l) = arg(0).and_then(|l| self.level(&l, cx)) {
                    v.push(EArg::Lvls(vec![l]));
                }
                let e = Ex::app(self.support_ex("Path", cx), v);
                self.apply_plain(e, None, &args[args.len().min(1)..], cx, m)
            }
            super::SIGMA | SIGMA_SYNTAX => {
                if !need(4) {
                    // partially applied: the support module's Σ under Agda's argument order
                    let mut v = Vec::new();
                    if let (Some(la), Some(lb)) = (
                        arg(0).and_then(|l| self.level(&l, cx)),
                        arg(1).and_then(|l| self.level(&l, cx)),
                    ) {
                        v.push(EArg::Lvls(vec![la, lb]));
                    }
                    let e = Ex::app(self.support_ex("Σ", cx), v);
                    return Some(self.apply_plain(e, None, &args[args.len().min(2)..], cx, m));
                }
                let a = self.term(&arg(2).unwrap(), cx, m);
                let b = arg(3).unwrap();
                let (x, body) = match &*b {
                    Term::Lam(_, x, body) => {
                        let name = cx.bind(x, LocalKind::Term(Some(arg(2).unwrap())));
                        let e = self.term(body, cx, m);
                        cx.pop(1);
                        (name, e)
                    }
                    other => {
                        let name = cx.bind("x", LocalKind::Term(Some(arg(2).unwrap())));
                        let lifted = db::shift(other, 1, 0);
                        let applied = db::apply(&lifted, &[vis(Rc::new(Term::Var(0, vec![])))]);
                        let e = self.term(&applied, cx, m);
                        cx.pop(1);
                        (name, e)
                    }
                };
                let sg = Ex::Sg(vec![(x, a)], Box::new(body));
                self.apply_plain(sg, None, &args[4..], cx, m)
            }
            "Agda.Builtin.Sigma.Σ.fst" | "Agda.Builtin.Sigma.Σ.snd" => return None,
            "Agda.Builtin.Sigma._,_" => return None,
            SUB | CORE_SUB => {
                // Sub {ℓ} A φ u
                if !need(4) {
                    return Some(self.hole("a cubical subtype former not fully applied"));
                }
                let a = self.term(&arg(1).unwrap(), cx, m);
                let phi = self.cof(&arg(2).unwrap(), cx);
                let fs = self.faces(&arg(3).unwrap(), phi, cx, m)?;
                Ex::Sub(Box::new(a), fs)
            }
            INS => {
                // inS {ℓ}{A}{φ} x — inserted by antt's elaborator; writing it is not supported.
                // x is at the type A inS states: a constructor or a constructor line there
                // ('inS (merid (inr b) (~ i ∧ j))', an hfill's base) takes its type from it
                if !need(4) {
                    return Some(self.hole("inS unapplied"));
                }
                let x = arg(3).unwrap();
                let e = self.with_expected(arg(1), cx, |em, cx| em.term(&x, cx, m));
                self.apply_plain(e, None, &args[4..], cx, m)
            }
            OUTS => {
                if !need(5) {
                    return Some(self.hole("outS unapplied"));
                }
                let e = self.term(&arg(4).unwrap(), cx, m);
                self.apply_plain(e, None, &args[5..], cx, m)
            }
            PARTIAL => {
                if !need(3) {
                    return Some(self.hole("Partial not fully applied"));
                }
                let c = self.cof(&arg(1).unwrap(), cx)?;
                Ex::Partial(c, Box::new(self.term(&arg(2).unwrap(), cx, m)))
            }
            PARTIALP => {
                if !need(3) {
                    return Some(self.hole("PartialP not fully applied"));
                }
                let c = self.cof(&arg(1).unwrap(), cx)?;
                let fs = self.faces(&arg(2).unwrap(), Some(c.clone()), cx, m)?;
                match fs.as_slice() {
                    [(_, ty)] => Ex::Partial(c, Box::new(ty.clone())),
                    _ => self.hole("PartialP over a system of several types"),
                }
            }
            ISONE => self.hole("IsOne as a type outside a Π domain"),
            ITISONE | ISONE1 | ISONE2 => Ex::Under,
            super::cubical::EMPTY => Ex::Sys(vec![]),
            super::cubical::POR => {
                let fs = self.faces(&Term::Def(f.clone(), args.to_vec()), None, cx, m)?;
                Ex::Sys(fs)
            }
            HCOMP => {
                // primHComp {ℓ}{A}{φ} u a
                if !need(5) {
                    return Some(self.hole("hcomp not fully applied"));
                }
                let phi = self.interval(&arg(2).unwrap(), cx);
                let saved = self.expect(arg(1), cx);
                let tubes = self.tubes(&arg(3).unwrap(), phi, cx, m);
                let cap = self.term(&arg(4).unwrap(), cx, m);
                *self.expected.borrow_mut() = saved;
                let Some(tubes) = tubes else {
                    return Some(self.hole("hcomp with a system of unrecognized shape"));
                };
                let e = Ex::Hcom(Dim::Zero, Dim::One, Box::new(cap), tubes);
                self.apply_plain(e, None, &args[5..], cx, m)
            }
            COMP => {
                // primComp {ℓ} A {φ} u a
                if !need(5) {
                    return Some(self.hole("comp not fully applied"));
                }
                let (j, ty) = self.type_line(&arg(1).unwrap(), cx, m);
                let phi = self.interval(&arg(2).unwrap(), cx);
                let Some(tubes) = self.tubes(&arg(3).unwrap(), phi, cx, m) else {
                    return Some(self.hole("comp with a system of unrecognized shape"));
                };
                let cap = self.term(&arg(4).unwrap(), cx, m);
                let e = Ex::Com(Dim::Zero, Dim::One, j, Box::new(ty), Box::new(cap), tubes);
                self.apply_plain(e, None, &args[5..], cx, m)
            }
            TRANSP => {
                // primTransp {ℓ} A φ a
                if !need(4) {
                    return Some(self.hole("transp not fully applied"));
                }
                match self.transp(&arg(1).unwrap(), &arg(2).unwrap(), &arg(3).unwrap(), cx, m) {
                    Some(e) => self.apply_plain(e, None, &args[4..], cx, m),
                    None => self.hole("transp whose φ and type line fit no Cartesian coe idiom"),
                }
            }
            HFILL | HFILL2 => {
                // hfill {ℓ}{A}{φ} u u0 i
                if !need(5) {
                    return Some(self.hole("hfill not applied to its system and base"));
                }
                let phi = self.interval(&arg(2).unwrap(), cx);
                let saved = self.expect(arg(1), cx);
                let tubes = self.tubes(&arg(3).unwrap(), phi, cx, m);
                let base = self.term(&arg(4).unwrap(), cx, m);
                *self.expected.borrow_mut() = saved;
                let Some(tubes) = tubes else {
                    return Some(self.hole("hfill with a system of unrecognized shape"));
                };
                self.fill_at(args.get(5), &args[args.len().min(6)..], cx, m, |i| {
                    Ex::Hcom(Dim::Zero, i, Box::new(base.clone()), tubes.clone())
                })
            }
            FILL | FILL2 => {
                // fill {ℓ} A {φ} u u0 i
                if !need(5) {
                    return Some(self.hole("fill not applied to its system and base"));
                }
                let (j, ty) = self.type_line(&arg(1).unwrap(), cx, m);
                let phi = self.interval(&arg(2).unwrap(), cx);
                let Some(tubes) = self.tubes(&arg(3).unwrap(), phi, cx, m) else {
                    return Some(self.hole("fill with a system of unrecognized shape"));
                };
                let base = self.term(&arg(4).unwrap(), cx, m);
                self.fill_at(args.get(5), &args[args.len().min(6)..], cx, m, |i| {
                    Ex::Com(
                        Dim::Zero,
                        i,
                        j.clone(),
                        Box::new(ty.clone()),
                        Box::new(base.clone()),
                        tubes.clone(),
                    )
                })
            }
            GLUE => {
                // Glue {ℓ ℓ'} A {φ} Te
                if !need(5) {
                    return Some(self.hole("Glue not fully applied"));
                }
                let e = self.glue_type(
                    &arg(2).unwrap(),
                    &arg(3).unwrap(),
                    Ok(&arg(4).unwrap()),
                    cx,
                    m,
                );
                self.apply_plain(e, None, &args[5..], cx, m)
            }
            PRIM_GLUE => {
                // primGlue {ℓ ℓ'} A {φ} T e
                if !need(6) {
                    return Some(self.hole("primGlue not fully applied"));
                }
                let (t, e) = (arg(4).unwrap(), arg(5).unwrap());
                let ex = self.glue_type(&arg(2).unwrap(), &arg(3).unwrap(), Err((&t, &e)), cx, m);
                self.apply_plain(ex, None, &args[6..], cx, m)
            }
            UNGLUE => {
                // unglue {ℓ ℓ'} {A} φ {T} {e} g
                if !need(7) {
                    return Some(self.hole("unglue not fully applied (needs its glued argument)"));
                }
                let e = self.unglue(&arg(3).unwrap(), &arg(5).unwrap(), &arg(6).unwrap(), cx, m);
                self.apply_plain(e, None, &args[7..], cx, m)
            }
            PRIM_UNGLUE => {
                // prim^unglue {ℓ ℓ' A φ T e} g
                if !need(7) {
                    return Some(self.hole("prim^unglue not fully applied"));
                }
                let e = self.unglue(&arg(3).unwrap(), &arg(5).unwrap(), &arg(6).unwrap(), cx, m);
                self.apply_plain(e, None, &args[7..], cx, m)
            }
            PRIM_GLUE_IN => {
                // prim^glue {ℓ ℓ' A φ T e} t a
                if !need(8) {
                    return Some(self.hole("prim^glue not fully applied"));
                }
                let e = self.glue(
                    &arg(3).unwrap(),
                    &arg(5).unwrap(),
                    &arg(6).unwrap(),
                    &arg(7).unwrap(),
                    cx,
                    m,
                );
                self.apply_plain(e, None, &args[8..], cx, m)
            }
            // Agda stores '~ i0' and the like unreduced under substituted corners (a Cube type's
            // implicit points): such an expression is the endpoint it simplifies to; a genuinely
            // open interval expression standing as a value has no antt spelling
            IMIN | IMAX | INEG => match self
                .interval(&Term::Def(f.clone(), args.to_vec()), cx)
                .and_then(|it| it.atomic())
            {
                Some(d) => Ex::Dim(d),
                None => self.hole("an interval expression (~ ∧ ∨) used as a value"),
            },
            LZERO | LSUC | LMAX => self.hole("a level expression used as a value"),
            LEVEL => self.hole("the type Level"),
            INTERVAL => Ex::I,
            UNIT => Ex::app(
                self.prim_ex("Unit", cx),
                vec![EArg::Lvls(vec![Lvl::Lit(0)])],
            ),
            "Agda.Primitive.SSet"
            | "Agda.Primitive.Setω"
            | "Agda.Primitive.Cubical.IUniv"
            | "Agda.Primitive.LevelUniv" => self.hole(format!("{t} (no such universe in antt)")),
            _ => return None,
        })
    }

    /// 'λ j. T' (a type line) as a binder name and body.
    fn type_line(&self, fam: &Term, cx: &mut Cx, m: &str) -> (String, Ex) {
        match fam {
            Term::Lam(_, x, body) => {
                let j = cx.bind(if x == "_" { "j" } else { x }, LocalKind::Dim);
                let ty = self.term(body, cx, m);
                cx.pop(1);
                (j, ty)
            }
            other => {
                let j = cx.bind("j", LocalKind::Dim);
                let lifted = db::shift(other, 1, 0);
                let applied = db::apply(&lifted, &[vis(Rc::new(Term::Var(0, vec![])))]);
                let ty = self.term(&applied, cx, m);
                cx.pop(1);
                (j, ty)
            }
        }
    }

    /// hfill/fill at their dimension argument: given → the filler at it; absent → λ i. filler.
    fn fill_at(
        &self,
        i: Option<&Arg<Rc<Term>>>,
        more: &[Arg<Rc<Term>>],
        cx: &mut Cx,
        m: &str,
        build: impl Fn(Dim) -> Ex,
    ) -> Ex {
        match i {
            None => {
                let name = cx.bind("i", LocalKind::Dim);
                let body = build(Dim::Var(name.clone()));
                cx.pop(1);
                Ex::lam(vec![LamB::Plain(name)], body)
            }
            Some(a) => match self.interval(&a.value, cx) {
                Some(it) if it.atomic().is_some() => {
                    let e = build(it.atomic().unwrap());
                    self.apply_plain(e, None, more, cx, m)
                }
                Some(it) => {
                    let name = cx.bind("i", LocalKind::Dim);
                    let body = build(Dim::Var(name.clone()));
                    cx.pop(1);
                    let line = Ex::lam(vec![LamB::Plain(name)], body);
                    let e = self.at_interval(line, &it, cx);
                    self.apply_plain(e, None, more, cx, m)
                }
                None => self.hole("hfill/fill at a non-interval argument"),
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Emitter;
    use crate::antt::show;
    use crate::emit::Library;
    use crate::emit::cx::{Cx, LocalKind};
    use crate::names::Names;
    use std::collections::HashSet;

    // data D {ℓ} (A : Type ℓ) : Type ℓ with a point constructor 'inc : A → D', the line
    // 'ln : (a b : A) → inc a ≡ inc b', the square 'sq : (a b : A) → ln a b ≡ ln a b' (its later
    // dimension's endpoints, inc a and inc b, do not mention the earlier one) and the dependent
    // square 'dsq : (a : A) → PathP (λ i → ln a a i ≡ ln a a i) _ _' (they do), a recursive point
    // constructor 'wrap : D A → D A', and a postulate 'g : (a : A) (i : I) (y : A) → ln a a i ≡ ln
    // a a i'. Constructor terms carry their parameters as 'unknown', as Agda's do.
    const DUMP: &str = r#"
(entry ["T.D" 1 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi vrw "A" (sort (set (var 0))) (sort (set (var 1)))))) (data 2 ["T.D.inc" 2 9] ["T.D.ln" 3 9] ["T.D.sq" 4 9] ["T.D.dsq" 5 9] ["T.D.wrap" 8 9]) (fixity non unrelated))
(entry ["T.D.inc" 2 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi vrw "a" (var 0) (def ["T.D" 1 9] (arg hrw (var 2)) (arg vrw (var 1))))))) (data-cons ["T.D" 1 9] ω) (fixity non unrelated))
(entry ["T.D.ln" 3 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi vrw "a" (var 0) (pi vrw "b" (var 1) (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 3)) (arg hrw (def ["T.D" 1 9] (arg hrw (var 3)) (arg vrw (var 2)))) (arg vrw (con ["T.D.inc" 2 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 1)))) (arg vrw (con ["T.D.inc" 2 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 0)))))))))) (data-cons ["T.D" 1 9] ω) (fixity non unrelated))
(entry ["T.D.sq" 4 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi vrw "a" (var 0) (pi vrw "b" (var 1) (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 3)) (arg hrw (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 3)) (arg hrw (def ["T.D" 1 9] (arg hrw (var 3)) (arg vrw (var 2)))) (arg vrw (con ["T.D.inc" 2 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 1)))) (arg vrw (con ["T.D.inc" 2 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 0)))))) (arg vrw (con ["T.D.ln" 3 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 1)) (arg vrw (var 0)))) (arg vrw (con ["T.D.ln" 3 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 1)) (arg vrw (var 0)))))))))) (data-cons ["T.D" 1 9] ω) (fixity non unrelated))
(entry ["T.D.dsq" 5 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi vrw "a" (var 0) (def ["Agda.Primitive.Cubical.PathP" 110 17266683046914518736] (arg hrw (var 2)) (arg vrw (lam v "i" (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 3)) (arg hrw (def ["T.D" 1 9] (arg hrw (var 3)) (arg vrw (var 2)))) (arg vrw (con ["T.D.ln" 3 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 1)) (arg vrw (var 1)) (arg vrw (var 0)))) (arg vrw (con ["T.D.ln" 3 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 1)) (arg vrw (var 1)) (arg vrw (var 0))))))) (arg vrw (unknown)) (arg vrw (unknown))))))) (data-cons ["T.D" 1 9] ω) (fixity non unrelated))
(entry ["T.D.wrap" 8 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi vrw "d" (def ["T.D" 1 9] (arg hrw (var 1)) (arg vrw (var 0))) (def ["T.D" 1 9] (arg hrw (var 2)) (arg vrw (var 1))))))) (data-cons ["T.D" 1 9] ω) (fixity non unrelated))
(entry ["T.g" 6 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi vrw "a" (var 0) (pi vrw "i" (def ["Agda.Primitive.Cubical.I" 7 17266683046914518736]) (pi vrw "y" (var 2) (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 4)) (arg hrw (def ["T.D" 1 9] (arg hrw (var 4)) (arg vrw (var 3)))) (arg vrw (con ["T.D.ln" 3 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 2)) (arg vrw (var 2)) (arg vrw (var 1)))) (arg vrw (con ["T.D.ln" 3 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 2)) (arg vrw (var 2)) (arg vrw (var 1))))))))))) (axiom) (fixity non unrelated))
"#;

    // Prelude's _∙_ and _∙∙_∙∙_ as bare signatures (enough for printing applications).
    const PRELUDE: &str = r#"
(entry ["Cubical.Foundations.Prelude._∙∙_∙∙_" 40 15283807859016429579] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi hrw "x" (var 0) (pi hrw "y" (var 1) (pi hrw "z" (var 2) (pi hrw "w" (var 3) (pi vrw "p" (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 5)) (arg hrw (var 4)) (arg vrw (var 3)) (arg vrw (var 2))) (pi vrw "q" (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 6)) (arg hrw (var 5)) (arg vrw (var 3)) (arg vrw (var 2))) (pi vrw "r" (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 7)) (arg hrw (var 6)) (arg vrw (var 3)) (arg vrw (var 2))) (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 8)) (arg hrw (var 7)) (arg vrw (var 6)) (arg vrw (var 3))))))))))))) (axiom) (fixity non unrelated))
(entry ["Cubical.Foundations.Prelude._∙_" 41 15283807859016429579] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi hrw "x" (var 0) (pi hrw "y" (var 1) (pi hrw "z" (var 2) (pi vrw "p" (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 4)) (arg hrw (var 3)) (arg vrw (var 2)) (arg vrw (var 1))) (pi vrw "q" (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 5)) (arg hrw (var 4)) (arg vrw (var 2)) (arg vrw (var 1))) (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 6)) (arg hrw (var 5)) (arg vrw (var 4)) (arg vrw (var 2))))))))))) (axiom) (fixity non unrelated))
"#;

    #[test]
    fn a_double_composite_at_a_constant_first_line_is_printed_as_the_single_one() {
        // cx: a : A, p : a ≡ b-ish, q (de Bruijn 2, 1, 0); _∙∙_∙∙_ {…} (λ _ → a) p q ↦ _∙_ {…} p q,
        // with the hidden points shifted along (x dropped, y z w become x y z)
        let lib = Library::parse(PRELUDE).unwrap();
        let names = Names::new(vec![]);
        let em = Emitter::new(&lib, &names, false);
        let mut cx = Cx::new(HashSet::new());
        for n in ["a", "b", "c", "p", "q"] {
            cx.push(n.into(), LocalKind::Term(None));
        }
        let t = crate::syntax::term(
            &crate::sexp::parse(
                r#"(def ["Cubical.Foundations.Prelude._∙∙_∙∙_" 40 15283807859016429579] (arg hrw (unknown)) (arg hrw (unknown)) (arg hrw (var 4)) (arg hrw (var 4)) (arg hrw (var 3)) (arg hrw (var 2)) (arg vrw (lam v "_" (var 5))) (arg vrw (var 1)) (arg vrw (var 0)))"#,
            )
            .unwrap(),
        )
        .unwrap();
        assert_eq!(
            show(&em.term(&t, &mut cx, "T")),
            "‹Cubical.Foundations.Prelude._∙_› {x = a} {y = b} {z = c} p q"
        );
        // Prelude's refl short of its dimension counts as constant too …
        let t = crate::syntax::term(
            &crate::sexp::parse(
                r#"(def ["Cubical.Foundations.Prelude._∙∙_∙∙_" 40 15283807859016429579] (arg hrw (unknown)) (arg hrw (unknown)) (arg hrw (var 4)) (arg hrw (var 4)) (arg hrw (var 3)) (arg hrw (var 2)) (arg vrw (def ["Cubical.Foundations.Prelude.refl" 42 15283807859016429579] (arg hrw (unknown)) (arg hrw (unknown)) (arg hrw (var 4)))) (arg vrw (var 1)) (arg vrw (var 0)))"#,
            )
            .unwrap(),
        )
        .unwrap();
        assert_eq!(
            show(&em.term(&t, &mut cx, "T")),
            "‹Cubical.Foundations.Prelude._∙_› {x = a} {y = b} {z = c} p q"
        );
        // … and a genuine line does not fold
        let t = crate::syntax::term(
            &crate::sexp::parse(
                r#"(def ["Cubical.Foundations.Prelude._∙∙_∙∙_" 40 15283807859016429579] (arg hrw (unknown)) (arg hrw (unknown)) (arg hrw (var 4)) (arg hrw (var 4)) (arg hrw (var 3)) (arg hrw (var 2)) (arg vrw (var 1)) (arg vrw (var 1)) (arg vrw (var 0)))"#,
            )
            .unwrap(),
        )
        .unwrap();
        assert!(
            show(&em.term(&t, &mut cx, "T")).starts_with("‹Cubical.Foundations.Prelude._∙∙_∙∙_›")
        );
    }

    /// Render the constructor term CON (an s-expression; de Bruijn 2 = a, 1 = b, 0 = the
    /// dimension i) in a context binding a, b and i.
    fn render(con: &str) -> String {
        let lib = Library::parse(DUMP).unwrap();
        let names = Names::new(vec![]);
        let em = Emitter::new(&lib, &names, false);
        let mut cx = Cx::new(HashSet::new());
        cx.push("a".into(), LocalKind::Term(None));
        cx.push("b".into(), LocalKind::Term(None));
        cx.push("i".into(), LocalKind::Dim);
        let t = crate::syntax::term(&crate::sexp::parse(con).unwrap()).unwrap();
        let before = cx.locals.len();
        let out = em.term(&t, &mut cx, "T");
        assert_eq!(cx.locals.len(), before, "a binder was not popped");
        show(&out)
    }
    const NEG_I: &str = r#"(arg vrw (def ["Agda.Primitive.Cubical.primINeg" 20 17266683046914518736] (arg vrw (var 0))))"#;
    const PARS: &str = "(arg hrw (unknown)) (arg hrw (unknown))";

    #[test]
    fn a_constructor_reversed_short_of_its_last_dimension_is_filled_at_the_later_path_type() {
        // sq a b (~ i): a line of LINES — the filler's type is the later dimension's path type,
        // inc a ≡ inc b, read off sq's declared type (parameters unknown: '_'), not D
        assert_eq!(
            render(&format!(
                r#"(con ["T.D.sq" 4 9] {PARS} (arg vrw (var 2)) (arg vrw (var 1)) {NEG_I})"#
            )),
            "rev {A = ◌≡◌ {A = ‹T.D› _} (‹T.D.inc› a) (‹T.D.inc› b)} (λ k. ‹T.D.sq› a b k) i"
        );
        // at its LAST dimension the points are points of D, as before: sq a b i (~ i), ln a b (~ i)
        assert_eq!(
            render(&format!(
                r#"(con ["T.D.sq" 4 9] {PARS} (arg vrw (var 2)) (arg vrw (var 1)) (arg vrw (var 0)) {NEG_I})"#
            )),
            "rev {A = ‹T.D› _} (λ k. ‹T.D.sq› a b i k) i"
        );
        assert_eq!(
            render(&format!(
                r#"(con ["T.D.ln" 3 9] {PARS} (arg vrw (var 2)) (arg vrw (var 1)) {NEG_I})"#
            )),
            "rev {A = ‹T.D› _} (λ k. ‹T.D.ln› a b k) i"
        );
    }

    #[test]
    fn the_library_path_type_and_the_builtin_one_are_spelled_alike() {
        // Cubical.Core.Primitives.Path (explicit type) and Agda.Builtin.Cubical.Path._≡_ (hidden
        // type): one type, one spelling — never the support module's 'Path' head
        let by_eq = render(
            r#"(def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (unknown)) (arg hrw (def ["T.D" 1 9] (arg hrw (unknown)) (arg vrw (unknown)))) (arg vrw (var 2)) (arg vrw (var 1)))"#,
        );
        let by_path = render(
            r#"(def ["Cubical.Core.Primitives.Path" 16 13768523453856539829] (arg hrw (unknown)) (arg vrw (def ["T.D" 1 9] (arg hrw (unknown)) (arg vrw (unknown)))) (arg vrw (var 2)) (arg vrw (var 1)))"#,
        );
        assert_eq!(by_eq, "◌≡◌ {A = ‹T.D› _} a b");
        assert_eq!(by_path, by_eq);
        // PathP (λ _ → D) a b — Agda's stored form of an elaborated ≡ — likewise; a family that
        // mentions its dimension keeps PathP
        let by_pathp = render(
            r#"(def ["Agda.Primitive.Cubical.PathP" 110 17266683046914518736] (arg hrw (unknown)) (arg vrw (lam v "i" (def ["T.D" 1 9] (arg hrw (unknown)) (arg vrw (unknown))))) (arg vrw (var 2)) (arg vrw (var 1)))"#,
        );
        assert_eq!(by_pathp, by_eq);
        let dependent = render(
            r#"(def ["Agda.Primitive.Cubical.PathP" 110 17266683046914518736] (arg hrw (unknown)) (arg vrw (lam v "i" (con ["T.D.ln" 3 9] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var 3)) (arg vrw (var 2)) (arg vrw (var 0))))) (arg vrw (unknown)) (arg vrw (unknown)))"#,
        );
        assert_eq!(dependent, "PathP (λ i'. ‹T.D.ln› a b i') _ _");
        // 'Path' short of its type argument keeps its own head (its type argument is explicit)
        assert_eq!(
            render(
                r#"(def ["Cubical.Core.Primitives.Path" 16 13768523453856539829] (arg hrw (unknown)))"#
            ),
            "Path"
        );
    }

    #[test]
    fn when_the_later_endpoints_mention_the_reversed_dimension_the_line_is_dependent() {
        // dsq a (~ i): the points' type 'ln a a k ≡ ln a a k' varies with k — rev_p over that family
        assert_eq!(
            render(&format!(
                r#"(con ["T.D.dsq" 5 9] {PARS} (arg vrw (var 2)) {NEG_I})"#
            )),
            "rev_p (λ i'. ◌≡◌ {A = ‹T.D› _} (‹T.D.ln› a a i') (‹T.D.ln› a a i')) (λ k. ‹T.D.dsq› a k) i"
        );
    }

    #[test]
    fn a_definition_at_a_reversed_dimension_its_result_depends_on_takes_the_later_arguments_inside_the_line()
     {
        // g : (a : A) (i : I) (y : A) → ln a a i ≡ ln a a i, applied as 'g a (~ i)' with y
        // η-contracted away: the missing binder is bound afresh, taken inside the line, and
        // rev_p acts at the whole application's type (de Bruijn 2 = a, 0 = i in the context; g's
        // hidden A is left 'unknown' here, hence the '_' in the family)
        assert_eq!(
            render(&format!(
                r#"(def ["T.g" 6 9] (arg hrw (def ["Agda.Primitive.lzero" 19 10880583612240331187])) (arg hrw (unknown)) (arg vrw (var 2)) {NEG_I})"#
            )),
            "λ y. rev_p (λ i'. ◌≡◌ {0} {A = ‹T.D› {0} _} (‹T.D.ln› a a i') (‹T.D.ln› a a i')) (λ i'. ‹T.g› {0} a i' y) i"
        );
        // fully applied: no fresh binder
        assert_eq!(
            render(&format!(
                r#"(def ["T.g" 6 9] (arg hrw (def ["Agda.Primitive.lzero" 19 10880583612240331187])) (arg hrw (unknown)) (arg vrw (var 2)) {NEG_I} (arg vrw (var 1)))"#
            )),
            "rev_p (λ i'. ◌≡◌ {0} {A = ‹T.D› {0} _} (‹T.D.ln› a a i') (‹T.D.ln› a a i')) (λ i'. ‹T.g› {0} a i' b) i"
        );
    }

    #[test]
    fn a_constructor_line_under_ins_takes_its_data_types_parameters_from_ins_type_argument() {
        // inS {ℓ} {A = D a} {φ} (ln a b (~ i)): the filler's annotation names D's parameter,
        // which the constructor term itself does not store (without a stated type it is '_')
        let ins = |stated: &str| {
            format!(
                r#"(def ["Agda.Builtin.Cubical.Sub.inS" 30 5263312265425160269] (arg hrw (def ["Agda.Primitive.lzero" 19 10880583612240331187])) (arg hrw {stated}) (arg hrw (var 0)) (arg vrw (con ["T.D.ln" 3 9] {PARS} (arg vrw (var 2)) (arg vrw (var 1)) {NEG_I})))"#
            )
        };
        assert_eq!(
            render(&ins(
                r#"(def ["T.D" 1 9] (arg hrw (def ["Agda.Primitive.lzero" 19 10880583612240331187])) (arg vrw (var 2)))"#
            )),
            "rev {A = ‹T.D› {0} a} (λ k. ‹T.D.ln› a b k) i"
        );
        assert_eq!(
            render(&ins("(unknown)")),
            "rev {A = ‹T.D› _} (λ k. ‹T.D.ln› a b k) i"
        );
        // one constructor deeper: wrap's field is rendered at its declared type D A under the
        // parameters the stated type gave wrap, so the line inside is annotated too
        let nested = |stated: &str| {
            format!(
                r#"(def ["Agda.Builtin.Cubical.Sub.inS" 30 5263312265425160269] (arg hrw (def ["Agda.Primitive.lzero" 19 10880583612240331187])) (arg hrw {stated}) (arg hrw (var 0)) (arg vrw (con ["T.D.wrap" 8 9] {PARS} (arg vrw (con ["T.D.ln" 3 9] {PARS} (arg vrw (var 2)) (arg vrw (var 1)) {NEG_I})))))"#
            )
        };
        assert_eq!(
            render(&nested(
                r#"(def ["T.D" 1 9] (arg hrw (def ["Agda.Primitive.lzero" 19 10880583612240331187])) (arg vrw (var 2)))"#
            )),
            "‹T.D.wrap› (rev {A = ‹T.D› {0} a} (λ k. ‹T.D.ln› a b k) i)"
        );
        assert_eq!(
            render(&nested("(unknown)")),
            "‹T.D.wrap› (rev {A = ‹T.D› _} (λ k. ‹T.D.ln› a b k) i)"
        );
    }
}
