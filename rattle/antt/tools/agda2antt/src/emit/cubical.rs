// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Interval expressions, cofibrations, systems and the Kan-operation idioms.

use super::Emitter;
use super::cx::{Cx, LocalKind};
use crate::antt::{Cof, Dim, EArg, Ex, LamB};
use crate::syntax::{Pattern, Term, Visibility, db};
use std::rc::Rc;

pub const I0: &str = "Agda.Primitive.Cubical.i0";
pub const I1: &str = "Agda.Primitive.Cubical.i1";
pub const IMIN: &str = "Agda.Primitive.Cubical.primIMin";
pub const IMAX: &str = "Agda.Primitive.Cubical.primIMax";
pub const INEG: &str = "Agda.Primitive.Cubical.primINeg";
pub const POR: &str = "Agda.Primitive.Cubical.primPOr";
pub const EMPTY: &str = "Agda.Primitive.Cubical.isOneEmpty";
/// The cubical library's identity equivalence, which V has on its r = 1 side.
const ID_EQUIV: &str = "Cubical.Foundations.Equiv.Base.idEquiv";
/// The second projection of Agda's built-in Σ.
const SIGMA_SND: &str = "Agda.Builtin.Sigma.Σ.snd";

/// A face's value as translated, with the Agda term it was translated from (None for a value
/// the emitter wrote itself: a hole).
pub type Sourced = (Ex, Option<Rc<Term>>);

/// A De Morgan interval expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ITm {
    Zero,
    One,
    Var(String),
    Neg(Box<ITm>),
    Min(Box<ITm>, Box<ITm>),
    Max(Box<ITm>, Box<ITm>),
}

impl ITm {
    pub fn atomic(&self) -> Option<Dim> {
        match self {
            ITm::Zero => Some(Dim::Zero),
            ITm::One => Some(Dim::One),
            ITm::Var(v) => Some(Dim::Var(v.clone())),
            _ => None,
        }
    }
}

/// The cofibration 'e = 1'.
pub fn cof1(e: &ITm) -> Cof {
    match e {
        ITm::Zero => Cof::bot(),
        ITm::One => Cof::top(),
        ITm::Var(v) => Cof::Eq(Dim::Var(v.clone()), Dim::One),
        ITm::Neg(e) => cof0(e),
        ITm::Max(a, b) => Cof::or(cof1(a), cof1(b)),
        ITm::Min(a, b) => Cof::and(cof1(a), cof1(b)),
    }
}

/// The cofibration 'e = 0'.
pub fn cof0(e: &ITm) -> Cof {
    match e {
        ITm::Zero => Cof::top(),
        ITm::One => Cof::bot(),
        ITm::Var(v) => Cof::Eq(Dim::Var(v.clone()), Dim::Zero),
        ITm::Neg(e) => cof1(e),
        ITm::Max(a, b) => Cof::and(cof0(a), cof0(b)),
        ITm::Min(a, b) => Cof::or(cof0(a), cof0(b)),
    }
}

impl ITm {
    /// Agda's constant simplifications: i0 ∧ r = i0, i1 ∧ r = r, i0 ∨ r = r, i1 ∨ r = i1,
    /// ~ i0 = i1, ~ i1 = i0, ~ ~ r = r, and De Morgan's laws pushing ~ inward (as Agda's primINeg
    /// reduces), so negation stands only on variables.
    pub fn simplify(self) -> ITm {
        match self {
            ITm::Neg(e) => match e.simplify() {
                ITm::Zero => ITm::One,
                ITm::One => ITm::Zero,
                ITm::Neg(inner) => *inner,
                ITm::Min(a, b) => ITm::Max(Box::new(ITm::Neg(a)), Box::new(ITm::Neg(b))).simplify(),
                ITm::Max(a, b) => ITm::Min(Box::new(ITm::Neg(a)), Box::new(ITm::Neg(b))).simplify(),
                other => ITm::Neg(Box::new(other)),
            },
            ITm::Min(a, b) => match (a.simplify(), b.simplify()) {
                (ITm::Zero, _) | (_, ITm::Zero) => ITm::Zero,
                (ITm::One, x) | (x, ITm::One) => x,
                (x, y) => ITm::Min(Box::new(x), Box::new(y)),
            },
            ITm::Max(a, b) => match (a.simplify(), b.simplify()) {
                (ITm::One, _) | (_, ITm::One) => ITm::One,
                (ITm::Zero, x) | (x, ITm::Zero) => x,
                (x, y) => ITm::Max(Box::new(x), Box::new(y)),
            },
            other => other,
        }
    }
}

impl ITm {
    /// The variables the expression mentions, in order of first occurrence.
    pub fn vars(&self) -> Vec<String> {
        fn go(e: &ITm, out: &mut Vec<String>) {
            match e {
                ITm::Zero | ITm::One => {}
                ITm::Var(v) => {
                    if !out.contains(v) {
                        out.push(v.clone())
                    }
                }
                ITm::Neg(a) => go(a, out),
                ITm::Min(a, b) | ITm::Max(a, b) => {
                    go(a, out);
                    go(b, out)
                }
            }
        }
        let mut out = Vec::new();
        go(self, &mut out);
        out
    }

    /// The expression at v := 0 (one = false) or v := 1, simplified.
    pub fn restrict(&self, v: &str, one: bool) -> ITm {
        fn go(e: &ITm, v: &str, one: bool) -> ITm {
            match e {
                ITm::Var(w) if w == v => {
                    if one {
                        ITm::One
                    } else {
                        ITm::Zero
                    }
                }
                ITm::Zero | ITm::One | ITm::Var(_) => e.clone(),
                ITm::Neg(a) => ITm::Neg(Box::new(go(a, v, one))),
                ITm::Min(a, b) => ITm::Min(Box::new(go(a, v, one)), Box::new(go(b, v, one))),
                ITm::Max(a, b) => ITm::Max(Box::new(go(a, v, one)), Box::new(go(b, v, one))),
            }
        }
        go(self, v, one).simplify()
    }

    /// One of the shapes the one-variable fillers render directly with every face strict: an
    /// atom, ~ x, and x ∧ y, x ∨ y over any two atoms (x ∧ x included: meet L x x is strict on
    /// its faces too).
    fn primitive(&self) -> bool {
        match self {
            ITm::Zero | ITm::One | ITm::Var(_) => true,
            ITm::Neg(a) => a.atomic().is_some(),
            ITm::Min(a, b) | ITm::Max(a, b) => a.atomic().is_some() && b.atomic().is_some(),
        }
    }
}

/// One of Core.Everything's four named two-variable fillers: its name, its dependent variant
/// (over a line of types) and its stage-a contraction (the same hcom stopped at a).
#[derive(Clone, Copy)]
struct NamedSquare {
    name: &'static str,
    dep: &'static str,
    staged: &'static str,
}

const MEET_N: NamedSquare = NamedSquare {
    name: "meet_n",
    dep: "meet_np",
    staged: "meet_ns",
};
const MEET_NN: NamedSquare = NamedSquare {
    name: "meet_nn",
    dep: "meet_nnp",
    staged: "meet_nns",
};
const JOIN_N: NamedSquare = NamedSquare {
    name: "join_n",
    dep: "join_np",
    staged: "join_ns",
};
const JOIN_NN: NamedSquare = NamedSquare {
    name: "join_nn",
    dep: "join_nnp",
    staged: "join_nns",
};

/// The named filler for ~x ∧ y, ~x ∧ ~y, ~x ∨ y, ~x ∨ ~y (either way round), with its first
/// (the negated, or first negated) variable and its second.
fn named_square(e: &ITm) -> Option<(NamedSquare, String, String)> {
    let neg_var = |t: &ITm| match t {
        ITm::Neg(a) => match &**a {
            ITm::Var(v) => Some(v.clone()),
            _ => None,
        },
        _ => None,
    };
    let var = |t: &ITm| match t {
        ITm::Var(v) => Some(v.clone()),
        _ => None,
    };
    let (min, a, b) = match e {
        ITm::Min(a, b) => (true, &**a, &**b),
        ITm::Max(a, b) => (false, &**a, &**b),
        _ => return None,
    };
    let one_neg = if min { MEET_N } else { JOIN_N };
    let two_neg = if min { MEET_NN } else { JOIN_NN };
    let (sq, x, y) = match (neg_var(a), var(b), var(a), neg_var(b)) {
        (Some(x), Some(y), _, _) => (one_neg, x, y),
        (_, _, Some(y), Some(x)) => (one_neg, x, y),
        _ => match (neg_var(a), neg_var(b)) {
            (Some(x), Some(y)) => (two_neg, x, y),
            _ => return None,
        },
    };
    (x != y).then_some((sq, x, y))
}

impl Emitter<'_> {
    /// Does 'f' have face clauses (i0/i1 patterns)? Such functions are inlined, never emitted.
    pub fn is_face_function(&self, f: &crate::syntax::QName) -> bool {
        let Some(crate::syntax::Defn::Function(clauses)) = self.entry(f).map(|e| &e.defn) else {
            return false;
        };
        clauses.iter().any(|c| {
            c.pats.iter().any(|p| matches!(&p.value, Pattern::Con(c, ps) if ps.is_empty() && (c.is(I0) || c.is(I1))))
        })
    }

    /// Read a term of Agda type I as an interval expression (simplified).
    pub fn interval(&self, t: &Term, cx: &Cx) -> Option<ITm> {
        self.interval_raw(t, cx).map(ITm::simplify)
    }

    /// Read a term of Agda type I as an interval expression.
    /// A function whose result type is the interval (φ i = i ∨ ~ i helpers): antt has no
    /// interval-valued functions, so its single all-variable clause is inlined at each use.
    pub fn is_interval_function(&self, f: &crate::syntax::QName) -> bool {
        let Some(e) = self.entry(f) else { return false };
        let mut ty: &Term = &e.ty;
        while let Term::Pi(_, _, b) = ty {
            ty = b;
        }
        super::sig::is_def(ty, super::sig::INTERVAL)
            && matches!(&e.defn, crate::syntax::Defn::Function(cs) if cs.len() == 1
                && cs[0].body.is_some()
                && cs[0].pats.iter().all(|p| matches!(p.value, Pattern::Var(_))))
    }

    /// A function whose result type is Level (the library's 'ℓ' : Level ; ℓ' = _' idiom for
    /// naming an inferred level, or 'ℓ* = ℓ-maxList (…)'): antt has no Level-valued
    /// definitions, so it is read as a level expression where used (Emitter::level) and not
    /// emitted as a declaration.
    pub fn is_level_function(&self, f: &crate::syntax::QName) -> bool {
        let Some(e) = self.entry(f) else { return false };
        let mut ty: &Term = &e.ty;
        while let Term::Pi(_, _, b) = ty {
            ty = b;
        }
        super::sig::is_def(ty, super::sig::LEVEL)
            && matches!(&e.defn, crate::syntax::Defn::Function(_))
            && !super::term::is_builtin(f)
    }

    fn interval_raw(&self, t: &Term, cx: &Cx) -> Option<ITm> {
        match t {
            Term::Def(f, args) if self.is_interval_function(f) => {
                let crate::syntax::Defn::Function(cs) = &self.entry(f)?.defn else {
                    return None;
                };
                let cl = &cs[0];
                if args.len() < cl.pats.len() {
                    return None;
                }
                let n = cl.tel.len();
                let mut sigma: Vec<Rc<Term>> = (0..n).map(|_| Rc::new(Term::Unknown)).collect();
                for (p, a) in cl.pats.iter().zip(args) {
                    if let Pattern::Var(x) = p.value
                        && x < n
                    {
                        sigma[x] = a.value.clone();
                    }
                }
                let body = db::subst(cl.body.as_ref()?, 0, &sigma);
                self.interval_raw(&body, cx)
            }
            Term::Var(x, args) if args.is_empty() => match &cx.lookup(*x)?.kind {
                LocalKind::Dim | LocalKind::Term(_) => Some(ITm::Var(cx.lookup(*x)?.name.clone())),
                _ => None,
            },
            Term::Con(c, args) if args.is_empty() && c.is(I0) => Some(ITm::Zero),
            Term::Con(c, args) if args.is_empty() && c.is(I1) => Some(ITm::One),
            Term::Def(f, args) if f.is(INEG) && args.len() == 1 => {
                Some(ITm::Neg(Box::new(self.interval_raw(&args[0].value, cx)?)))
            }
            Term::Def(f, args) if (f.is(IMIN) || f.is(IMAX)) && args.len() == 2 => {
                let a = Box::new(self.interval_raw(&args[0].value, cx)?);
                let b = Box::new(self.interval_raw(&args[1].value, cx)?);
                Some(if f.is(IMIN) {
                    ITm::Min(a, b)
                } else {
                    ITm::Max(a, b)
                })
            }
            _ => None,
        }
    }

    /// A term in cofibration position.
    pub fn cof(&self, t: &Term, cx: &Cx) -> Option<Cof> {
        self.interval(t, cx).map(|e| cof1(&e))
    }

    /// As 'at_interval', for a line whose type 'fam' (a line of types, as an antt expression
    /// 'λ i. A i' or anything of type 𝕀 → Type) varies: through rev_p/meet_p/join_p and, for
    /// the four named two-variable shapes, meet_np/meet_nnp/join_np/join_nnp; other shapes are holes.
    pub fn at_interval_dep(&self, line: Ex, fam: Ex, e: &ITm, cx: &mut Cx) -> Ex {
        if let Some(d) = e.atomic() {
            return Ex::apply(line, [Ex::Dim(d)]);
        }
        if let Some(c) = constant_line(&line) {
            return c;
        }
        let eta = |l: &Ex, cx: &mut Cx| -> Ex { self.eta_line(l, cx) };
        match e {
            ITm::Neg(inner) if inner.atomic().is_some() => {
                let r = Ex::apply(
                    self.support_ex("rev_p", cx),
                    [eta(&fam, cx), eta(&line, cx)],
                );
                Ex::apply(r, [Ex::Dim(inner.atomic().unwrap())])
            }
            ITm::Min(a, b) | ITm::Max(a, b) if a.atomic().is_some() && b.atomic().is_some() => {
                let op = if matches!(e, ITm::Min(..)) {
                    "meet_p"
                } else {
                    "join_p"
                };
                let sq = Ex::apply(self.support_ex(op, cx), [eta(&fam, cx), eta(&line, cx)]);
                Ex::apply(
                    sq,
                    [Ex::Dim(a.atomic().unwrap()), Ex::Dim(b.atomic().unwrap())],
                )
            }
            _ if let Some((sq, x, y)) = named_square(e) => {
                // (as 'square', over a line of types: Core.Everything's meet_np etc.)
                let sq = Ex::apply(self.support_ex(sq.dep, cx), [eta(&fam, cx), eta(&line, cx)]);
                Ex::apply(sq, [Ex::Dim(Dim::Var(x)), Ex::Dim(Dim::Var(y))])
            }
            _ => self.hole("a dependent line applied to a nested interval expression"),
        }
    }

    /// Apply a line (an antt expression denoting a function of one dimension) at an interval
    /// expression, through the strict-boundary fillers for the non-atomic shapes:
    /// L (~ x) = rev L x;  L (a ∧ b) = meet L a b;  L (a ∨ b) = join L a b; every other shape,
    /// in any number of variables, through 'square'.
    pub fn at_interval(&self, line: Ex, e: &ITm, cx: &mut Cx) -> Ex {
        self.at_interval_ann(line, None, e, cx)
    }

    /// As 'at_interval', giving the fillers their type argument '{A = ty}' when it is known —
    /// needed when the line's body does not synthesize (a constructor: 'rev (λ k. push a k) i'
    /// leaves rev's implicit A undetermined, and antt never infers a constructor's type).
    pub fn at_interval_ann(&self, line: Ex, ann: Option<&Ex>, e: &ITm, cx: &mut Cx) -> Ex {
        if let Some(d) = e.atomic() {
            return at_point(&line, d);
        }
        // a line that does not mention its variable is constant: Agda's refl (~ i), refl (i ∧ j)
        // reduce to the point, and so must the translation (a filler of a constant line is a
        // stuck composition in antt, not the point)
        if let Some(c) = constant_line(&line) {
            return c;
        }
        // an expression the one-variable fillers would only render by composition ('rev (λ l.
        // meet L l j) i' for L (~ i ∧ j)) — which leaves the inner variables' faces as
        // compositions of constant lines, not the points Agda has there — gets one filler with
        // every face strict instead (Core.Everything meet_n etc., or the same construction
        // inline): 'square'
        if let Some(sq) = self.square(&line, ann, e, cx) {
            return sq;
        }
        // the primitive shapes: ~ x, x ∧ y, x ∨ y over atoms
        let lam = self.eta_line(&line, cx);
        match e {
            ITm::Neg(inner) => {
                let r = Ex::app(self.support_ex("rev", cx), filler_args(ann, lam));
                at_point(
                    &r,
                    inner.atomic().expect("square renders a negated compound"),
                )
            }
            ITm::Min(a, b) | ITm::Max(a, b) => {
                let op = if matches!(e, ITm::Min(..)) {
                    "meet"
                } else {
                    "join"
                };
                let sq = Ex::app(self.support_ex(op, cx), filler_args(ann, lam));
                let (Some(da), Some(dbb)) = (a.atomic(), b.atomic()) else {
                    unreachable!("square renders every compound operand")
                };
                Ex::apply(sq, [Ex::Dim(da), Ex::Dim(dbb)])
            }
            _ => unreachable!("atomic handled above"),
        }
    }

    /// A line at an interval expression that is not a primitive shape (x, ~ x, x ∧ y, x ∨ y):
    /// ONE composition along a fresh direction 'a' from L 0, with a tube per face x = ε that
    /// contracts that face's own rendering to L 0 ('contraction') — so that every face of the
    /// result is, by hcom's tube law, exactly what this module renders for the restricted
    /// expression, and adjacent tubes agree on their shared edge because both restrict there
    /// to the contraction of the same doubly-restricted expression (De Morgan normalization by
    /// 'restrict' is confluent and each normal form has one rendering). The four common
    /// two-variable shapes are Core.Everything's meet_n / meet_nn / join_n / join_nn (L written
    /// once); every other shape, in two variables or more, is spelled out. None for the
    /// primitive shapes (today's rev/meet/join, unchanged).
    fn square(&self, line: &Ex, ann: Option<&Ex>, e: &ITm, cx: &mut Cx) -> Option<Ex> {
        if e.primitive() {
            return None;
        }
        // the fillers take the line as a one-binder λ; its points (L 0, L a) are taken from
        // the line as given, β-reduced when that is a λ (antt does not infer a λ in head position)
        let lam = self.eta_line(line, cx);
        if let Some((sq, x, y)) = named_square(e) {
            let sq = Ex::app(self.support_ex(sq.name, cx), filler_args(ann, lam));
            return Some(Ex::apply(sq, [Ex::Dim(Dim::Var(x)), Ex::Dim(Dim::Var(y))]));
        }
        Some(self.filled(line, &lam, ann, e, Dim::One, cx))
    }

    /// 'square' spelled out: hcom 0 → 'to' from L 0 with one contraction tube per face of 'e'
    /// (which see). 'to' is 1 for the square itself, a stage variable for a contraction.
    fn filled(&self, line: &Ex, lam: &Ex, ann: Option<&Ex>, e: &ITm, to: Dim, cx: &mut Cx) -> Ex {
        let a = cx.bind("a", LocalKind::Dim);
        let mut tubes: Vec<(Cof, String, Ex)> = Vec::new();
        for v in &e.vars() {
            for one in [false, true] {
                let face = e.restrict(v, one);
                let tube = self.contraction(line, lam, ann, &face, &a, cx);
                let d = if one { Dim::One } else { Dim::Zero };
                tubes.push((Cof::Eq(Dim::Var(v.clone()), d), a.clone(), tube));
            }
        }
        cx.pop(1);
        Ex::Hcom(Dim::Zero, to, Box::new(at_point(line, Dim::Zero)), tubes)
    }

    /// The tube of 'square' for a face whose restricted expression is 'e': a line in the fresh
    /// dimension 'a' from L 0 to e's rendering whose own face at each x = ε is, again, the
    /// contraction of e[x := ε]'s rendering (the property that makes adjacent tubes of
    /// 'filled' agree). Per rendering:
    ///   0 ↦ L 0;  1 ↦ L a;  y ↦ meet L y a;  ~ y ↦ rev_f L y a;
    ///   y ∧ z (Core's meet) ↦ kmeet L y z a;  y ∨ z (Core's join) ↦ kjoin L y z a — meet and
    ///   join run to stage a would NOT do: meet's y = 1 face at stage a is conn L a z, not
    ///   meet L z a, so Core.Everything gives each a contraction with exactly these faces;
    ///   the four named squares ↦ the same hcom run to a (Core's meet_ns, meet_nns, join_ns,
    ///   join_nns);  anything else ↦ its own 'filled', stopped at stage a (its tubes are these
    ///   contractions one variable down, so its faces are right by construction).
    fn contraction(
        &self,
        line: &Ex,
        lam: &Ex,
        ann: Option<&Ex>,
        e: &ITm,
        a: &str,
        cx: &mut Cx,
    ) -> Ex {
        let dim_a = Dim::Var(a.to_string());
        let named = |cx: &Cx, name: &'static str, dims: Vec<Dim>| -> Ex {
            let f = Ex::app(self.support_ex(name, cx), filler_args(ann, lam.clone()));
            Ex::apply(f, dims.into_iter().map(Ex::Dim))
        };
        match e {
            ITm::Zero => at_point(line, Dim::Zero),
            ITm::One => at_point(line, dim_a),
            ITm::Var(y) => named(cx, "meet", vec![Dim::Var(y.clone()), dim_a]),
            ITm::Neg(inner) if let ITm::Var(y) = &**inner => {
                named(cx, "rev_f", vec![Dim::Var(y.clone()), dim_a])
            }
            ITm::Min(p, q) | ITm::Max(p, q) if let (ITm::Var(y), ITm::Var(z)) = (&**p, &**q) => {
                let name = if matches!(e, ITm::Min(..)) {
                    "kmeet"
                } else {
                    "kjoin"
                };
                named(
                    cx,
                    name,
                    vec![Dim::Var(y.clone()), Dim::Var(z.clone()), dim_a],
                )
            }
            _ if let Some((sq, x, y)) = named_square(e) => {
                named(cx, sq.staged, vec![Dim::Var(x), Dim::Var(y), dim_a])
            }
            _ => self.filled(line, lam, ann, e, dim_a, cx),
        }
    }

    /// A line as a one-binder λ (η-expanded when it is not one already).
    fn eta_line(&self, l: &Ex, cx: &mut Cx) -> Ex {
        if let Ex::Lam(bs, _) = l
            && bs.len() == 1
        {
            return l.clone();
        }
        let k = cx.bind("k", LocalKind::Dim);
        let body = Ex::apply(l.clone(), [Ex::Dim(Dim::Var(k.clone()))]);
        cx.pop(1);
        Ex::lam(vec![LamB::Plain(k)], body)
    }

    /// The faces of a partial element: a list of (cofibration, term). 'default' is the
    /// cofibration the context says the element is defined on, used when the term is opaque
    /// (a variable, an unrecognized shape). A face that cannot hold is left out, so there may be
    /// fewer than Agda wrote, or none: Agda leaves 'i1 = i0' in elaborated implicit arguments, and
    /// antt refuses text under such a face (docs/kernel/cubical.md "Dead positions").
    pub fn faces(
        &self,
        t: &Term,
        default: Option<Cof>,
        cx: &mut Cx,
        m: &str,
    ) -> Option<Vec<(Cof, Ex)>> {
        let faces = self.sourced_faces(t, default, cx, m)?;
        Some(faces.into_iter().map(|(c, (e, _))| (c, e)).collect())
    }

    /// As 'faces', each value with the Agda term it was translated from (the term stands in
    /// the face's own context, which may bind a proof more than 'cx' does: look at its global
    /// names only). A face the emitter wrote itself, a hole, carries no term.
    pub fn sourced_faces(
        &self,
        t: &Term,
        default: Option<Cof>,
        cx: &mut Cx,
        m: &str,
    ) -> Option<Vec<(Cof, Sourced)>> {
        // (fold.rs) whatever is rendered from here on stands under a face
        self.fold.borrow_mut().under_face += 1;
        let out = self.faces_inner(t, default, cx, m);
        self.fold.borrow_mut().under_face -= 1;
        out
    }

    fn faces_inner(
        &self,
        t: &Term,
        default: Option<Cof>,
        cx: &mut Cx,
        m: &str,
    ) -> Option<Vec<(Cof, Sourced)>> {
        let translated =
            |t: &Term, cx: &mut Cx| -> Sourced { (self.term(t, cx, m), Some(Rc::new(t.clone()))) };
        // (a face that cannot hold is dropped BEFORE its value is translated: otherwise a hole in that
        // value is reported though the text has none)
        let each = |parts: Vec<(Cof, Term)>, cx: &mut Cx| -> Vec<(Cof, Sourced)> {
            (parts.into_iter().filter(|(c, _)| !c.is_bot()))
                .map(|(c, t)| (c, translated(&t, cx)))
                .collect()
        };
        let one = |c: Cof, t: &Term, cx: &mut Cx| each(vec![(c, t.clone())], cx);
        match t {
            Term::Def(f, args) if f.is(EMPTY) => Some(Vec::new()),
            Term::Def(f, args) if f.is(POR) && args.len() >= 6 => {
                // primPOr {ℓ} i j {A} u v
                let ci = self.cof(&args[1].value, cx);
                let cj = self.cof(&args[2].value, cx);
                let mut out = self.sourced_faces(&args[4].value, ci, cx, m)?;
                out.extend(self.sourced_faces(&args[5].value, cj, cx, m)?);
                Some(out)
            }
            Term::Def(f, args) => {
                if let Some(parts) = self.system_faces_terms(f, args, cx) {
                    return Some(each(parts, cx));
                }
                let default = default?;
                if self.is_face_function(f) && !default.is_bot() {
                    return Some(vec![(
                        default,
                        (
                            self.hole(format!(
                                "the system {} applied in a shape that could not be inlined",
                                f.text
                            )),
                            None,
                        ),
                    )]);
                }
                Some(one(default, t, cx))
            }
            // Agda's 'λ { _ → u }' / 'λ { (φ = i1) → u }': a pattern λ whose one clause binds
            // just the proof — the same partial element as 'λ o → u'
            Term::PatLam(clauses, pargs)
                if pargs.is_empty()
                    && let [cl] = clauses.as_slice()
                    && let Some(body) = &cl.body
                    && cl.pats.len() == 1
                    && cl.tel.len() <= 1 =>
            {
                for b in &cl.tel {
                    cx.push(b.name.clone(), LocalKind::Proof);
                }
                let out = match self.split_on_system(body, cx) {
                    Some(parts) => Some(each(parts, cx)),
                    None => default.map(|d| one(d, body, cx)),
                };
                cx.pop(cl.tel.len());
                out
            }
            // λ o → e : a partial element that binds the proof (which antt never names). If e
            // passes the proof to a system (λ o → Te o .snd, as Glue's arguments do), split e
            // over that system's faces; otherwise one face on the ambient cofibration.
            Term::Lam(_, _, body) => {
                cx.push("proof".into(), LocalKind::Proof);
                let out = match self.split_on_system(body, cx) {
                    Some(parts) => Some(each(parts, cx)),
                    None => default.map(|d| one(d, body, cx)),
                };
                cx.pop(1);
                out
            }
            _ => Some(one(default?, t, cx)),
        }
    }

    /// A term mentioning a system application (a face function applied) somewhere along its
    /// spine of arguments: the term under each of that system's faces, with the application
    /// replaced by the face's value. None if no system is found.
    fn split_on_system(&self, t: &Term, cx: &mut Cx) -> Option<Vec<(Cof, Term)>> {
        use crate::syntax::Arg;
        match t {
            Term::Def(f, args) if self.is_face_function(f) => self.system_faces_terms(f, args, cx),
            Term::Def(_, args) | Term::Var(_, args) | Term::Con(_, args) => {
                for (k, a) in args.iter().enumerate() {
                    if let Some(parts) = self.split_on_system(&a.value, cx) {
                        let rebuild = |v: Term| -> Term {
                            let mut args2 = args.clone();
                            args2[k] = Arg {
                                info: a.info,
                                value: Rc::new(v),
                            };
                            match t {
                                Term::Def(f, _) => Term::Def(f.clone(), args2),
                                Term::Var(x, _) => Term::Var(*x, args2),
                                Term::Con(c, _) => Term::Con(c.clone(), args2),
                                _ => unreachable!(),
                            }
                        };
                        return Some(parts.into_iter().map(|(c, v)| (c, rebuild(v))).collect());
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// If 'f' is defined by face clauses (patterns i0/i1 on interval arguments, the shape of a
    /// lifted system λ{ (i = i0) → … } or of Prelude's doubleComp-faces), the faces of 'f args',
    /// their values as Agda terms (substituted, β-reduced).
    pub fn system_faces_terms(
        &self,
        f: &crate::syntax::QName,
        args: &[crate::syntax::Arg<Rc<Term>>],
        cx: &mut Cx,
    ) -> Option<Vec<(Cof, Term)>> {
        let crate::syntax::Defn::Function(clauses) = &self.entry(f)?.defn else {
            return None;
        };
        let is_end = |c: &crate::syntax::QName| c.is(I0) || c.is(I1);
        let any_face = clauses.iter().any(|c| {
            c.pats
                .iter()
                .any(|p| matches!(&p.value, Pattern::Con(c, ps) if ps.is_empty() && is_end(c)))
        });
        if !any_face {
            return None;
        }
        let mut out = Vec::new();
        for cl in clauses {
            let Some(body) = &cl.body else { continue };
            // trailing patterns beyond the given arguments (the IsOne proof, typically) must
            // be variables or dots; they are bound to unknown
            if cl.pats[args.len().min(cl.pats.len())..]
                .iter()
                .any(|p| !matches!(p.value, Pattern::Var(_) | Pattern::Dot(_)))
            {
                return None;
            }
            let n = cl.tel.len();
            let mut sigma: Vec<Option<Rc<Term>>> = vec![None; n];
            let mut cof = Cof::top();
            let mut first = true;
            for (p, a) in cl.pats.iter().zip(args.iter()) {
                match &p.value {
                    Pattern::Var(x) => {
                        if *x < n {
                            sigma[*x] = Some(a.value.clone());
                        }
                    }
                    Pattern::Dot(_) => {}
                    Pattern::Con(c, ps) if ps.is_empty() && is_end(c) => {
                        let e = self.interval(&a.value, cx)?;
                        let face = if c.is(I0) { cof0(&e) } else { cof1(&e) };
                        cof = if first { face } else { Cof::and(cof, face) };
                        first = false;
                    }
                    _ => return None,
                }
            }
            // σ indexed by de Bruijn: unbound slots (an IsOne proof not supplied) become unknown
            let sigma: Vec<Rc<Term>> = sigma
                .into_iter()
                .map(|s| s.unwrap_or_else(|| Rc::new(Term::Unknown)))
                .collect();
            let reduced = db::subst(body, 0, &sigma);
            let applied = db::apply(&reduced, &args[cl.pats.len().min(args.len())..]);
            if first {
                // a clause with no face pattern in a face function: a catch-all; not a system
                return None;
            }
            out.push((cof, applied));
        }
        Some(out)
    }

    /// 'u : (k : I) → Partial φ A' as tubes binding k.
    pub fn tubes(
        &self,
        u: &Term,
        default: Option<ITm>,
        cx: &mut Cx,
        m: &str,
    ) -> Option<Vec<(Cof, String, Ex)>> {
        let (k, body): (String, Term) = match u {
            Term::Lam(_, x, body) => (
                cx.bind(if x == "_" { "k" } else { x }, LocalKind::Dim),
                (**body).clone(),
            ),
            other => {
                let k = cx.bind("k", LocalKind::Dim);
                let lifted = db::shift(other, 1, 0);
                let applied = db::apply(&lifted, &[vis(Rc::new(Term::Var(0, vec![])))]);
                (k, applied)
            }
        };
        let dflt = default.map(|e| cof1(&e));
        let fs = self.faces(&body, dflt, cx, m);
        cx.pop(1);
        Some(fs?.into_iter().map(|(c, e)| (c, k.clone(), e)).collect())
    }

    /// primTransp (λ j → T) φ a, by the idiom table; None when no Cartesian form applies.
    pub fn transp(&self, family: &Term, phi: &Term, a: &Term, cx: &mut Cx, m: &str) -> Option<Ex> {
        let phi = self.interval(phi, cx)?;
        // the body of the family under its binder j
        let body: Term = match family {
            Term::Lam(_, _, b) => (**b).clone(),
            other => db::apply(
                &db::shift(other, 1, 0),
                &[vis(Rc::new(Term::Var(0, vec![])))],
            ),
        };
        let jname = match family {
            Term::Lam(_, x, _) if x != "_" => x.clone(),
            _ => "j".into(),
        };
        let mk = |em: &Self, r: Dim, s: Dim, t: &Term, cx: &mut Cx| -> Ex {
            let j = cx.bind(&jname, LocalKind::Dim);
            let ty = em.term(t, cx, m);
            cx.pop(1);
            let cap = em.term(a, cx, m);
            Ex::Coe(r, s, j, Box::new(ty), Box::new(cap))
        };
        if phi == ITm::Zero {
            return Some(mk(self, Dim::Zero, Dim::One, &body, cx));
        }
        // transp A i1 a = a in Agda whatever A is (φ = i1 requires the transport to be
        // constant everywhere); Agda leaves 'transp (λ i → C (f (u (i ∨ i1)))) i1 x' in
        // elaborated implicit arguments, where the family need not be syntactically constant
        if phi == ITm::One {
            return Some(self.term(a, cx, m));
        }
        if !body.mentions(0) {
            // a constant line: transp (λ _ → A) φ a with φ = x or ~x
            return match &phi {
                ITm::Var(x) => Some(mk(self, Dim::Var(x.clone()), Dim::One, &body, cx)),
                ITm::Neg(e) => match &**e {
                    ITm::Var(x) => Some(mk(self, Dim::Zero, Dim::Var(x.clone()), &body, cx)),
                    _ => None,
                },
                _ => None,
            };
        }
        // the filler idioms: every j sits inside 'i ∨ j' (φ = i) or 'i ∧ j' (φ = ~i)
        // φ = i: the connection is ∨ and the coercion runs i → 1; φ = ~i: ∧, 0 → i
        let (ivar, op, forward): (String, &str, bool) = match &phi {
            ITm::Var(i) => (i.clone(), IMAX, true),
            ITm::Neg(e) => match &**e {
                ITm::Var(i) => (i.clone(), IMIN, false),
                _ => return None,
            },
            _ => return None,
        };
        let r_to_s = |i: String| {
            if forward {
                (Dim::Var(i), Dim::One)
            } else {
                (Dim::Zero, Dim::Var(i))
            }
        };
        // i's de Bruijn index in cx, then +1 under the family's binder
        let i_idx = cx.locals.iter().rev().position(|l| l.name == ivar)? + 1;
        if let Some(rewritten) = rewrite_connection(&body, op, i_idx, 0, false) {
            let (r, s) = r_to_s(ivar);
            return Some(mk(self, r, s, &rewritten, cx));
        }
        // the same with j reversed: T[i ∧ ~j] under φ = ~i runs from i (j=0) to 0 (j=1);
        // T[i ∨ ~j] under φ = i runs from 1 to i
        let rewritten = rewrite_connection(&body, op, i_idx, 0, true)?;
        let (r, s) = match &phi {
            ITm::Var(i) => (Dim::One, Dim::Var(i.clone())),
            _ => (Dim::Var(ivar.clone()), Dim::Zero),
        };
        Some(mk(self, r, s, &rewritten, cx))
    }
}

impl Emitter<'_> {
    /// Agda's equivalence (f , isEquiv-record with the contraction center-to-point) reshaped
    /// to the kernel's Equiv Σ (contraction point-to-center), inline:
    /// (e.0 , λ b. ((e.1.equiv-proof b).0 , λ x k. rev (λ k'. (e.1.equiv-proof b).1 x k') k))
    ///
    /// The binders are written around 'e', which was translated before they existed, so each
    /// is kept off every name 'e' mentions (an import is printed bare unless a binder in scope
    /// when it is printed shadows it).
    pub fn to_equiv(&self, e: Ex, cx: &mut Cx) -> Ex {
        // (this 'rev' reshapes the equivalence's contraction; it stands for no interval term of
        // the source, so it is not what the tag "filler" records)
        let had_filler = self.paths.borrow().contains("filler");
        let rev = self.support_ex("rev", cx);
        if !had_filler {
            self.paths.borrow_mut().remove("filler");
        }
        let mut bind = |suggestion: &str, kind: LocalKind| {
            let name = cx.fresh_but(suggestion, |n| e.mentions(n));
            cx.push(name.clone(), kind);
            name
        };
        let b = bind("b", LocalKind::Term(None));
        let x = bind("fib", LocalKind::Term(None));
        let k = bind("k", LocalKind::Dim);
        let k2 = bind("k'", LocalKind::Dim);
        cx.pop(4);
        // isEquiv's one field, spelled as the record's declaration spells it (--qualified-labels)
        let equiv_proof = self
            .fields
            .keys()
            .find(|f| f.is("Agda.Builtin.Cubical.Equiv.isEquiv.equiv-proof"))
            .map_or_else(|| "equiv-proof".to_string(), |f| self.field_local(f));
        let proof = |e: &Ex| {
            Ex::app(
                e.clone(),
                vec![
                    EArg::Proj("1".into()),
                    EArg::Proj(equiv_proof.clone()),
                    EArg::Ex(Ex::name(b.clone())),
                ],
            )
        };
        let center = Ex::app(proof(&e), vec![EArg::Proj("0".into())]);
        let contr = Ex::app(
            proof(&e),
            vec![
                EArg::Proj("1".into()),
                EArg::Ex(Ex::name(x.clone())),
                EArg::Ex(Ex::Dim(Dim::Var(k2.clone()))),
            ],
        );
        let reversed = Ex::apply(rev, [Ex::lam(vec![LamB::Plain(k2)], contr)]);
        let reversed = Ex::apply(reversed, [Ex::Dim(Dim::Var(k.clone()))]);
        Ex::Tuple(vec![
            Ex::app(e, vec![EArg::Proj("0".into())]),
            Ex::lam(
                vec![LamB::Plain(b)],
                Ex::Tuple(vec![
                    center,
                    Ex::lam(vec![LamB::Plain(x), LamB::Plain(k)], reversed),
                ]),
            ),
        ])
    }

    /// A system of the univalence shape: faces exactly {r = 0 ↦ u, r = 1 ↦ v} (or just r = 0);
    /// returns (r, u, v?).
    fn v_shape<T: Clone>(faces: &[(Cof, T)]) -> Option<(Dim, T, Option<T>)> {
        let at = |eps: Dim| {
            faces.iter().find_map(|(c, e)| match c {
                Cof::Eq(Dim::Var(v), d) | Cof::Eq(d, Dim::Var(v)) if *d == eps => {
                    Some((v.clone(), e.clone()))
                }
                _ => None,
            })
        };
        let (r0, u) = at(Dim::Zero)?;
        match faces.len() {
            1 => Some((Dim::Var(r0), u, None)),
            2 => {
                let (r1, v) = at(Dim::One)?;
                (r0 == r1).then_some((Dim::Var(r0), u, Some(v)))
            }
            _ => None,
        }
    }

    /// Is this face's equivalence, as Agda has it, the library's identity equivalence: an
    /// application of Cubical.Foundations.Equiv.Base.idEquiv? V makes the r = 1 side the base
    /// type with the identity; any other equivalence there is not V. The test reads the face's
    /// Agda term, so a definition that is merely called idEquiv, with another qualified name,
    /// is not taken for it however it is printed; nor is one with that very qualified name
    /// declared in a file of another name, such as Cubical.agda ('QName::is' asks the name's
    /// file too; a file that REPLACES the library's Cubical/Foundations/Equiv/Base.agda is, for
    /// this test, the library's). 'Te o .snd'
    /// over a system of pairs reaches here as the second projection of a literal pair
    /// (split_on_system), which is that pair's second component.
    fn is_id_equiv(&self, t: &Term) -> bool {
        match t {
            Term::Def(f, _) if f.is(ID_EQUIV) => true,
            // (the projection applied to the pair and to nothing more: the pair is its last
            // argument and its only visible one. 'q .snd x' arrives as 'snd {…} q x', and
            // 'q .snd {x}' as 'snd {…} q {x}': a function applied, not the pair's component)
            Term::Def(p, args) if p.is(SIGMA_SND) => match args.split_last() {
                Some((pair, parameters))
                    if pair.info.visibility == Visibility::Visible
                        && parameters
                            .iter()
                            .all(|a| a.info.visibility != Visibility::Visible) =>
                {
                    self.pair_component(&pair.value, 1)
                        .is_some_and(|e| self.is_id_equiv(&e))
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// The k-th component of a literal pair of Agda's built-in Σ, None for any other term.
    fn pair_component(&self, t: &Term, k: usize) -> Option<Rc<Term>> {
        let Term::Con(c, args) = t else {
            return None;
        };
        if !self.ctors.get(c).is_some_and(|(o, _)| self.is_sigma(o)) || args.len() < 2 {
            return None;
        }
        Some(args[args.len() - 2 + k].value.clone())
    }

    /// The univalence shape's r = 1 side must be (base , idEquiv base): check the faces that
    /// v_shape set aside. 'base' is the translated base type when known.
    fn r1_is_identity(
        &self,
        t1: Option<&Ex>,
        e1: Option<&Option<Rc<Term>>>,
        base: Option<&Ex>,
    ) -> bool {
        let type_ok = match (t1, base) {
            (None, _) => true,
            (Some(t), Some(b)) => crate::antt::show(t) == crate::antt::show(b),
            (Some(_), None) => true,
        };
        // (a face the emitter wrote itself, a hole, has no term and is not the identity)
        let equiv_ok = match e1 {
            None => true,
            Some(e) => e.as_deref().is_some_and(|t| self.is_id_equiv(t)),
        };
        type_ok && equiv_ok
    }

    fn component(e: &Ex, k: usize) -> Ex {
        match e {
            Ex::Tuple(xs) if xs.len() == 2 => xs[k].clone(),
            other => Ex::app(other.clone(), vec![EArg::Proj(k.to_string())]),
        }
    }

    /// Glue at the univalence shape → V. 'base' is Agda's A (the φ-everywhere type), 'te' the
    /// partial family of (T , e) pairs (Cubical.Core.Glue.Glue's argument) or 't' and 'e'
    /// separately (primGlue's).
    pub fn glue_type(
        &self,
        base: &Term,
        phi: &Term,
        te: Result<&Term, (&Term, &Term)>,
        cx: &mut Cx,
        m: &str,
    ) -> Ex {
        let phi_c = self.cof(phi, cx);
        let (faces_t, faces_e) = match te {
            Ok(te) => {
                let Some(fs) = self.sourced_faces(te, phi_c, cx, m) else {
                    return self.hole("Glue with a system of unrecognized shape");
                };
                let t: Vec<(Cof, Ex)> = fs
                    .iter()
                    .map(|(c, (e, _))| (c.clone(), Self::component(e, 0)))
                    .collect();
                let e: Vec<(Cof, Sourced)> = fs
                    .iter()
                    .map(|(c, (e, source))| {
                        let source = source.as_deref().and_then(|t| self.pair_component(t, 1));
                        (c.clone(), (Self::component(e, 1), source))
                    })
                    .collect();
                (t, e)
            }
            Err((t, e)) => {
                let Some(ft) = self.faces(t, phi_c.clone(), cx, m) else {
                    return self.hole("primGlue with a type system of unrecognized shape");
                };
                let Some(fe) = self.sourced_faces(e, phi_c, cx, m) else {
                    return self.hole("primGlue with an equivalence system of unrecognized shape");
                };
                (ft, fe)
            }
        };
        let (Some((r, t0, t1)), Some((r2, (e0, _), e1))) =
            (Self::v_shape(&faces_t), Self::v_shape(&faces_e))
        else {
            return self.hole("Glue along a cofibration other than the univalence shape (r = 0 [, r = 1]); V covers only that");
        };
        if r != r2 {
            return self.hole("Glue whose type and equivalence systems disagree");
        }
        let a = self.term(base, cx, m);
        if !self.r1_is_identity(t1.as_ref(), e1.as_ref().map(|(_, source)| source), Some(&a)) {
            return self.hole("Glue whose r = 1 side is not (A , idEquiv A): V's r = 1 side is the base with the identity, this would mean something else");
        }
        let eq = self.to_equiv(e0, cx);
        self.fired("glue");
        Ex::V(r, Box::new(t0), Box::new(a), Box::new(eq))
    }

    /// unglue at the univalence shape → vproj r g (toEquiv e0).
    pub fn unglue(&self, phi: &Term, e_sys: &Term, g: &Term, cx: &mut Cx, m: &str) -> Ex {
        let phi_c = self.cof(phi, cx);
        let Some(fe) = self.sourced_faces(e_sys, phi_c, cx, m) else {
            return self.hole("unglue with an equivalence system of unrecognized shape");
        };
        // (both unglue and prim^unglue hand us primGlue's {e} system: equivalences, not pairs)
        let Some((r, (e0, _), e1)) = Self::v_shape(&fe) else {
            return self.hole("unglue along a cofibration other than the univalence shape");
        };
        if !self.r1_is_identity(None, e1.as_ref().map(|(_, source)| source), None) {
            return self.hole("unglue whose r = 1 equivalence is not the identity (not V's shape)");
        }
        let gv = self.term(g, cx, m);
        let eq = self.to_equiv(e0, cx);
        self.fired("glue");
        Ex::Vproj(r, Box::new(gv), Box::new(eq))
    }

    /// glue at the univalence shape → vin r t0 a ('e_sys' is primGlue's {e}, checked for the
    /// identity on the r = 1 side like the type).
    pub fn glue(
        &self,
        phi: &Term,
        e_sys: &Term,
        t_sys: &Term,
        a: &Term,
        cx: &mut Cx,
        m: &str,
    ) -> Ex {
        let phi_c = self.cof(phi, cx);
        let Some(ft) = self.faces(t_sys, phi_c.clone(), cx, m) else {
            return self.hole("glue with a system of unrecognized shape");
        };
        let Some(fe) = self.sourced_faces(e_sys, phi_c, cx, m) else {
            return self.hole("glue with an equivalence system of unrecognized shape");
        };
        let Some((r, t0, t1)) = Self::v_shape(&ft) else {
            return self.hole("glue along a cofibration other than the univalence shape");
        };
        let Some((r2, _, e1)) = Self::v_shape(&fe) else {
            return self.hole("glue whose equivalence system is not of the univalence shape");
        };
        if r != r2 || t1.is_some() != e1.is_some() {
            return self.hole("glue whose type and equivalence systems disagree");
        }
        if !self.r1_is_identity(None, e1.as_ref().map(|(_, source)| source), None) {
            return self.hole("glue whose r = 1 equivalence is not the identity (not V's shape)");
        }
        let av = self.term(a, cx, m);
        self.fired("glue");
        Ex::Vin(r, Box::new(t0), Box::new(av))
    }
}

pub fn vis(t: Rc<Term>) -> crate::syntax::Arg<Rc<Term>> {
    crate::syntax::Arg {
        info: crate::syntax::ArgInfo {
            visibility: crate::syntax::Visibility::Visible,
            relevant: true,
            omega: true,
        },
        value: t,
    }
}

/// Replace every 'op (Var i) (Var j)' (either order; j = Var depth, i = Var i_idx+depth; with
/// 'neg_j', '~ (Var j)' in place of 'Var j') by 'Var j', failing if j occurs anywhere else.
fn rewrite_connection(t: &Term, op: &str, i_idx: usize, depth: usize, neg_j: bool) -> Option<Term> {
    use crate::syntax::Arg;
    let j = depth;
    let i = i_idx + depth;
    let is_var = |t: &Term, k: usize| {
        if neg_j && k == j {
            matches!(t, Term::Def(f, a) if f.is(INEG) && a.len() == 1 && matches!(&*a[0].value, Term::Var(x, b) if *x == k && b.is_empty()))
        } else {
            matches!(t, Term::Var(x, a) if *x == k && a.is_empty())
        }
    };
    let go_args = |args: &[Arg<Rc<Term>>], depth: usize| -> Option<Vec<Arg<Rc<Term>>>> {
        args.iter()
            .map(|a| {
                Some(Arg {
                    info: a.info,
                    value: Rc::new(rewrite_connection(&a.value, op, i_idx, depth, neg_j)?),
                })
            })
            .collect()
    };
    match t {
        Term::Def(f, args) if f.is(op) && args.len() == 2 => {
            let (a, b) = (&*args[0].value, &*args[1].value);
            if (is_var(a, i) && is_var(b, j)) || (is_var(a, j) && is_var(b, i)) {
                return Some(Term::Var(j, vec![]));
            }
            Some(Term::Def(f.clone(), go_args(args, depth)?))
        }
        Term::Var(x, args) => {
            if *x == j {
                return None;
            }
            Some(Term::Var(*x, go_args(args, depth)?))
        }
        Term::Con(c, args) => Some(Term::Con(c.clone(), go_args(args, depth)?)),
        Term::Def(f, args) => Some(Term::Def(f.clone(), go_args(args, depth)?)),
        Term::Meta(mm, args) => Some(Term::Meta(mm.clone(), go_args(args, depth)?)),
        Term::Lam(v, x, b) => Some(Term::Lam(
            *v,
            x.clone(),
            Rc::new(rewrite_connection(b, op, i_idx, depth + 1, neg_j)?),
        )),
        Term::Pi(a, x, b) => Some(Term::Pi(
            Arg {
                info: a.info,
                value: Rc::new(rewrite_connection(&a.value, op, i_idx, depth, neg_j)?),
            },
            x.clone(),
            Rc::new(rewrite_connection(b, op, i_idx, depth + 1, neg_j)?),
        )),
        Term::Sort(crate::syntax::Sort::Set(l)) => Some(Term::Sort(crate::syntax::Sort::Set(
            Rc::new(rewrite_connection(l, op, i_idx, depth, neg_j)?),
        ))),
        Term::Sort(crate::syntax::Sort::Prop(l)) => Some(Term::Sort(crate::syntax::Sort::Prop(
            Rc::new(rewrite_connection(l, op, i_idx, depth, neg_j)?),
        ))),
        Term::PatLam(..) => None,
        other => Some(other.clone()),
    }
}

/// The fillers' argument list: '{A = ty}' first when the type is known, then the line.
fn filler_args(ann: Option<&Ex>, line: Ex) -> Vec<EArg> {
    let mut v = Vec::new();
    if let Some(t) = ann {
        v.push(EArg::Imp("A".into(), t.clone()));
    }
    v.push(EArg::Ex(line));
    v
}

/// A line at a dimension: 'L d', or, when the line is a one-binder λ, its body at d — a
/// constant line is its point and '(λ k. t) d' would be a β-redex with a λ in head position,
/// which antt does not infer (the application is kept only when the substitution cannot be
/// done on this representation: Ex::subst_dim).
fn at_point(line: &Ex, d: Dim) -> Ex {
    if let Ex::Lam(bs, body) = line
        && bs.len() == 1
    {
        let LamB::Plain(k) = &bs[0];
        if is_plain_binder(k)
            && let Some(b) = body.subst_dim(k, &d)
        {
            return b;
        }
    }
    Ex::apply(line.clone(), [Ex::Dim(d)])
}

/// A λ binder that is one name (not a tuple pattern '(q , α)' the printer packs into the
/// binder text — 'mentions' cannot see through those, so such a λ is never read as a line).
fn is_plain_binder(k: &str) -> bool {
    !k.is_empty() && !k.contains(|c: char| c.is_whitespace() || "(),".contains(c))
}

/// 'λ k. C' with k not free in C: Some(C).
fn constant_line(line: &Ex) -> Option<Ex> {
    match line {
        Ex::Lam(bs, body) if bs.len() == 1 => {
            let LamB::Plain(k) = &bs[0];
            (is_plain_binder(k) && !body.mentions(k)).then(|| (**body).clone())
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::antt::show;
    use crate::names::Names;
    use std::collections::{HashMap, HashSet};

    fn v(x: &str) -> Box<ITm> {
        Box::new(ITm::Var(x.into()))
    }
    fn n(e: Box<ITm>) -> Box<ITm> {
        Box::new(ITm::Neg(e))
    }

    /// Render L at 'e' for a named line p, in a context binding the dimensions i, j and l.
    fn render(e: ITm) -> String {
        let lib = super::super::Library {
            entries: HashMap::new(),
            order: vec![],
        };
        let names = Names::new(vec![]);
        let em = Emitter::new(&lib, &names, false);
        let mut cx = Cx::new(HashSet::new());
        cx.push("p".into(), LocalKind::Term(None));
        cx.push("i".into(), LocalKind::Dim);
        cx.push("j".into(), LocalKind::Dim);
        cx.push("l".into(), LocalKind::Dim);
        let before = cx.locals.len();
        let out = em.at_interval(Ex::name("p"), &e.simplify(), &mut cx);
        assert_eq!(cx.locals.len(), before, "a fresh dimension was not popped");
        show(&out)
    }

    #[test]
    fn two_variable_shapes_take_the_named_fillers_in_the_right_order() {
        // ~i ∧ j and j ∧ ~i are both L (~i ∧ j) = meet_n L i j; likewise the other three shapes
        assert_eq!(render(ITm::Min(n(v("i")), v("j"))), "meet_n (λ k. p k) i j");
        assert_eq!(render(ITm::Min(v("j"), n(v("i")))), "meet_n (λ k. p k) i j");
        assert_eq!(render(ITm::Max(v("i"), n(v("j")))), "join_n (λ k. p k) j i");
        assert_eq!(
            render(ITm::Min(n(v("i")), n(v("j")))),
            "meet_nn (λ k. p k) i j"
        );
        assert_eq!(
            render(ITm::Max(n(v("j")), n(v("i")))),
            "join_nn (λ k. p k) j i"
        );
        // negation is pushed inward first: ~(i ∧ j) is ~i ∨ ~j
        assert_eq!(
            render(ITm::Neg(Box::new(ITm::Min(v("i"), v("j"))))),
            "join_nn (λ k. p k) i j"
        );
        // the primitives keep the one-variable fillers
        assert_eq!(render(ITm::Min(v("i"), v("j"))), "meet (λ k. p k) i j");
        assert_eq!(render(ITm::Neg(v("i"))), "rev (λ k. p k) i");
        assert_eq!(render(ITm::Var("i".into())), "p i");
    }

    #[test]
    fn three_variable_shapes_fill_along_a_fresh_dimension_with_two_variable_contractions() {
        // L (i ∧ (j ∨ l)): faces i = 0 ↦ L 0, i = 1 ↦ join L j l (contracted by kjoin),
        // j = 0 ↦ meet L i l (kmeet), j = 1 ↦ L i (meet L i a), l likewise
        let s = render(ITm::Min(v("i"), Box::new(ITm::Max(v("j"), v("l")))));
        assert_eq!(
            s,
            "hcom 0 1 (p 0) [ i = 0 ↦ a. p 0 | i = 1 ↦ a. kjoin (λ k. p k) j l a | j = 0 ↦ a. kmeet (λ k. p k) i l a | j = 1 ↦ a. meet (λ k. p k) i a | l = 0 ↦ a. kmeet (λ k. p k) i j a | l = 1 ↦ a. meet (λ k. p k) i a ]"
        );
        assert!(no_lambda_head(&s), "{s}");
        // L ((~i ∨ j) ∧ ~l): the named two-variable faces contract by their stage-a fillers —
        // i = 0 ↦ rev L l (rev_f), i = 1 ↦ L (j ∧ ~l) = meet_n L l j (meet_ns), j = 0 ↦
        // L (~i ∧ ~l) = meet_nn L i l (meet_nns), l = 0 ↦ L (~i ∨ j) = join_n L i j (join_ns),
        // l = 1 ↦ L 0
        let s = render(ITm::Min(Box::new(ITm::Max(n(v("i")), v("j"))), n(v("l"))));
        assert_eq!(
            s,
            "hcom 0 1 (p 0) [ i = 0 ↦ a. rev_f (λ k. p k) l a | i = 1 ↦ a. meet_ns (λ k. p k) l j a | j = 0 ↦ a. meet_nns (λ k. p k) i l a | j = 1 ↦ a. rev_f (λ k. p k) l a | l = 0 ↦ a. join_ns (λ k. p k) i j a | l = 1 ↦ a. p 0 ]"
        );
        // a two-variable face that is not a named shape contracts by its own hcom to stage a:
        // L (i ∨ (j ∧ ~j) ∨ l) at i = 0 is L ((j ∧ ~j) ∨ l)
        let s = render(ITm::Max(
            v("i"),
            Box::new(ITm::Max(Box::new(ITm::Min(v("j"), n(v("j")))), v("l"))),
        ));
        assert!(
            s.starts_with("hcom 0 1 (p 0) [ i = 0 ↦ a. hcom 0 a (p 0) ["),
            "{s}"
        );
        assert!(no_lambda_head(&s), "{s}");
    }

    /// An applied λ — '(λ k. …) d' — can only stand first in a tube body, as the cap, or
    /// parenthesized as an argument; as a filler's ARGUMENT the λ is fine.
    fn no_lambda_head(s: &str) -> bool {
        !s.contains(". (λ") && !s.contains("((λ") && !s.starts_with("(λ")
    }

    #[test]
    fn other_shapes_are_spelled_out_without_a_lambda_in_head_position() {
        // i ∨ ~i: both faces L 1 — tubes contract L 1 to L 0 along a, the cap is L 0, and every
        // point of the line is p applied, never (λ k. p k) applied
        let s = render(ITm::Max(v("i"), n(v("i"))));
        assert_eq!(s, "hcom 0 1 (p 0) [ i = 0 ↦ a. p a | i = 1 ↦ a. p a ]");
        assert!(no_lambda_head(&s), "{s}");
        // (i ∧ j) ∨ (~i ∧ ~j): faces i=0 ↦ rev L j, i=1 ↦ L j, j=0 ↦ rev L i, j=1 ↦ L i
        let s = render(ITm::Max(
            Box::new(ITm::Min(v("i"), v("j"))),
            Box::new(ITm::Min(n(v("i")), n(v("j")))),
        ));
        assert!(no_lambda_head(&s), "{s}");
        assert!(
            s.starts_with(
                "hcom 0 1 (p 0) [ i = 0 ↦ a. rev_f (λ k. p k) j a | i = 1 ↦ a. meet (λ k. p k) j a"
            ),
            "{s}"
        );
        // a face that is itself one variable met twice contracts by its own hcom to stage a
        let s = render(ITm::Max(Box::new(ITm::Min(v("i"), n(v("i")))), v("j")));
        assert!(s.contains("j = 0 ↦ a. hcom 0 a (p 0) ["), "{s}");
        assert!(no_lambda_head(&s), "{s}");
    }
}
