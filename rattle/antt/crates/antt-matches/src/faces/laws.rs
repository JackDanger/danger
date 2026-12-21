// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Law 2 on the model, where σ moves more than one end: two dimensions of Γ (an end for either, for both, the diagonal) and a
//! cofibration of Γ (a face, a disjunction, ⊤, ⊥). Each text goes through the model's reader and the whole crate, at the
//! open Γ and at the instance with σ written out in the text; where both are admitted, the base's TYPE and TERM at σ
//! are held to the instance's by conversion: both halves of the law. (One dimension, at its two ends:
//! `law_2_at_the_ends` in the model's own tests.)

use std::rc::Rc;

use crate::judge;
use crate::model::read::{Program, Serve};
use crate::model::{Face, M, Model, Val};
use crate::text::Function;
use crate::why::Ended;
use crate::{rec, tree};

const DECLARED: &str = "
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true false : Bool
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
Lp : Type 0
Lp = (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
Sq : Type 0
Sq = (i j : 𝕀) → ℕ [ ]
data D2 (s t : S¹) : Type 0 where
  d0 d1 : D2 s t
data EE (A : Type 0) (a : A) : A → Type 0 where
  rf : EE A a a
gid : ℕ → ℕ
gid x = x
gk : ℕ → ℕ
gk x = zero
data D (T : Type 0) : ℕ → T → T → Type 0 where
  d0 : (t : T) → D T zero t t
  dk : (a : ℕ) (b d : T) → D T a b d → D T a b d
data D1 (T : Type 0) : ℕ → T → Type 0 where
  e0 : (t : T) → D1 T zero t
  e1 : (a : ℕ) (b : T) → D1 T a b → D1 T a b
data Dg (g : ℕ → ℕ) : ℕ → ℕ → Type 0 where
  g0 : Dg g zero zero
  g1 : (a b : ℕ) → Dg g a (g b) → Dg g a (g b)
data V0 (A : Type 0) : ℕ → Type 0 where
  vn : V0 A zero
  vc : (k : ℕ) → A → V0 A k → V0 A (suc k)
data Z : ℕ → Type 0 where
  zz : Z zero
  zs : (m : ℕ) → Z (suc m)
data Zt (T : Type 0) : ℕ → T → Type 0 where
  zt0 : (t : T) → Zt T zero t
  zt1 : (m : ℕ) (t : T) → Zt T (suc m) t
data Y (T : Type 0) : ℕ → T → Type 0 where
  y0 : (a : ℕ) (b : T) → Y T a b
  y1 : (a : ℕ) (b : T) → Y T a b → Y T a b
Qn : Type 0
Qn = (i : 𝕀) → ℕ [ ]
data C : Type 0 where
  pt : ℕ → C
  node : C → C
  seg : (n : ℕ) (j : 𝕀) → C [ j = 0 ↦ pt n | j = 1 ↦ pt n ]
data Cp (s : S¹) : Type 0 where
  cpt : ℕ → Cp s
  cnode : Cp s → Cp s
  cseg : (n : ℕ) (j : 𝕀) → Cp s [ j = 0 ↦ cpt n | j = 1 ↦ cpt n ]
";

/// A face, as σ puts it for a cofibration variable: written in the text, and made as a value.
#[derive(Clone)]
enum F {
    /// `r = s`, each an end or a variable of Γ.
    Eq(&'static str, &'static str),
    Or(Vec<F>),
}

impl F {
    fn text(&self) -> String {
        match self {
            F::Eq(r, s) => format!("({r} = {s})"),
            F::Or(all) => {
                let all: Vec<String> = all.iter().map(F::text).collect();
                format!("({})", all.join(" ∨ "))
            }
        }
    }

    fn face(&self, m: &mut Model, dim: &dyn Fn(&mut Model, &str) -> Val) -> Face {
        match self {
            F::Eq(r, s) => {
                let (r, s) = (dim(m, r), dim(m, s));
                m.face_eq(r, s)
            }
            F::Or(all) => {
                let all: Vec<Face> = all.iter().map(|f| f.face(m, dim)).collect();
                m.face_or(&all)
            }
        }
    }
}

/// What σ puts for a variable of Γ.
#[derive(Clone)]
enum Put {
    /// An end, or another variable of Γ.
    Dim(&'static str),
    Face(F),
    /// A closed term, or a closed type, as the text writes it.
    Term(&'static str),
}

fn read(p: &mut Program, text: &str) -> Result<(), String> {
    let serve: Serve = Rc::new(rec::serve);
    let mut compile = |m: &mut Model, f: &Function<M>| {
        tree::compile(m, f).map_err(|ended| match ended {
            Ended::Stopped(_) => "stopped".to_owned(),
            Ended::Refused(failed) => format!("refused: {}", failed.into_parts().0.name()),
        })
    };
    p.read(text, &serve, &mut compile)
}

fn under(gamma: &[(&str, &str)], decl: &str) -> String {
    if gamma.is_empty() {
        return format!("{decl}\n");
    }
    let binders: Vec<String> = (gamma.iter())
        .map(|(x, ty)| format!("({x} : {ty})"))
        .collect();
    let indented: String = decl.lines().map(|l| format!("  {l}\n")).collect();
    format!("mod _ {} where\n{indented}", binders.join(" "))
}

/// `decl` is a signature with its clauses, `@` for the function's name, over Γ = `gamma`. What was said of the base; and
/// of the instance at σ, with, where both are admitted, whether the base's type and term at σ convert with the instance's.
/// What σ does not name stays a variable of Γ, at the instance too.
fn law_2(
    gamma: &[(&'static str, &'static str)],
    decl: &str,
    sigma: &[(&'static str, Put)],
) -> (Result<(), String>, Result<bool, String>) {
    let mut p = Program::new();
    read(&mut p, DECLARED).expect("the declarations are read");
    let said = read(&mut p, &under(gamma, &decl.replace('@', "fb")));
    let of_the_base: Vec<_> = (gamma.iter())
        .map(|(x, _)| (*x, p.outer(x).expect("a variable of Γ")))
        .collect();
    // σ, written out
    let mut text = decl.replace('@', "fi");
    for (x, put) in sigma {
        text = text.replace(
            x,
            &match put {
                Put::Dim(r) => (*r).to_owned(),
                Put::Face(face) => face.text(),
                Put::Term(t) => format!("({t})"),
            },
        );
    }
    let left: Vec<(&str, &str)> = (gamma.iter())
        .filter(|(x, _)| !sigma.iter().any(|(y, _)| x == y))
        .copied()
        .collect();
    let instance = read(&mut p, &under(&left, &text));
    let kept = instance.map(|()| {
        if said.is_err() {
            return true; // no law is owed
        }
        // The instance's module has bound what is left of Γ anew: σ puts those variables for the base's.
        let anew: Vec<_> = (left.iter())
            .map(|(x, _)| (*x, p.outer(x).expect("a variable of Γ")))
            .collect();
        let dim = |m: &mut Model, r: &str| match r {
            "0" => m.end(false),
            "1" => m.end(true),
            x => {
                let (_, var) = anew.iter().find(|(y, _)| *y == x).expect("it is left");
                m.var_value(*var)
            }
        };
        let values: Vec<_> = (of_the_base.iter())
            .map(|(x, var)| {
                let value = match sigma.iter().find(|(y, _)| y == x) {
                    Some((_, Put::Dim(r))) => dim(&mut p.m, r),
                    Some((_, Put::Face(face))) => {
                        let face = face.face(&mut p.m, &dim);
                        p.m.face_value(face)
                    }
                    Some((_, Put::Term(t))) => p.term(t, None).expect("σ's term is read"),
                    None => dim(&mut p.m, x),
                };
                (*var, value)
            })
            .collect();
        let ok = |answer: crate::sem::Ask<Val>| answer.unwrap_or_else(|_| panic!("a stop"));
        let (ty, value) = (p.ty("fb").unwrap(), p.value("fb").unwrap());
        let (ty, value) = (
            ok(p.m.instance(ty, &values)),
            ok(p.m.instance(value, &values)),
        );
        let (its_ty, its_value) = (p.ty("fi").unwrap(), p.value("fi").unwrap());
        let types = judge::types_convert(&mut p.m, ty, its_ty);
        let terms = judge::converts(&mut p.m, value, its_value, its_ty);
        types.unwrap_or_else(|_| panic!("a stop")).is_ok()
            && terms.unwrap_or_else(|_| panic!("a stop")).is_ok()
    });
    (said, kept)
}

const TWO: &[(&str, &str)] = &[("oi", "𝕀"), ("oj", "𝕀")];

/// Every σ on two dimensions that puts an end or the other dimension for one or both.
fn on_two_dimensions() -> Vec<Vec<(&'static str, Put)>> {
    let mut all = Vec::new();
    for end in ["0", "1"] {
        all.push(vec![("oi", Put::Dim(end))]);
        all.push(vec![("oj", Put::Dim(end))]);
        for other in ["0", "1"] {
            all.push(vec![("oi", Put::Dim(end)), ("oj", Put::Dim(other))]);
        }
    }
    // the diagonal
    all.push(vec![("oi", Put::Dim("oj"))]);
    all
}

fn kept_at_each(
    gamma: &[(&'static str, &'static str)],
    decl: &str,
    all: &[Vec<(&'static str, Put)>],
) {
    for sigma in all {
        let names: Vec<String> = (sigma.iter())
            .map(|(x, put)| match put {
                Put::Dim(r) => format!("{x} := {r}"),
                Put::Face(face) => format!("{x} := {}", face.text()),
                Put::Term(t) => format!("{x} := {t}"),
            })
            .collect();
        assert_eq!(
            law_2(gamma, decl, sigma),
            (Ok(()), Ok(true)),
            "at {}",
            names.join(", ")
        );
    }
}

#[test]
fn two_dimensions_of_gamma_in_a_body_a_parameter_and_an_index() {
    let all = on_two_dimensions();
    // at a leaf, and under a cube
    kept_at_each(
        TWO,
        "@ : (b : Bool) (q : Sq) → ℕ\n@ true q = q oi oj\n@ false q = q oj oi",
        &all,
    );
    kept_at_each(
        TWO,
        "@ : (x : S¹) (q : Sq) → ℕ\n@ base q = q oi oj\n@ (loop k) q = q oi oj",
        &all,
    );
    // beside a call
    kept_at_each(
        TWO,
        "@ : (n : ℕ) (q : Sq) → ℕ\n@ zero q = q oi oj\n@ (suc n) q = @ n q",
        &all,
    );
    // two parameters, each of which computes on one of the two
    kept_at_each(
        TWO,
        "@ : (p : Lp) → D2 (p oi) (p oj) → ℕ\n@ p d0 = zero\n@ p d1 = suc zero",
        &all,
    );
    // an index, solved by Binder
    kept_at_each(
        TWO,
        "@ : (q : Sq) (n : ℕ) (e : EE ℕ n (q oi oj)) → ℕ\n@ q n rf = zero",
        &all,
    );
}

/// That the comparison is no empty one: the base at the diagonal does not convert with another function's instance.
#[test]
fn the_comparison_can_say_no() {
    let decl = "@ : (b : Bool) (q : Sq) → ℕ\n@ true q = q oi oj\n@ false q = zero";
    let mut p = Program::new();
    read(&mut p, DECLARED).unwrap();
    read(&mut p, &under(TWO, &decl.replace('@', "fb"))).unwrap();
    let (oi, oj) = (p.outer("oi").unwrap(), p.outer("oj").unwrap());
    read(
        &mut p,
        &decl
            .replace('@', "fi")
            .replace("oi", "0")
            .replace("oj", "1"),
    )
    .unwrap();
    let (base, other, ty) = (
        p.value("fb").unwrap(),
        p.value("fi").unwrap(),
        p.ty("fi").unwrap(),
    );
    for (ends, same) in [((false, true), true), ((true, false), false)] {
        let sigma = [(oi, p.m.end(ends.0)), (oj, p.m.end(ends.1))];
        let at =
            p.m.instance(base, &sigma)
                .unwrap_or_else(|_| panic!("a stop"));
        let answer = judge::converts(&mut p.m, at, other, ty).unwrap_or_else(|_| panic!("a stop"));
        assert_eq!(answer.is_ok(), same);
    }
}

const WITH_A_COFIBRATION: &[(&str, &str)] = &[("oi", "𝕀"), ("oj", "𝕀"), ("oφ", "𝔽")];

/// A face, a disjunction, ⊤ and ⊥ for a cofibration of Γ.
fn on_the_cofibration() -> Vec<Vec<(&'static str, Put)>> {
    let faces = [
        F::Eq("oi", "0"),
        F::Eq("oi", "oj"),
        F::Or(vec![F::Eq("oi", "0"), F::Eq("oj", "1")]),
        F::Eq("0", "0"),
        F::Eq("0", "1"),
    ];
    faces
        .into_iter()
        .map(|face| vec![("oφ", Put::Face(face))])
        .collect()
}

#[test]
fn a_cofibration_of_gamma_in_the_type_of_an_entry_that_stays() {
    // s stays (15.2): its type is a pretype, and lives before b
    let all = on_the_cofibration();
    let decl = "@ : (b : Bool) (s : ℕ [ oφ ↦ zero ]) → ℕ\n@ true s = zero\n@ false s = suc zero";
    kept_at_each(WITH_A_COFIBRATION, decl, &all);
}

/// 3.8, 15.6: a hypothesis that the match would bring in is refused whatever its face is.
#[test]
fn a_hypothesis_at_a_cofibration_of_gamma_is_refused_at_the_base_and_at_each_instance() {
    let decl = "@ : (b : Bool) → [ oφ ] → ℕ\n@ true = zero\n@ false = suc zero";
    let refused = || "refused: NotDesigned".to_owned();
    for sigma in on_the_cofibration() {
        let (base, instance) = law_2(WITH_A_COFIBRATION, decl, &sigma);
        assert_eq!((base, instance), (Err(refused()), Err(refused())));
    }
}

// ---- 6.3's copy at a recursion node, and 11.8's order, at a type and at a function of Γ

/// The texts at `oT : Type 0` of Γ. In each but the last an equation stands at oT.
const AT_A_TYPE_OF_GAMMA: &[&str] = &[
    // 6.3: y's indices are no variables, so the node puts equations, and each is solved at a copy of Σ
    "@ : (c : ℕ) (j : oT) → D oT (suc c) j j → ℕ\n@ c j (dk a b d r) = suc (@ c j r)",
    "@ : (c : ℕ) (j : oT) → D1 oT (suc c) j → ℕ\n@ c j (e1 a b r) = suc (@ c j r)",
    "@ : (c : ℕ) (j l : oT) → D oT (suc c) j l → ℕ\n@ c j l (dk a b d r) = suc (@ c j l r)",
    // with an entry typed over the copies before y, and after it
    "@ : (c : ℕ) (j : oT) (x : D1 oT c j) → D1 oT (suc c) j → ℕ\n@ c j x (e1 a b r) = suc (@ c j x r)",
    "@ : (c : ℕ) (j : oT) → D1 oT (suc c) j → D1 oT c j → ℕ\n@ c j (e1 a b r) x = suc (@ c j r x)",
    // 11.8's order: an entry of Σ has its place in a LATER column than y's
    "@ : (n : ℕ) (e : oT) (w : V0 ℕ n) (z : Zt oT n e) → ℕ\n@ n e w (zt0 t) = zero\n@ n e (vc p a vn) (zt1 m t) = zero\n@ n e (vc p a (vc q b u)) (zt1 m t) = suc (@ p t (vc q b u) (zt1 q t))",
    "@ : (n : ℕ) (e : oT) (y : Y oT n e) (z : Zt oT n e) → ℕ\n@ n e y (zt0 t) = zero\n@ n e (y0 a b) (zt1 m t) = m\n@ n e (y1 a b r) (zt1 m t) = suc (@ (suc m) t r (zt1 m t))",
    "@ : (n : ℕ) (w : V0 oT n) (z : Z n) → ℕ\n@ n w zz = zero\n@ n (vc p a vn) (zs m) = zero\n@ n (vc p a (vc q b t)) (zs m) = suc (@ p (vc q b t) (zs q))",
];

#[test]
fn the_copy_at_a_node_and_the_order_of_a_calls_columns_at_a_type_of_gamma() {
    let gamma: &[(&str, &str)] = &[("oT", "Type 0")];
    for decl in AT_A_TYPE_OF_GAMMA {
        for ty in ["ℕ", "Bool", "ℕ → ℕ"] {
            let said = law_2(gamma, decl, &[("oT", Put::Term(ty))]);
            assert_eq!(said, (Ok(()), Ok(true)), "oT := {ty} in {decl}");
        }
    }
}

/// Where σ makes an equation's type a record type, the verdict and the term are kept: at a type with no head form only Field
/// and Binder can have fired, and at the record type they fire again, with the same premises (7.0). It is no exception of 1.4's.
#[test]
fn at_a_record_type_for_a_type_of_gamma_the_verdict_and_the_term_are_kept() {
    let gamma: &[(&str, &str)] = &[("oT", "Type 0")];
    for decl in AT_A_TYPE_OF_GAMMA {
        let said = law_2(gamma, decl, &[("oT", Put::Term("ℕ × ℕ"))]);
        assert_eq!(said, (Ok(()), Ok(true)), "{decl}");
    }
}

#[test]
fn the_copy_at_a_node_at_a_function_of_gamma() {
    let gamma: &[(&str, &str)] = &[("og", "ℕ → ℕ")];
    // og stands in the DECLARATION's index: the field b is under it, and j is solved by `og b`
    let declared = "@ : (c j : ℕ) → Dg og (suc c) j → ℕ\n@ c j (g1 a b r) = suc (@ c j r)";
    // og stands in a later argument's index, which no equation reads
    let later =
        "@ : (n : ℕ) (w : V0 ℕ (og n)) (z : Z n) → ℕ\n@ n w zz = zero\n@ n w (zs m) = suc zero";
    for decl in [declared, later] {
        for g in ["gid", "gk"] {
            let said = law_2(gamma, decl, &[("og", Put::Term(g))]);
            assert_eq!(said, (Ok(()), Ok(true)), "og := {g} in {decl}");
        }
    }
    // og stands in the SIGNATURE's index: a neutral is no leaf that 11.5 can name: refused at the base, and no law is owed
    let signature = "@ : (c j : ℕ) → D1 ℕ (suc c) (og j) → ℕ\n@ c j (e1 a b r) = suc (@ c j r)";
    let (base, _) = law_2(gamma, signature, &[("og", Put::Term("gid"))]);
    assert_eq!(base, Err("refused: IndexLeaf".to_owned()));
}

// ---- 11.3's pool, beneath one and two splits at higher inductive types, at two dimensions of Γ

#[test]
fn the_pool_at_two_dimensions_of_gamma() {
    let all = on_two_dimensions();
    // in the bodies, beneath two circles
    kept_at_each(
        TWO,
        "@ : S¹ → S¹ → Sq → C → ℕ\n@ base base q (pt n) = q oi oj\n@ base base q (node c) = @ base base q c\n@ base base q (seg n j) = q oi oj\n@ base (loop l) q (pt n) = q oi oj\n@ base (loop l) q (node c) = @ base (loop l) q c\n@ base (loop l) q (seg n j) = q oi oj\n@ (loop k) base q (pt n) = q oi oj\n@ (loop k) base q (node c) = @ (loop k) base q c\n@ (loop k) base q (seg n j) = q oi oj\n@ (loop k) (loop l) q (pt n) = q oi oj\n@ (loop k) (loop l) q (node c) = @ (loop k) (loop l) q c\n@ (loop k) (loop l) q (seg n j) = q oi oj",
        &all,
    );
    // in the parameter of y's type, and of a later argument's
    kept_at_each(
        TWO,
        "@ : S¹ → (p : Lp) → Cp (p oi) → Cp (p oj) → ℕ\n@ base p (cpt n) d = n\n@ base p (cnode c) d = @ base p c d\n@ base p (cseg n j) d = n\n@ (loop k) p (cpt n) d = n\n@ (loop k) p (cnode c) d = @ (loop k) p c d\n@ (loop k) p (cseg n j) d = n",
        &all,
    );
    // (A third shape, in which every call writes `q oi oj` at an argument between the splits and y, is kept on the real judge.
    // The model's reader does not read that call: "applied to too much".)
}
