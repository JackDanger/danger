// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The built-in definitions (`docs/kernel/universe.md`), written as s-expressions ([`crate::sexp`]). A session takes them unchecked,
//! under the first ids; tests of antt-core have each kernel type them.
//!
//! `Fiber`, `IsContr` and `Equiv` give names to what the V type's rule fixes. Each kernel has its own text of these three, by which
//! it checks, and those tests hold it to this one.
//!
//! `hcom:V`, `coe:V/along`, `coe:V/across` and `hcom:composite` state the right-hand sides of the universe's Kan rules, each at a
//! subtype that gives the rule's boundary. No kernel computes by them; the export lists them. Their names contain `:`, which the
//! text format cannot lex.

use crate::Globals;
use crate::syntax::DefId;

/// Handles of the prelude's definitions.
#[derive(Clone, Debug)]
pub struct Prelude {
    /// `Fiber {α} (A B : Type α) (f : A → B) (b : B) : Type α = {0 : A; 1 : Path B (f 0) b}`
    pub fiber: DefId,
    /// `IsContr {α} (C : Type α) : Type α = {0 : C; 1 : (c : C) → Path C c 0}` — the contraction
    /// points TO the center (App. B p.163).
    pub is_contr: DefId,
    /// `Equiv {α} (A B : Type α) : Type α = {0 : A → B; 1 : (b : B) → IsContr (Fiber A B 0 b)}`
    pub equiv: DefId,
}

/// The names of the prelude's shape definitions, in `DEFS`' order. They live in the built-in
/// module `Prim` like every builtin: a front end shows them unqualified and lets a file's own
/// `Fiber` shadow them, `Prim.Fiber` reaching the kernel's regardless; to the kernel they are
/// three definition names like any other, which a user's bare `Fiber` does not collide with.
pub const NAMES: &[&str] = &["Prim.Fiber", "Prim.IsContr", "Prim.Equiv"];

/// How many definitions are built in. They have the first ids.
pub const BUILT_IN: u32 = DEFS.len() as u32;

/// (name, level parameters, type, body) in [`crate::sexp`] notation, in dependency order. The
/// shapes come first; then the Kan rules' right-hand sides (`universe.md`, "How the rules are
/// implemented"), whose names contain `:` so that no front end can write them. Each Kan term is
/// a closed function of its rule's data: dimensions, the types, the equivalence, and — for a
/// composition — ONE cofibration `φ` with ONE partial element `N : (y : 𝕀) → [y = r ∨ φ] → T`
/// standing for the cap (`N r *`) and every tube (`N y *` under `φ`), so that tube–cap
/// agreement holds syntactically and the kernel's own `hcom` rule admits the body for an
/// arbitrary `N`. Each result type is the cubical SUBTYPE stating the rule's own boundary
/// (`… ≡ N s` under `φ ∨ r = s` for a composition, `… ≡ u` under `r = s` for a coercion), so
/// admitting the term checks not only that it inhabits the right type but that it is a
/// composition / coercion structure there; the bodies are `in_s` of the construction.
const DEFS: &[(&str, &[&str], &str, &str)] = &[
    (
        "Prim.Fiber",
        &["α"],
        "(Pi A (Type α) (Pi B (Type α) (Pi f (-> A B) (Pi b B (Type α)))))",
        "(lam A B f b (Sg (0 A) (1 (Path B (f 0) b))))",
    ),
    (
        "Prim.IsContr",
        &["α"],
        "(Pi C (Type α) (Type α))",
        "(lam C (Sg (0 C) (1 (Pi c C (Path C c 0)))))",
    ),
    (
        "Prim.Equiv",
        &["α"],
        "(Pi A (Type α) (Pi B (Type α) (Type α)))",
        "(lam A B (Sg (0 (-> A B)) (1 (Pi b B ((def Prim.IsContr α) ((def Prim.Fiber α) A B 0 b))))))",
    ),
    // hcom r⇝s (V x A B e) [φ ↦ y.N y] (N r)  =
    //   vin x A B e (O s) (hcom r⇝s B [φ ↦ y. vproj (N y) | x=0 ↦ y. e.0 (O y) | x=1 ↦ y. hcom r⇝y B [φ ↦ N] (N r)] (vproj (N r)))
    //   with O y := hcom r⇝y A [φ ↦ N] (N r) under x = 0            (Mörtberg §5.1.1; App. B p.163 H̃)
    (
        "hcom:V",
        &["α"],
        "(Pi x I (Pi A (Pi _ (Prf (= x i0)) (Type α)) (Pi B (Type α) \
           (Pi e (Pi _ (Prf (= x i0)) ((def Prim.Equiv α) (A *) B)) \
           (Pi r I (Pi s I (Pi φ F \
           (Pi N (Pi y I (Pi _ (Prf (or (= y r) φ)) (V x (A *) B (e *)))) \
             (Sub (V x (A *) B (e *)) (or (= r s) φ) ((N s) *))))))))))",
        "(ilam x (lam A B e (ilam r (ilam s (clam φ (lam N \
           (let O (Pi _ (Prf (= x i0)) (Pi y I (A *))) \
                  (lam* (= x i0) (ilam y (hcom r y (A *) ((N r) *) (φ z ((N z) *))))) \
           (in_s (vin x (A *) B (e *) ((O *) s) \
                  (hcom r s B (vproj x (A *) B (e *) ((N r) *)) \
                     (φ y (vproj x (A *) B (e *) ((N y) *))) \
                     ((= x i0) y ((. (e *) 0) ((O *) y))) \
                     ((= x i1) y (hcom r y B ((N r) *) (φ z ((N z) *))))))))))))))",
    ),
    // coe r⇝s (x. V x A (B x) e) u  along the V dimension (universe.md "Coercion at V", written out
    // from redtt Val.ml:738-819; App. B p.163's letters):
    //   N := coe r⇝s (x.B) (vproj r u e);  under s=0: F := Fiber e.0 N, C := e.1 N,
    //   O := hcom 1⇝0 F [r=0 ↦ y. (C.1 (u, λ_.N)) @ y | r=1 ↦ _. C.0] (C.0);
    //   P := hcom 1⇝s B[s] [r=0 ↦ _.N | r=s ↦ _.N | s=0 ↦ y. O.1 @ y] N;   result vin s A B[s] e (O.0) P
    (
        "coe:V/along",
        &["α"],
        "(Pi A (Type α) (Pi B (Pi _ I (Type α)) (Pi e ((def Prim.Equiv α) A (B i0)) \
           (Pi r I (Pi s I (Pi u (V r A (B r) e) (Sub (V s A (B s) e) (= r s) u)))))))",
        "(lam A B e (ilam r (ilam s (lam u \
           (let N (B s) (coe r s (z (B z)) (vproj r A (B r) e u)) \
           (let O (Pi _ (Prf (= s i0)) (Sg (0 A) (1 (Path (B i0) ((. e 0) 0) N)))) \
                  (lam* (= s i0) \
                    (let C ((def Prim.IsContr α) (Sg (0 A) (1 (Path (B i0) ((. e 0) 0) N)))) ((. e 1) N) \
                    (hcom i1 i0 (Sg (0 A) (1 (Path (B i0) ((. e 0) 0) N))) (. C 0) \
                       ((= r i0) y (@ ((. C 1) (rec (0 u) (1 (plam _ N)))) y)) \
                       ((= r i1) y (. C 0))))) \
           (in_s (vin s A (B s) e (. (O *) 0) \
                  (hcom i1 s (B s) N \
                     ((= r i0) y N) \
                     ((= r s) y N) \
                     ((= s i0) y (@ (. (O *) 1) y)))))))))))",
    ),
    // coe r⇝s (z. V x (A z) (B z) (e z)) u  across (z ≠ x):
    //   vin x (A s) (B s) (e s) (coe r⇝s (z.A z) u) (com r⇝s (z.B z) [x=0 ↦ z. (e z).0 (coe r⇝z A u) | x=1 ↦ z. coe r⇝z B u] (vproj x u (e r)))
    (
        "coe:V/across",
        &["α"],
        "(Pi x I (Pi A (Pi _ (Prf (= x i0)) (Pi _ I (Type α))) (Pi B (Pi _ I (Type α)) \
           (Pi e (Pi _ (Prf (= x i0)) (Pi z I ((def Prim.Equiv α) ((A *) z) (B z)))) \
           (Pi r I (Pi s I (Pi u (V x ((A *) r) (B r) ((e *) r)) \
             (Sub (V x ((A *) s) (B s) ((e *) s)) (= r s) u))))))))",
        "(ilam x (lam A B e (ilam r (ilam s (lam u \
           (in_s (vin x ((A *) s) (B s) ((e *) s) (coe r s (z ((A *) z)) u) \
                  (hcom r s (B s) (coe r s (z (B z)) (vproj x ((A *) r) (B r) ((e *) r) u)) \
                     ((= x i0) z (coe z s (w (B w)) ((. ((e *) z) 0) (coe r z (w ((A *) w)) u)))) \
                     ((= x i1) z (coe z s (w (B w)) (coe r z (w (B w)) u)))))))))))",
    ),
    // hcom r⇝r' F [ψ ↦ y.N y] (N r)  at the formal composite  F = hcom s⇝s' (Type) [φ ↦ z.H z] (H s)
    // (App. B p.164; Mörtberg §5.2.1):
    //   P y := hcom r⇝y (H s') [ψ ↦ N] (N r)  under φ
    //   Q   := hcom r⇝r' (H s) [ψ ↦ y. cap (N y) | φ ↦ y. coe s'⇝s (z.H z) (P y) | s=s' ↦ y. hcom r⇝y (H s) [ψ ↦ N] (N r)] (cap (N r))
    //   result box s⇝s' (H s) [φ ↦ (z.H z) P r'] Q
    (
        "hcom:composite",
        &["α"],
        "(Pi s I (Pi s' I (Pi φ F (Pi H (Pi z I (Pi _ (Prf (or (= z s) φ)) (Type α))) \
           (Pi r I (Pi r' I (Pi ψ F \
           (Pi N (Pi y I (Pi _ (Prf (or (= y r) ψ)) (hcom s s' (Type α) ((H s) *) (φ z ((H z) *))))) \
             (Sub (hcom s s' (Type α) ((H s) *) (φ z ((H z) *))) (or (= r r') ψ) ((N r') *))))))))))",
        "(ilam s (ilam s' (clam φ (lam H (ilam r (ilam r' (clam ψ (lam N \
           (let P (Pi _ (Prf φ) (Pi y I ((H s') *))) \
                  (lam* φ (ilam y (hcom r y ((H s') *) ((N r) *) (ψ w ((N w) *))))) \
           (in_s (box s s' ((H s) *) \
                (hcom r r' ((H s) *) (cap s s' ((H s) *) ((N r) *) (φ z ((H z) *))) \
                   (ψ y (cap s s' ((H s) *) ((N y) *) (φ z ((H z) *)))) \
                   (φ y (coe s' s (z ((H z) *)) ((P *) y))) \
                   ((= s s') y (hcom r y ((H s) *) ((N r) *) (ψ w ((N w) *))))) \
                (φ z ((H z) *) ((P *) r')))))))))))))",
    ),
];

/// Installs the prelude (called by [`Globals::try_with_limits`] on the empty table). It unwinds if the arena has no room.
pub(crate) fn install(g: &mut Globals) {
    let ids = Vec::from_iter(DEFS.iter().map(|&(name, levels, ty, body)| {
        let [ty, body] = [ty, body].map(|it| crate::sexp::term_with_levels(g, levels, &[], it));
        g.add_built_in(name, levels, ty, body)
    }));
    g.set_prelude(Prelude {
        fiber: ids[0],
        is_contr: ids[1],
        equiv: ids[2],
    });
}
