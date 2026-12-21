// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The parsed, still named, syntax of a file. Positions are byte offsets into the source.

/// A byte range in the source.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

/// A level expression as written. It has no `Clone` and no `Debug`, as [`Raw`] has none.
/// ```compile_fail,E0277
/// fn has<T: Clone>() {}
/// has::<antt_text::ast::RawLevel>();
/// ```
/// ```compile_fail,E0277
/// fn has<T: std::fmt::Debug>() {}
/// has::<antt_text::ast::RawLevel>();
/// ```
pub enum RawLevel {
    Num(u32),
    Var(String, Span),
    Plus(Box<RawLevel>, u32),
    Max(Box<RawLevel>, Box<RawLevel>),
}

/// Freed by a loop, as [`Raw`] is.
impl Drop for RawLevel {
    fn drop(&mut self) {
        fn take(l: &mut RawLevel, todo: &mut Vec<RawLevel>) {
            let mut one = |l: &mut Box<RawLevel>| {
                if matches!(**l, RawLevel::Plus(..) | RawLevel::Max(..)) {
                    todo.push(std::mem::replace(&mut **l, RawLevel::Num(0)));
                }
            };
            match l {
                RawLevel::Num(_) | RawLevel::Var(..) => {}
                RawLevel::Plus(a, _) => one(a),
                RawLevel::Max(a, b) => {
                    one(a);
                    one(b);
                }
            }
        }
        let mut todo = Vec::new();
        take(self, &mut todo);
        while let Some(mut l) = todo.pop() {
            take(&mut l, &mut todo);
        }
    }
}

/// A term as written.
///
/// It has no `Clone` and no `Debug`. Those that the compiler derives recurse, a stack frame or more for each level
/// of the term, and nothing copies or prints one.
/// ```compile_fail,E0277
/// fn has<T: Clone>() {}
/// has::<antt_text::ast::Raw>();
/// ```
/// ```compile_fail,E0277
/// fn has<T: std::fmt::Debug>() {}
/// has::<antt_text::ast::Raw>();
/// ```
pub enum Raw {
    /// A name: local variable, record field in a telescope, or top-level definition. The number is its
    /// mark, `x@k`: how many nearer bindings of the spelling it passes over (0: none is written).
    Var(String, u32, Span),
    /// `c {ℓ̄}` — a name, with its mark, and explicit level arguments (only definitions take them).
    Inst(String, u32, Vec<RawLevel>, Span),
    Type(RawLevel, Span),
    /// `(x : A) → B`; `A → B` has binder `_`.
    Pi(String, Box<Raw>, Box<Raw>, Span),
    /// `(x y z : A) → B` — one domain shared by several binders. Kept distinct from nested
    /// `Pi`s because the later binders' copies of `A` live under the earlier binders and must
    /// be *weakened*, not re-read with those binders in scope (`(A B : A) → …` binds `B : A`
    /// at the OUTER `A`, as in Agda).
    Pis(Vec<(String, Span)>, Box<Raw>, Box<Raw>, Span),
    /// `λ x. t`, `λ (i : 𝕀). t`, `λ (φ : 𝔽). t` — the binder's sort is written (the kernel's λ
    /// carries it; the surface language will have one λ and take the sort from the type).
    Lam(BinderSort, String, Box<Raw>, Span),
    App(Box<Raw>, Box<Raw>, Span),
    Let(String, Box<Raw>, Box<Raw>, Box<Raw>, Span),
    The(Box<Raw>, Box<Raw>, Span),
    RecTy(Vec<(String, Raw)>, Span),
    /// `(a : A) × (b : B) × C` — the positional record type with fields `0`, `1`, `2`, …: one
    /// entry per component, carrying the binder name later components may use (`_` when the
    /// component was written without one). At least two components; flat, so `A × (B × C)` is
    /// a two-field type whose second field is a pair (`docs/surface-syntax.md` §1.5).
    Sigma(Vec<(String, Raw)>, Span),
    Rec(Vec<(String, Raw)>, Span),
    /// `t.f` — a projection; or, when `t` is a sort's name, `X.c`, a constructor written by its
    /// sort (the scope checker decides), which may carry level arguments `X.c {ℓ̄}` (a path
    /// constructor's; refused on a real projection).
    Proj(Box<Raw>, String, Vec<RawLevel>, Span),
    /// `(t)`, at the two places where parentheses count (docs/listing.md, "What a name means in core text"): as what is projected from,
    /// `(t).f`, and as the head of an application, `(t) u`. Everywhere else the parser gives `t` itself.
    Paren(Box<Raw>, Span),
    Hole(Span),
    /// `\nat 5`, without the backslash.
    Lit(String, Span),
    /// `elim X` or `elim X {ℓ̄}` — a sort's eliminator (all level arguments: the data
    /// declaration's, then the motive universe).
    Elim(String, Vec<RawLevel>, Span),

    // ---- the cubical forms (`docs/kernel/cubical.md`) ----
    /// `𝕀`, `0`, `1`.
    I(Span),
    I0(Span),
    I1(Span),
    /// `𝔽`, `r = s`, `φ ∧ ψ`, `φ ∨ ψ`, `⊤`, `⊥`.
    CofTy(Span),
    CofEq(Box<Raw>, Box<Raw>, Span),
    CofAnd(Box<Raw>, Box<Raw>, Span),
    CofOr(Box<Raw>, Box<Raw>, Span),
    CofTop(Span),
    CofBot(Span),
    /// `Υ c`: the symbol's name, the span of the name, and the span of the whole.
    CofSym(String, Span, Span),
    /// `[ φ ]` and `*`.
    PrfTy(Box<Raw>, Span),
    Star(Span),
    /// `λ [φ]. t` — abstraction over a proof of `φ`.
    LamP(Box<Raw>, Box<Raw>, Span),
    /// `Ext (i j. A) [φ₁ ↦ u₁ | …]` — the n-ary extension type; the binders scope over `A` AND the
    /// faces (`docs/kernel/extension-types.md`).
    Ext(Vec<String>, Box<Raw>, Vec<(Raw, Raw)>, Span),
    /// `PathP (i. A) a₀ a₁`; `Path A a₀ a₁` has binder `_` — the spelling of the unary extension type
    /// `Ext (i. A) [i=0 ↦ a₀ | i=1 ↦ a₁]`.
    PathP(String, Box<Raw>, Box<Raw>, Box<Raw>, Span),
    /// `⟨i j⟩ t` — dimension abstraction (one node per binder).
    PLam(String, Box<Raw>, Span),
    /// `e @ r s` — extension application: head, dimensions.
    ExtApp(Box<Raw>, Vec<Raw>, Span),
    /// `Sub A [φ ↦ u]` — the cubical subtype.
    SubTy(Box<Raw>, Box<Raw>, Box<Raw>, Span),
    /// `in_s t`; `out_s t`.
    InS(Box<Raw>, Span),
    OutS(Box<Raw>, Span),
    /// `[ φ₁ ↦ t₁ | … ]` — a partial element by cases.
    Sys(Vec<(Raw, Raw)>, Span),
    /// `coe r s (i. A) t`.
    Coe(Box<Raw>, Box<Raw>, String, Box<Raw>, Box<Raw>, Span),
    /// `fcoe r s (z. T) t` — formal coercion between indices (a kernel value form, written mostly
    /// in normal forms): same shape as `Coe`.
    FCoe(Box<Raw>, Box<Raw>, String, Box<Raw>, Box<Raw>, Span),
    /// `tcoe r s (z. X ps) ⟨ē⟩ t` — total-space coercion along a parameter line, with the
    /// argument's index tuple.
    TCoe(
        Box<Raw>,
        Box<Raw>,
        String,
        Box<Raw>,
        Vec<Raw>,
        Box<Raw>,
        Span,
    ),
    /// `hcom r s A [ φ₁ ↦ i. t₁ | … ] b`.
    HCom(
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Vec<(Raw, String, Raw)>,
        Box<Raw>,
        Span,
    ),
    /// `V r A B e` (`docs/kernel/universe.md`).
    V(Box<Raw>, Box<Raw>, Box<Raw>, Box<Raw>, Span),
    /// `vin r A B e u v` — the V type's data, then the two components.
    VIn(Vec<Raw>, Span),
    /// `vproj r A B e t` — the V type's data, then the principal.
    VProj(Vec<Raw>, Span),
    /// `box r s A [ φ₁ ↦ (i. B₁) u₁ | … ] a` — the cap type, each side with the tube it lives in.
    Box(
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Vec<(Raw, String, Raw, Raw)>,
        Box<Raw>,
        Span,
    ),
    /// `cap r s A [ φ₁ ↦ i. B₁ | … ] t` — the cap type, the tubes, then the principal.
    Cap(
        Box<Raw>,
        Box<Raw>,
        Box<Raw>,
        Vec<(Raw, String, Raw)>,
        Box<Raw>,
        Span,
    ),
}

/// Dropping a term frees its subterms, which the derived glue would do by recursion, one frame
/// per node. Some forms the parser builds by LOOPS, to any length from flat text — application
/// spines `f x₁ … xₙ`, projection chains, `∧`/`∨` chains, the binders of one `λ x₁ … xₙ.` or
/// `⟨i₁ … iₙ⟩`, a telescope `(x₁ : A) (x₂ : B) … → C` (twenty million arguments are a 40 MB
/// file and would be twenty million nested frames) — and the rest by a recursion it probes
/// against the reading thread's stack (`parser.rs`, `antt_terms::stack`). Rather than keep a
/// list of which is which, every node's children are moved onto a work list here and freed one
/// at a time, so no drop of a `Raw` recurses more than one level whatever built it. `Clone` is
/// still the derived, recursive one: nothing clones a parsed term (the parser moves them).
impl Drop for Raw {
    fn drop(&mut self) {
        let mut pending = Vec::new();
        take_children(self, &mut pending);
        while let Some(mut r) = pending.pop() {
            take_children(&mut r, &mut pending);
            // `r` drops here with hole leaves (or emptied vectors) for children: one level of glue
        }
    }
}

/// Move `r`'s direct subterms onto `out`, leaving hole leaves in the boxes and the vectors empty
/// (a child that is already a childless leaf is left where it is: nothing below it to unhook).
fn take_children(r: &mut Raw, out: &mut Vec<Raw>) {
    fn leaf(r: &Raw) -> bool {
        matches!(
            r,
            Raw::Var(..)
                | Raw::Inst(..)
                | Raw::Type(..)
                | Raw::Hole(_)
                | Raw::Lit(..)
                | Raw::Elim(..)
                | Raw::I(_)
                | Raw::I0(_)
                | Raw::I1(_)
                | Raw::CofTy(_)
                | Raw::CofTop(_)
                | Raw::CofBot(_)
                | Raw::CofSym(..)
                | Raw::Star(_)
        )
    }
    let mut tk = |b: &mut Box<Raw>| {
        if !leaf(b) {
            out.push(std::mem::replace(
                &mut **b,
                Raw::Hole(Span { start: 0, end: 0 }),
            ));
        }
    };
    match r {
        Raw::Var(..)
        | Raw::Inst(..)
        | Raw::Type(..)
        | Raw::Hole(_)
        | Raw::Lit(..)
        | Raw::Elim(..)
        | Raw::I(_)
        | Raw::I0(_)
        | Raw::I1(_)
        | Raw::CofTy(_)
        | Raw::CofTop(_)
        | Raw::CofBot(_)
        | Raw::CofSym(..)
        | Raw::Star(_) => {}
        Raw::Lam(_, _, a, _)
        | Raw::Proj(a, _, _, _)
        | Raw::Paren(a, _)
        | Raw::PrfTy(a, _)
        | Raw::PLam(_, a, _)
        | Raw::InS(a, _)
        | Raw::OutS(a, _) => tk(a),
        Raw::Pi(_, a, b, _)
        | Raw::Pis(_, a, b, _)
        | Raw::App(a, b, _)
        | Raw::The(a, b, _)
        | Raw::CofEq(a, b, _)
        | Raw::CofAnd(a, b, _)
        | Raw::CofOr(a, b, _)
        | Raw::LamP(a, b, _) => {
            tk(a);
            tk(b);
        }
        Raw::Let(_, a, b, c, _) | Raw::PathP(_, a, b, c, _) | Raw::SubTy(a, b, c, _) => {
            tk(a);
            tk(b);
            tk(c);
        }
        Raw::V(a, b, c, d, _) => {
            tk(a);
            tk(b);
            tk(c);
            tk(d);
        }
        Raw::Coe(a, b, _, c, d, _) | Raw::FCoe(a, b, _, c, d, _) => {
            tk(a);
            tk(b);
            tk(c);
            tk(d);
        }
        Raw::RecTy(fs, _) | Raw::Sigma(fs, _) | Raw::Rec(fs, _) => {
            out.extend(std::mem::take(fs).into_iter().map(|(_, t)| t));
        }
        Raw::Ext(_, a, faces, _) => {
            tk(a);
            out.extend(std::mem::take(faces).into_iter().flat_map(|(p, t)| [p, t]));
        }
        Raw::ExtApp(a, dims, _) => {
            tk(a);
            out.append(dims);
        }
        Raw::Sys(faces, _) => {
            out.extend(std::mem::take(faces).into_iter().flat_map(|(p, t)| [p, t]));
        }
        Raw::TCoe(a, b, _, c, idx, d, _) => {
            tk(a);
            tk(b);
            tk(c);
            tk(d);
            out.append(idx);
        }
        Raw::HCom(a, b, c, tubes, d, _) | Raw::Cap(a, b, c, tubes, d, _) => {
            tk(a);
            tk(b);
            tk(c);
            tk(d);
            out.extend(
                std::mem::take(tubes)
                    .into_iter()
                    .flat_map(|(p, _, t)| [p, t]),
            );
        }
        Raw::VIn(args, _) | Raw::VProj(args, _) => out.append(args),
        Raw::Box(a, b, c, sides, d, _) => {
            tk(a);
            tk(b);
            tk(c);
            tk(d);
            out.extend(
                std::mem::take(sides)
                    .into_iter()
                    .flat_map(|(p, _, t, u)| [p, t, u]),
            );
        }
    }
}

/// What a λ binds in the core format (see [`Raw::Lam`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BinderSort {
    Term,
    Interval,
    Cof,
}

impl Raw {
    pub fn span(&self) -> Span {
        match self {
            Raw::Var(_, _, s)
            | Raw::Inst(_, _, _, s)
            | Raw::Type(_, s)
            | Raw::Pi(_, _, _, s)
            | Raw::Pis(_, _, _, s)
            | Raw::Lam(_, _, _, s)
            | Raw::App(_, _, s)
            | Raw::Let(_, _, _, _, s)
            | Raw::The(_, _, s)
            | Raw::RecTy(_, s)
            | Raw::Sigma(_, s)
            | Raw::Rec(_, s)
            | Raw::Proj(_, _, _, s)
            | Raw::Paren(_, s)
            | Raw::Hole(s)
            | Raw::Lit(_, s)
            | Raw::Elim(_, _, s)
            | Raw::I(s)
            | Raw::I0(s)
            | Raw::I1(s)
            | Raw::CofTy(s)
            | Raw::CofEq(_, _, s)
            | Raw::CofAnd(_, _, s)
            | Raw::CofOr(_, _, s)
            | Raw::CofTop(s)
            | Raw::CofBot(s)
            | Raw::CofSym(_, _, s)
            | Raw::PrfTy(_, s)
            | Raw::Star(s)
            | Raw::LamP(_, _, s)
            | Raw::Ext(_, _, _, s)
            | Raw::PathP(_, _, _, _, s)
            | Raw::PLam(_, _, s)
            | Raw::ExtApp(_, _, s)
            | Raw::SubTy(_, _, _, s)
            | Raw::InS(_, s)
            | Raw::OutS(_, s)
            | Raw::Sys(_, s)
            | Raw::Coe(_, _, _, _, _, s)
            | Raw::FCoe(_, _, _, _, _, s)
            | Raw::TCoe(_, _, _, _, _, _, s)
            | Raw::HCom(_, _, _, _, _, s)
            | Raw::V(_, _, _, _, s)
            | Raw::VIn(_, s)
            | Raw::VProj(_, s)
            | Raw::Box(_, _, _, _, _, s)
            | Raw::Cap(_, _, _, _, _, s) => *s,
        }
    }
}

/// `data X {ᾱ} (p : A)… : Δ → Type ℓ where` (or `data X | Y … ` for a mutual family) followed by
/// its constructors `c : T`, one per line at a common indentation (deeper-indented lines continue
/// a constructor); each constructor's target says which sort it belongs to and at which indices.
pub struct DataClause {
    /// The sorts declared: one, or several separated by `|` for a mutual family (they share the
    /// level parameters, the parameters and the universe — and, in the shared form, the declared
    /// type; see `sort_tys`).
    pub names: Vec<(String, Span)>,
    pub level_params: Vec<String>,
    pub params: Vec<(String, Raw)>,
    /// The declared types of the sorts, after the colon: `(δ : Δ) → … → Type ℓ` — an index
    /// telescope (possibly empty; always empty for a `record`) ending in the universe, read in
    /// the scope of the parameters. In the per-sort form `data A (ps) : T₁ | B : T₂` one entry
    /// per name in `names` (the universes must agree); in the shared form `data A | B (ps) : T`
    /// ONE entry, every sort's ([`DataClause::sort_ty`] does the lookup either way).
    pub sort_tys: Vec<Raw>,
    pub cons: Vec<(String, Span, Raw)>,
    pub span: Span,
}

impl DataClause {
    /// The declared type of sort `k` (see `sort_tys`: shared, it is the one written).
    pub fn sort_ty(&self, k: usize) -> &Raw {
        &self.sort_tys[k.min(self.sort_tys.len() - 1)]
    }
}

/// One layout block: a type signature or a defining equation.
pub enum Clause {
    Sig {
        name: String,
        level_params: Vec<String>,
        ty: Raw,
        span: Span,
    },
    Def {
        name: String,
        body: Raw,
        span: Span,
    },
    /// `sealed name {ᾱ} : ty`: a whole declaration, with no defining equation.
    Sealed {
        name: String,
        name_span: Span,
        level_params: Vec<String>,
        ty: Raw,
    },
    /// `axiom name {ᾱ} : ty`: a whole declaration, with no defining equation. The name is admitted by its type alone.
    Axiom {
        name: String,
        name_span: Span,
        level_params: Vec<String>,
        ty: Raw,
    },
    /// `symbol name ≤ bound`, or `symbol name` for the bound `⊤`: a whole declaration.
    Symbol {
        name: String,
        name_span: Span,
        bound: Option<Raw>,
    },
    Data(DataClause),
    /// `record Name {ᾱ} (p : A)… : Type ℓ where` followed by one field `f : A` per line (the
    /// same layout as `data`; the "constructors" slot holds the fields).
    Record(DataClause),
}

/// `name {ᾱ} : ty` paired with its `name = body`.
pub struct Decl {
    pub name: String,
    pub level_params: Vec<String>,
    pub ty: Raw,
    pub body: Raw,
    pub span: Span,
}
