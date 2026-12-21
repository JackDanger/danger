// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Data declarations (`docs/kernel/signatures.md`, `docs/kernel/eliminators.md`): sorts with an
//! **index telescope** and constructors with **target indices** (Cavallo–Harper's indexed
//! families, `docs/kernel/indexed-families.md` — `Vec`, `Fin`, `≤`, `Acc`, and the identity family
//! `Id` whose eliminator J computes exactly on `refl`), and **higher constructors** of any
//! dimension and boundary shape (`docs/kernel/hits.md`, "This stage": dimension parameters
//! after the fields, a boundary of faces `i = ε` / `i = j` in the closed grammar agreeing on
//! overlaps — S¹, the interval, suspensions, pushouts, ‖–‖₋₁, the set quotient by hub and spokes,
//! the torus, the 2-simplex): the signature language, its shape, what is derived from a signature,
//! and a walk that says what is wrong with one (R1–R6), which asks a checker for the typing ([`Typing`]).
//!
//! # What is stated ([`DataSig`])
//!
//! A telescope of **uniform parameters** `Γ_P` and a **signature**: sorts `X : (δ : Δ) → Type ℓ`,
//! each with its index telescope `Δ` over `Γ_P` (every index type fits in `Type ℓ` — no large
//! indices, `core.md` (levels)), and constructors whose fields are *external* (an ambient type
//! checked in `Γ_P` extended by the constructor's earlier external fields — the sorts and the
//! recursive fields are not in scope there, R1, so strict positivity is a property of the
//! grammar, not of a checker) or *recursive* (an argument type `(ȳ : Ā) →ext X ē'`: infinitary
//! domains `Ā` and instance indices `ē'` external in the same sense, target a sort of this
//! signature), ending in a target `X ē` whose index terms are external too. Nothing of `Γ_P` is
//! written in constructor terms (R3): `c t̄` is checked against `X ps ē₀`, takes `ps` from the
//! type, and requires its own target indices `ē[ps, t̄]` to be convertible with `ē₀`.
//!
//! # What is derived ([`DataDecl`])
//!
//! Ordinary core terms, taken as correct (`eliminators.md`):
//! - per sort, the formation type `(ps : Γ_P) → (δ : Δ) → Type ℓ` of the constant `X{ᾱ}`;
//! - per constructor, its full field telescope over `Γ_P` — external types weakened past the
//!   recursive fields they cannot see, recursive fields as `(ȳ : Ā) → X{ᾱ} ps ē'` — and its
//!   target indices `ē` over that telescope;
//! - per sort, the eliminator's type `(ps : Γ_P) → (P̄ : (δ : Δᵢ) → (x : Xᵢ ps δ) → Type κ)ᵢ →
//!   (m_c : method)꜀ → (δ : Δ) → (x : X ps δ) → P_X δ x`, where a method takes each field and,
//!   after each recursive field `r : (ȳ : Ā) → Xⱼ ps ē'`, its hypothesis
//!   `rᴰ : (ȳ : Ā) → Pⱼ ē' (r ȳ)`, ending in `P_X ē (c fields)` — the motive *refined at the
//!   constructor's indices*, with no equation in sight — KK's displayed-algebra sections, CH
//!   Def. 6.21–6.26 for this schema; `κ` is an extra level parameter of the eliminator (large
//!   elimination).
//!
//! The ι-rule is `elim ps P̄ m̄ ē (c v̄) ≡ m_c v̄⁺`, each recursive field followed by its hypothesis
//! `λȳ. elim ps P̄ m̄ ē'[ps, v̄, ȳ] (r ȳ)` ([`ConDecl::kinds`]). At the identity family it is J's exact
//! β-rule on `refl` (CH §7.6), which is what clauses lowered to eliminators rely on
//! (`indexed-families.md`). On a PATH constructor it is `elim ps P̄ m̄ ē (c ps v̄ r) ≡ (m_c v̄⁺) @ r`
//! ([`Iota`]).

use crate::level::{Level, LevelParam};
use crate::syntax::{
    Args, Block, ConRef, DataId, Fields, Ix, LevelArgs, Name, SortRef, Terms, Tm, TmId, ix_at,
    raised,
};
use crate::value::Store;
use std::sync::Arc;

#[cfg(debug_assertions)]
pub(crate) mod as_stated;

/// A data declaration as handed to [`crate::Globals::add_data`]. Terms are in the arena of the
/// `Globals` it is handed to; each is scoped as its field says (de Bruijn, innermost last).
#[derive(Clone, Debug)]
pub struct DataSig {
    /// Names of the prenex level parameters `{ᾱ}` shared by everything derived.
    pub level_names: Vec<String>,
    /// The one universe `Type ℓ` every sort of the signature lives in (R6): external field types,
    /// infinitary domains and index types must fit in it; recursive fields need no check.
    pub level: Level,
    /// `Γ_P`: each type scoped in the previous parameters.
    pub params: Vec<(String, TmId)>,
    pub sorts: Vec<SortSig>,
    pub cons: Vec<ConSig>,
}

impl DataSig {
    /// The first of the declaration's names a front door refuses it for, considering the sorts'
    /// in order, then the constructors' (`docs/kernel/signatures.md`, "Names"): a sort name that
    /// repeats an earlier sort's or is `taken` — by anything outside the declaration, constructors
    /// included; a constructor name that repeats any earlier name of the declaration (a sort's or
    /// a constructor's, whichever sort it constructs), or is `taken_for_con` — by a definition,
    /// sort or record outside the declaration (another declaration's constructor may bear it:
    /// constructors are addressed by declaration and index, and written `X.c` where the bare name
    /// would be ambiguous).
    pub(crate) fn first_unavailable_name(
        &self,
        taken: impl Fn(&str) -> bool,
        taken_for_con: impl Fn(&str) -> bool,
    ) -> Option<NameClash<'_>> {
        let sorts: Vec<&str> = self.sorts.iter().map(|s| s.name.as_str()).collect();
        let cons: Vec<&str> = self.cons.iter().map(|c| c.name.as_str()).collect();
        Self::first_unavailable_of(&sorts, &cons, taken, taken_for_con)
    }

    /// [`DataSig::first_unavailable_name`] on the names alone — the rule reads nothing else —,
    /// for a front end that refuses a declaration before building its signature.
    pub fn first_unavailable_of<'a>(
        sorts: &[&'a str],
        cons: &[&'a str],
        taken: impl Fn(&str) -> bool,
        taken_for_con: impl Fn(&str) -> bool,
    ) -> Option<NameClash<'a>> {
        let mut seen: std::collections::HashSet<&str, crate::store::FixedState> =
            std::collections::HashSet::with_capacity_and_hasher(
                sorts.len() + cons.len(),
                Default::default(),
            );
        for &n in sorts {
            if !seen.insert(n) {
                return Some(NameClash::Twice(n));
            }
            if taken(n) {
                return Some(NameClash::Taken(n));
            }
        }
        for &n in cons {
            if !seen.insert(n) {
                return Some(NameClash::Twice(n));
            }
            if taken_for_con(n) {
                return Some(NameClash::Taken(n));
            }
        }
        None
    }

    /// The error a front door gives for `clash` ([`DataSig::first_unavailable_name`]): the
    /// kernel's words, for a driver that refuses the declaration before submitting it too.
    #[cold]
    pub fn name_error(clash: NameClash<'_>, taken: impl FnOnce(&str) -> Error) -> Error {
        match clash {
            NameClash::Taken(n) => taken(n),
            NameClash::Twice(n) => Error::new(
                ErrorKind::DuplicateDefinition,
                format!(
                    "the declaration gives the name `{n}` twice: its sorts and constructors take distinct names (constructors of DIFFERENT declarations may share one)"
                ),
            ),
        }
    }
}

/// Why a data declaration's name is refused ([`DataSig::first_unavailable_name`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NameClash<'a> {
    /// Something outside the declaration bears it.
    Taken(&'a str),
    /// Two of the declaration's own sorts and constructors bear it.
    Twice(&'a str),
}

#[derive(Clone, Debug)]
pub struct SortSig {
    pub name: String,
    /// The index telescope `Δ`, each type scoped in `Γ_P` + previous indices; each must fit in
    /// the signature's universe (no large indices).
    pub indices: Vec<(String, TmId)>,
}

#[derive(Clone, Debug)]
pub struct ConSig {
    pub name: String,
    pub fields: Vec<FieldSig>,
    /// The target sort (by position in [`DataSig::sorts`]).
    pub sort: u32,
    /// Index terms `ē` of the target `X ē`, scoped in `Γ_P` + the external fields (R1), checked
    /// against the target sort's `Δ` instantiated at the parameters; as many as `Δ` is long.
    pub target_indices: Vec<TmId>,
    /// Names of the dimension parameters `[ī]`, which come after all fields (CH's x̄); any number.
    pub dims: Vec<String>,
    /// The boundary `[φₖ ↦ mₖ]`: pairs (cofibration, term), both scoped in `Γ_P` + ALL fields
    /// (external and recursive, in order) + the dimensions, in the order written. Empty for a
    /// point constructor (with or without dimensions). Each `φₖ` is one equation between the
    /// constructor's own dimensions and `0`/`1` — `i = ε` or `i = j` (CH Def. 3.1; R4); any set of
    /// them is a boundary (`hits.md`, "This stage"). Each `mₖ` is a term of the closed
    /// boundary grammar (`signatures.md`, BdryTm): a recursive field, possibly applied to external
    /// terms; an earlier constructor of this declaration — point or path — applied to the
    /// parameters (a path constructor only), external terms, boundary terms at its recursive
    /// positions and, for a path constructor, dimension terms over `ī ∪ {0, 1}`; external
    /// subterms seeing the parameters, the external fields and the dimensions only.
    pub boundary: Vec<(TmId, TmId)>,
}

#[derive(Clone, Debug)]
pub enum FieldSig {
    /// `(x : A) →Ext` — `A` scoped in `Γ_P` + the constructor's earlier *external* fields only (R1).
    Ext { name: String, ty: TmId },
    /// `(x : (ȳ : Ā) →ext X_sort ē') →` — each `Aₖ` scoped in `Γ_P` + earlier external fields +
    /// `y₁…yₖ₋₁`; `sort` by position; `indices`: the instance's index terms `ē'`, scoped likewise +
    /// all `ȳ`, as many as the sort's `Δ` is long.
    Rec {
        name: String,
        doms: Vec<(String, TmId)>,
        sort: u32,
        indices: Vec<TmId>,
    },
}

/// An installed data declaration: the signature's shape plus every derived term.
#[derive(Debug)]
pub struct DataDecl {
    pub id: DataId,
    /// The final range of the term arena that holds the derived terms (`syntax::Block`); set when
    /// the declaration is prepared.
    pub block: crate::syntax::Block,
    /// What installing this declaration read of other admitted items (`trace.rs`).
    pub trace: crate::trace::Trace,
    /// Every other item the declaration's terms mention (`globals::ItemRef`; set at installation,
    /// like `trace`): its static dependencies, within which `trace` stays.
    pub mentions: Vec<crate::globals::ItemRef>,
    /// The signature's universe (R6).
    pub level: Level,
    pub level_names: Arc<[Arc<str>]>,
    /// `|ᾱ|`; the eliminator takes one more (`κ`, last).
    pub level_params: u32,
    /// `Γ_P` as a field list (name, type), each type scoped in the previous parameters.
    pub params: Fields,
    pub sorts: Vec<SortDecl>,
    pub cons: Vec<ConDecl>,
    /// Whether this session's kernel checked it, or took it on trust (`crate::trust`): set when
    /// the declaration is admitted (`Checked` from derivation until then).
    pub admission: crate::trust::Admission,
    /// [`crate::Globals::set_home`]
    pub home: u32,
}

#[derive(Debug)]
pub struct SortDecl {
    pub name: Arc<str>,
    /// Length of the index telescope `Δ`.
    pub nindices: u32,
    /// `(ps : Γ_P) → (δ : Δ) → Type ℓ`, closed.
    pub formation_ty: TmId,
    /// The eliminator's type, closed, over `level_params + 1` parameters (`κ` last).
    pub elim_ty: TmId,
    /// Constructors of this sort, by `ConRef::con`, in declaration order.
    pub cons: Vec<u32>,
}

/// How `hcom` at a plain sort composes one field of the constructor it goes through
/// (`kan-data.md`, "Composition"). A fact of the declaration's text, found once
/// by [`derive`]: the two rules have different normal forms, so every use must get one answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Composes {
    /// By `hcom` at its type, which as declared mentions no earlier field.
    AtItsType,
    /// By `com` along the earlier fields' fillers: its type as declared mentions one of them.
    AlongEarlierFields,
}

impl Composes {
    /// For a field whose type does, or does not, mention an earlier field.
    fn when_it_mentions_one(mentions: bool) -> Composes {
        match mentions {
            true => Composes::AlongEarlierFields,
            false => Composes::AtItsType,
        }
    }
}

#[derive(Debug)]
pub struct ConDecl {
    pub name: Arc<str>,
    pub sort: u32,
    /// Number of dimension parameters (0 for a point constructor).
    pub dims: u32,
    /// For a constructor with dimension parameters, its derived terms (`PathCon`); `None` for a
    /// point constructor without any.
    pub path: Option<PathCon>,
    /// The full field telescope as a field list: field `k`'s type is scoped in `Γ_P` followed by
    /// fields `0..k` (external AND recursive — externals weakened accordingly).
    pub fields: Fields,
    pub kinds: Vec<FieldKind>,
    /// How a composite through this constructor composes each field ([`Composes`]).
    pub composes: Vec<Composes>,
    /// The target's index terms `ē` (`|ē| = |Δ|` of the sort), each scoped in `Γ_P` followed by
    /// ALL the fields: what `c t̄ ⇐ X ps ē₀` instantiates and compares with `ē₀`.
    pub target_indices: Args,
    /// Some recursive field is at an indexed sort.
    pub indexed_hyps: bool,
    /// Position of this constructor's method among the eliminator's arguments, counted from
    /// after the motives: methods are in constructor declaration order.
    pub method_index: u32,
    /// `(ps : Γ_P) → (fields) → X ps ē` — the constructor read as a function. For a constructor with
    /// dimensions the target is the extension type over them whose boundary is the declared faces
    /// (`Ext (i j. X ps ē) [i=0 ↦ m | …]` for the torus).
    pub ctor_ty: TmId,
    /// `λ ps x̄. c x̄` (resp. `λ ps x̄. ⟨i⟩⟨j⟩ c{ℓ̄} ps x̄ i j`, one abstraction per dimension), of the type `ctor_ty`.
    pub ctor_tm: TmId,
    /// The ι-rule's two sides as open terms.
    pub iota: Iota,
}

/// The ι-rule of one constructor as two OPEN terms — `lhs = E_s ē (c x̄)`, the redex,
/// and `rhs = m_c x̄⁺` (for a constructor with dimensions
/// both under its dimensions `ī`, with `rhs` the method applied at all of them at once,
/// `(m_c x̄⁺) @ ī`) — scoped
/// in the eliminator's shared telescope `ps P̄ m̄`, then one variable `E_s` per sort standing for
/// the shared head `elim_s ps P̄ m̄` (a hypothesis reads `λȳ. E_j ē' (r ȳ)`), then the
/// constructor's fields, then its dimensions.
#[derive(Clone, Copy, Debug)]
pub struct Iota {
    pub lhs: TmId,
    pub rhs: TmId,
}

/// One face of a constructor's boundary, an equation over the constructor's dimensions (by
/// position, 0 = the first written): `i = ε` or the diagonal `i = j` (Cavallo–Harper Def. 3.1;
/// `extension-types.md` §7 — the eliminator's method is typed by one extension type over all
/// the dimensions, so every such face has a type).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Face {
    /// `i = ε`
    End { dim: u32, end: bool },
    /// `i = j`, `lo < hi`
    Diag { lo: u32, hi: u32 },
}

impl Face {
    /// This face's equation as a cofibration TERM over the constructor's `nd` dimensions bound
    /// innermost (dimension `d` is index `nd − 1 − d`).
    ///
    /// # Panics
    /// If the face names a dimension that is not among the `nd`.
    pub fn cof_tm(self, ts: &Terms, nd: usize) -> TmId {
        let v = |d: u32| var_at(ts, nd, d as usize);
        match self {
            Face::End { dim, end } => {
                let e = ts.add(if end { Tm::I1 } else { Tm::I0 });
                ts.add(Tm::CofEq(v(dim), e))
            }
            Face::Diag { lo, hi } => ts.add(Tm::CofEq(v(lo), v(hi))),
        }
    }

    /// For messages: `i = 0`, `i = j`.
    pub(crate) fn show(self, ts: &Terms, dims: &[Name]) -> String {
        match self {
            Face::End { dim, end } => {
                format!("{} = {}", ts.name_str(dims[dim as usize]), u8::from(end))
            }
            Face::Diag { lo, hi } => format!(
                "{} = {}",
                ts.name_str(dims[lo as usize]),
                ts.name_str(dims[hi as usize])
            ),
        }
    }
}

/// The derived data of a constructor WITH dimension parameters (a path constructor, or a point
/// constructor taking dimensions with an empty boundary). Its TERM is the constant `c{ℓ̄}`
/// (`Tm::PathCon`) applied to the parameters, the fields and the dimensions — unlike a point
/// constructor it carries the level arguments and parameters, because its value must reduce to
/// a boundary that may mention them with no type in hand (`signatures.md` R3; cctt's `HCon` and
/// redtt's intro form do the same).
#[derive(Debug)]
pub struct PathCon {
    /// The dimensions' names, in order, for messages and printing; at least one.
    pub dims: Vec<Name>,
    /// The faces `[φ ↦ m]` (`φ` an `i = ε` or an `i = j`) in the order declared, each term scoped in `Γ_P` followed by ALL
    /// the fields and then the dimensions: the value of the constructor at `r̄` is the term of the
    /// FIRST face whose equation `r̄` satisfies (CH Fig. 5),
    /// and a value of its own when none does. Possibly empty.
    pub boundary: Vec<(Face, TmId)>,
    /// `X ps ē`, the sort instance the constructor lands in, scoped in `Γ_P` followed by all
    /// the fields: what the faces are checked against.
    pub sort_tm: TmId,
    /// `(ps : Γ_P) → (x̄ : fields) → (ī : 𝕀) → X ps ē`, closed: the type `c{ℓ̄}` infers.
    pub fn_ty: TmId,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FieldKind {
    Ext,
    /// A recursive field into `sort` with `arity` infinitary binders (0: `r : X ps ē'`); `indices`
    /// are the instance's index terms `ē'` (`|ē'| = |Δ|` of `sort`), each scoped in `Γ_P` followed
    /// by all the EARLIER fields and then the `arity` binders `ȳ` — what the ι-rule instantiates to
    /// state the hypothesis `λȳ. elim ps P̄ m̄ ē' (r ȳ)`.
    Rec {
        sort: u32,
        arity: u32,
        indices: Args,
    },
}

impl DataDecl {
    pub fn nparams(&self) -> usize {
        self.params.len()
    }

    pub fn nsorts(&self) -> usize {
        self.sorts.len()
    }

    /// Number of eliminator arguments shared by every sort's eliminator: parameters, one motive
    /// per sort, one method per constructor.
    pub fn elim_shared(&self) -> usize {
        self.nparams() + self.nsorts() + self.cons.len()
    }

    /// Number of arguments `elim_X` takes before its scrutinee: the shared ones, then `X`'s
    /// indices.
    pub fn elim_prefix(&self, sort: u32) -> usize {
        self.elim_shared() + self.sorts[sort as usize].nindices as usize
    }

    /// A PLAIN declaration: no constructor takes a dimension parameter and every index
    /// telescope is empty (`kan-data.md`) — composition is structural through a shared
    /// constructor and coercion goes through the constructor's field telescope. Computed from the
    /// recorded index-telescope lengths and dimension counts, so the stages that admit more of
    /// either change the answer here without anyone remembering to. An indexed sort, or one
    /// with a higher constructor, is not plain: `hcom` there is the value `fhcom` (eliminated by
    /// `com` in the motive) and `coe` is the identity (closed), CH Fig. 8's corrected composite
    /// (unindexed), or the formal coercion `fcoe` after total-space coercion (indexed).
    pub fn is_plain(&self) -> bool {
        self.sorts.iter().all(|s| s.nindices == 0) && self.cons.iter().all(|c| c.dims == 0)
    }

    /// Whether the types of the fields of `c` that are `known` (the value of such a field has one type) leave one choice for the parameters and levels: some recursive field is
    /// known, or each parameter is a known field's type and each level a parameter's universe.
    pub fn fields_fix_the_type(
        &self,
        ts: &Terms,
        c: ConRef,
        known: impl Fn(usize) -> bool,
    ) -> bool {
        let (con, n) = (self.con(c), self.nparams());
        let fields = || (0..con.kinds.len()).filter(|k| known(*k));
        let is_a_fields_type = |p: usize| {
            fields()
                .any(|k| ts.get(ts.field(con.fields, k).1) == Tm::Var(Ix((n + k - 1 - p) as u32)))
        };
        let is_a_universe = |l: u32| {
            let level = Level::param(LevelParam(l), 0);
            (0..n).any(|p| matches!(ts.get(ts.field(self.params, p).1), Tm::Type(u) if ts.get_level(u) == level))
        };
        fields().any(|k| con.kinds[k] != FieldKind::Ext)
            || (0..n).all(is_a_fields_type) && (0..self.level_params).all(is_a_universe)
    }

    /// The entry of constructor `c`.
    ///
    /// # Panics
    /// If `c` is a constructor of another declaration, or names a position that this
    /// one has not (in Rust's own words).
    pub fn con(&self, c: ConRef) -> &ConDecl {
        assert!(c.data == self.id, "a constructor of another declaration");
        &self.cons[c.con as usize]
    }

    pub(crate) fn sort(&self, s: SortRef) -> &SortDecl {
        &self.sorts[s.sort as usize]
    }
}

// ------------------------------------------------------------------------------------------
// Term construction helpers for the derivations: a context of names with variables addressed
// by *level* (position from the outside), converted to indices when a node is built — so the
// arithmetic of "how many binders are between here and there" is done in one place.
// ------------------------------------------------------------------------------------------

/// A variable by level `l` in a context of `depth` binders, as an index.
pub(crate) fn var_at(ts: &Terms, depth: usize, l: usize) -> TmId {
    ts.add(Tm::Var(Ix(ix_at(depth, l))))
}

/// `f a₁ … aₙ`.
pub(crate) fn apps(ts: &Terms, f: TmId, xs: &[TmId]) -> TmId {
    xs.iter().fold(f, |f, &x| ts.add(Tm::App(f, x)))
}

/// `(f, [a₁, …, aₙ])` of `f a₁ … aₙ`, where `f` is no application.
fn spine(ts: &Terms, t: TmId) -> (TmId, Vec<TmId>) {
    let (mut head, mut args) = (t, Vec::new());
    while let Tm::App(f, a) = ts.get(head) {
        args.push(a);
        head = f;
    }
    args.reverse();
    (head, args)
}

/// `(x₁ : A₁) → … → (xₙ : Aₙ) → B` from a telescope already scoped correctly.
pub(crate) fn pis(ts: &Terms, tele: &[(Name, TmId)], body: TmId) -> TmId {
    tele.iter()
        .rev()
        .fold(body, |b, &(x, a)| ts.add(Tm::Pi(x, a, b)))
}

/// The identity level arguments `{α₀, …, α_{n-1}}` of a declaration with `n` level parameters, as
/// an interned list — what derived terms use to refer to the declaration's own constants.
pub(crate) fn identity_level_args(ts: &Terms, n: u32) -> LevelArgs {
    let ids: Vec<_> = (0..n)
        .map(|a| ts.level(Level::param(crate::level::LevelParam(a), 0)))
        .collect();
    ts.level_args(&ids)
}

/// Re-scope `t` from a source context of depth `src` into a target context of depth `dst`, where
/// source variable at *level* `l` becomes target level `map[l]`; binders inside `t` map to
/// themselves. This is how a field type written where only parameters and external fields are in
/// scope (R1) is placed into the full constructor telescope, the method types, and so on — and,
/// outside the kernel, how the elaborator weakens a term it built under a shorter context.
///
/// # Panics
/// If `map` is not `src` long, if `t` has a free variable that is not among the `src`, or if `map`
/// sends one to a level that is not among the `dst`.
pub fn rescope(ts: &Terms, t: TmId, src: usize, map: &[usize], dst: usize) -> TmId {
    let Ok(placed) = rescope_each(ts, t, src, map, dst, &unlimited);
    placed
}

/// Called by [`rescope_each`] before each node it adds. An `Err` stops the copy there, which is how [`derive`] holds what it builds to a limit
/// ([`Budget`]).
type Each<'a, E> = &'a dyn Fn(&Terms) -> Result<(), E>;

/// An [`Each`] that never stops the copy.
fn unlimited(_: &Terms) -> Result<(), std::convert::Infallible> {
    Ok(())
}

fn rescope_each<E>(
    ts: &Terms,
    t: TmId,
    src: usize,
    map: &[usize],
    dst: usize,
    each: Each<'_, E>,
) -> Result<TmId, E> {
    assert_eq!(
        map.len(),
        src,
        "rescope: the level map must cover the source context"
    );
    let mut var = |ts: &Terms, _, i: u32, under: u32| {
        each(ts)?;
        let dst_level = map[ix_at(src, i as usize) as usize];
        Ok(ts.add(Tm::Var(Ix(raised(ix_at(dst, dst_level), under)))))
    };
    ts.rebuild_free_vars_each(t, None, &mut var, each)
}

/// The derivations for a signature that has the SHAPE [`check_shape`] demands — and only that:
/// its types and index terms need not have been checked yet (a whole file is derived before any
/// of it is typed; an ill-typed signature yields derived terms nobody uses, since its check then
/// rejects it). `id` is the `DataId` the declaration will have. Pure term construction; nothing
/// is evaluated. Contexts are built outside-in and variables addressed by level; every term the
/// signature supplies (scoped as its `DataSig` field says) is placed with [`rescope`].
///
/// It runs when a declaration is PREPARED, outside any task and its budget, and what it builds can
/// be far larger than the signature. The dependent reading of a path constructor's boundary grows
/// with the compositions nested in the faces, and a Rust caller or a cache artifact can give K fields
/// one N-node type, which is copied K times. So two counts are held to `limits.max_steps` (a term built is a
/// step): the terms
/// it adds, and the entries they write in the arena's run tables (`Terms::run_entries`; a node
/// with W arguments is one term and W entries). Past either it is `Err`, the resource-limit refusal
/// that the declaration's check reports, naming the constructor in hand or the sorts'
/// types, instead of a process that runs out of memory. A face nested deeper than the preparing
/// thread's stack (`limits.stack`) can follow is refused the same way: `dep` probes at every level.
///
/// The counts are checked ([`Budget`]) before every node a copy adds
/// (`Terms::rebuild_free_vars_each`), and, for terms made one at a time (`apps`, `pis`, `var_at`), at
/// each constructor, field and sort, between nodes of a reading, and at the end. So a count
/// overshoots by one node and its run, or by what one constructor, field, face or sort adds node
/// by node, which is linear in the signature.
pub(crate) fn derive(
    ts: &Terms,
    id: DataId,
    sig: &DataSig,
    limits: &Limits,
) -> Result<DataDecl, Error> {
    let budget = Budget {
        start: ts.nodes_written(),
        start_entries: ts.run_entries(),
        max: limits.max_steps,
        stack: limits.stack,
        con: std::cell::Cell::new(None),
    };
    derive_within(ts, id, sig, &budget).map_err(|over| budget.stopped(ts, sig, over))
}

fn derive_within(ts: &Terms, id: DataId, sig: &DataSig, budget: &Budget) -> Result<DataDecl, Over> {
    let nlp = sig.level_names.len() as u32;
    let own = identity_level_args(ts, nlp);
    // κ, the eliminator's own level parameter, after {α₀ … α_{n-1}}
    let kappa = Level::param(crate::level::LevelParam(nlp), 0);
    let np = sig.params.len();
    let params: Vec<(Name, TmId)> = sig.params.iter().map(|(x, a)| (ts.name(x), *a)).collect();
    // Δ_s placed at `depth` (a context whose first np levels are the parameters): entry i, given
    // scoped Γ_P ++ δ<i, lands at level depth + i
    let delta_at = |s: u32, depth: usize| -> Result<Vec<(Name, TmId)>, Over> {
        // entry i's level map, the parameters and then the earlier entries, kept as the loop goes
        // (rebuilding it per entry is quadratic in the entries, and no count sees it)
        let mut map: Vec<usize> = (0..np).collect();
        (sig.sorts[s as usize].indices.iter().enumerate())
            .map(|(i, (x, a))| {
                let placed = (ts.name(x), budget.rescope(ts, *a, np + i, &map, depth + i)?);
                map.push(depth + i);
                Ok(placed)
            })
            .collect()
    };
    let nindices = |s: u32| sig.sorts[s as usize].indices.len();
    // X_s{ᾱ} p̄ ē in a context of depth `depth` whose first np levels are the parameters; ē already
    // scoped at `depth`
    let sort_at = |s: u32, depth: usize, idx: &[TmId]| {
        assert_eq!(idx.len(), nindices(s));
        let head = ts.add(Tm::DataTy(SortRef { data: id, sort: s }, own));
        let ps: Vec<_> = (0..np).map(|l| var_at(ts, depth, l)).collect();
        apps(ts, apps(ts, head, &ps), idx)
    };
    // X_s p̄ δ̄ where δ̄ are the `nindices(s)` variables at levels from..: the generic instance
    let sort_generic = |s: u32, depth: usize, from: usize| {
        let idx: Vec<_> = (0..nindices(s))
            .map(|i| var_at(ts, depth, from + i))
            .collect();
        sort_at(s, depth, &idx)
    };

    // the term for constructor `ci` at `depth`: `c x̄`, x̄ the variables at `field_lv`; or, for a constructor with
    // dimensions, `c{ᾱ} ps x̄ r̄`, r̄ the terms `dims`
    let con_at = |ci: usize, field_lv: &[usize], depth: usize, dims: &[TmId]| {
        let (data, con) = (id, ci as u32);
        let fields = field_lv.iter().map(|&l| var_at(ts, depth, l));
        if sig.cons[ci].dims.is_empty() {
            let fields: Vec<TmId> = fields.collect();
            return ts.add(Tm::Con(ConRef { data, con }, ts.args(&fields)));
        }
        let mut args: Vec<TmId> = (0..np).map(|l| var_at(ts, depth, l)).collect();
        args.extend(fields);
        args.extend(dims.iter().copied());
        apps(ts, ts.add(Tm::PathCon(ConRef { data, con }, own)), &args)
    };

    // --- constructors: the full field telescope over Γ_P, and the target indices over it ---
    // How a face term `m` (scoped Γ_P ++ fields ++ dims) reads at `depth`, given terms there for
    // all the dimensions: by substitution (the constructor's own type) or dependently (a method's).
    type ReadFace<'a> = &'a dyn Fn(usize, &[TmId], TmId) -> Result<TmId, Over>;
    // The type an extension type is over, at `depth`, given terms there for all the dimensions.
    type Family<'a> = &'a dyn Fn(usize, &[TmId]) -> Result<TmId, Over>;
    // the n dimension variables of `b`, bound innermost at `depth + n`
    fn dim_vars(ts: &Terms, b: &PathCon, depth: usize) -> Vec<TmId> {
        (0..b.dims.len())
            .map(|k| var_at(ts, depth + b.dims.len(), depth + k))
            .collect()
    }
    // The boundary as a system at `depth + n`, the dimensions the n innermost binders:
    // `[φₕ ↦ read(depth + n, ī, mₕ) | …]` (`extension-types.md` §7).
    fn bdry_sys(ts: &Terms, b: &PathCon, depth: usize, read: ReadFace<'_>) -> Result<TmId, Over> {
        let n = b.dims.len();
        let vars = dim_vars(ts, b, depth);
        let mut comps: Vec<TmId> = Vec::with_capacity(2 * b.boundary.len());
        for &(f, m) in &b.boundary {
            comps.push(f.cof_tm(ts, n));
            comps.push(read(depth + n, &vars, m)?);
        }
        Ok(ts.add(Tm::Sys(ts.args(&comps))))
    }
    // The extension type over ALL of `b`'s dimensions at `depth`:
    // `Ext (ī). base(depth + n, ī) [φₕ ↦ read(depth + n, ī, mₕ) | …]` — diagonal, one-sided and
    // unconstrained dimensions alike (one rule: `extension-types.md` §7, letter (e)).
    fn ext_ty(
        ts: &Terms,
        b: &PathCon,
        depth: usize,
        base: Family<'_>,
        read: ReadFace<'_>,
    ) -> Result<TmId, Over> {
        let vars = dim_vars(ts, b, depth);
        let fam = base(depth + b.dims.len(), &vars)?;
        let sys = bdry_sys(ts, b, depth, read)?;
        let body = ts.add(Tm::ExtBody(fam, sys));
        Ok((b.dims.iter().rev()).fold(body, |acc, &x| ts.add(Tm::Ext(x, acc))))
    }
    // `⟨ī⟩ m` — an element of that type: `m` a term already at `depth + n` (under the dimensions)
    fn ext_abs(ts: &Terms, b: &PathCon, m: TmId) -> TmId {
        (b.dims.iter().rev()).fold(m, |acc, &x| ts.add(Tm::ExtLam(x, acc)))
    }
    // `t` (an element of the extension type) applied at the dimension terms `dims`, all of them: `t @ r̄`.
    // The ι-rule's right-hand side; an earlier path constructor's dependent reading.
    fn at_dims(ts: &Terms, b: &PathCon, t: TmId, dims: &[TmId]) -> TmId {
        assert_eq!(dims.len(), b.dims.len());
        let mut run = vec![t];
        run.extend_from_slice(dims);
        ts.add(Tm::ExtApp(ts.args(&run)))
    }
    // λ x₁ … xₙ. body over a telescope (names only)
    let lams_over = |ts: &Terms, tele: &[(Name, TmId)], body: TmId| {
        tele.iter()
            .rev()
            .fold(body, |b, &(x, _)| ts.add(Tm::Lam(x, b)))
    };
    let mut cons: Vec<ConDecl> = Vec::with_capacity(sig.cons.len());
    for (ci, c) in sig.cons.iter().enumerate() {
        budget.turn_to(ts, Some(ci))?;
        let mut fields: Vec<(Name, TmId)> = Vec::new();
        let mut kinds = Vec::new();
        // the source context's level map for an external type — params ++ the levels (in the
        // full context Γ_P ++ fields) of the external fields seen so far — kept as the loop goes
        // (rebuilding it per field was quadratic in the fields: ≈1.5 s of a 100,000-field
        // constructor's admission)
        let mut map: Vec<usize> = (0..np).collect();
        for f in &c.fields {
            // (a recursive field's type spells the sort out at all the parameters)
            budget.check(ts)?;
            let k = fields.len(); // this field's position; full depth before it = np + k
            match f {
                FieldSig::Ext { name, ty } => {
                    let ty = budget.rescope(ts, *ty, map.len(), &map, np + k)?;
                    fields.push((ts.name(name), ty));
                    kinds.push(FieldKind::Ext);
                    map.push(np + k);
                }
                FieldSig::Rec {
                    name,
                    doms,
                    sort,
                    indices,
                } => {
                    // (ȳ : Ā) → X_sort p̄ ē', each A_j scoped params ++ externals ++ y_<j and ē'
                    // scoped params ++ externals ++ ȳ
                    // (ȳ's levels are appended to the running map for this field and taken off
                    // again after it)
                    let base_len = map.len();
                    let mut tele = Vec::with_capacity(doms.len());
                    for (j, (y, a)) in doms.iter().enumerate() {
                        let a = budget.rescope(ts, *a, map.len(), &map, np + k + j)?;
                        tele.push((ts.name(y), a));
                        map.push(np + k + j);
                    }
                    let depth_t = np + k + doms.len();
                    let idx: Vec<TmId> = indices
                        .iter()
                        .map(|e| budget.rescope(ts, *e, map.len(), &map, depth_t))
                        .collect::<Result<_, Over>>()?;
                    map.truncate(base_len);
                    let target = sort_at(*sort, depth_t, &idx);
                    let ty = pis(ts, &tele, target);
                    fields.push((ts.name(name), ty));
                    kinds.push(FieldKind::Rec {
                        sort: *sort,
                        arity: doms.len() as u32,
                        indices: ts.args(&idx),
                    });
                }
            }
        }
        let nf = fields.len();
        let nd = c.dims.len();
        let target: Vec<TmId> = c
            .target_indices
            .iter()
            .map(|e| budget.rescope(ts, *e, map.len(), &map, np + nf))
            .collect::<Result<_, Over>>()?;
        let flds = ts.fields(&fields);
        let mut ctele = params.clone();
        ctele.extend(fields.iter().copied());
        let sort_tm = sort_at(c.sort, np + nf, &target);
        // the constructor as a term over Γ_P ++ fields (++ its dimension): c x̄  |  c{ᾱ} ps x̄ i
        let depth_c = np + nf + nd;
        // (its dimensions are the levels after its fields', so they go along as variables)
        let con_term = con_at(ci, &Vec::from_iter(np..depth_c), depth_c, &[]);
        // fn_ty: the constructor-with-dimensions as the constant it is, (ps)(x̄)(ī : 𝕀) → X ps ē
        // — what `c{ℓ̄}` infers; ctor_ty states its boundary as the extension type over ī
        // (the faces by substitution)
        let (path, ty, tm) = if nd == 0 {
            (None, sort_tm, con_term)
        } else {
            let dims: Vec<Name> = c.dims.iter().map(|x| ts.name(x)).collect();
            let sort_up = budget.shift(ts, sort_tm, nd)?;
            let mut ftele = ctele.clone();
            ftele.extend(dims.iter().map(|&x| (x, ts.add(Tm::IType))));
            let path = PathCon {
                dims,
                boundary: faces_of(ts, c),
                sort_tm,
                fn_ty: pis(ts, &ftele, sort_up),
            };
            // a face read by substitution: parameters and fields are this context's own
            // levels 0..np+nf, the dimensions the given terms
            let by_subst = |depth: usize, dims: &[TmId], m: TmId| {
                let mut repl: Vec<TmId> = (0..np + nf).map(|l| var_at(ts, depth, l)).collect();
                repl.extend(dims.iter().copied());
                budget.subst_levels(ts, m, depth_c, &repl)
            };
            let sort_there = |depth, _: &[TmId]| budget.shift(ts, sort_tm, depth - (np + nf));
            let ty = ext_ty(ts, &path, np + nf, &sort_there, &by_subst)?;
            // ⟨ī⟩ c{ℓ̄} ps x̄ ī: con_term is at depth_c (under the dimensions) already
            let tm = ext_abs(ts, &path, con_term);
            (Some(path), ty, tm)
        };
        let (ctor_ty, ctor_tm) = (pis(ts, &ctele, ty), lams_over(ts, &ctele, tm));
        cons.push(ConDecl {
            name: c.name.as_str().into(),
            sort: c.sort,
            dims: nd as u32,
            path,
            fields: flds,
            // (field k's type stands under Γ_P and the k earlier fields, its innermost variables;
            // the walk is not counted: it looks at the copy just built, which was)
            composes: (fields.iter().enumerate())
                .map(|(k, &(_, a))| {
                    Composes::when_it_mentions_one(mentions_between(ts, a, 0..k as u32).0)
                })
                .collect(),
            target_indices: ts.args(&target),
            indexed_hyps: kinds
                .iter()
                .any(|k| matches!(k, FieldKind::Rec { indices, .. } if !indices.is_empty())),
            kinds,
            method_index: ci as u32,
            ctor_ty,
            ctor_tm,
            iota: Iota {
                lhs: ctor_ty,
                rhs: ctor_ty,
            }, // set below, once every method type exists
        });
    }
    // The DEPENDENT reading ⟦m⟧ᴰ of a boundary term of constructor ci (eliminators.md: earlier
    // constructors read as their methods applied to fields and hypotheses, recursive variables
    // as their hypotheses, applied where they are applied), produced as a term in a target context
    // together with the PLAIN reading of the same term, which the dependent one applies methods
    // to. Source level l < `src` (of Γ_P ++ fields(ci)) reads as
    // the term `repl[l]` and a recursive field's level additionally has its hypothesis term
    // `hyps[l]`, both scoped at target depth `dst`; the source levels from `src` on — the
    // constructor's dimensions, then the binders of the term entered so far (a face's λ over an
    // external, a tube's dimension) — are
    // the target's own innermost `under` binders, level
    // `src + k` reading as level `dst + k`, with no hypothesis. Entering a binder is a count,
    // and a replacement is weakened where a variable occurrence asks for it: weakening every
    // entry at every binder entered made a face's λ with n binders cost n² terms. Constructor k's
    // method is the term `method(k, depth)`, sort s's motive variable `motive(s, depth)`. The
    // grammar was checked (check_shape's boundary_shape_ok), so anything else here is unreachable.
    #[derive(Clone, Copy)]
    struct Dep<'a> {
        budget: &'a Budget,
        np: usize,
        src: usize,
        repl: &'a [TmId],
        hyps: &'a [Option<TmId>],
        dst: usize,
        under: usize,
        method: &'a dyn Fn(usize, usize) -> TmId,
        motive: &'a dyn Fn(u32, usize) -> TmId,
    }
    impl<'a> Dep<'a> {
        // where the term being read is scoped, and where its readings are
        fn src_depth(&self) -> usize {
            self.src + self.under
        }
        fn dst_depth(&self) -> usize {
            self.dst + self.under
        }
        // the same reading one binder deeper: the bound variable reads as itself
        fn enter(&self) -> Dep<'a> {
            assert_eq!(self.repl.len(), self.src);
            Dep {
                under: self.under + 1,
                ..*self
            }
        }
        // source level `l`, read `more` binders inside the term (a substitution passing under
        // the term's own binders weakens what it brings in) — a copy of the replacement, so
        // refused once the budget is spent
        fn var(&self, ts: &Terms, l: usize, more: u32) -> Result<TmId, Over> {
            assert!(
                l < self.src_depth(),
                "a face scoped past its context (check_shape)"
            );
            if l < self.src {
                self.budget
                    .shift(ts, self.repl[l], self.under + more as usize)
            } else {
                Ok(var_at(
                    ts,
                    self.dst_depth() + more as usize,
                    self.dst + (l - self.src),
                ))
            }
        }
        fn hyp(&self, ts: &Terms, l: usize) -> Result<Option<TmId>, Over> {
            match (l < self.src).then(|| self.hyps[l]).flatten() {
                Some(h) => Ok(Some(self.budget.shift(ts, h, self.under)?)),
                None => Ok(None),
            }
        }
        // `P_s ē` of `ty`, which is `X_s ps ē` at `depth`
        fn motive_at(&self, ts: &Terms, ty: TmId, depth: usize) -> TmId {
            let (head, args) = spine(ts, ty);
            let Tm::DataTy(s, _) = ts.get(head) else {
                unreachable!("a boundary composition or coercion is at a sort (boundary grammar)")
            };
            apps(ts, (self.motive)(s.sort, depth), &args[self.np..])
        }
        // the plain reading of `t` (scoped at `src_depth`): substituted, at `dst_depth`
        fn sub(&self, ts: &Terms, t: TmId) -> Result<TmId, Over> {
            let sd = self.src_depth();
            let mut var =
                |ts: &Terms, _, i: u32, more: u32| self.var(ts, sd - 1 - i as usize, more);
            let s = ts.rebuild_free_vars_each(t, None, &mut var, |ts| self.budget.check(ts))?;
            self.budget.check(ts)?;
            Ok(s)
        }
    }
    // `(plain, dependent)`. The plain reading is assembled from the subterms' plain readings
    // wherever the dependent reading descends (a constructor's fields, a λ's body, a
    // composition's cap and tubes, a coercion's argument), so that a boundary term nested n
    // constructors deep is substituted once, not once per enclosing constructor (which was n²
    // terms: a face `w (w (… b))` 20,000 deep exhausted 20 GiB); where it does not descend — an
    // external subterm — the subterm is read whole by `Dep::sub`. The reading makes no β-redex: a
    // field, external or recursive, reads as a variable, and so does a hypothesis. A redex that a
    // face WROTE stays as written.
    fn dep(ts: &Terms, cons: &[ConDecl], m: TmId, d: &Dep<'_>) -> Result<(TmId, TmId), Over> {
        d.budget.descend(ts)?;
        let dd = d.dst_depth();
        {
            let (head, args) = spine(ts, m);
            match ts.get(head) {
                // an earlier constructor WITH dimensions, applied — c'{ℓ̄} ps ē m̄ r̄ — reads as
                // its method
                Tm::PathCon(c, _) => return dep_pcon(ts, cons, head, c, &args, d),
                // a recursive variable applied to external terms — r e₁ … eₙ, an infinitary field
                // at arguments — reads as its hypothesis applied, and plainly as what stands for
                // the field applied
                Tm::Var(Ix(i)) if !args.is_empty() => {
                    let l = d.src_depth() - 1 - i as usize;
                    let h = d.hyp(ts, l)?.expect("a recursive field (boundary grammar)");
                    let es: Vec<TmId> = (args.iter())
                        .map(|&e| d.sub(ts, e))
                        .collect::<Result<_, Over>>()?;
                    let field = d.var(ts, l, 0)?;
                    return Ok((apps(ts, field, &es), apps(ts, h, &es)));
                }
                _ => {}
            }
        }
        match ts.get(m) {
            Tm::Var(Ix(i)) => {
                let l = d.src_depth() - 1 - i as usize;
                let h = d.hyp(ts, l)?.expect("a recursive field (boundary grammar)");
                Ok((d.sub(ts, m)?, h))
            }
            // an infinitary face λa. n reads as λa. ⟦n⟧ᴰ (CH Def. 6.24)
            Tm::Lam(x, body) => {
                let (plain, body_d) = dep(ts, cons, body, &d.enter())?;
                Ok((ts.add(Tm::Lam(x, plain)), ts.add(Tm::Lam(x, body_d))))
            }
            // ⟦fhcom r s (M; φₖ ↦ j.Nₖ)⟧ᴰ = com r s (j. P ē (fhcom r j (M; φₖ ↦ j.Nₖ))) [φₖ ↦ j. ⟦Nₖ⟧ᴰ] ⟦M⟧ᴰ
            // (CH Def. 6.24) — com spelled out as hcom after coe along that line. `P ē` is read off
            // the composition's OWN type `X_s ps ē` (the grammar check made it this declaration's
            // sort at its parameters; where the composition is typed, that is the type of the position
            // it stands at — the constructor's target at the top, a recursive field's instance when
            // nested; in a tube that cannot hold nothing says so, and all of this stays under that tube)
            Tm::HCom(args) => {
                let up = |t: TmId| d.budget.shift(ts, t, 1);
                let (r, s, a) = (
                    d.sub(ts, ts.arg(args, 0))?,
                    d.sub(ts, ts.arg(args, 1))?,
                    d.sub(ts, ts.arg(args, 2))?,
                );
                let (cap, cap_d) = dep(ts, cons, ts.arg(args, 3), d)?;
                let target = d.motive_at(ts, a, dd);
                let ntubes = (args.len() - 4) / 2;
                let phis: Vec<TmId> = (0..ntubes)
                    .map(|k| d.sub(ts, ts.arg(args, 4 + 2 * k)))
                    .collect::<Result<_, Over>>()?;
                // each tube `j. Nₖ` read both ways under its binder
                let d1 = d.enter();
                let tubes: Vec<(Name, TmId, TmId)> = (0..ntubes)
                    .map(|k| {
                        let Tm::Bind(x, body) = ts.get(ts.arg(args, 5 + 2 * k)) else {
                            unreachable!("a tube is a Bind")
                        };
                        let (plain, body_d) = dep(ts, cons, body, &d1)?;
                        Ok((x, plain, body_d))
                    })
                    .collect::<Result<_, Over>>()?;
                // the filler to a dimension term t at a depth `by` binders deeper: fhcom r t (…)
                // (a copy of everything below when `by` > 0 — counted as it goes)
                let filler = |by: usize, t: TmId| -> Result<TmId, Over> {
                    let w = |x: TmId| d.budget.shift(ts, x, by);
                    let mut run = vec![w(r)?, t, w(a)?, w(cap)?];
                    for (&phi, &(x, plain, _)) in phis.iter().zip(&tubes) {
                        run.push(w(phi)?);
                        run.push(w(ts.add(Tm::Bind(x, plain)))?);
                    }
                    Ok(ts.add(Tm::HCom(ts.args(&run))))
                };
                // j. P ē (fhcom r j …)
                let j = ts.name("j");
                let jv = var_at(ts, dd + 1, dd);
                let line = ts.add(Tm::Bind(j, ts.add(Tm::App(up(target)?, filler(1, jv)?))));
                // cap: coe r s line ⟦M⟧ᴰ;  tube k: j. coe j s lineₖ ⟦Nₖ⟧ᴰ, where lineₖ is the line as it
                // is under φₖ: j. P ē Nₖ, the filler being its k-th tube there. (A copy of `line` would
                // do as well and would be longer.)
                let cap_c = ts.add(Tm::Coe(r, s, line, cap_d));
                let mut run = vec![r, s, ts.add(Tm::App(target, filler(0, s)?)), cap_c];
                for (&phi, &(x, plain, body_d)) in phis.iter().zip(&tubes) {
                    let Tm::Bind(_, n_k) = ts.get(up(ts.add(Tm::Bind(x, plain)))?) else {
                        unreachable!("a shifted Bind is a Bind")
                    };
                    let target_k = d.budget.shift(ts, target, 2)?;
                    let line_k = ts.add(Tm::Bind(j, ts.add(Tm::App(target_k, n_k))));
                    let tube = ts.add(Tm::Coe(jv, up(s)?, line_k, body_d));
                    run.push(phi);
                    run.push(ts.add(Tm::Bind(x, tube)));
                }
                let plain = filler(0, s)?;
                Ok((plain, ts.add(Tm::HCom(ts.args(&run)))))
            }
            // ⟦fcoe r s (z. X ps ē(z)) M⟧ᴰ = coe r s (w. P (ē w) (fcoe r w (z. X ps ē(z)) M)) ⟦M⟧ᴰ
            // (CH Def. 6.24; the eliminator's own rule on fcoe, Fig. 9, read as a term): the
            // motive at the line's indices — read off the coercion's OWN type line — applied to
            // the filler to the bound dimension
            Tm::FCoe(r, s, line, v) => {
                let up = |t: TmId| d.budget.shift(ts, t, 1);
                let (r, s, line) = (d.sub(ts, r)?, d.sub(ts, s)?, d.sub(ts, line)?);
                let (v_plain, v_d) = dep(ts, cons, v, d)?;
                let Tm::Bind(_, body) = ts.get(line) else {
                    unreachable!("an fcoe line is a Bind (boundary grammar)")
                };
                // P (ē z), one binder deep: the motive at the line's own index terms
                let target = d.motive_at(ts, body, dd + 1);
                // w. P (ē w) (fcoe r w (z. …) M) — the line's binder reused as w (copies, one up)
                let wv = var_at(ts, dd + 1, dd);
                let filler = ts.add(Tm::FCoe(up(r)?, wv, up(line)?, up(v_plain)?));
                let w = ts.name("w");
                let mline = ts.add(Tm::Bind(w, ts.add(Tm::App(target, filler))));
                Ok((
                    ts.add(Tm::FCoe(r, s, line, v_plain)),
                    ts.add(Tm::Coe(r, s, mline, v_d)),
                ))
            }
            Tm::Con(c, args) => {
                let info = &cons[c.con as usize];
                let mut t = (d.method)(c.con as usize, dd);
                let mut fields = Vec::with_capacity(info.kinds.len());
                for (k, kind) in info.kinds.iter().enumerate() {
                    let a = ts.arg(args, k);
                    if let FieldKind::Rec { .. } = kind {
                        let (plain, h) = dep(ts, cons, a, d)?;
                        t = ts.add(Tm::App(ts.add(Tm::App(t, plain)), h));
                        fields.push(plain);
                    } else {
                        let plain = d.sub(ts, a)?;
                        t = ts.add(Tm::App(t, plain));
                        fields.push(plain);
                    }
                }
                Ok((ts.add(Tm::Con(c, ts.args(&fields))), t))
            }
            _ => unreachable!("boundary grammar (checked before derivation)"),
        }
    }
    // ⟦c'{ℓ̄} ps ē m̄ r̄⟧ᴰ for an earlier constructor WITH dimensions (`head` the constant, the
    // application spine already peeled into `args`: parameters, fields, dimension terms): its
    // method at the fields and hypotheses, applied at the dimension terms r̄ (CH Def. 6.24's intro
    // clause: R⟨r̄/x̄⟩[…]); with the application's plain reading, assembled from the arguments'.
    fn dep_pcon(
        ts: &Terms,
        cons: &[ConDecl],
        head: TmId,
        c: ConRef,
        args: &[TmId],
        d: &Dep<'_>,
    ) -> Result<(TmId, TmId), Over> {
        d.budget.check(ts)?;
        let info = &cons[c.con as usize];
        let b = info.path.as_ref().expect("a constructor with dimensions");
        let (nf, nd) = (info.kinds.len(), b.dims.len());
        assert_eq!(args.len(), d.np + nf + nd, "arity (boundary grammar)");
        let mut t = (d.method)(c.con as usize, d.dst_depth());
        let mut spine: Vec<TmId> = Vec::with_capacity(args.len());
        for &p in &args[..d.np] {
            spine.push(d.sub(ts, p)?);
        }
        for (k, kind) in info.kinds.iter().enumerate() {
            let a = args[d.np + k];
            let plain = if let FieldKind::Rec { .. } = kind {
                let (plain, h) = dep(ts, cons, a, d)?;
                t = ts.add(Tm::App(ts.add(Tm::App(t, plain)), h));
                plain
            } else {
                let plain = d.sub(ts, a)?;
                t = ts.add(Tm::App(t, plain));
                plain
            };
            spine.push(plain);
        }
        let dims: Vec<TmId> = (args[d.np + nf..].iter())
            .map(|&r| d.sub(ts, r))
            .collect::<Result<_, Over>>()?;
        spine.extend_from_slice(&dims);
        Ok((apps(ts, head, &spine), at_dims(ts, b, t, &dims)))
    }
    // the index terms of recursive field i of constructor ci (scoped Γ_P ++ fields[..i] ++ ȳ),
    // placed where `map` says the parameters and the fields before it are and the ȳ start at level
    // `ys`, in a context of depth `ys + arity`. `map` comes back as it was.
    let rec_indices_at =
        |kind: &FieldKind, map: &mut Vec<usize>, ys: usize| -> Result<Vec<TmId>, Over> {
            let FieldKind::Rec { arity, indices, .. } = *kind else {
                unreachable!()
            };
            let (arity, before) = (arity as usize, map.len());
            map.extend((0..arity).map(|q| ys + q));
            let placed = (ts.arg_vec(indices).into_iter())
                .map(|e| budget.rescope(ts, e, map.len(), map, ys + arity))
                .collect();
            map.truncate(before);
            placed
        };
    // a constructor's target indices (scoped Γ_P ++ fields) placed likewise at `depth`
    let target_at = |ci: usize, field_lv: &[usize], depth: usize| -> Result<Vec<TmId>, Over> {
        let mut map: Vec<usize> = (0..np).collect();
        map.extend(field_lv.iter().copied());
        (ts.arg_vec(cons[ci].target_indices).into_iter())
            .map(|e| budget.rescope(ts, e, map.len(), &map, depth))
            .collect()
    };

    // --- the eliminators' shared argument telescope: params | motives | methods ---
    let ns = sig.sorts.len();
    let nc = sig.cons.len();
    let klvl = ts.level(kappa.clone());
    let type_k = ts.add(Tm::Type(klvl));
    let motive_level = |j: usize| np + j;
    let method_level = |ci: usize| np + ns + ci;
    let mut prefix: Vec<(Name, TmId)> = params.clone();
    budget.turn_to(ts, None)?;
    for j in 0..ns {
        budget.check(ts)?;
        // P_j : (δ : Δ_j) → (x : X_j ps δ) → Type κ
        let here = np + j;
        let delta = delta_at(j as u32, here)?;
        let ni = delta.len();
        let dom = sort_generic(j as u32, here + ni, here);
        let p_ty = pis(ts, &delta, ts.add(Tm::Pi(ts.name("x"), dom, type_k)));
        let pname = if ns == 1 {
            "P".to_string()
        } else {
            format!("P{j}")
        };
        prefix.push((ts.name(&pname), p_ty));
    }
    // per constructor, besides its method type: the ι-rule's two sides as open terms (`Iota`).
    // method types first (they extend `prefix` one by one); the hypothesis domains are kept for
    // the ι sides' λȳ (names) — one entry per field, `Some` for a recursive one
    type Doms = Vec<(Name, TmId)>;
    let mut hyp_doms: Vec<Vec<Option<Doms>>> = Vec::with_capacity(nc);
    for (ci, c) in sig.cons.iter().enumerate() {
        budget.turn_to(ts, Some(ci))?;
        let base = method_level(ci);
        assert_eq!(prefix.len(), base);
        let info = &cons[ci];
        let mut mtele: Vec<(Name, TmId)> = Vec::new();
        let mut field_lv: Vec<usize> = Vec::new();
        let mut hyp_lv: Vec<Option<usize>> = Vec::new(); // level of field i's hypothesis, if recursive
        let mut hyps: Vec<Option<Doms>> = Vec::new();
        // the source context's level map for field i's type — params ++ the earlier fields' levels
        // here — kept as the loop goes (`field_lv` with the parameters in front; rebuilding it
        // per field was quadratic in the fields)
        let mut map: Vec<usize> = (0..np).collect();
        for (i, kind) in info.kinds.iter().enumerate() {
            let ((fname, fty), depth_here) = (ts.field(info.fields, i), base + mtele.len());
            assert_eq!(
                map.last().copied(),
                field_lv.last().copied().or((np > 0).then(|| np - 1))
            );
            let fty = budget.rescope(ts, fty, np + i, &map, depth_here)?;
            mtele.push((fname, fty));
            let mut hyp = None;
            if let FieldKind::Rec { sort, arity, .. } = kind {
                // rᴰ : (ȳ : Ā) → P_sort ē' (r ȳ), the Ā peeled off the field's (placed) type
                let depth_h = base + mtele.len();
                let mut doms: Doms = Vec::new();
                let mut cur = fty;
                for j in 0..*arity as usize {
                    match ts.get(cur) {
                        Tm::Pi(y, a, b) => {
                            // from under the j domains before it to under the field r and then them
                            doms.push((y, budget.shift_from(ts, a, j, 1)?));
                            cur = b;
                        }
                        _ => unreachable!("recursive field type has fewer Π than its arity"),
                    }
                }
                let depth_in = depth_h + *arity as usize;
                let r = var_at(ts, depth_in, depth_here);
                let ys: Vec<_> = (0..*arity as usize)
                    .map(|q| var_at(ts, depth_in, depth_h + q))
                    .collect();
                let p = var_at(ts, depth_in, motive_level(*sort as usize));
                let idx = rec_indices_at(kind, &mut map, depth_h)?;
                let hyp_ty = pis(
                    ts,
                    &doms,
                    ts.add(Tm::App(apps(ts, p, &idx), apps(ts, r, &ys))),
                );
                mtele.push((ts.name(&format!("{}ᴰ", ts.name_str(fname))), hyp_ty));
                hyp = Some(doms);
                hyp_lv.push(Some(depth_h));
            } else {
                hyp_lv.push(None);
            }
            field_lv.push(depth_here);
            map.push(depth_here);
            hyps.push(hyp);
        }
        let depth_end = base + mtele.len();
        // P_s ē at `depth` (the sort instance the constructor and its faces inhabit, read as a
        // motive instance), and the target P_s ē (c …) given the dimension terms
        let motive_at = |depth: usize| -> Result<TmId, Over> {
            let p = var_at(ts, depth, motive_level(c.sort as usize));
            Ok(apps(ts, p, &target_at(ci, &field_lv, depth)?))
        };
        let target = |depth: usize, dims: &[TmId]| -> Result<TmId, Over> {
            let motive = motive_at(depth)?;
            Ok(ts.add(Tm::App(motive, con_at(ci, &field_lv, depth, dims))))
        };
        let m_ty = match &info.path {
            // … → P_s ē (c x̄): the motive at the constructor's own indices
            None => pis(ts, &mtele, target(depth_end, &[])?),
            // … → the extension type over the dimensions around P_s ē (c ps x̄ ī) whose boundary is
            // the constructor's faces read DEPENDENTLY — the face conditions of the method, which
            // application then enforces by computation (eliminators.md; extension-types.md §7)
            Some(b) => {
                // the faces read at depth_end (parameters at their levels, fields and hypotheses
                // at this telescope's), the dimensions the extension type's own binders
                let repl: Vec<TmId> = (0..np)
                    .chain(field_lv.iter().copied())
                    .map(|l| var_at(ts, depth_end, l))
                    .collect();
                let hyps: Vec<Option<TmId>> = (0..np)
                    .map(|_| None)
                    .chain(hyp_lv.iter().map(|h| h.map(|l| var_at(ts, depth_end, l))))
                    .collect();
                let read = |depth: usize, _: &[TmId], m: TmId| {
                    dep(
                        ts,
                        &cons,
                        m,
                        &Dep {
                            budget,
                            np,
                            src: np + info.fields.len(),
                            repl: &repl,
                            hyps: &hyps,
                            dst: depth_end,
                            under: depth - depth_end,
                            method: &|k, at| var_at(ts, at, method_level(k)),
                            motive: &|s, at| var_at(ts, at, motive_level(s as usize)),
                        },
                    )
                    .map(|r| r.1)
                };
                let ext = ext_ty(ts, b, depth_end, &target, &read)?;
                pis(ts, &mtele, ext)
            }
        };
        prefix.push((ts.name(&format!("m{}", c.name)), m_ty));
        hyp_doms.push(hyps);
    }
    let depth_x = np + ns + nc;
    assert_eq!(prefix.len(), depth_x);

    // ι: per constructor both sides, as OPEN terms in the context
    //     prefix (ps, P̄, m̄ — depth_x) ++ heads ++ fields of c ++ [i]
    // where `heads` is one variable per sort standing for the shared eliminator head
    // `elim_s ps P̄ m̄` (so that a rule costs its fields, not the whole prefix again).
    let build = |ci: usize| -> Result<Iota, Over> {
        let c = &sig.cons[ci];
        budget.turn_to(ts, Some(ci))?;
        let info = &cons[ci];
        let fbase = depth_x + ns; // level of field 0
        let nf = info.fields.len();
        let nd = info.dims as usize;
        let depth_b = fbase + nf + nd;
        // the eliminator of `sort` short of indices and scrutinee, at `depth`
        let head = |sort: u32, depth: usize| var_at(ts, depth, depth_x + sort as usize);
        let field_lv: Vec<usize> = (0..nf).map(|q| fbase + q).collect();
        // m_c's arguments x̄⁺ at depth_b: each field, a recursive one followed by its hypothesis
        // λȳ. head_j ē' (r ȳ)
        let mut args_plus: Vec<TmId> = Vec::new();
        // where the parameters and the fields before field i are, kept as the loop goes
        let mut map: Vec<usize> = (0..np).collect();
        for (i, kind) in info.kinds.iter().enumerate() {
            budget.check(ts)?;
            args_plus.push(var_at(ts, depth_b, fbase + i));
            match kind {
                FieldKind::Ext => {}
                FieldKind::Rec { sort, arity, .. } => {
                    let arity = *arity as usize;
                    let depth_in = depth_b + arity;
                    let r = var_at(ts, depth_in, fbase + i);
                    let ys: Vec<_> = (0..arity)
                        .map(|q| var_at(ts, depth_in, depth_b + q))
                        .collect();
                    let idx = rec_indices_at(kind, &mut map, depth_b)?;
                    let mut h = apps(
                        ts,
                        apps(ts, head(*sort, depth_in), &idx),
                        &[apps(ts, r, &ys)],
                    );
                    let doms = hyp_doms[ci][i]
                        .as_ref()
                        .expect("a recursive field has domains");
                    for q in (0..arity).rev() {
                        h = ts.add(Tm::Lam(doms[q].0, h));
                    }
                    args_plus.push(h);
                }
            }
            map.push(fbase + i);
        }
        let m = var_at(ts, depth_b, method_level(ci));
        let applied = apps(ts, m, &args_plus);
        // the dimensions ī as this context's last nd variables
        let dim_vars: Vec<TmId> = (0..nd)
            .map(|q| var_at(ts, depth_b, fbase + nf + q))
            .collect();
        let con_tm = con_at(ci, &field_lv, depth_b, &dim_vars);
        let tgt = target_at(ci, &field_lv, depth_b)?;
        // lhs: head_s ē (c …);  rhs: m_c x̄⁺, or (m_c x̄⁺) @ ī for a constructor with dimensions
        let lhs = ts.add(Tm::App(apps(ts, head(c.sort, depth_b), &tgt), con_tm));
        let rhs = match &info.path {
            None => applied,
            Some(b) => at_dims(ts, b, applied, &dim_vars),
        };
        Ok(Iota { lhs, rhs })
    };
    let rules: Vec<Iota> = (0..nc).map(build).collect::<Result<_, Over>>()?;
    for (cd, iota) in cons.iter_mut().zip(rules) {
        cd.iota = iota;
    }

    // --- sorts: formation and eliminator types ---
    let mut sorts = Vec::with_capacity(ns);
    budget.turn_to(ts, None)?;
    for (si, s) in sig.sorts.iter().enumerate() {
        // (each eliminator's type spells the whole prefix out: sorts × prefix terms in all)
        budget.check(ts)?;
        let lvl = ts.level(sig.level.clone());
        // X : (ps : Γ_P) → (δ : Δ) → Type ℓ
        let formation_ty = pis(
            ts,
            &params,
            pis(ts, &delta_at(si as u32, np)?, ts.add(Tm::Type(lvl))),
        );
        // elim_X : (ps P̄ m̄) → (δ : Δ) → (x : X ps δ) → P_X δ x
        let mut tele = prefix.clone();
        let delta = delta_at(si as u32, depth_x)?;
        let ni = delta.len();
        tele.extend(delta.iter().copied());
        tele.push((ts.name("x"), sort_generic(si as u32, depth_x + ni, depth_x)));
        let depth_r = depth_x + ni + 1;
        let p = var_at(ts, depth_r, motive_level(si));
        let ds: Vec<_> = (0..ni).map(|i| var_at(ts, depth_r, depth_x + i)).collect();
        let x = var_at(ts, depth_r, depth_x + ni);
        let elim_ty = pis(ts, &tele, ts.add(Tm::App(apps(ts, p, &ds), x)));
        let cons_of: Vec<u32> = sig
            .cons
            .iter()
            .enumerate()
            .filter(|(_, c)| c.sort as usize == si)
            .map(|(i, _)| i as u32)
            .collect();
        sorts.push(SortDecl {
            name: s.name.as_str().into(),
            nindices: ni as u32,
            formation_ty,
            elim_ty,
            cons: cons_of,
        });
    }
    budget.check(ts)?;
    Ok(DataDecl {
        id,
        block: crate::syntax::Block { start: 0, end: 0 },
        trace: crate::trace::Trace::default(),
        mentions: Vec::new(),
        admission: crate::trust::Admission::Checked,
        home: 0,
        level: sig.level.clone(),
        level_names: sig
            .level_names
            .iter()
            .map(|s| Arc::from(s.as_str()))
            .collect(),
        level_params: nlp,
        params: ts.fields(&params),
        sorts,
        cons,
    })
}

/// Why a prepared declaration carries no derived content.
#[derive(Debug)]
pub(crate) enum NotDerived {
    /// The signature's shape does not allow deriving ([`check_shape`]): the condition that failed, in words.
    Shape(&'static str),
    /// Reading its boundaries ([`check_shape`]) or deriving from them ([`derive`]) met the step
    /// limit or the end of the stack.
    Limit(Error),
}

impl NotDerived {
    pub(crate) fn into_error(self) -> Error {
        match self {
            NotDerived::Shape(why) => sig_err(why),
            NotDerived::Limit(refusal) => refusal,
        }
    }
}

/// What bounds [`derive`]: how many terms and how many run entries ([`Terms::run_entries`]) the
/// arena held when it started, the most of either it may add, and the stack of the thread it runs
/// on.
struct Budget {
    start: usize,
    start_entries: usize,
    max: u64,
    stack: StackBudget,
    /// The constructor being derived from (`None`: the sorts' own types), for the refusal.
    con: std::cell::Cell<Option<usize>>,
}
/// Which part of the budget is spent.
#[derive(Clone, Copy)]
enum Over {
    Terms,
    Entries,
    Stack,
}
impl Budget {
    fn built(&self, ts: &Terms) -> u64 {
        (ts.nodes_written() - self.start) as u64
    }
    fn entries(&self, ts: &Terms) -> u64 {
        (ts.run_entries() - self.start_entries) as u64
    }
    /// Checks the counts, then records `con` as the constructor being derived from. In that order,
    /// so that an overrun is reported against what built it.
    fn turn_to(&self, ts: &Terms, con: Option<usize>) -> Result<(), Over> {
        self.check(ts)?;
        self.con.set(con);
        Ok(())
    }
    fn check(&self, ts: &Terms) -> Result<(), Over> {
        if self.built(ts) > self.max {
            Err(Over::Terms)
        } else if self.entries(ts) > self.max {
            Err(Over::Entries)
        } else {
            Ok(())
        }
    }
    /// Probe the stack, then [`Budget::check`]: called on entering a level of a recursion as deep as
    /// a face is nested.
    fn descend(&self, ts: &Terms) -> Result<(), Over> {
        if self.stack.exhausted() {
            return Err(Over::Stack);
        }
        self.check(ts)
    }
    /// The refusal of a declaration whose signature has the shape to derive from but whose
    /// constructors' and eliminators' terms this budget cannot build.
    fn stopped(&self, ts: &Terms, sig: &DataSig, over: Over) -> Error {
        let con = self.con.get().map(|ci| &sig.cons[ci]);
        let at = match con {
            Some(c) => format!("constructor `{}`", c.name),
            None => "the sorts' formation and eliminator types".to_string(),
        };
        let grows = "what is built grows with the parameters × (constructors + recursive fields + sorts), with the sorts × (sorts + constructors), and with every use of a type that several fields or indices share. If the declaration is meant to be this large, raise the step limit";
        let why = match (over, con) {
            (Over::Terms, Some(c)) if !c.boundary.is_empty() => format!(
                "deriving the eliminator's treatment of constructor `{}`'s boundary built more than the step limit of {} terms ({} by the time it stopped, in the whole declaration). Its faces are read for the method type, an earlier constructor as its method and a recursive argument with its hypothesis. Compositions nested in a face make those readings grow quickly. Apart from the faces, {grows}",
                c.name,
                self.max,
                self.built(ts)
            ),
            (Over::Terms, _) => format!(
                "deriving this declaration's constructors and eliminators built more than the step limit of {} terms ({} by the time it stopped, at {at}). In general, {grows}",
                self.max,
                self.built(ts)
            ),
            (Over::Entries, _) => format!(
                "deriving this declaration's constructors and eliminators wrote more than {} arguments, record fields and level arguments into their terms ({} by the time it stopped, at {at}). These are held to the same number as the terms, the step limit. In general, {grows}",
                self.max,
                self.entries(ts)
            ),
            (Over::Stack, Some(c)) => format!(
                "deriving the eliminator's treatment of constructor `{}`'s boundary: a face {}",
                c.name,
                nested_too_deep(self.stack)
            ),
            (Over::Stack, None) => unreachable!("only the reading of a face probes the stack"),
        };
        let limit = match over {
            Over::Terms | Over::Entries => crate::store::Resource::Steps,
            Over::Stack => crate::store::Resource::Stack,
        };
        Error {
            limit: Some(limit),
            ..Error::new(ErrorKind::ResourceLimit, why)
        }
    }
    /// [`rescope`]. It and the copies below check the counts before every node they
    /// add, so that the one copy that crosses the limit is abandoned part-way rather than
    /// finished. A type from a Rust caller or a cache artifact can be as large as the arena.
    fn rescope(
        &self,
        ts: &Terms,
        t: TmId,
        src: usize,
        map: &[usize],
        dst: usize,
    ) -> Result<TmId, Over> {
        rescope_each(ts, t, src, map, dst, &|ts| self.check(ts))
    }
    /// `t` — scoped in a source context of depth `src` — with every free variable replaced: the
    /// variable at source *level* `l` becomes the TERM `repl[l]`, all of them scoped in one target
    /// context (and weakened as the substitution passes under `t`'s own binders). [`rescope`] is
    /// the special case where every replacement is a variable; this general form instantiates a
    /// path constructor's dimensions at an endpoint or at an annotation's binders (`derive`'s
    /// reading of a boundary by substitution).
    fn subst_levels(&self, ts: &Terms, t: TmId, src: usize, repl: &[TmId]) -> Result<TmId, Over> {
        assert_eq!(repl.len(), src);
        let mut var = |ts: &Terms, _, i: u32, under: u32| {
            // weaken the replacement past the binders entered so far
            self.shift(ts, repl[ix_at(src, i as usize) as usize], under as usize)
        };
        ts.rebuild_free_vars_each(t, None, &mut var, |ts| self.check(ts))
    }
    fn shift(&self, ts: &Terms, t: TmId, by: usize) -> Result<TmId, Over> {
        self.shift_from(ts, t, 0, by)
    }
    /// `t` weakened by `by` more binders put in `from` binders out, wherever it stands: every free
    /// variable of index `from` or more raised by `by`, the nearer ones and the binders inside `t`
    /// untouched ([`rescope`] into a context `by` deeper, without building the map). `by == 0` is `t`
    /// itself.
    fn shift_from(&self, ts: &Terms, t: TmId, from: usize, by: usize) -> Result<TmId, Over> {
        self.check(ts)?;
        if by == 0 {
            return Ok(t);
        }
        let mut var = |ts: &Terms, _, i: u32, under: u32| {
            self.check(ts)?;
            let by = if i as usize >= from { by } else { 0 };
            let by = u32::try_from(by).expect("context depth fits u32");
            Ok(ts.add(Tm::Var(Ix(raised(raised(i, by), under)))))
        };
        ts.rebuild_free_vars_each(t, None, &mut var, |ts| self.check(ts))
    }
}

// ------------------------------------------------------------------------------------------
// The walk over a signature (R1–R6: indexed sorts, higher constructors) and its boundaries
// ------------------------------------------------------------------------------------------

use crate::Globals;
use crate::error::{Error, ErrorKind, Own, Part, words};
use crate::eval::Ev;
use crate::published::View;
use crate::scope::{Place, Vars, scope_ok_at};
use crate::stack::StackBudget;
use crate::store::Limits;

pub(crate) fn sig_err(msg: impl Into<String>) -> Error {
    Error::new(ErrorKind::InvalidSignature, msg)
}

/// `ℓ_A ≤ ℓ_X` on normal forms: `ℓ_A ⊔ ℓ_X = ℓ_X`.
fn fits(l_a: &Level, l_x: &Level) -> bool {
    l_a.max(l_x) == *l_x
}

/// The universe that a stated type has to fit in, and the words for one that does not, given its level and the universe's.
type Most<'a> = (&'a Level, &'a dyn Fn(String, String) -> String);

/// What the walk over a declaration asks of a checker. Each term has passed the scope walk where it stands.
pub trait Typing {
    type Cx: Clone;
    fn empty(&mut self) -> Self::Cx;
    /// From here on terms may name the data declaration itself. False: this checker cannot take it in.
    fn sees_itself(&mut self) -> bool {
        true
    }
    /// Called when the walk ends and has found no fault.
    fn found_nothing(&mut self) {}
    /// The universe of the type `a`; none if this checker does not tell.
    fn universe(&mut self, cx: &Self::Cx, a: TmId) -> Result<Option<Level>, Error>;
    /// One more variable: of the type `a`, or a dimension.
    fn bind(&mut self, cx: &Self::Cx, x: Name, a: Option<TmId>) -> Self::Cx;
    /// `terms` of the first context instantiate the telescope `tys` over the second, which is a prefix of it.
    fn instance(&mut self, cx: [&Self::Cx; 2], tys: &[TmId], terms: &[TmId]) -> Result<(), Error>;
    /// Where the face holds, the term has the sort, which stands in the second context.
    fn face(&mut self, cx: [&Self::Cx; 2], face_sort_term: [TmId; 3]) -> Result<(), Error>;
    /// Whether the walk calls `differ` on each pair of faces.
    fn compares(&self) -> bool {
        true
    }
    /// The values of `both`, if they differ where the face holds.
    fn differ(
        &mut self,
        cx: [&Self::Cx; 2],
        face_sort: [TmId; 2],
        both: [TmId; 2],
    ) -> Option<[Part; 2]>;
}

/// With no checker, the walk finds what the shape and the scope of a declaration tell.
impl Typing for () {
    type Cx = ();
    fn empty(&mut self) {}
    fn universe(&mut self, _: &(), _: TmId) -> Result<Option<Level>, Error> {
        Ok(None)
    }
    fn bind(&mut self, _: &(), _: Name, _: Option<TmId>) {}
    fn instance(&mut self, _: [&(); 2], _: &[TmId], _: &[TmId]) -> Result<(), Error> {
        Ok(())
    }
    fn face(&mut self, _: [&(); 2], _: [TmId; 3]) -> Result<(), Error> {
        Ok(())
    }
    fn compares(&self) -> bool {
        false
    }
    fn differ(&mut self, _: [&(); 2], _: [TmId; 2], _: [TmId; 2]) -> Option<[Part; 2]> {
        None
    }
}

/// A walk over a declaration: the scope pass is its own, and the typing is asked for.
pub(crate) struct Walk<'a, 'v, T> {
    ev: Ev<'a, 'v>,
    st: &'a mut Store<'v>,
    levels: &'a [Arc<str>],
    typing: &'a mut T,
}

/// A context of the checker's, and its size.
pub(crate) type At<C> = (C, Vars);

impl<'a, 'v, T: Typing> Walk<'a, 'v, T> {
    pub(crate) fn new(
        view: &'a View<'_>,
        st: &'a mut Store<'v>,
        levels: &'a [Arc<str>],
        typing: &'a mut T,
    ) -> Self {
        let ev = view.ev_in(st);
        Walk {
            ev,
            st,
            levels,
            typing,
        }
    }

    pub(crate) fn empty(&mut self) -> At<T::Cx> {
        (self.typing.empty(), Vars { all: 0, dims: 0 })
    }

    fn nlevels(&self) -> u32 {
        u32::try_from(self.levels.len()).expect("level parameter count fits u32")
    }

    fn scope_ok(&mut self, cx: &At<T::Cx>, t: TmId) -> Result<(), Error> {
        let nlevels = self.nlevels();
        scope_ok_at(&self.ev, self.st, t, Place::Term, cx.1, nlevels)
    }

    fn bind(&mut self, cx: &At<T::Cx>, x: Name, a: Option<TmId>) -> At<T::Cx> {
        let (all, dims) = (cx.1.all + 1, cx.1.dims + u32::from(a.is_none()));
        (self.typing.bind(&cx.0, x, a), Vars { all, dims })
    }

    /// A declared universe: scoped and small.
    pub(crate) fn level_ok(&self, l: &Level) -> Result<(), Error> {
        crate::scope::declared_level_ok(self.ev.terms(), l, self.nlevels())
    }

    /// `l` for a message: by the names of the parameters, parenthesized to stand after `Type`.
    fn level_words(&self, l: &Level) -> String {
        let named = |p: LevelParam| self.levels.get(p.0 as usize);
        let s = l.show_with(&|p| named(p).map_or(format!("α{}", p.0), |n| n.to_string()));
        if s.contains(' ') { format!("({s})") } else { s }
    }

    /// One entry of a telescope that a declaration states: `a` is scoped and typed in `cx`, and `x` is bound. With `most` the type
    /// has to fit in that universe (R6). `here` puts a refusal of the checker's in its place.
    pub(crate) fn bind_stated(
        &mut self,
        cx: &At<T::Cx>,
        (x, a): (Name, TmId),
        here: &dyn Fn(Error) -> Error,
        most: Option<Most<'_>>,
    ) -> Result<At<T::Cx>, Error> {
        self.scope_ok(cx, a).map_err(here)?;
        let l = self.typing.universe(&cx.0, a).map_err(here)?;
        if let Some((l, (most, too_large))) = l.zip(most).filter(|(l, most)| !fits(l, most.0)) {
            let words = too_large(self.level_words(&l), self.level_words(most));
            return Err(sig_err(words));
        }
        Ok(self.bind(cx, x, Some(a)))
    }
}

/// The shape and the scope of a signature, with nothing typed.
pub(crate) fn in_shape<'v>(
    view: View<'_>,
    st: &mut Store<'v>,
    (id, sig, derived): (DataId, &DataSig, Option<&DataDecl>),
    limits: &Limits,
) -> Result<(), Error> {
    let (datas, cons, decl) = (id.0, sig.cons.clone(), None);
    let view = view.within(crate::published::Bound {
        datas,
        ..view.items.bound()
    });
    signature_ok(view, st, (id, sig), limits, &mut ())
        .map_err(|no| no.seen_with(Own { id, cons, decl }))?;
    // (the faces, which may name the declaration's own constructors)
    let Some(own) = derived.map(|it| view.with_own_data(it)) else {
        return Ok(());
    };
    boundaries_ok(own, st, id, &mut ())
}

impl Globals {
    /// What is wrong with a data declaration that this session has refused under the id `id`, as far as `typing` finds it. It admits nothing.
    pub fn fault_of_data<T: Typing>(
        &self,
        limits: Limits,
        (id, sig): (DataId, &DataSig),
        typing: &mut T,
    ) -> Option<Error> {
        let view = self.view();
        let (datas, cons) = (id.0, sig.cons.clone());
        let view = view.within(crate::published::Bound {
            datas,
            ..view.items.bound()
        });
        let found = self.in_small_task(limits, |_, st| {
            st.met.begin(Block { start: 0, end: 0 });
            let (found, decl) = match signature_ok(view, st, (id, sig), &limits, typing) {
                Err(no) => (no, None),
                Ok(()) if sig.cons.iter().all(|c| c.boundary.is_empty()) => {
                    typing.found_nothing();
                    return None;
                }
                Ok(()) => {
                    let decl = derive(view.terms, id, sig, &limits).ok()?;
                    let own = typing.sees_itself().then(|| view.with_own_data(&decl))?;
                    let found = boundaries_ok(own, st, id, typing);
                    (
                        found.inspect(|()| typing.found_nothing()).err()?,
                        Some(decl),
                    )
                }
            };
            let mut reads = st.reads().clone();
            (reads.reads).retain(|r| r.item() != crate::globals::ItemRef::Data(id));
            Some(found.seen_with(Own { id, cons, decl }).having_read(reads))
        });
        found.ok()?.filter(|it| it.limit.is_none())
    }

    /// Likewise of a record.
    pub fn fault_of_record<T: Typing>(
        &self,
        limits: Limits,
        sig: &crate::record::RecordSig,
        typing: &mut T,
    ) -> Option<Error> {
        let (view, ts) = (self.view(), self.terms());
        let named =
            |all: &[(String, TmId)]| Vec::from_iter(all.iter().map(|(x, a)| (ts.name(x), *a)));
        let levels = Vec::from_iter(sig.level_names.iter().map(|s| Arc::from(s.as_str())));
        let stated = crate::record::Stated {
            name: &sig.name,
            levels: &levels,
            level: &sig.level,
            params: named(&sig.params),
            fields: named(&sig.fields),
        };
        let found = self.in_small_task(limits, |_, st| {
            st.met.begin(Block { start: 0, end: 0 });
            let found = crate::record::stated_ok(view, st, &stated, typing);
            let found = found.inspect(|_| typing.found_nothing()).err()?;
            Some(found.having_read(st.reads().clone()))
        });
        found.ok()?.filter(|it| it.limit.is_none())
    }
}

/// Every term of a signature with the class that its place asks for and the size of the context it
/// is scoped in (`DataSig`'s field
/// documentation; the contexts [`signature_ok`] checks them in and [`derive`] re-scopes them
/// from): parameter k under k parameters; sort index i under Γ_P and i indices; an external field
/// under Γ_P and the earlier EXTERNAL fields; an infinitary domain under those and the earlier
/// domains, the instance's indices under all the domains; the target's indices under Γ_P and the
/// externals; a boundary's cofibrations and terms under Γ_P, ALL fields and the dimensions.
pub(crate) fn sig_terms(sig: &DataSig) -> Vec<(TmId, Place, Vars)> {
    let at = |n: usize| u32::try_from(n).expect("context depth fits u32");
    let vars = |all: usize, dims: usize| Vars {
        all: at(all),
        dims: at(dims),
    };
    let term = |t: &TmId, depth: usize| (*t, Place::Term, vars(depth, 0));
    let np = sig.params.len();
    let mut out = Vec::new();
    for (k, (_, a)) in sig.params.iter().enumerate() {
        out.push(term(a, k));
    }
    for s in &sig.sorts {
        for (i, (_, a)) in s.indices.iter().enumerate() {
            out.push(term(a, np + i));
        }
    }
    for c in &sig.cons {
        let mut ext = 0usize;
        for f in &c.fields {
            match f {
                FieldSig::Ext { ty, .. } => {
                    out.push(term(ty, np + ext));
                    ext += 1;
                }
                FieldSig::Rec { doms, indices, .. } => {
                    for (j, (_, a)) in doms.iter().enumerate() {
                        out.push(term(a, np + ext + j));
                    }
                    for e in indices {
                        out.push(term(e, np + ext + doms.len()));
                    }
                }
            }
        }
        for e in &c.target_indices {
            out.push(term(e, np + ext));
        }
        let depth_b = vars(np + c.fields.len() + c.dims.len(), c.dims.len());
        for (phi, m) in &c.boundary {
            out.push((*phi, Place::Cof, depth_b));
            out.push((*m, Place::Term, depth_b));
        }
    }
    out
}

/// The roots of a signature's terms: what a prepared declaration's mentions are read from when
/// nothing was derived from it (`Globals::prepare_data`).
pub(crate) fn sig_roots(sig: &DataSig) -> Vec<TmId> {
    sig_terms(sig).into_iter().map(|(t, ..)| t).collect()
}

/// Whether `sig` has the SHAPE [`derive`] needs — the purely syntactic part of what
/// [`signature_ok`] establishes, checked without evaluating anything so that a whole file's
/// declarations can be derived and frozen before any of it is typed (`docs/parallelism.md`, stage
/// two, Phase A). Exactly derive's needs and nothing more. Whatever this refuses,
/// [`signature_ok`] rejects. Condition by condition, with where it makes the same refusal:
///
/// - at least one sort — `signature_ok`'s first test;
/// - every constructor's target sort and every recursive field's sort in range — its
///   "targets sort #k of n" tests;
/// - as many target / instance index terms as that sort's telescope is long — `check_indices`'s
///   count test, made for the target and for every recursive field;
/// - every signature term's free de Bruijn indices below the depth it is scoped at
///   ([`sig_terms`]) — for parameters, index types, field types, infinitary domains and index
///   terms: `Walk::scope_ok` in exactly those contexts (`UnboundVariable`); for a boundary's
///   cofibrations: `equation_of` (only an equation between the constructor's own dimensions and
///   `0`/`1` passes; any other variable is "not ONE equation"); for a boundary's terms:
///   `bdry_term_ok`, which meets every variable in one of five positions and refuses an index
///   past the context in each — a head (must be a recursive field's level), a parameter of a
///   path constructor or of the sort instance (must be parameter level k), a dimension argument
///   or composition endpoint (`is_dim`: a dimension's level or a tube's binder), and any
///   variable inside an external subterm or an index term of the sort instance (`mentions`:
///   "ill-scoped"), with λ and tube binders counted as locals — all inside `boundary_shape_ok`;
/// - `boundary_shape_ok` itself, which `signature_ok` runs per constructor (the same call,
///   so every refusal in it is the signature check's too) — among its conditions: the type a
///   boundary's composition is taken at, or a boundary coercion's line, names a sort index this
///   declaration actually has (`bdry_sort_instance_ok`), since derivation indexes the motives
///   by it.
///
/// What derive does NOT need is deliberately not looked at: holes (`Tm::Meta`) and references
/// to definitions, sorts, constructors, eliminators and records of ANY id are leaves to
/// `rescope`/`subst_levels` and are copied through; whether they exist, and everything about
/// types, is the signature check's and the boundary check's to judge, in their words.
///
/// `limits` bounds the reading of the boundaries ([`WalkBudget`]). Past it the answer is
/// [`NotDerived::Limit`], which says nothing about the shape: the invariant above is about
/// [`NotDerived::Shape`] alone.
pub(crate) fn check_shape(
    ts: &Terms,
    id: DataId,
    sig: &DataSig,
    limits: &Limits,
) -> Result<(), NotDerived> {
    let no = |why| Err(NotDerived::Shape(why));
    if sig.sorts.is_empty() {
        return no("it declares no sort");
    }
    let instance = |sort: u32, indices: &[TmId]| match sig.sorts.get(sort as usize) {
        None => no("a constructor or field targets a sort it does not declare"),
        Some(s) if s.indices.len() != indices.len() => {
            no("a target or instance gives a sort the wrong number of indices")
        }
        Some(_) => Ok(()),
    };
    for c in &sig.cons {
        instance(c.sort, &c.target_indices)?;
        for f in &c.fields {
            if let FieldSig::Rec { sort, indices, .. } = f {
                instance(*sort, indices)?;
            }
        }
    }
    let mut needs = ScopeNeeds::default();
    for (t, _, vars) in sig_terms(sig) {
        if !vars_below(ts, t, vars.all, &mut needs) {
            return no("a term of it mentions a variable not in scope where it stands");
        }
    }
    let budget = WalkBudget::new(limits);
    for (ci, c) in sig.cons.iter().enumerate() {
        boundary_shape_ok(ts, id, sig, ci, c, &budget).map_err(|e| match e.kind {
            ErrorKind::ResourceLimit => NotDerived::Limit(e),
            _ => NotDerived::Shape(
                "a path constructor's boundary is outside the closed grammar of faces",
            ),
        })?;
    }
    Ok(())
}

/// For each node [`vars_below`] has visited, the least context depth its free variables fit in.
pub(crate) type ScopeNeeds = std::collections::HashMap<TmId, u32, crate::store::FixedState>;

/// Whether every free de Bruijn index of `t` is below `depth` — what `rescope`/`subst_levels`
/// in [`derive`] rely on (an index past the source context would underflow there). Holes and
/// references to items are leaves, whatever they name. A work list, not a recursion: this runs
/// on a prepared signature BEFORE its probed check, and a front end's flat application spine in
/// a parameter, index or field type is one `App` per argument deep (`stack.rs`). It computes,
/// once per NODE, the least context depth the node's free variables fit in — a property of the
/// node wherever it stands — so it is linear in the term's graph, not its tree: an elaborator's
/// zonked type shares a β-reduct's argument among the bound variable's occurrences and can be
/// exponentially larger as a tree (`Terms::rebuild_free_vars`, which the derivation then runs on
/// the same terms, keeps that sharing likewise).
///
/// `needs` holds those depths and is kept for all the terms of one declaration. A Rust caller or a
/// cache artifact can give K fields one N-node type, and with a memo per field the walk would visit
/// those N nodes K times, outside any count.
pub(crate) fn vars_below(ts: &Terms, t: TmId, depth: u32, needs: &mut ScopeNeeds) -> bool {
    // (node, whether its children are already computed)
    let mut work = vec![(t, false)];
    while let Some((n, ready)) = work.pop() {
        if needs.contains_key(&n) {
            continue;
        }
        match ts.get(n) {
            Tm::Var(i) => {
                needs.insert(n, i.0.saturating_add(1));
            }
            _ => {
                let kids = ts.children_under(n);
                if ready || kids.is_empty() {
                    let most = kids
                        .iter()
                        .map(|&(c, binders)| needs[&c].saturating_sub(binders))
                        .max()
                        .unwrap_or(0);
                    needs.insert(n, most);
                } else {
                    work.push((n, true));
                    work.extend(
                        kids.iter()
                            .filter(|(c, _)| !needs.contains_key(c))
                            .map(|&(c, _)| (c, false)),
                    );
                }
            }
        }
    }
    needs[&t] <= depth
}

/// Whether `t` mentions a variable of its context whose de Bruijn index lies in `indices`, and how
/// many nodes were looked at to tell. It uses a work list, not recursion, so a term as deep as flat
/// source can make it does not overflow the stack. A node met again under the same number of
/// binders is skipped, as in [`Terms::rebuild_free_vars`], so the cost follows the term's graph
/// (times the binder depths a shared node is met at), not its tree.
pub(crate) fn mentions_between(ts: &Terms, t: TmId, indices: std::ops::Range<u32>) -> (bool, u64) {
    if indices.is_empty() {
        return (false, 0);
    }
    let mut met: std::collections::HashSet<(TmId, u32), crate::store::FixedState> =
        Default::default();
    let mut work = vec![(t, 0u32)];
    while let Some((n, under)) = work.pop() {
        if !met.insert((n, under)) {
            continue;
        }
        if let Tm::Var(i) = ts.get(n)
            && i.0 >= under
            && indices.contains(&(i.0 - under))
        {
            return (true, met.len() as u64);
        }
        ts.push_children_under(n, under, &mut work);
    }
    (false, met.len() as u64)
}

/// R1–R6 for sorts with indices and higher constructors. Every external type and
/// every index term is checked in a context holding only the parameters and the constructor's
/// earlier external fields (plus, for an infinitary domain or an instance's indices, the
/// earlier domains): the sorts do not exist in `g` and the recursive fields are never bound, so
/// a signature cannot even *state* a non-positive occurrence, nor index a sort over a sort (R5).
/// What is checked: the parameter telescope; the signature's universe well-scoped; each index
/// telescope a telescope of types fitting that universe (no large indices, `core.md` (levels));
/// every external type a type whose universe fits it (R6); sort references in range; every
/// target and instance index list as long as its sort's telescope and typed by it, instantiated
/// at the parameters and the earlier index terms; and each constructor's boundary SHAPE and
/// GRAMMAR (`boundary_shape_ok`: single-equation faces over the constructor's own dimensions,
/// none constant or repeated, terms in the closed grammar) — the faces' TYPING and their
/// agreement on overlaps wait until the derived declaration is in view (`boundaries_ok`).
fn signature_ok<'v, T: Typing>(
    view: View<'_>,
    st: &mut Store<'v>,
    (id, sig): (DataId, &DataSig),
    limits: &Limits,
    typing: &mut T,
) -> Result<(), Error> {
    if sig.sorts.is_empty() {
        return Err(sig_err("a data declaration needs at least one sort"));
    }
    let names: Arc<[Arc<str>]> = sig
        .level_names
        .iter()
        .map(|s| Arc::from(s.as_str()))
        .collect();
    let ts = view.terms;
    // Γ_P
    let budget = WalkBudget::new(limits);
    let w = &mut Walk::new(&view, st, &names, typing);
    let mut pcx = w.empty();
    for (x, a) in &sig.params {
        let here = |e| within(&format!("parameter `{x}`"), e);
        pcx = w.bind_stated(&pcx, (ts.name(x), *a), &here, None)?;
    }
    // sorts: one universe for all of them (R6: `sig.level`), each with its index telescope over
    // Γ_P — the sorts themselves are not in scope there (R5), and every index type fits the
    // universe (no large indices)
    w.level_ok(&sig.level)
        .map_err(|e| within("the signature's universe", e))?;
    for s in &sig.sorts {
        let here = |e| within(&format!("the indices of sort `{}`", s.name), e);
        let mut dcx = pcx.clone();
        for (x, a) in &s.indices {
            let too_large = |l, most| {
                format!(
                    "sort `{}`: the index `{x}` ranges over a type in `Type {l}`, which does not fit in the sort's `Type {most}` (no large indices)",
                    s.name
                )
            };
            let most = Some((&sig.level, &too_large as _));
            dcx = w.bind_stated(&dcx, (ts.name(x), *a), &here, most)?;
        }
    }
    // `terms`, written in `cx` (an extension of `pcx`), instantiate sort `tgt`'s index telescope:
    // as many as it is long, each checked against its index type under the parameters (generic)
    // and the earlier terms
    let check_indices = |cx: &At<T::Cx>,
                         w: &mut Walk<'_, 'v, T>,
                         tgt: u32,
                         terms: &[TmId],
                         what: &dyn Fn() -> String| {
        let delta = &sig.sorts[tgt as usize].indices;
        if terms.len() != delta.len() {
            return Err(sig_err(format!(
                "{}: sort `{}` takes {} index term(s) but is given {}",
                what(),
                sig.sorts[tgt as usize].name,
                delta.len(),
                terms.len()
            )));
        }
        for &e in terms {
            w.scope_ok(cx, e).map_err(|e| within(&what(), e))?;
        }
        let tys: Vec<TmId> = delta.iter().map(|(_, a)| *a).collect();
        (w.typing.instance([&cx.0, &pcx.0], &tys, terms)).map_err(|e| within(&what(), e))
    };
    // constructors. A limit met while reading a boundary is reported last, as one met at
    // preparation is: what this check finds outside the boundary terms keeps its own error.
    let mut over_limit = None;
    for (ci, c) in sig.cons.iter().enumerate() {
        let here = |e| within(&format!("constructor `{}`", c.name), e);
        if sig.sorts.get(c.sort as usize).is_none() {
            return Err(sig_err(format!(
                "constructor `{}` targets sort #{} of {}",
                c.name,
                c.sort,
                sig.sorts.len()
            )));
        }
        // the boundary's SHAPE and GRAMMAR (its typing and agreement wait for the derived
        // declaration: `boundaries_ok`): faces `i = ε` / `i = j` over its own dimensions,
        // none constant or repeated, each term of the closed grammar
        if let Err(e) = boundary_shape_ok(ts, id, sig, ci, c, &budget) {
            if e.kind != ErrorKind::ResourceLimit {
                return Err(e);
            }
            over_limit.get_or_insert(e);
        }
        let mut ecx = pcx.clone(); // params + external fields so far: all an external type may see (R1)
        for f in &c.fields {
            match f {
                FieldSig::Ext { name, ty } => {
                    let too_large = |l, most| {
                        format!(
                            "constructor `{}`: field `{name}` lives in `Type {l}`, which does not fit in the sort's `Type {most}`",
                            c.name
                        )
                    };
                    let most = Some((&sig.level, &too_large as _));
                    ecx = w.bind_stated(&ecx, (ts.name(name), *ty), &here, most)?;
                }
                FieldSig::Rec {
                    name,
                    doms,
                    sort: tgt,
                    indices,
                } => {
                    if sig.sorts.get(*tgt as usize).is_none() {
                        return Err(sig_err(format!(
                            "constructor `{}`: recursive field `{name}` targets sort #{tgt} of {}",
                            c.name,
                            sig.sorts.len()
                        )));
                    }
                    let mut dcx = ecx.clone();
                    for (y, a) in doms {
                        let too_large = |l, most| {
                            format!(
                                "constructor `{}`: the domain `{y}` of infinitary field `{name}` lives in `Type {l}`, which does not fit in the sort's `Type {most}`",
                                c.name
                            )
                        };
                        let most = Some((&sig.level, &too_large as _));
                        dcx = w.bind_stated(&dcx, (ts.name(y), *a), &here, most)?;
                    }
                    // the instance's indices, under the infinitary binders
                    check_indices(&dcx, w, *tgt, indices, &|| {
                        format!(
                            "constructor `{}`: the indices of recursive field `{name}`",
                            c.name
                        )
                    })?;
                    // the recursive field itself is NOT bound in ecx (R1)
                }
            }
        }
        // the target's indices see the parameters and the external fields only
        check_indices(&ecx, w, c.sort, &c.target_indices, &|| {
            format!("constructor `{}`: the target's indices", c.name)
        })?;
    }
    over_limit.map_or(Ok(()), Err)
}

pub(crate) fn within(what: &str, e: Error) -> Error {
    e.after(format!("in {what}: "))
}

/// A boundary cofibration read as a CH equation over the constructor's `nd` dimensions (the
/// innermost `nd` binders at the boundary's depth, dimension `d` being index `nd - 1 - d`):
/// `i = ε` (a face), `i = j` (a diagonal), or an equation between constants. `None` when it is
/// not a single such equation (a conjunction, a disjunction, a foreign variable).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Equation {
    Face(Face),
    Constant(bool),
}

fn equation_of(ts: &Terms, phi: TmId, nd: usize) -> Option<Equation> {
    enum Atom {
        End(bool),
        Dim(u32),
    }
    let atom = |t| match ts.get(t) {
        Tm::I0 => Some(Atom::End(false)),
        Tm::I1 => Some(Atom::End(true)),
        Tm::Var(Ix(i)) if (i as usize) < nd => Some(Atom::Dim((nd - 1 - i as usize) as u32)),
        _ => None,
    };
    let Tm::CofEq(a, b) = ts.get(phi) else {
        return None;
    };
    Some(match (atom(a)?, atom(b)?) {
        (Atom::Dim(d), Atom::End(e)) | (Atom::End(e), Atom::Dim(d)) => {
            Equation::Face(Face::End { dim: d, end: e })
        }
        (Atom::Dim(d), Atom::Dim(e)) if d == e => Equation::Constant(true),
        (Atom::Dim(d), Atom::Dim(e)) => Equation::Face(Face::Diag {
            lo: d.min(e),
            hi: d.max(e),
        }),
        (Atom::End(d), Atom::End(e)) => Equation::Constant(d == e),
    })
}

/// `[i = ε ↦ m]` of a constructor whose boundary shape was checked (`boundary_shape_ok`), in the
/// order written.
fn faces_of(ts: &Terms, c: &ConSig) -> Vec<(Face, TmId)> {
    c.boundary
        .iter()
        .map(|&(phi, m)| match equation_of(ts, phi, c.dims.len()) {
            Some(Equation::Face(f)) => (f, m),
            _ => unreachable!("shape checked"),
        })
        .collect()
}

/// The boundary shapes the schema admits, and the closed grammar of boundary terms
/// (`signatures.md`'s BdryTm as `hits.md` lists it). Everything here is syntactic; the faces are
/// TYPED, and their agreement on overlaps checked, with the derived declaration in view, by
/// [`boundaries_ok`]. A face is ONE equation between the constructor's own dimensions and
/// `0`/`1` — `i = ε` or a diagonal `i = j` (Cavallo–Harper Def. 3.1); any set of them is a
/// boundary (their "empty or valid" condition, Def. 3.2(d), is not imposed: antt's composition
/// takes any tube cofibration, so every boundary shape has its eliminator method typed by the
/// extension type over the constructor's dimensions — `extension-types.md` §7). An equation that holds outright (`i = i`, `0 = 0`: the constructor would
/// be its face everywhere) or never (`0 = 1`: a dead face whose term would never be checked) is
/// refused.
fn boundary_shape_ok(
    ts: &Terms,
    id: DataId,
    sig: &DataSig,
    ci: usize,
    c: &ConSig,
    budget: &WalkBudget,
) -> Result<(), Error> {
    let nd = c.dims.len();
    if nd == 0 && !c.boundary.is_empty() {
        return Err(sig_err(format!(
            "constructor `{}` has a boundary but no dimension parameter",
            c.name
        )));
    }
    let mut faces_seen = std::collections::BTreeSet::new();
    for &(phi, _) in &c.boundary {
        match equation_of(ts, phi, nd) {
            Some(Equation::Face(f)) => {
                // the same face twice (in either orientation): its overlap is the whole face, so two
                // terms for it are one term or a disagreement — refused as saying nothing
                if !faces_seen.insert(f) {
                    let names: Vec<Name> = c.dims.iter().map(|d| ts.name(d)).collect();
                    return Err(sig_err(format!(
                        "constructor `{}`: the face `{}` is given twice",
                        c.name,
                        f.show(ts, &names)
                    )));
                }
            }
            Some(Equation::Constant(holds)) => {
                return Err(sig_err(format!(
                    "constructor `{}`: a boundary face whose equation {} (`i = i`, `0 = 0`, `0 = 1`) says nothing — {} (antt's docs/kernel/hits.md)",
                    c.name,
                    if holds { "always holds" } else { "never holds" },
                    if holds {
                        "the constructor would be its face everywhere"
                    } else {
                        "its term could never be reached or checked"
                    }
                )));
            }
            None => {
                return Err(sig_err(format!(
                    "constructor `{}`: a boundary face must be ONE equation between its own dimensions and `0`/`1` — no conjunction, disjunction or other variable (antt's docs/kernel/signatures.md R4; Cavallo–Harper Def. 3.1)",
                    c.name
                )));
            }
        }
    }
    // the grammar, at depth Γ_P ++ fields ++ dims
    let np = sig.params.len();
    let nf = c.fields.len();
    let rec_level =
        |l: usize| l >= np && l < np + nf && matches!(c.fields[l - np], FieldSig::Rec { .. });
    let scope = BdryScope {
        ts,
        id,
        sig,
        ci,
        np,
        depth: np + nf + nd,
        nd,
        rec_level: &rec_level,
        budget,
    };
    for &(_, m) in &c.boundary {
        bdry_term_ok(&scope, &mut Vec::new(), m, 0).map_err(|msg| {
            // (the walk has two limits: only a visit that was refused leaves the count above `max`)
            let limit = match budget.visits.get() > budget.max {
                true => crate::store::Resource::Steps,
                false => crate::store::Resource::Stack,
            };
            Error {
                limit: (msg.0 == ErrorKind::ResourceLimit).then_some(limit),
                ..Error::new(
                    msg.0,
                    format!("constructor `{}`: a boundary term {}", c.name, msg.1),
                )
            }
        })?;
    }
    Ok(())
}

pub(crate) type Why = (ErrorKind, String);

/// Refuses a boundary term that is outside the grammar. `why` ends the sentence that begins "a boundary term …".
#[cold]
fn bad<T>(why: impl Into<String>) -> Result<T, Why> {
    Err((ErrorKind::InvalidSignature, why.into()))
}

/// The end of a refusal that begins "a face …" or "a boundary term …".
fn nested_too_deep(stack: StackBudget) -> String {
    format!(
        "is nested deeper than the checker can follow on its {} MiB of stack (a limit of this build of the checker, not a judgment about the input; inputs close to it may pass on one build and not another)",
        stack.bytes() >> 20
    )
}

/// What bounds the grammar check of one declaration's boundaries ([`boundary_shape_ok`]). No
/// counted or probed pass has read the faces before it, and a Rust caller or a cache artifact can
/// supply one nested deeper than the stack, or one whose shared subterms make it exponentially
/// larger as the tree this check walks. So it counts against the step limit every boundary term
/// it takes up, every application it peels off a spine and every node it scans in an external
/// subterm, and every level of the recursion probes the stack. Two parts of its work are not
/// counted: the test of the faces' own shape, one turn per face, and the level arguments, of which
/// each list in the arena is compared once.
///
/// The count is this check's own: it adds nothing to a task's steps. It never exceeds the number of
/// nodes the faces have as trees (but for the atoms of a tube's face, which it counts once more).
pub(crate) struct WalkBudget {
    stack: StackBudget,
    max: u64,
    visits: std::cell::Cell<u64>,
    /// The lists of level arguments found to be the declaration's own ([`WalkBudget::own_levels`]).
    own_levels: std::cell::RefCell<std::collections::HashSet<LevelArgs, crate::store::FixedState>>,
}

impl WalkBudget {
    pub(crate) fn new(limits: &Limits) -> WalkBudget {
        WalkBudget {
            stack: limits.stack,
            max: limits.max_steps,
            visits: std::cell::Cell::new(0),
            own_levels: Default::default(),
        }
    }

    /// Whether `largs`, which the caller has found to be as many as the declaration's level
    /// parameters, are those parameters in order. A list found so is remembered: the walk visits a
    /// shared node once per use, and comparing its n arguments each time would cost visits × n, of
    /// which only the visits are counted.
    fn own_levels(&self, ts: &Terms, largs: LevelArgs) -> bool {
        if self.own_levels.borrow().contains(&largs) {
            return true;
        }
        let own = (0..largs.len())
            .all(|k| ts.level_arg(largs, k) == Level::param(crate::level::LevelParam(k as u32), 0));
        if own {
            self.own_levels.borrow_mut().insert(largs);
        }
        own
    }

    /// Count a visit to one node.
    fn visit(&self) -> Result<(), Why> {
        self.visits.set(self.visits.get() + 1);
        if self.visits.get() > self.max {
            return Err((
                ErrorKind::ResourceLimit,
                format!(
                    "was not read to its end. Reading this declaration's boundary terms takes more than the step limit of {} (one step per node visited; a shared subterm counts once per use). If the declaration is meant to be this large, raise the step limit",
                    self.max
                ),
            ));
        }
        Ok(())
    }

    /// Probe the stack, then [`WalkBudget::visit`]: called on entering a level of the recursion.
    fn descend(&self) -> Result<(), Why> {
        if self.stack.exhausted() {
            return Err((ErrorKind::ResourceLimit, nested_too_deep(self.stack)));
        }
        self.visit()
    }
}

/// Where a boundary term is read: declaration `id`/`sig`, constructor `ci`, at context depth
/// `depth` = `np` parameters ++ the fields ++ `nd` dimensions (innermost); `rec_level` says which
/// context levels are recursive fields.
struct BdryScope<'a> {
    ts: &'a Terms,
    id: DataId,
    sig: &'a DataSig,
    ci: usize,
    np: usize,
    depth: usize,
    nd: usize,
    rec_level: &'a dyn Fn(usize) -> bool,
    budget: &'a WalkBudget,
}

/// A binder a boundary term has gone under: a `λ`'s (an external TERM variable, at an infinitary
/// position) or a tube's (a DIMENSION).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Local {
    Term,
    Dim,
}

/// What a variable of a boundary term names: a binder entered, or a level of the context.
enum BdryVar {
    Local(Local),
    Level(usize),
    Unbound,
}

impl BdryScope<'_> {
    fn var(&self, locals: &[Local], i: u32) -> BdryVar {
        let (i, nl) = (i as usize, locals.len());
        if i < nl {
            BdryVar::Local(locals[nl - 1 - i])
        } else if i - nl < self.depth {
            BdryVar::Level(self.depth - 1 - (i - nl))
        } else {
            BdryVar::Unbound
        }
    }

    /// A dimension term: one of the constructor's dimensions, a tube's, or `0`/`1`.
    fn is_dim(&self, locals: &[Local], t: TmId) -> bool {
        match self.ts.get(t) {
            Tm::I0 | Tm::I1 => true,
            Tm::Var(Ix(i)) => match self.var(locals, i) {
                BdryVar::Local(l) => l == Local::Dim,
                BdryVar::Level(l) => l >= self.depth - self.nd,
                BdryVar::Unbound => false,
            },
            _ => false,
        }
    }

    /// Why the subterm `e`, which stands under `locals`, is not external: it mentions a recursive field, or this
    /// declaration's own sorts, constructors or eliminators. `Ok` if it is fine; also `Err` once the budget is spent.
    fn mentions(&self, locals: &[Local], e: TmId) -> Result<(), Why> {
        let (ts, depth, own) = (self.ts, self.depth, self.id);
        // a work list, in pre-order (leftmost child on top): the
        // face terms scanned here are as deep as the source makes them and no probed pass has seen
        // them yet (`stack.rs`); binder arithmetic per child is `Terms::children_under`'s
        let mut work = vec![(e, locals.len() as u32)];
        // a node already scanned under as many binders says nothing new (a violation returns at
        // once): one visit per (node, binders), linear in a term that shares subterms
        let mut seen: std::collections::HashSet<(TmId, u32), crate::store::FixedState> =
            Default::default();
        while let Some((e, under)) = work.pop() {
            // counted before the seen-test, so that every turn of this loop is counted, arrivals at a
            // node already scanned included
            self.budget.visit()?;
            if !seen.insert((e, under)) {
                continue;
            }
            match ts.get(e) {
                Tm::Var(Ix(i)) => {
                    if i >= under {
                        let Some(l) = (depth + under as usize).checked_sub(1 + i as usize) else {
                            return bad(
                                "is ill-scoped: a variable index past the constructor's parameters, fields and dimension",
                            );
                        };
                        if (self.rec_level)(l) {
                            return bad(
                                "mentions a recursive field inside an external subterm — recursive fields stand only in boundary-term position (antt's docs/kernel/signatures.md R2 and the counterexample at its end)",
                            );
                        }
                    }
                }
                Tm::DataTy(s, _) | Tm::Elim(s, _) if s.data == own => {
                    return bad(
                        "mentions a sort of this declaration inside an external subterm, where the sorts are not in scope (R1)",
                    );
                }
                Tm::PathCon(c, _) | Tm::Con(c, _) if c.data == own => {
                    return bad(
                        "applies a constructor of this declaration inside an external subterm, where the sorts are not in scope (R1)",
                    );
                }
                _ => {
                    let kids = ts.children_under(e);
                    for &(c, k) in kids.iter().rev() {
                        work.push((c, under + k));
                    }
                }
            }
        }
        Ok(())
    }

    /// [`spine`], each application a visit.
    fn spine(&self, t: TmId) -> Result<(TmId, Vec<TmId>), Why> {
        let (head, args) = spine(self.ts, t);
        for _ in &args {
            self.budget.visit()?;
        }
        Ok((head, args))
    }

    /// `args` are exactly Γ_P's own variables, in order (R3: a constructor, and the sort instance a face lives in, is uniform
    /// in the parameters; parameter k is context level k, seen through the locals entered). `what` begins the refusal.
    fn own_params(
        &self,
        locals: &[Local],
        args: &[TmId],
        what: &dyn Fn() -> String,
    ) -> Result<(), Why> {
        for (k, &p) in args.iter().enumerate() {
            let ok = matches!(self.ts.get(p), Tm::Var(Ix(i)) if matches!(self.var(locals, i), BdryVar::Level(l) if l == k));
            if !ok {
                return bad(format!(
                    "{} parameters other than the declaration's own, in order (uniform in the parameters — antt's docs/kernel/signatures.md R3)",
                    what()
                ));
            }
        }
        Ok(())
    }

    /// `e` is an external term. It is a TERM: it stands as the argument of an application, where the
    /// scope walk would take a dimension, a cofibration or `*` too, and in a
    /// tube that cannot hold nothing types it. (No variable here is a cofibration or a proof.)
    fn external(&self, locals: &[Local], e: TmId) -> Result<(), Why> {
        let cof_or_proof = matches!(
            self.ts.get(e),
            Tm::CofEq(..)
                | Tm::CofAnd(..)
                | Tm::CofOr(..)
                | Tm::CofTop
                | Tm::CofBot
                | Tm::CofSym(_)
                | Tm::Prf
        );
        if cof_or_proof || self.is_dim(locals, e) {
            return bad("has a dimension, a cofibration or `*` where an external term is required");
        }
        self.mentions(locals, e)
    }
}

/// `ty` is this declaration's sort at its own level parameters and exactly its parameter
/// variables, with EXTERNAL index terms — the only type a boundary composition or coercion has
/// (CH Fig. 2), as many as the sort has indices. Returns that number. `locals` as for
/// [`bdry_term_ok`].
fn bdry_sort_instance_ok(
    sc: &BdryScope<'_>,
    locals: &[Local],
    ty: TmId,
    what: &str,
) -> Result<usize, Why> {
    let ts = sc.ts;
    let (head, targs) = sc.spine(ty)?;
    let (sr, largs) = match ts.get(head) {
        Tm::DataTy(sr, largs) if sr.data == sc.id && targs.len() >= sc.np => (sr, largs),
        _ => {
            return bad(format!(
                "is a {what} at a type other than a sort of this declaration applied to its parameters — the only type a face has (Cavallo–Harper Fig. 2)"
            ));
        }
    };
    // an own-sort INDEX out of range: the text front end cannot write one, a term built directly
    // can, and derivation indexes the motives with it
    let nsorts = sc.sig.sorts.len();
    if sr.sort as usize >= nsorts {
        return bad(format!(
            "is a {what} at sort #{} of this declaration, which declares {nsorts} sort(s)",
            sr.sort
        ));
    }
    let nindices = sc.sig.sorts[sr.sort as usize].indices.len();
    if targs.len() != sc.np + nindices {
        return bad(format!(
            "is a {what} at the sort applied to {} index term(s); it takes {nindices}",
            targs.len() - sc.np
        ));
    }
    let nlp = sc.sig.level_names.len();
    if largs.len() != nlp {
        return Err((
            ErrorKind::LevelArity,
            format!(
                "is a {what} at the sort applied to {} level argument(s); it takes the declaration's {nlp} — written with `{{ℓ̄}}` after its name",
                largs.len()
            ),
        ));
    }
    if !sc.budget.own_levels(ts, largs) {
        return bad(format!(
            "is a {what} at the sort applied to level arguments other than the declaration's own"
        ));
    }
    let applied = || format!("is a {what} at the sort applied to");
    sc.own_params(locals, &targs[..sc.np], &applied)?;
    for &e in &targs[sc.np..] {
        sc.external(locals, e)?;
    }
    Ok(nindices)
}

/// `m ::= x ē | c' ē m̄ | c'{ℓ̄} ps ē m̄ r̄ | λa. m | hcom r s (X ps ē) [φ ↦ j. m] m | fcoe r s (z. X ps ē(z)) m`
/// — a recursive field
/// applied to external terms; an earlier POINT constructor of this declaration at external terms
/// and, in its recursive positions, boundary terms; an earlier constructor WITH dimensions
/// applied to exactly the declaration's parameter variables (R3), then likewise, then dimension
/// terms (CH Fig. 2: `intro` of an earlier label at `r dim [Ψ, x̄]`); a `λ` over an external around
/// a boundary term (an infinitary position; CH →-I); a composition at the sort instance whose
/// cap and tubes are boundary terms (CH `fhcom`). A dimension term is one of the constructor's
/// dimensions, a tube's, or `0`/`1`. An external term mentions neither a recursive field nor this
/// declaration's own sorts, constructors or eliminators (R1/R2). `locals` are the binders entered.
///
/// `m` is read at a `length`, the number of arguments that it still takes (`theory-data.md`, 17.3):
/// 0 for a face's term, a cap, a tube's body and what an `fcoe` moves, and at a recursive field of
/// an earlier constructor the number of that field's infinitary domains. A `λ` takes one off it, a
/// field variable has as many domains as it has arguments and `length` together, and every other
/// form stands at 0.
fn bdry_term_ok(
    sc: &BdryScope<'_>,
    locals: &mut Vec<Local>,
    m: TmId,
    length: usize,
) -> Result<(), Why> {
    sc.budget.descend()?;
    let ts = sc.ts;
    // `locals` is one stack for the whole term, pushed and popped around each binder (a copy per
    // binder, all alive down the recursion, was quadratic: a λ with 160,000 binders took 14 GB);
    // the helpers read it as it stands where they are called
    let earlier = |c: ConRef| -> Result<&ConSig, Why> {
        if c.data != sc.id {
            return bad(
                "applies a constructor of ANOTHER declaration where a boundary term is required (only this declaration's earlier constructors, and its recursive fields, build boundary terms)",
            );
        }
        if (c.con as usize) >= sc.ci {
            return bad(format!(
                "mentions constructor #{} — only EARLIER constructors may appear in a boundary",
                c.con
            ));
        }
        Ok(&sc.sig.cons[c.con as usize])
    };
    let fields_ok =
        |locals: &mut Vec<Local>, con: &ConSig, arg: &dyn Fn(usize) -> TmId| -> Result<(), Why> {
            for (k, f) in con.fields.iter().enumerate() {
                match f {
                    FieldSig::Ext { .. } => sc.external(locals, arg(k))?,
                    FieldSig::Rec { doms, .. } => bdry_term_ok(sc, locals, arg(k), doms.len())?,
                }
            }
            Ok(())
        };
    // peel the applications down to the head (arguments outermost-last)
    let (head, app_args) = sc.spine(m)?;
    let field = match ts.get(head) {
        Tm::Var(Ix(i)) => match sc.var(locals, i) {
            BdryVar::Level(l) if (sc.rec_level)(l) => Some(&sc.sig.cons[sc.ci].fields[l - sc.np]),
            _ => None,
        },
        _ => None,
    };
    if let Some(FieldSig::Rec { doms, .. }) = field {
        if app_args.len() + length != doms.len() {
            return bad(format!(
                "gives a recursive field of {} domain(s) {} argument(s) at a place that takes {length} more: the two must add up to the domains",
                doms.len(),
                app_args.len()
            ));
        }
        for e in app_args {
            sc.external(locals, e)?;
        }
        return Ok(());
    }
    if length != 0 && !matches!(ts.get(head), Tm::Lam(..)) {
        return bad(format!(
            "stands at a recursive field that takes {length} argument(s), where only a `λ` or a recursive field that takes as many may stand"
        ));
    }
    match ts.get(head) {
        Tm::Con(c, args) if app_args.is_empty() => {
            let con = earlier(c)?;
            if !con.dims.is_empty() {
                return Err((
                    ErrorKind::ConstructorArity,
                    format!(
                        "writes `{}`, which takes dimensions, in the point-constructor form; in a boundary, as elsewhere, it is the constant `{}{{ℓ̄}}` applied to the parameters, its fields and its dimensions",
                        con.name, con.name
                    ),
                ));
            }
            if args.len() != con.fields.len() {
                return Err((
                    ErrorKind::ConstructorArity,
                    format!(
                        "applies `{}` to {} field(s); it takes {}",
                        con.name,
                        args.len(),
                        con.fields.len()
                    ),
                ));
            }
            fields_ok(locals, con, &|k| ts.arg(args, k))
        }
        // c'{ℓ̄} ps ē m̄ r̄: an earlier constructor with dimensions, at this declaration's own level
        // parameters and parameter variables, its fields, then one dimension term per dimension
        Tm::PathCon(c, largs) => {
            let con = earlier(c)?;
            if con.dims.is_empty() {
                return Err((
                    ErrorKind::ConstructorArity,
                    format!(
                        "writes `{}`, which takes no dimensions, as the constant `{}{{ℓ̄}}` applied to parameters; in a boundary, as elsewhere, a point constructor is applied to exactly its fields, with no level arguments or parameters",
                        con.name, con.name
                    ),
                ));
            }
            let (name, nlp) = (&con.name, sc.sig.level_names.len());
            if largs.len() != nlp {
                return Err((
                    ErrorKind::LevelArity,
                    format!(
                        "applies the earlier constructor `{name}` to {} level argument(s); it takes the declaration's {nlp} — in a boundary, as elsewhere, it is written with `{{ℓ̄}}` after its name",
                        largs.len(),
                    ),
                ));
            }
            if !sc.budget.own_levels(ts, largs) {
                return bad(format!(
                    "applies the earlier constructor `{name}` at level arguments other than the declaration's own level parameters"
                ));
            }
            let want = sc.np + con.fields.len() + con.dims.len();
            if app_args.len() != want {
                return Err((
                    ErrorKind::ConstructorArity,
                    format!(
                        "applies `{}` to {} argument(s); in a boundary it takes exactly its {} parameter(s), {} field(s) and {} dimension(s)",
                        con.name,
                        app_args.len(),
                        sc.np,
                        con.fields.len(),
                        con.dims.len()
                    ),
                ));
            }
            let applies = || format!("applies the earlier constructor `{name}` at");
            sc.own_params(locals, &app_args[..sc.np], &applies)?;
            fields_ok(locals, con, &|k| app_args[sc.np + k])?;
            for (k, &r) in app_args[sc.np + con.fields.len()..].iter().enumerate() {
                if !sc.is_dim(locals, r) {
                    return bad(format!(
                        "applies the earlier constructor `{}` at a dimension argument (its #{}) that is neither a dimension in scope nor `0`/`1` (Cavallo–Harper Def. 3.1: r ::= 0 | 1 | x)",
                        con.name,
                        k + 1
                    ));
                }
            }
            Ok(())
        }
        // λa. m: an infinitary face, a binder over an external around a boundary term (CH →-I)
        Tm::Lam(_, body) if app_args.is_empty() => {
            let Some(rest) = length.checked_sub(1) else {
                return bad(
                    "is a `λ` where an element of the sort is wanted: a `λ` stands only at a recursive field that still takes an argument",
                );
            };
            locals.push(Local::Term);
            let r = bdry_term_ok(sc, locals, body, rest);
            locals.pop();
            r
        }
        // hcom r s (X ps ē) [φ ↦ j. m] m: CH's fhcom of boundary terms, at this declaration's sort
        // instance at its own parameters (the face's type); the tube cofibrations mention only
        // dimensions in scope
        Tm::HCom(args) if app_args.is_empty() => {
            let (r, s, ty, cap) = (
                ts.arg(args, 0),
                ts.arg(args, 1),
                ts.arg(args, 2),
                ts.arg(args, 3),
            );
            if !sc.is_dim(locals, r) || !sc.is_dim(locals, s) {
                return bad(
                    "is a composition whose endpoints are not dimensions in scope or `0`/`1`",
                );
            }
            bdry_sort_instance_ok(sc, locals, ty, "composition")?;
            bdry_term_ok(sc, locals, cap, 0)?;
            let ntubes = (args.len() - 4) / 2;
            for k in 0..ntubes {
                let psi = ts.arg(args, 4 + 2 * k);
                sc.mentions(locals, psi)?;
                // (the walk below goes over the face as a tree, so that is counted first)
                ts.fold_cof(psi, |_| sc.budget.visit(), |_, (), ()| ())?;
                // the face may mention dimensions only. No cofibration variable is in scope, and the walk
                // refuses whatever is no cofibration. A proposition symbol is a closed cofibration, so it
                // is refused here
                let atom = |a| match ts.get(a) {
                    Tm::CofSym(_) => Err(()),
                    _ => Ok(()),
                };
                if ts.fold_cof(psi, atom, |_, (), ()| ()).is_err() {
                    return bad(
                        "has a tube whose face mentions a proposition symbol; in a constructor's boundary a tube's face may mention only dimensions",
                    );
                }
                let Tm::Bind(_, body) = ts.get(ts.arg(args, 5 + 2 * k)) else {
                    return bad("has a malformed tube");
                };
                locals.push(Local::Dim);
                let r = bdry_term_ok(sc, locals, body, 0);
                locals.pop();
                r?;
            }
            Ok(())
        }
        // fcoe r s (z. X ps ē(z)) m: CH's formal coercion of a boundary term between indices of
        // this declaration's sort at its own parameters — the line's indices external terms that
        // may mention z (Fig. 2, fcoe); an indexed sort only
        Tm::FCoe(r, s, line, t) if app_args.is_empty() => {
            if !sc.is_dim(locals, r) || !sc.is_dim(locals, s) {
                return bad(
                    "is a formal coercion whose endpoints are not dimensions in scope or `0`/`1`",
                );
            }
            let Tm::Bind(_, body) = ts.get(line) else {
                return bad("has a malformed line");
            };
            locals.push(Local::Dim);
            let line_ok = bdry_sort_instance_ok(sc, locals, body, "formal coercion");
            locals.pop();
            if line_ok? == 0 {
                return bad("is a formal coercion at a sort that has no index to coerce between");
            }
            bdry_term_ok(sc, locals, t, 0)
        }
        Tm::Coe(..) | Tm::TCoe(_) => bad(
            "is a coe/tcoe: a boundary moves a term between INDICES with `fcoe r s (z. X ps ē(z)) m` (Cavallo–Harper Fig. 2); the parameters never vary in a boundary",
        ),
        _ => bad(
            "is not in the closed boundary grammar: a recursive field applied to external terms, an earlier constructor at external and boundary terms, a λ over an external, a composition of boundary terms at the sort, or a formal coercion `fcoe r s (z. X ps ē(z)) m` of one between indices (antt's docs/kernel/signatures.md, BdryTm)",
        ),
    }
}

/// Type the faces of every constructor of declaration `id` (in view for this task alone) that has a
/// boundary: in the context of the parameters, ALL the constructor's fields and its dimensions
/// `ī`, under each face's equation, `m_k ⇐ X ps ē`, now that the sorts
/// exist (CH Def. 3.2(e), Fig. 2). The grammar check already kept recursive fields and the sorts
/// out of external subterms, so binding the recursive fields here admits nothing R1 forbids.
/// Then AGREEMENT on overlaps (R4; CH Def. 3.2(e)'s second clause): for every two faces whose
/// equations are jointly satisfiable (`i = 0` with `j = ε` or with `i = j`; never `i = 0` with
/// `i = 1`) the two terms are convertible under the conjunction of their equations. Faces are real terms here (an
/// earlier path constructor at its own face reduces, so the torus's corners meet), which decides
/// a superset of Fig. 2's equational theory on the closed grammar. (What is typed is the derived
/// copy of each face. The grammar was checked on the face as stated.)
fn boundaries_ok<'v, T: Typing>(
    view: View<'_>,
    st: &mut Store<'v>,
    id: DataId,
    typing: &mut T,
) -> Result<(), Error> {
    let decl = (view.items.data(id)).expect("the view shows the declaration being checked");
    let ts = view.terms;
    let w = &mut Walk::new(&view, st, &decl.level_names, typing);
    for c in &decl.cons {
        let Some(path) = &c.path else { continue };
        if path.boundary.is_empty() {
            continue;
        }
        let here = |e| within(&format!("constructor `{}`'s boundary", c.name), e);
        let mut base = w.empty();
        for telescope in [decl.params, c.fields] {
            for k in 0..telescope.len() {
                let (x, a) = ts.field(telescope, k);
                base = w.bind(&base, x, Some(a));
            }
        }
        let nd = path.dims.len();
        let cx = (path.dims.iter()).fold(base.clone(), |cx, &i| w.bind(&cx, i, None));
        // the face's equation as a term at this depth: dimension d is index nd - 1 - d
        let eq_tm = |f: Face| f.cof_tm(ts, nd);
        let face_name = |f: Face| f.show(ts, &path.dims);
        let (at, sort) = ([&cx.0, &base.0], path.sort_tm);
        for &(f, m) in &path.boundary {
            w.scope_ok(&cx, m).map_err(here)?;
            (w.typing.face(at, [eq_tm(f), sort, m])).map_err(|err| {
                within(
                    &format!("constructor `{}`'s face at {}", c.name, face_name(f)),
                    err,
                )
            })?;
        }
        if !w.typing.compares() {
            continue;
        }
        let faces = Vec::from_iter(path.boundary.iter().map(|&(f, m)| (f, eq_tm(f), m)));
        for (k, &(fk, ek, mk)) in faces.iter().enumerate() {
            for &(fl, el, ml) in &faces[k + 1..] {
                // (for the terms that it makes)
                crate::store::Tables::step_by(w.st, 64);
                // (two faces that cannot hold together — i = 0 with i = 1 — have no overlap)
                let both = ts.add(Tm::CofAnd(ek, el));
                if let Some([pk, pl]) = w.typing.differ(at, [both, sort], [mk, ml]) {
                    return Err(Error::saying(
                        ErrorKind::BoundaryMismatch,
                        words![format!("constructor `{}`: the faces at {} and at {} disagree where both hold — `", c.name, face_name(fk), face_name(fl)), pk, "` versus `", pl, "` there (antt's docs/kernel/signatures.md R4; Cavallo–Harper Def. 3.2(e))"],
                    )
                    .at(mk));
                }
            }
        }
    }
    Ok(())
}

/// Every term a declaration holds, in a fixed order: parameter types, formation and eliminator
/// types, constructor types and terms, both sides of each ι statement, field types, target and
/// instance index terms, and a path constructor's faces, sort instance and function type: what
/// its mentions are read from.
pub(crate) fn decl_roots(ts: &Terms, d: &DataDecl) -> Vec<TmId> {
    let np = d.params.len();
    let mut roots: Vec<TmId> = Vec::new();
    for k in 0..np {
        roots.push(ts.field(d.params, k).1);
    }
    for s in &d.sorts {
        roots.push(s.formation_ty);
        roots.push(s.elim_ty);
    }
    for c in &d.cons {
        roots.push(c.ctor_ty);
        roots.push(c.ctor_tm);
        roots.push(c.iota.lhs);
        roots.push(c.iota.rhs);
        for k in 0..c.fields.len() {
            roots.push(ts.field(c.fields, k).1);
        }
        roots.extend(ts.arg_vec(c.target_indices));
        for kind in &c.kinds {
            if let FieldKind::Rec { indices, .. } = kind {
                roots.extend(ts.arg_vec(*indices));
            }
        }
        if let Some(p) = &c.path {
            roots.extend(p.boundary.iter().map(|&(_, m)| m));
            roots.push(p.sort_tm);
            roots.push(p.fn_ty);
        }
    }
    roots
}
