// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt's textual core format — the file syntax fixtures and people use to talk to the kernel
//! until an elaborator exists (`docs/kernel/interface.md` gives its shape; this documentation
//! describes the grammar). This crate is *outside* the trusted base: it
//! turns text into kernel terms ([`antt_terms::syntax`]) and submits them through
//! [`antt_terms::Globals::add_definition`], which re-checks everything.
//!
//! # The format
//!
//! Core files are named `*.core.antt`, the kernel fixtures included; plain `.antt` is the surface
//! language's. The extension alone decides which front end `antt check` and the editor
//! (`crate::ide`) use; a fixture's `-- expect:` first line pins its verdict and nothing else.
//!
//! A file is a sequence of declarations in Agda's layout: a declaration starts on a line that
//! begins in column 0 and continues over following indented (or blank) lines. Before the first
//! declaration stand comments and blank lines only. Each definition
//! is a type signature followed by its defining equation:
//!
//! ```text
//! id {α} : (A : Type α) → A → A          -- {α β …}: prenex universe-level parameters
//! id = λ A x. x
//! ```
//! A declaration without level parameters is written without the braces: `id {} : …` is an error.
//!
//! Terms (see `docs/kernel/core.md`, "Raw syntax"; every definition is explicit, there are no
//! implicit arguments and no inference beyond bidirectional checking):
//!
//! ```text
//! Type ℓ                       universes; ℓ ::= n | α | α + n | (ℓ) | (ℓ) + n | ℓ ⊔ ℓ  (one + per atom)
//! (x : A) → B    A → B         Π; also (x y : A) → B (one A for both, as in Agda)
//! λ x y. t                     λ; white space after the dot is required (a space, the line's end, a
//!                              block comment), as after every dot that ends a binder's names
//! f x                          application
//! c {ℓ, ℓ}                     a definition applied to level arguments
//! let x : A = t in u           local definition
//! the A t                      ascription: the only way to give a λ or a record literal a type
//! {x : A; y : B}               record type with named fields (a dependent telescope, possibly
//!                              empty — `{}` is a unit type —, each in scope in the later types by its name)
//! (a : A) × (b : B) × C        the positional record type: fields 0, 1, 2, …, a component
//!   A × B                      written (a : A) when a later one mentions it; flat — one n-field
//!                              telescope, so A × (B × C) is a different, nested, type —;
//!                              binds tighter than →: A × B → C is a function from the pair
//!                              (printed back as (A × B) → C, for the reader's sake) and a
//!                              binder is in scope in the later components only, never past a
//!                              following →. So a product whose LAST component is named may not
//!                              stand before an arrow: (a : A) × (b : B) → C is a Parse error,
//!                              and brackets say which is meant, ((a : A) × (b : B)) → C or
//!                              (a : A) × ((b : B) → C). Looser than ∨ ∧ = and application. This is
//!                              the surface language's Σ notation and the form `antt print`
//!                              writes; {0 : A; 1 : B} spells the same type with braces (a
//!                              numeral inside a field's type is an interval endpoint: a later
//!                              field means a numbered one by its name in quotes, "0")
//! record {x = t; y = u}        record literal; record {0 = t; 1 = u} at a positional type
//! t.x                          projection (no space or line's end on either side of the dot; a
//!                              comment that touches the dot does not part it from t: t {- c -}.x);
//!                              a dot that is neither this nor a binder's is an error. (x).c is always
//!                              this, whatever the name x means: see X.c below
//! ?  ?3                        a hole: a metavariable, which the kernel refuses
//! elim X {ℓ̄, κ} ps P̄ m̄ ē x     a data type's eliminator: the declaration's level arguments then
//!                              the motive's universe κ; parameters, one motive per sort, one
//!                              method per constructor (declaration order), X's index terms ē,
//!                              the scrutinee
//! c t̄    c {ℓ̄} ps t̄ r̄        a point constructor applied to exactly its fields (no parameters), which are the
//!                              arguments of the application that its name heads. Parentheses end that:
//!                              (c t̄) u is c t̄ applied to u, and (c) t gives c no field;
//!                              a constructor with dimensions — a constant with the declaration's
//!                              level arguments — applied to the parameters, its fields, its dimensions
//! X.c t̄  X.c {ℓ̄} ps t̄ r̄      the same, the constructor written by its sort X (no space around
//!                              the dot): always allowed, and required where constructors of
//!                              several declarations in view bear the name c — the bare name is then an
//!                              `AmbiguousName` error (nothing here is resolved by type); the
//!                              printer writes X.c in exactly those places. Only a name that itself stands
//!                              before the dot is read so: (X).c is a projection from the type former X
//! \nat 5    \string "x"       a native literal: a backslash, the extension's name, one space, the literal as the extension prints it. As an
//!                              argument it stands in parentheses. A text can't enable an extension: the caller binds it, as `antt-core` does
//!                              and `antt check` does not (`docs/core-checker.md`)
//! -- …    {- … -}              comments; {- … -} nest, as in the surface language
//! ```
//!
//! The cubical forms (`docs/kernel/cubical.md`). This is the CORE format: every annotation the
//! kernel's terms carry is written, and a λ says what sort of variable it binds; the surface
//! language will have one λ, infer the path annotations, and none of this is its syntax.
//!
//! ```text
//! 𝕀   0   1                    the interval pretype and its endpoints
//! 𝔽   r = s  φ ∧ ψ  φ ∨ ψ  ⊤  ⊥  cofibrations (an equation only where a cofibration can stand,
//!                              never as a `let`'s or a definition's `=`)
//! Υ c                          the proposition symbol that `symbol c` declares: a cofibration. It
//!                              binds as an application does, Υ c ∧ Υ d, g (Υ c), and like Type ℓ it
//!                              ends the application that it begins: Υ c x is a Parse error
//! [ φ ]   *                    the proof pretype of φ and its inhabitant
//! (i : 𝕀) → A   (φ : 𝔽) → A   [φ] → A      lines, cofibration-generic types, partial elements
//! λ x (i j : 𝕀) (φ : 𝔽). t     λ binders: bare = term variable, annotated with a sort otherwise
//! λ [φ]. t                     λ over a proof of φ (the proof is `*` in t)
//! Ext (i j. A) [φ ↦ u | …]          the extension type: n-cubes in A with the given faces; i j bind in A AND the faces
//! PathP (i. A) a₀ a₁   Path A a₀ a₁     its path spelling: Ext (i. A) [i=0 ↦ a₀ | i=1 ↦ a₁]
//! ⟨i j⟩ t                      dimension abstraction (distinct from λ (i : 𝕀) in the core)
//! e @ r s                      extension application; binds looser than application. Every atom after @ is a
//!                              dimension, so what is applied further stands in parentheses: (e @ r s) x
//! Sub A [φ ↦ u]   in_s t   out_s t   the cubical subtype, its introduction, its elimination
//! [ φ₁ ↦ t₁ | φ₂ ↦ t₂ ]   []    a partial element by cases (checked where φ₁ ∨ φ₂ holds)
//! coe r s (i. A) t             coercion along the line i. A from r to s
//! fcoe r s (z. X ps ē) t       formal coercion between the indices of an indexed sort (a value)
//! tcoe r s (z. X ps) ⟨ē⟩ t     total-space coercion along a parameter line (stuck on neutrals);
//!                              several index terms are separated by commas, ⟨e₀, e₁⟩
//! hcom r s A [φ ↦ i. u | …] b   homogeneous composition: tubes i. u on faces φ, cap b
//! ```
//!
//! The universe (`docs/kernel/universe.md`). `Fiber`, `IsContr` and `Equiv` name the kernel's
//! built-in prelude (level-polymorphic: `Equiv {ℓ} A B`), present in every session as the
//! definitions `Prim.Fiber`, `Prim.IsContr`, `Prim.Equiv` of the built-in module `Prim`, which
//! every file sees open as its outermost scope: the bare names reach them unless the file (or an
//! earlier load) declares its own, which then shadows them from that point on; `Prim.Fiber`
//! reaches the builtin regardless (unless `Prim` itself is a local or a declaration — a definition,
//! sort, record or constructor — there, which hides the module as in the surface); the printer
//! writes their kernel names, `Prim.Equiv {ℓ} A B`.
//!
//! ```text
//! V r A B e                    the V type: A at r = 0, B at r = 1, glued along e : Equiv A B
//! vin r A B e u v              its element, carrying the type's data: u : A under r = 0, v : B with e.0 u ≡ v there
//! vproj r A B e t              its projection to B, carrying the type's data (e.0 t at r = 0, t at r = 1)
//! hcom r s (Type ℓ) [φ ↦ i. B | …] A    at a universe hcom is the formal composite TYPE
//! box r s A [φ ↦ (i. B) u | …] a   its element, carrying the type's data: cap a : A, side u : B[s] under φ in the tube i. B
//! cap r s A [φ ↦ i. B | …] t   its projection to the cap type, carrying the type's data
//! ```
//!
//! A proposition symbol (`docs/kernel/sealed.md`) is declared by the word `symbol`, its name and,
//! after the word `≤`, its bound, a cofibration read as any term is (it may run over indented
//! lines). With no `≤` the bound is `⊤`. `≤` is no reserved word: it is expected at that one place,
//! and is a name like any other everywhere else. A sealed constant is one declaration too, a type
//! signature after the word `sealed`, with no defining equation:
//!
//! ```text
//! symbol υf                                -- symbol υk ≤ Υ υf ∧ Υ υg with a bound
//! δf : ℕ → ℕ
//! δf = λ n. suc n
//! sealed f : Sub (ℕ → ℕ) [Υ υf ↦ δf]       -- sealed f {α β} : … with level parameters
//! ```
//!
//! An axiom is one declaration as well, a type signature after the word `axiom`, with no defining
//! equation (`docs/kernel/interface.md`, `add_assumed_definition`; `docs/kernel/theory.md`, Δ5):
//!
//! ```text
//! axiom choice : (n : ℕ) → P n             -- axiom pick {α β} : … with level parameters
//! ```
//!
//! The name is admitted by its type alone. That type may be what a definition's type may be: a type or a pretype in the empty
//! context, and no binder sort (`𝕀`, `𝔽` and `[φ]` are refused, also right of an arrow). Nothing unfolds the name. A reference to it, at its
//! level arguments, is equal to what a variable of that type would be equal to: itself at equal level arguments, with η at its type,
//! and at an extension type or a subtype its faces hold. (What a comparison costs can differ from a variable's.) A `name = …` line
//! after it is refused as any equation with no signature is.
//!
//! A reference to a sealed constant, `f`, has the type `ℕ → ℕ`, not the subtype: it is read as `out_s` of the
//! constant. So `out_s f` is ill typed, and
//! `in_s f` is the element of the subtype.
//!
//! Data declarations (`docs/kernel/signatures.md`; sorts with index telescopes and
//! higher constructors):
//!
//! ```text
//! data List {α} (A : Type α) : Type α where     -- level parameters, uniform parameters, the
//!   nil  : List A                               -- signature's universe; then one constructor
//!   cons : A → List A → List A                  -- per line at a common indentation, each
//!                                               -- ending in the sort at exactly its parameters
//! data Vec (A : Type 0) : (n : ℕ) → Type 0 where  -- an INDEXED family: the index telescope
//!   vnil  : Vec A zero                             -- after the colon, before the universe; a
//!   vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)  -- target is the sort at its parameters
//!                                                  -- then one term per index
//! data S¹ : Type 0 where                        -- a PATH constructor: fields, then ONE
//!   base : S¹                                   -- dimension `(i : 𝕀)`, the target, then both
//!   loop : (i : 𝕀) → S¹ [i = 0 ↦ base | i = 1 ↦ base]   -- faces; it is a CONSTANT applied to the
//!                                               -- declaration's parameters, its fields and its
//!                                               -- dimension: `loop i`, `squash A x y i`, `eq {ℓ} A R a b r i`
//! data Even | Odd : Type 0 where                -- a mutual family: one block, several sorts
//!   ezero : Even                                -- (sharing parameters, universe and — in this
//!   esuc  : Odd → Even                          -- form — the declared type), the target saying
//!   osuc  : Even → Odd                          -- which sort a constructor builds (a choice for
//!                                               -- this core format; the surface language's is not this)
//! data Tree (A : Type 0) : Type 0               -- … or with a declared type PER SORT, so that
//!    | Forest : ℕ → Type 0 where                -- index telescopes may differ (one universe;
//!   node  : A → (n : ℕ) → Forest A n → Tree A   -- level parameters and parameters are written
//!   fnil  : Forest A zero                       -- once, on the first sort)
//!   fcons : (n : ℕ) → Tree A → Forest A n → Forest A (suc n)
//! ```
//! Inside the declaration a sort stands at the declaration's own level parameters: `List A`, or
//! `List {ℓ} A` with `ℓ` equal to `α` as a level (`α ⊔ 0` is); at any other level it is an error.
//! One of its own constructors with dimensions takes the level arguments there as anywhere
//! (`seg {α} A a j` in a later face): left out, it is an error.
//! Each constructor type is resolved as an ordinary term with the sorts in scope, then each
//! argument is classified: *recursive* when its type, after its own binders, is a sort applied
//! to exactly the parameters and then its index terms (those binders are its infinitary domains,
//! `(P s → W S P)`); *external* when no sort occurs in it; anything else — a sort to the left of
//! an arrow, under another type former or inside an index term, or a later argument type or
//! index term mentioning a recursive argument — is refused as `NotStrictlyPositive`, the shapes
//! `docs/kernel/signatures.md`'s language cannot express; a parameter that varies in a target is
//! a `Parse` error saying to declare it an index. A dimension in a target's index term is
//! `NotStrictlyPositive` as well. Two more refusals are `Parse` errors of this layer, where the
//! kernel's own kind would be `InvalidSignature`: the sorts of one block declared in two universes,
//! and a target with fewer index terms than its sort's telescope is long.
//!
//! Record declarations (`docs/kernel/signatures.md`; nominal and non-recursive):
//!
//! ```text
//! record Sigma {α β} (A : Type α) (B : A → Type β) : Type (α ⊔ β) where
//!   fst : A                                     -- level parameters, parameters, the declared
//!   snd : B fst                                 -- universe; then one named field per line, each
//!                                               -- in the scope of the parameters and earlier fields
//! ```
//! The record's own name is not in scope in its fields (a field mentioning it is an unbound
//! name: records are not recursive — use `data`). The declared type is used applied to level
//! arguments and parameters, `Sigma {0, 0} ℕ B`; its literals and projections are the ordinary
//! `record {fst = t; snd = u}` and `p.fst` above.
//!
//! White space is the space and the newline. A text, its comments included, holds those two and
//! characters a reader can count on seeing where they stand; any other is a lexical error that stops the
//! file ([`lexer::is_forbidden`], the surface language's rule too).
//! Identifiers are runs of characters other than white space, the double quote, the backslash and `( ) { } : ; , . = → λ × ⊔ ? | [ ]
//! @ ↦ ∧ ∨ ⊤ ⊥ ⟨ ⟩` (each token has one, Unicode, spelling), so `+_comm` and `is-equiv` are names; `+` alone is the level operator and `*` alone
//! the proof term. A word of ASCII digits alone is a number, written as one writes it: `0`, or digits that do not begin with `0`. One with a leading zero is a
//! `Parse` error where it stands, right after a dot too (`r.07`). So is one of 2³² or more, which is too large to read and is never cut down to a smaller
//! number (docs/listing.md, "A number has one spelling too"). Between double quotes, on one line, stands a name whatever it holds: `"Core.Path.refl"`,
//! `"let"`, `"7"`, and `""`, the empty name. A character that cannot stand for itself there (the double
//! quote, the backslash, the line end, and whatever no text may hold) is written `\u{H}`, its code in
//! lower-case hexadecimal, and no other character is: `"a\u{22}b"` ([`names`]; docs/listing.md, "Names"). Reserved: `let in the Type record 𝕀 𝔽 Υ Ext PathP Path Sub in_s out_s coe fcoe tcoe hcom V vin
//! vproj box cap data where elim sealed symbol axiom`, and — for later stages — `com`.
//!
//! Names resolve innermost-first: local binders and record fields in scope, then earlier
//! top-level definitions, sorts, records and constructors, then — outermost — the kernel's
//! built-in module `Prim` (`Fiber`, `IsContr`, `Equiv`; `Prim.X` names them wherever `Prim` is
//! not itself bound nearer). `x@k`, written with no white space, is the name `x` with a MARK: it means the
//! binding of that spelling after `k` ≥ 1 nearer ones have been passed over, so that a name which a label
//! or a field hides can still be meant: `{c : D; z : E c@1}` (docs/listing.md, "What a name means in core
//! text"). A definition is not in scope in its own
//! type or body, nor is any later one — there is no recursion in the core. Definition, sort and
//! record names are unique; a declaration's sorts and constructors take distinct names, but
//! constructors of different declarations may share one (`zero` of ℕ and of Bin, `nil` of List
//! and of Vec; `docs/kernel/signatures.md` "Names"), and `X.c` — read as a constructor, not a
//! projection, exactly when `X` names a sort here (a local `X` shadows it, and that sort's
//! constructors are then written `X@1.c`) — says which; inside a data
//! declaration its own sorts qualify the constructors read so far. The name after `elim` stands
//! where only a sort can, so no local variable hides it; and it names a sort of an earlier
//! declaration, since the one being read has no eliminator yet (`UnboundName`). The name after `Υ` stands
//! where only an entry of the table of definitions can, so no local variable hides it either. It is ONE name, bare or in quotes:
//! `Υ c@1` (a mark), `Υ c {0}` (level arguments), `Υ (c)` (brackets) and `Υ x.where.unfolds` (a dotted name) are
//! `Parse` errors. It is looked up among the definitions by its whole spelling, and one that is no
//! earlier entry's there is `UnboundName`; one that is an entry's and no symbol's the kernel refuses
//! (`ExpectedCofibration`). The module `Prim` is not open there. A bare `_` reaches
//! no local binder but a label of a record type or a declared record's field. Beyond those it is a name like any other: it reaches a sort of the
//! declaration being read, an item already declared under that spelling, and a constructor of the declaration being
//! read that has been read so far.

// (Cargo's lint table says so too, for the whole workspace. A build that does not go through Cargo never reads that table,
// and Rattle's Bazel build compiles this crate: `docs/packaging.md` section 7.)
#![forbid(unsafe_code)]

pub mod ast;
pub mod binary;
pub mod copy;
pub mod data;
pub mod digest;
pub mod door;
pub mod hashed;
pub mod ide;
mod invisible_table;
pub mod lexer;
pub mod lines;
pub mod names;
pub mod parser;
pub mod pool;
pub mod print;
pub mod quoted;
pub mod readback;
pub mod refusal;
pub mod scope;
pub mod session;
pub mod show;
pub mod wire;
pub mod words;

#[cfg(test)]
mod tests;

pub use antt_bytes::{atoms, checksum, hash, items, straight};
pub use pool::{Pool, Schedule};
pub use session::{Item, Outcome, Session, Timing};

/// What went wrong in the front end or, through it, in the kernel. Reject fixtures pin the
/// kind: `Parse`, `UnboundName`, `AmbiguousName`, `NotStrictlyPositive`, or a kernel
/// [`antt_terms::ErrorKind`] by its name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FrontErrorKind {
    /// Lexical or syntactic error.
    Parse,
    /// A name that is neither a local binder, a level parameter, nor an earlier definition.
    UnboundName,
    /// A bare constructor name that constructors of several sorts in view bear: the core format
    /// resolves nothing by type, so it must be written by its sort, `X.c`.
    AmbiguousName,
    /// A data declaration mentions its own sort other than as the target of a constructor
    /// argument, or mentions a recursive argument in a later type — the shapes the signature
    /// language of `docs/kernel/signatures.md` has no way to express (strict positivity).
    NotStrictlyPositive,
    /// The text is nested deeper than the reading thread's stack can follow (the parser's own
    /// recursion, probed against the session's stack budget — the refusal the kernel gives a
    /// too-deep value, one stage earlier; named `ResourceLimit` like the kernel's). Also the kind
    /// of the editor's diagnostic when an analysis could not begin ([`not_analyzed`]) or go on.
    ResourceLimit,
    /// The kernel rejected a definition.
    Kernel(antt_terms::ErrorKind),
}

impl FrontErrorKind {
    /// The name fixtures use: `Parse`, `UnboundName`, or the kernel kind's variant name.
    pub fn name(self) -> String {
        match self {
            FrontErrorKind::Parse => "Parse".into(),
            FrontErrorKind::UnboundName => "UnboundName".into(),
            FrontErrorKind::AmbiguousName => "AmbiguousName".into(),
            FrontErrorKind::NotStrictlyPositive => "NotStrictlyPositive".into(),
            FrontErrorKind::ResourceLimit => "ResourceLimit".into(),
            FrontErrorKind::Kernel(k) => format!("{k:?}"),
        }
    }
}

/// What a front door says when a session's term arena cannot be reserved: the size asked for in
/// all, then the operating system's reason for refusing one of the arena's tables (so the two sizes
/// differ). It names no remedy: only the caller knows whether a flag sizes its session.
pub fn arena_refused(
    arena: antt_terms::syntax::ArenaCapacity,
    why: &antt_terms::ReserveError,
) -> String {
    format!(
        "cannot open a session's term arena ({} term nodes, {} of address space in all): {why}",
        arena.nodes,
        reserved_size(arena)
    )
}

/// The address space an arena of this capacity reserves in all, in GiB, or in MiB when "0.0 GiB"
/// would say nothing.
fn reserved_size(arena: antt_terms::syntax::ArenaCapacity) -> String {
    let total = antt_terms::syntax::ArenaCapacity::reserved_bytes(arena);
    if total < (1 << 30) / 10 {
        format!("{:.1} MiB", total as f64 / (1u64 << 20) as f64)
    } else {
        format!("{:.1} GiB", total as f64 / (1u64 << 30) as f64)
    }
}

/// What an editor's front end adds after the kernel's "the session's term arena is full" refusal,
/// whose remedy is a flag `antt info` and `antt lsp` do not take; `None` for any other message.
/// `arena` is what the session was opened with.
pub fn editor_arena_full_note(
    message: &str,
    arena: antt_terms::syntax::ArenaCapacity,
) -> Option<String> {
    // (once per message: a text that already carries the note is left alone)
    if !message.contains("the session's term arena is full")
        || message.contains("take no `--arena-nodes`")
    {
        return None;
    }
    let default = antt_terms::syntax::ArenaCapacity::LARGE.nodes;
    Some(if arena.nodes < default {
        " (but `antt info` and the editor's `antt lsp` take no `--arena-nodes`: their arena is a \
         quarter of the `ulimit -v` address-space limit, so raise that limit and run them \
         again)"
            .to_string()
    } else {
        format!(
            " (but `antt info` and the editor's `antt lsp` take no `--arena-nodes`: their arena is \
             fixed at {default} term nodes, `antt check`'s default; `antt check --arena-nodes N` with \
             N above that checks the file with a larger one)"
        )
    })
}

/// What an editor's front end adds after any message that names `--step-limit` or `--memory-limit`
/// as a remedy (a refusal at either limit, after which the front end has put the flag, and the other messages that suggest
/// one): `antt lsp` takes neither and `antt info` the first only. `None` otherwise, or if it is there already.
pub fn editor_limit_flag_note(message: &str) -> Option<&'static str> {
    ((message.contains("--step-limit") || message.contains("--memory-limit"))
        && !message.contains("takes neither `--step-limit` nor `--memory-limit`"))
    .then_some(
        " (`antt info` takes only `--step-limit`, and the editor's `antt lsp` takes neither \
         `--step-limit` nor `--memory-limit`: `antt check` with the flag checks the file with a larger \
         limit)",
    )
}

/// `message` as an editor's front end shows it: unchanged, or with the note after it when
/// [`editor_arena_full_note`] or [`editor_limit_flag_note`] has one for it.
pub fn with_editor_note(mut message: String, arena: antt_terms::syntax::ArenaCapacity) -> String {
    if let Some(note) = editor_arena_full_note(&message, arena) {
        message.push_str(&note);
    }
    if let Some(note) = editor_limit_flag_note(&message) {
        message.push_str(note);
    }
    message
}

/// The one diagnostic an editor's front end shows when a limit of the session was met outside any
/// declaration, so that the analysis could not go on: the kernel's text ([`with_editor_note`]).
pub fn analysis_stopped(
    limit: &antt_terms::store::ResourceLimitExceeded,
    arena: antt_terms::syntax::ArenaCapacity,
) -> String {
    with_editor_note(
        format!(
            "this file's analysis stopped, so nothing else is shown for it: {}",
            words::for_the_command(limit)
        ),
        arena,
    )
}

/// The one diagnostic an editor's front end shows when it could not open its session, which no
/// flag sizes: [`arena_refused`], said as a fact about antt and not about the file.
pub fn not_analyzed(
    arena: antt_terms::syntax::ArenaCapacity,
    why: &antt_terms::ReserveError,
) -> String {
    format!(
        "nothing in this file was checked: {}. antt reserves those {} before analyzing any file, \
         whatever the file's size; raise the limit to go on",
        arena_refused(arena, why),
        reserved_size(arena)
    )
}

/// A front-end error with a source position (1-based line and column) where one is known, and
/// the name of the definition being read or admitted when it happened, if any.
#[derive(Clone, Debug)]
pub struct FrontError {
    pub kind: FrontErrorKind,
    pub message: String,
    /// (line, column), 1-based, of where the error is — for the command line.
    pub pos: Option<(usize, usize)>,
    /// The byte range of the offending text, when known — for the language server.
    pub span: Option<(usize, usize)>,
    pub definition: Option<String>,
    /// For a refusal that a limit raised ([`FrontErrorKind::ResourceLimit`], or the kernel's kind of that name), where it is known:
    /// which limit was met. Such a refusal finds nothing wrong in the input.
    pub limit: Option<antt_terms::store::Resource>,
}

impl std::fmt::Display for FrontError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // (a name that the message states may hold a line end)
        let message = names::one_line(&self.message);
        match self.pos {
            Some((l, c)) => write!(f, "{l}:{c}: {}: {message}", self.kind.name()),
            None => write!(f, "{}: {message}", self.kind.name()),
        }
    }
}

impl std::error::Error for FrontError {}
