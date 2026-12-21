// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Concrete syntax (spec §1.2 phase 3): declarations, binders and bracketing structure, with
//! application sequences left *unresolved* — `a + b * c` is the item list `[a, +, b, *, c]`
//! until fixity resolution (§2.4), which needs the scope. Nodes live in two arenas indexed by
//! [`ExprId`] and [`DeclId`]; leaves are token indices into the laid-out [`Tokens`], so every
//! node knows its span and the formatter can find the trivia around any token. Nothing here
//! is interpreted: patterns are expressions to be reinterpreted, brace groups are classified
//! only by the punctuation inside them, and numerals are not yet levels or endpoints.

use crate::deep::{
    self,
    Piece::{Field, Tree},
};
use crate::span::Span;
use crate::token::{Rw, TokIx, TokKind, Tokens};
use std::fmt;

#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
pub struct ExprId(pub u32);

#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
pub struct DeclId(pub u32);

/// A parsed file: the arenas, and the top-level block in order.
#[derive(Clone, Debug, Default)]
pub struct Cst {
    /// private so that [`Cst::push_expr`] is the only way in: `ends` is kept in step with it
    exprs: Vec<Expr>,
    /// the first and last token of `exprs[i]`, recorded when it was pushed — every node a
    /// node refers to is pushed before it and none is changed afterward, so this is final and
    /// a span is a lookup, not a walk down the right spine of nested binders
    ends: Vec<(TokIx, TokIx)>,
    pub decls: Vec<Decl>,
    pub file: Vec<DeclId>,
    /// every [`LevelBound`] of the text, by its name, in the order of the text
    pub bounds: Vec<(TokIx, Level)>,
    /// the trees adopted since the file was parsed ([`Cst::adopt`])
    adopted: Adopted,
}

/// Trees kept beside a file's through a shared reference, for as long as it. The scope checker holds
/// the file's tree shared for as long as it runs; a term that a plug-in finds inside a raw body is
/// parsed only then, into a tree of its own, which has to live as long.
#[derive(Clone, Debug, Default)]
struct Adopted(crate::appended::Appended<Cst>);

/// Freed by a loop, whichever tree adopted which. (The scope checker has one tree adopt them all.)
impl Drop for Adopted {
    fn drop(&mut self) {
        let mut trees = self.0.take();
        while let Some(mut tree) = trees.pop() {
            trees.append(&mut tree.adopted.0.take());
        }
    }
}

impl Cst {
    /// A copy of a tree that has adopted nothing. (`clone` goes down into what was adopted, by a recursion.)
    pub(crate) fn copy_as_parsed(&self) -> Cst {
        assert_eq!(self.adopted.0.len(), 0, "it is copied before it adopts");
        Cst {
            exprs: self.exprs.clone(),
            ends: self.ends.clone(),
            decls: self.decls.clone(),
            file: self.file.clone(),
            bounds: self.bounds.clone(),
            adopted: Adopted::default(),
        }
    }

    /// Keep `tree` for as long as this one.
    pub(crate) fn adopt(&self, tree: Cst) -> &Cst {
        self.adopted.0.push(tree)
    }

    pub fn expr(&self, e: ExprId) -> &Expr {
        &self.exprs[e.0 as usize]
    }

    /// Every expression node, in the order pushed (children before parents).
    pub fn exprs(&self) -> &[Expr] {
        &self.exprs
    }

    pub fn decl(&self, d: DeclId) -> &Decl {
        &self.decls[d.0 as usize]
    }

    pub(crate) fn decl_mut(&mut self, d: DeclId) -> &mut Decl {
        &mut self.decls[d.0 as usize]
    }

    pub fn push_expr(&mut self, e: Expr) -> ExprId {
        let ends = self.ends_of(&e);
        self.exprs.push(e);
        self.ends.push(ends);
        ExprId(self.exprs.len() as u32 - 1)
    }

    pub fn push_decl(&mut self, d: Decl) -> DeclId {
        self.decls.push(d);
        DeclId(self.decls.len() as u32 - 1)
    }
}

// ----------------------------------------------------------------------------- expressions

#[derive(Clone, Debug)]
pub enum Expr {
    /// An application sequence: one or more items whose operator structure is not yet known.
    Seq(Vec<Item>),
    /// `λ b̄. e`
    Lam {
        kw: TokIx,
        binders: Vec<LamBinder>,
        dot: TokIx,
        body: ExprId,
    },
    /// `let lhs (: A)? = e₁ in e₂`
    Let {
        kw: TokIx,
        lhs: LetLhs,
        ty: Option<(TokIx, ExprId)>,
        eq: TokIx,
        val: ExprId,
        in_kw: TokIx,
        body: ExprId,
    },
    /// `unfold g h in e`
    Unfold {
        kw: TokIx,
        names: Vec<TokIx>,
        in_kw: TokIx,
        body: ExprId,
    },
    /// `do` and its block of statements: at least one, the last of them an expression
    Do(Block<Stmt>),
    /// `binder+ → e` — Π over typed, implicit and cofibration binders. An `𝕀`-only telescope
    /// whose codomain ends in a restriction is the extension type; that is decided later.
    Pi {
        binders: Vec<Binder>,
        arrow: TokIx,
        cod: ExprId,
    },
    /// `A → B` with `A` a sequence.
    Arrow {
        dom: ExprId,
        arrow: TokIx,
        cod: ExprId,
    },
}

/// One element of an application sequence.
#[derive(Clone, Debug)]
pub enum Item {
    Name(TokIx),
    QName(TokIx),
    Numeral(TokIx),
    /// `"…"`
    Text(TokIx),
    /// `_`
    Underscore(TokIx),
    /// `?` or `?name`
    Hole(TokIx),
    /// `{! e !}` or `{! !}`
    HoleFilled {
        open: TokIx,
        inner: Option<ExprId>,
        close: TokIx,
    },
    /// a use of imported syntax, `⟦ … ⟧`: the opener, the raw body, the closer (`crate::plugin`)
    Syntax {
        open: TokIx,
        body: TokIx,
        close: TokIx,
    },
    /// `.f` / `.k`, right behind a term in parentheses, a use of a plug-in's syntax or another projection: they are one atom
    Proj(TokIx),
    /// the built-in `×`
    Times(TokIx),
    /// `(x y : A) ×` — the dependent Σ binder; `times` is the `×` token
    SigmaBinder {
        binder: TypedBinder,
        times: TokIx,
    },
    /// `(e)`
    Paren {
        open: TokIx,
        inner: ExprId,
        close: TokIx,
    },
    /// `(← e)` — a nested action: `e` is run just before the statement of the `do` block that this stands in, and this is what it gives. (As the list of a
    /// tactic's call or of a `ruleset` it is one entry with the mark `←`: only the scope checker knows which names are tactics'.)
    Action {
        open: TokIx,
        arrow: TokIx,
        inner: ExprId,
        close: TokIx,
    },
    /// a `λ`, a `let` or a `do` block written without parentheses after other items: `f x λ y. e`,
    /// `m >>= λ a. e`. It reaches as far right as it can, so it is the last item of its sequence, but for a `do` block that a line further left has ended
    Tail(ExprId),
    /// `(e , … , e)`, two or more components
    Tuple {
        open: TokIx,
        elems: Vec<ExprId>,
        close: TokIx,
    },
    /// `[ e , … , e ]`, one or more elements
    List {
        open: TokIx,
        elems: Vec<ExprId>,
        close: TokIx,
    },
    /// `( φ )` — parenthesized, and its top level has `=`, or two names before a dot, as in `∀ i. φ`
    CofParen {
        open: TokIx,
        cof: Cof,
        close: TokIx,
    },
    /// `[ φ ]` — a bracket group that is neither system nor list: the type of a cofibration's proofs
    CofBrack {
        open: TokIx,
        cof: Cof,
        close: TokIx,
    },
    /// `[ φ ↦ e | … ]` — restriction after an item, a partial element standing first
    Sys(Sys),
    /// `{x = e}` or `⦃x = e⦄` — an implicit argument by name (in patterns, `{x = p}`)
    NamedArg {
        open: TokIx,
        name: TokIx,
        eq: TokIx,
        val: ExprId,
        close: TokIx,
    },
    /// `{ℓ, …}` — level arguments (in patterns, `{x}` is an implicit pun: reinterpreted)
    Levels {
        open: TokIx,
        levels: Vec<Level>,
        close: TokIx,
    },
    /// `⦃x⦄`: a pattern, `⦃x = x⦄`
    InstancePun {
        open: TokIx,
        name: TokIx,
        close: TokIx,
    },
    /// `record { f = e; … }`. With no field it is also the record type that has none: the type that is expected tells
    RecordLit {
        kw: TokIx,
        open: TokIx,
        fields: Vec<RecField>,
        close: TokIx,
    },
    /// `record r { f = e; … }`: `r` with the written fields given anew. `of` is one token, or one bracket group with its projections
    RecordUpdate {
        kw: TokIx,
        of: ExprId,
        open: TokIx,
        fields: Vec<RecField>,
        close: TokIx,
    },
    /// `record { f : A; … }`: a record type with no name, at least one field. In each field `eq` is the `:` and `val` the type
    RecTy {
        kw: TokIx,
        open: TokIx,
        fields: Vec<RecField>,
        close: TokIx,
    },
    /// `Type ℓ`
    Type {
        kw: TokIx,
        level: Level,
    },
    /// `𝕀`
    I(TokIx),
    /// `𝔽`
    F(TokIx),
    /// `coe r s (i. A) a`, and `fcoe` and `tcoe` in the same shape: `kw` is the word
    Coe {
        kw: TokIx,
        r: ExprId,
        s: ExprId,
        line: Line,
        body: ExprId,
    },
    /// `hcom r s a [tubes]`
    Hcom {
        kw: TokIx,
        r: ExprId,
        s: ExprId,
        cap: ExprId,
        tubes: Tubes,
    },
    /// `com r s (i. A) a [tubes]`
    Com {
        kw: TokIx,
        r: ExprId,
        s: ExprId,
        line: Line,
        cap: ExprId,
        tubes: Tubes,
    },
    /// `elim [cases]`, `elim e [cases]`, `elim e as P̄ [cases]`
    Elim {
        kw: TokIx,
        scrut: Option<ExprId>,
        motives: Option<(TokIx, Vec<ExprId>)>,
        cases: Cases,
    },
}

/// `(i. A)`
#[derive(Clone, Debug)]
pub struct Line {
    pub open: TokIx,
    pub name: TokIx,
    pub dot: TokIx,
    pub body: ExprId,
    pub close: TokIx,
}

#[derive(Clone, Debug)]
pub struct RecField {
    /// the label: a name, or a numeral in plain digits. In a record type it binds its field in the later fields' types
    pub name: TokIx,
    /// in a record type, `as` and the name that binds the field in the later fields' types; with none the label binds it
    pub alias: Option<(TokIx, TokIx)>,
    pub eq: TokIx,
    pub val: ExprId,
}

impl RecField {
    /// In a record type, the token that binds the field.
    pub fn binder(&self) -> TokIx {
        self.alias.map_or(self.name, |(_, name)| name)
    }
}

#[derive(Clone, Debug)]
pub struct Sys {
    pub open: TokIx,
    pub faces: Vec<Face>,
    pub close: TokIx,
}

#[derive(Clone, Debug)]
pub struct Face {
    pub cof: Cof,
    pub mapsto: TokIx,
    pub body: ExprId,
}

#[derive(Clone, Debug)]
pub struct Tubes {
    pub open: TokIx,
    pub tubes: Vec<Tube>,
    pub close: TokIx,
}

/// `φ ↦ j. u`
#[derive(Clone, Debug)]
pub struct Tube {
    pub cof: Cof,
    pub mapsto: TokIx,
    pub name: TokIx,
    pub dot: TokIx,
    pub body: ExprId,
}

#[derive(Clone, Debug)]
pub struct Cases {
    pub open: TokIx,
    pub cases: Vec<Case>,
    pub close: TokIx,
}

/// `c p̄ ↦ e` — the left side is an expression, reinterpreted as a pattern later.
#[derive(Clone, Debug)]
pub struct Case {
    pub lhs: ExprId,
    pub mapsto: TokIx,
    pub body: ExprId,
}

pub enum Cof {
    Eq(Dim, TokIx, Dim),
    /// `φ ∧ ψ` or `φ ∨ ψ`, nested to the right: which, and so the grouping, the scope checker finds by the name
    Joined(Box<Cof>, TokIx, Box<Cof>),
    /// `∀ i. φ`, by whatever name
    Forall {
        kw: TokIx,
        name: TokIx,
        dot: TokIx,
        body: Box<Cof>,
    },
    Paren {
        open: TokIx,
        inner: Box<Cof>,
        close: TokIx,
    },
    /// a cofibration variable
    Var(TokIx),
}

/// Copied by a loop, as [`Level`] is.
impl Clone for Cof {
    fn clone(&self) -> Cof {
        enum Step<'a> {
            Down(&'a Cof),
            Up(&'a Cof),
        }
        use Step::{Down, Up};
        let (mut todo, mut done) = (vec![Down(self)], Vec::new());
        let pop = |done: &mut Vec<Cof>| Box::new(done.pop().expect("a child's copy"));
        while let Some(step) = todo.pop() {
            match step {
                Down(Cof::Eq(r, eq, s)) => done.push(Cof::Eq(*r, *eq, *s)),
                Down(Cof::Var(x)) => done.push(Cof::Var(*x)),
                Down(c @ (Cof::Forall { body: a, .. } | Cof::Paren { inner: a, .. })) => {
                    todo.extend([Up(c), Down(a)]);
                }
                Down(c @ Cof::Joined(a, _, b)) => {
                    todo.extend([Up(c), Down(b), Down(a)]);
                }
                Up(Cof::Forall { kw, name, dot, .. }) => {
                    let (kw, name, dot, body) = (*kw, *name, *dot, pop(&mut done));
                    done.push(Cof::Forall {
                        kw,
                        name,
                        dot,
                        body,
                    });
                }
                Up(Cof::Paren { open, close, .. }) => {
                    let (open, inner, close) = (*open, pop(&mut done), *close);
                    done.push(Cof::Paren { open, inner, close });
                }
                Up(Cof::Joined(_, op, _)) => {
                    let b = pop(&mut done);
                    let a = pop(&mut done);
                    done.push(Cof::Joined(a, *op, b));
                }
                Up(Cof::Eq(..) | Cof::Var(_)) => unreachable!("a leaf has no way up"),
            }
        }
        done.pop().expect("the root's copy")
    }
}

/// Printed by a loop, as [`Level`] is.
impl fmt::Debug for Cof {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        deep::write(f, self, |c, out| match c {
            Cof::Eq(r, eq, s) => deep::tuple(out, "Eq", [Field(r), Field(eq), Field(s)]),
            Cof::Joined(a, op, b) => {
                deep::tuple(out, "Joined", [Tree(&**a), Field(op), Tree(&**b)])
            }
            Cof::Forall {
                kw,
                name,
                dot,
                body,
            } => {
                let body = ("body", Tree(&**body));
                let fields = [
                    ("kw", Field(kw)),
                    ("name", Field(name)),
                    ("dot", Field(dot)),
                    body,
                ];
                deep::record(out, "Forall", fields);
            }
            Cof::Paren { open, inner, close } => {
                let inner = ("inner", Tree(&**inner));
                deep::record(
                    out,
                    "Paren",
                    [("open", Field(open)), inner, ("close", Field(close))],
                );
            }
            Cof::Var(x) => deep::tuple(out, "Var", [Field(x)]),
        })
    }
}

/// Freed by a loop, as [`Level`] is.
impl Drop for Cof {
    fn drop(&mut self) {
        fn take(c: &mut Cof, todo: &mut Vec<Cof>) {
            let mut one = |c: &mut Box<Cof>| {
                if !matches!(**c, Cof::Eq(..) | Cof::Var(_)) {
                    todo.push(std::mem::replace(&mut **c, Cof::Var(TokIx::default())));
                }
            };
            match c {
                Cof::Eq(..) | Cof::Var(_) => {}
                Cof::Forall { body: a, .. } | Cof::Paren { inner: a, .. } => one(a),
                Cof::Joined(a, _, b) => {
                    one(a);
                    one(b);
                }
            }
        }
        let mut todo = Vec::new();
        take(self, &mut todo);
        while let Some(mut c) = todo.pop() {
            take(&mut c, &mut todo);
        }
    }
}

#[derive(Copy, Clone, Debug)]
pub enum Dim {
    /// the numeral `0` or `1` (which one, the token says)
    End(TokIx),
    Var(TokIx),
}

pub enum Level {
    Num(TokIx),
    /// a level parameter's name; or a blank, `_` or `?ℓ3`, whose token is no name
    Var(TokIx),
    /// `ℓ + n`
    Plus(Box<Level>, TokIx, TokIx),
    /// `ℓ ⊔ ℓ'`
    Max(Box<Level>, TokIx, Box<Level>),
    Paren {
        open: TokIx,
        inner: Box<Level>,
        close: TokIx,
    },
}

/// Copied by a loop, for the reason that it is freed by one (below): the derived `Clone` recurses.
impl Clone for Level {
    fn clone(&self) -> Level {
        enum Step<'a> {
            Down(&'a Level),
            Up(&'a Level),
        }
        use Step::{Down, Up};
        let (mut todo, mut done) = (vec![Down(self)], Vec::new());
        let pop = |done: &mut Vec<Level>| Box::new(done.pop().expect("a child's copy"));
        while let Some(step) = todo.pop() {
            match step {
                Down(Level::Num(n)) => done.push(Level::Num(*n)),
                Down(Level::Var(x)) => done.push(Level::Var(*x)),
                Down(l @ (Level::Plus(a, ..) | Level::Paren { inner: a, .. })) => {
                    todo.extend([Up(l), Down(a)]);
                }
                Down(l @ Level::Max(a, _, b)) => todo.extend([Up(l), Down(b), Down(a)]),
                Up(Level::Plus(_, plus, n)) => {
                    let a = pop(&mut done);
                    done.push(Level::Plus(a, *plus, *n));
                }
                Up(Level::Paren { open, close, .. }) => {
                    let (open, inner, close) = (*open, pop(&mut done), *close);
                    done.push(Level::Paren { open, inner, close });
                }
                Up(Level::Max(_, max, _)) => {
                    let b = pop(&mut done);
                    let a = pop(&mut done);
                    done.push(Level::Max(a, *max, b));
                }
                Up(Level::Num(_) | Level::Var(_)) => unreachable!("a leaf has no way up"),
            }
        }
        done.pop().expect("the root's copy")
    }
}

/// Printed by a loop, for the same reason ([`deep`]).
impl fmt::Debug for Level {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        deep::write(f, self, |l, out| match l {
            Level::Num(n) => deep::tuple(out, "Num", [Field(n)]),
            Level::Var(x) => deep::tuple(out, "Var", [Field(x)]),
            Level::Plus(a, plus, n) => {
                deep::tuple(out, "Plus", [Tree(&**a), Field(plus), Field(n)])
            }
            Level::Max(a, max, b) => deep::tuple(out, "Max", [Tree(&**a), Field(max), Tree(&**b)]),
            Level::Paren { open, inner, close } => {
                let inner = ("inner", Tree(&**inner));
                deep::record(
                    out,
                    "Paren",
                    [("open", Field(open)), inner, ("close", Field(close))],
                );
            }
        })
    }
}

/// Freed by a loop. A `+` chain `ℓ + m + n …` is the grammar's one left recursion, read by a loop
/// (`parse::level_plus`), so it can be longer than any stack is deep. Whatever else nests was followed by
/// the parser from the top of its stack, and the tree may be let go of far lower, or on a smaller one.
impl Drop for Level {
    fn drop(&mut self) {
        fn take(l: &mut Level, todo: &mut Vec<Level>) {
            let mut one = |l: &mut Box<Level>| {
                if !matches!(**l, Level::Num(_) | Level::Var(_)) {
                    todo.push(std::mem::replace(&mut **l, Level::Num(TokIx::default())));
                }
            };
            match l {
                Level::Num(_) | Level::Var(_) => {}
                Level::Plus(a, ..) | Level::Paren { inner: a, .. } => one(a),
                Level::Max(a, _, b) => {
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

/// `(x y : A)` or `{x y : A}`: names (possibly `_`) sharing one type, with its brackets.
#[derive(Clone, Debug)]
pub struct TypedBinder {
    pub open: TokIx,
    pub names: Vec<TokIx>,
    pub colon: TokIx,
    pub ty: ExprId,
    pub close: TokIx,
}

/// Π/telescope binders.
#[derive(Clone, Debug)]
pub enum Binder {
    /// `(x y : A)`
    Typed(TypedBinder),
    /// `{x y : A}` or `⦃x y : A⦄`
    Implicit(TypedBinder),
    /// `[φ]`
    Cof { open: TokIx, cof: Cof, close: TokIx },
}

#[derive(Clone, Debug)]
pub enum LamBinder {
    Name(TokIx),
    Underscore(TokIx),
    /// `{x}` or `{x = y}`, or either in `⦃ ⦄`
    Implicit {
        open: TokIx,
        name: TokIx,
        rename: Option<(TokIx, TokIx)>,
        close: TokIx,
    },
    /// `(x y : A)`
    Typed(TypedBinder),
    /// `(p , q , …)` — a tuple pattern, components as expressions
    Tuple {
        open: TokIx,
        elems: Vec<ExprId>,
        close: TokIx,
    },
    /// `record { x = p; y = q }`: a record's pattern, each field's `val` a pattern as an expression
    Record {
        kw: TokIx,
        open: TokIx,
        fields: Vec<RecField>,
        close: TokIx,
    },
    /// `((p , q) : A)` or `(record { x = p } : A)`: a tuple pattern or a record's, with its type
    Annotated {
        open: TokIx,
        pat: AnnotatedPat,
        colon: TokIx,
        ty: ExprId,
        close: TokIx,
    },
}

/// The pattern of a [`LamBinder::Annotated`].
#[derive(Clone, Debug)]
pub enum AnnotatedPat {
    /// as [`LamBinder::Tuple`]
    Tuple {
        open: TokIx,
        elems: Vec<ExprId>,
        close: TokIx,
    },
    /// as [`LamBinder::Record`]
    Record {
        kw: TokIx,
        open: TokIx,
        fields: Vec<RecField>,
        close: TokIx,
    },
}

impl AnnotatedPat {
    /// Its parts, each a pattern as an expression, in the order written: a tuple's components, or the values of a record's fields.
    pub fn parts(&self) -> impl Iterator<Item = ExprId> + '_ {
        // (one iterator for either variant: the slice that the other one would fill stays empty)
        let (elems, fields): (&[ExprId], &[RecField]) = match self {
            AnnotatedPat::Tuple { elems, .. } => (elems, &[]),
            AnnotatedPat::Record { fields, .. } => (&[], fields),
        };
        elems.iter().copied().chain(fields.iter().map(|f| f.val))
    }
}

/// One statement of a `do` block.
#[derive(Clone, Debug)]
pub enum Stmt {
    /// `b ← e`: `b` is one binder of a λ
    Bind {
        binder: LamBinder,
        arrow: TokIx,
        val: ExprId,
    },
    /// `let lhs (: A)? = e`, with no `in`: it holds for the statements after it
    Let {
        kw: TokIx,
        lhs: LetLhs,
        ty: Option<(TokIx, ExprId)>,
        eq: TokIx,
        val: ExprId,
    },
    /// `e`
    Expr(ExprId),
}

#[derive(Clone, Debug)]
pub enum LetLhs {
    Name(TokIx),
    /// `instance x`: the name
    Instance(TokIx),
    Tuple {
        open: TokIx,
        elems: Vec<ExprId>,
        close: TokIx,
    },
    /// `record { x = p; y = q }`, as [`LamBinder::Record`]
    Record {
        kw: TokIx,
        open: TokIx,
        fields: Vec<RecField>,
        close: TokIx,
    },
}

// ---------------------------------------------------------------------------- declarations

#[derive(Clone, Debug)]
pub enum Decl {
    Fixity(Fixity),
    /// `f {ℓ̄} : A` — the level parameters, if any, are the brace group of bare names between
    /// the name and the colon, as on `data`/`record`/`module` heads
    Sig {
        name: TokIx,
        levels: Option<LevelParams>,
        colon: TokIx,
        ty: ExprId,
    },
    /// `f = e` or a clause `f p̄ = e`, with an optional `where` block
    Def {
        lhs: ExprId,
        eq: TokIx,
        body: ExprId,
        wh: Option<Block<DeclId>>,
    },
    Data(DataDecl),
    Record(RecordDecl),
    Mutual(Block<DeclId>),
    /// `module _ {ℓ̄} Γ where` or `mod X {ℓ̄} Γ where`; or the header's line `module {ℓ̄} Γ` or `mod M {ℓ̄} Γ where`, whose body is every declaration of the file ([`Cst::module_line`])
    Module {
        kw: TokIx,
        /// `None`: the header's line. Its `body.kw` is its `where`, or the token of the layout that ends it
        underscore: Option<TokIx>,
        /// of the header's line, the name behind `mod`
        own: Option<TokIx>,
        /// `X`, which `underscore` is too
        name: Option<TokIx>,
        /// it has a name and no parameters, holds `use` lines alone, and only such blocks stand between it and the header
        in_the_header: bool,
        /// of a named block that is opened again: the names of its parameters, but for a first group in braces, which is `levels`
        again: Vec<LamBinder>,
        levels: Option<LevelParams>,
        params: Vec<Binder>,
        body: Block<DeclId>,
    },
    Use(UseDecl),
    /// `mod B`: this module has the child `B`
    Mod {
        kw: TokIx,
        name: TokIx,
    },
    Open(OpenDecl),
    /// `ruleset S = L`: `L` is a rewriting form's list (one entry, or a tuple of entries, each perhaps marked `←`)
    Ruleset {
        kw: TokIx,
        name: TokIx,
        eq: TokIx,
        list: ExprId,
    },
    /// `unfolding f g`, a line of its own: directly under a definition's signature, above its clauses, or first in a
    /// `mutual` or `module _` block
    Unfolding {
        kw: TokIx,
        names: Vec<TokIx>,
    },
    /// `unfolding K = (f, g)`: a name for unfolding `f` and `g`. One name needs no parentheses.
    Bundle {
        kw: TokIx,
        name: TokIx,
        eq: TokIx,
        names: Vec<TokIx>,
        last: TokIx,
    },
    /// a declaration with a mark in front of it: `pub D`, `unfoldable D`, `abbrev D`, `axiom D`
    Marked {
        kw: TokIx,
        mark: Mark,
        inner: DeclId,
    },
}

impl Decl {
    /// A `use` or `mod` line of the header.
    pub fn is_of_the_header(&self) -> bool {
        match self {
            Decl::Use(line) => !line.in_the_body,
            _ => matches!(self, Decl::Mod { .. }),
        }
    }

    pub fn is_the_module_line(&self) -> bool {
        matches!(self, Decl::Module { underscore, .. } if underscore.is_none())
    }
}

/// What stands in front of a [`Decl::Marked`].
#[derive(Clone, Debug)]
pub enum Mark {
    /// `pub`: whoever can name the module can name what `D` declares or brings in
    Pub,
    /// `unfoldable`: whoever can name what `D` declares or brings in may unfold it
    Unfoldable,
    /// `abbrev`: what `D` declares unfolds wherever all that its own `unfolding` line names does; with no such
    /// line, everywhere
    Abbreviation,
    /// `axiom`: `D` is a signature, and what it declares has that type and no body
    Axiom,
    /// `pattern`, in front of `abbrev`: the name that `D` declares may head a pattern. It is no reserved word
    Pattern,
    /// `instance`: `D` is a signature, and what it declares may fill an omitted `⦃x⦄`. It is no reserved word
    Instance,
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Assoc {
    Non,
    Left,
    Right,
}

#[derive(Clone, Debug)]
pub struct Fixity {
    pub kw: TokIx,
    pub assoc: Assoc,
    pub level: TokIx,
    pub names: Vec<TokIx>,
}

impl Fixity {
    fn last(&self) -> TokIx {
        *self.names.last().unwrap_or(&self.level)
    }
}

/// `{ℓ ℓ'}`: level parameter names — after a data type's, record's, module's or definition's name,
/// before the colon (or the parameters).
#[derive(Clone, Debug)]
pub struct LevelParams {
    pub open: TokIx,
    pub names: Vec<TokIx>,
    /// `h ≥ ℓ`, in the order of `names`
    pub bounds: Vec<LevelBound>,
    pub close: TokIx,
}

/// `name ≥ least`, among [`LevelParams`].
#[derive(Clone, Debug)]
pub struct LevelBound {
    pub name: TokIx,
    pub least: Level,
    /// the parentheses round it, unless it is the only parameter
    pub parentheses: Option<(TokIx, TokIx)>,
}

/// A layout block: the keyword that opened it and its items.
#[derive(Clone, Debug)]
pub struct Block<T> {
    pub kw: TokIx,
    pub items: Vec<T>,
}

#[derive(Clone, Debug)]
pub struct DataDecl {
    pub kw: TokIx,
    pub name: TokIx,
    pub levels: Option<LevelParams>,
    pub params: Vec<Binder>,
    pub colon: TokIx,
    pub ty: ExprId,
    pub cons: Block<ConDecl>,
}

#[derive(Clone, Debug)]
pub enum ConDecl {
    /// `c₁ c₂ : T`
    Con {
        names: Vec<TokIx>,
        colon: TokIx,
        ty: ExprId,
    },
    Fixity(Fixity),
}

#[derive(Clone, Debug)]
pub struct RecordDecl {
    pub kw: TokIx,
    pub name: TokIx,
    pub levels: Option<LevelParams>,
    pub params: Vec<Binder>,
    pub colon: TokIx,
    pub ty: ExprId,
    pub fields: Block<FieldDecl>,
}

#[derive(Clone, Debug)]
pub enum FieldDecl {
    Field {
        /// `pub`, if the field is marked
        public: Option<TokIx>,
        name: TokIx,
        /// `as` and the name that binds the field in the later fields' types; with none the label binds it
        alias: Option<(TokIx, TokIx)>,
        colon: TokIx,
        ty: ExprId,
        /// the `open` line under the field, if it has one
        opened: Option<FieldOpen>,
    },
    Fixity(Fixity),
}

/// `open f use *` or `open f use` and a list, perhaps marked `pub`: the line under the field `f` of a record's body.
#[derive(Clone, Debug)]
pub struct FieldOpen {
    pub public: Option<TokIx>,
    pub kw: TokIx,
    pub field: TokIx,
    /// none: `*`
    pub list: Option<UsingList>,
    /// the `*`, or the list's last token
    pub last: TokIx,
}

/// A name: where, behind the names of its blocks (`X.f`; with a blank behind it if a line brings it), and whether it is a block's, is `pub`, is a constructor's.
pub(crate) type InABlock = (TokIx, Box<str>, (bool, bool, bool));

impl Cst {
    /// The first token of a declaration, or of the marks in front of it.
    pub fn first_of_a_decl(&self, d: DeclId) -> TokIx {
        match self.decl(d) {
            Decl::Fixity(f) => f.kw,
            Decl::Sig { name, .. } => *name,
            Decl::Def { lhs, .. } => self.expr_toks(*lhs).0,
            Decl::Data(x) => x.kw,
            Decl::Record(x) => x.kw,
            Decl::Mutual(b) => b.kw,
            Decl::Use(u) => u.kw,
            Decl::Open(o) => o.kw,
            Decl::Module { kw, .. }
            | Decl::Marked { kw, .. }
            | Decl::Ruleset { kw, .. }
            | Decl::Unfolding { kw, .. }
            | Decl::Bundle { kw, .. }
            | Decl::Mod { kw, .. } => *kw,
        }
    }

    /// The last token of a declaration, or of the blocks inside it.
    pub fn last_of_a_decl(&self, mut d: DeclId) -> TokIx {
        // (a loop and not recursion: blocks nest as deep as the text does)
        loop {
            let block = match self.decl(d) {
                Decl::Marked { inner, .. } => {
                    d = *inner;
                    continue;
                }
                Decl::Def { wh: Some(b), .. } | Decl::Mutual(b) | Decl::Module { body: b, .. } => b,
                Decl::Def { body: e, .. }
                | Decl::Sig { ty: e, .. }
                | Decl::Ruleset { list: e, .. } => break self.expr_toks(*e).1,
                Decl::Data(x) => match x.cons.items.last() {
                    Some(ConDecl::Con { ty, .. }) => break self.expr_toks(*ty).1,
                    Some(ConDecl::Fixity(f)) => break f.last(),
                    None => break x.cons.kw,
                },
                Decl::Record(x) => {
                    let last = x.fields.items.last();
                    break last.map_or(x.fields.kw, |it| self.last_of_a_field(it));
                }
                Decl::Fixity(f) => break f.last(),
                Decl::Unfolding { kw, names } => break *names.last().unwrap_or(kw),
                Decl::Bundle { last, .. } => break *last,
                Decl::Use(u) => break u.span_tokens().1,
                Decl::Mod { name, .. } => break *name,
                Decl::Open(o) => break o.using.close,
            };
            match block.items.last() {
                Some(inner) => d = *inner,
                None => break block.kw,
            }
        }
    }

    /// The last token of an item of a record's body.
    pub fn last_of_a_field(&self, item: &FieldDecl) -> TokIx {
        match item {
            FieldDecl::Field { ty, opened, .. } => {
                (opened.as_ref()).map_or_else(|| self.expr_toks(*ty).1, |line| line.last)
            }
            FieldDecl::Fixity(f) => f.last(),
        }
    }
}

/// `use tree` (docs/packaging.md §1): each leaf of the tree brings ONE name into the module's table, the
/// last segment of its path or its alias. But for a glob, `a.b.*` ([`UseLeaf::glob`]).
/// `from a.b use c, d` has the tree of `use a.b.{c, d}`, and `from a.b use *` that of `use a.b.*`.
#[derive(Clone, Debug)]
pub struct UseDecl {
    pub kw: TokIx,
    pub tree: UseTree,
    /// the trees that stand inside the line's groups, at whatever depth: a group's `items` are places in this list
    /// ([`UseDecl::item`]). (So no tree holds a tree, and a line whose groups nest deep is freed, copied and shown
    /// without recursion.)
    pub below: Vec<UseTree>,
    /// `use (a.b {ℓ̄}).{…}`: the module at the tree's root is applied
    pub applied: Option<Applied>,
    /// the line stands among the declarations, and is no line of the header
    pub in_the_body: bool,
    /// of a line that begins with `from`, its `use`
    pub from: Option<TokIx>,
}

/// The parentheses of `(a.b {ℓ̄} t̄)`, and what stands in them.
#[derive(Clone, Debug)]
pub struct Applied {
    /// where no parentheses are written, this and `close` are the first and the last token of what would stand in them
    pub open: TokIx,
    /// all of it as an application, with the path at its head
    pub whole: ExprId,
    /// the levels, if nothing else is given
    pub levels: Option<Vec<Level>>,
    /// the `..` of `(a.b ..)`, which stands alone behind the path; `levels` is then an empty list
    pub rest: Option<TokIx>,
    pub close: TokIx,
}

impl Applied {
    /// The module's path.
    pub fn head(&self, cst: &Cst) -> TokIx {
        cst.expr_toks(self.whole).0
    }

    /// Whether its arguments can stand between `from` and `use`, and before `as`.
    pub(crate) fn fits_a_from_line(&self, toks: &Tokens) -> bool {
        let mut open = 0;
        (self.open.0 + 1..=self.close.0).all(|k| {
            let kind = toks.kind(TokIx(k));
            open += i32::from(kind.opens_bracket()) - i32::from(kind.closes_bracket());
            open != 0 || !crate::token::ends_the_look_for_a_use(kind) && kind != TokKind::Rw(Rw::As)
        })
    }

    /// Whether it gives nothing but numbers, as levels.
    pub(crate) fn names_nothing(&self) -> bool {
        let mut todo = Vec::from_iter(self.levels.iter().flatten());
        while let Some(level) = todo.pop() {
            match level {
                Level::Num(_) => {}
                Level::Var(_) => return false,
                Level::Plus(it, ..) | Level::Paren { inner: it, .. } => todo.push(it),
                Level::Max(a, _, b) => todo.extend([&**a, b]),
            }
        }
        self.levels.is_some()
    }
}

/// A place in [`UseDecl::below`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UseIx(pub u32);

#[derive(Clone, Debug)]
pub enum UseTree {
    /// `a.b.c`, `a.b.c as d`, `a.b.*`; inside a group also `syntax ⟦◌⟧` and `syntax ⟦◌⟧ as ⟪◌⟫` (`crate::plugin`)
    Leaf {
        /// the word `syntax` before the name
        syntax: Option<TokIx>,
        /// a `Name` or `QName` token
        path: TokIx,
        /// `as d`: the keyword and the alias
        alias: Option<(TokIx, TokIx)>,
    },
    /// `a.b.{tree, …}`: every path inside goes on from `a.b`. On a `from` line `dot` and `open` are its `use`, and `close` is its last token
    Group {
        /// a `Name` or `QName` token
        path: TokIx,
        dot: TokIx,
        open: TokIx,
        items: Vec<UseIx>,
        close: TokIx,
    },
}

/// One leaf of a `use` line, with what stands around it.
#[derive(Clone, Debug)]
pub struct UseLeaf {
    /// the line is marked `pub`, `unfoldable`
    pub public: bool,
    pub unfoldable: bool,
    /// the paths of the groups around the leaf, outermost first
    pub groups: Vec<TokIx>,
    pub syntax: bool,
    pub path: TokIx,
    pub alias: Option<TokIx>,
}

impl UseLeaf {
    /// The leaf's whole path as written: the groups' paths and its own, joined by dots.
    pub fn whole(&self, src: &str, toks: &Tokens) -> String {
        let parts = self.groups.iter().chain([&self.path]);
        (parts.map(|t| toks.text(src, *t)).collect::<Vec<_>>()).join(".")
    }

    /// Where the beginning of the whole path that has `segments` segments ends: in the token that holds its last
    /// segment, from that token's start to that segment's end. It is where a module named by such a beginning is
    /// reported, by the loader and by the scope checker alike. (With more segments than the path has: the leaf's
    /// own part.)
    pub fn place_of(&self, src: &str, toks: &Tokens, segments: usize) -> Span {
        let places = self.places(src, toks);
        (places.get(segments.wrapping_sub(1)).copied()).unwrap_or(toks.span(self.path))
    }

    /// [`UseLeaf::place_of`] for every beginning of the whole path, the shortest first.
    pub fn places(&self, src: &str, toks: &Tokens) -> Vec<Span> {
        let mut out = Vec::new();
        for t in self.groups.iter().chain([&self.path]) {
            let span = toks.span(*t);
            let mut end = span.start;
            // (as written: no escape holds a dot)
            for segment in span.text(src).split('.') {
                end += segment.len() as u32;
                out.push(Span {
                    start: span.start,
                    end,
                });
                end += 1;
            }
        }
        // (the `*` of `from a.b use *` is placed at the path's token)
        out.extend(self.star_apart(src, toks).map(|_| toks.span(self.path)));
        out
    }

    /// The token that spells the name which the leaf brings in, or ends with it: the alias, or else the path.
    pub fn local(&self) -> TokIx {
        self.alias.unwrap_or(self.path)
    }

    /// Whether the leaf is a glob, `a.b.*`: it brings every name that the file may see of the module `a.b`. That is asked of the
    /// text as it is written, as [`UseLeaf::rooted`] is: the leaf's own part ends in a dot and a bare `*`. An item that is itself named `*` is written
    /// in braces, `a.b.{*}`, and behind a dot there escaped, `a.{b.«*»}`. On a `from` line it is escaped, and `from a.b use *` is the glob.
    pub fn glob(&self, src: &str, toks: &Tokens) -> bool {
        toks.written(src, self.path).ends_with(".*") || self.star_apart(src, toks).is_some()
    }

    /// The `*` of `from a.b use *`. (The path's token spells `a.b.*`.)
    pub(crate) fn star_apart(&self, src: &str, toks: &Tokens) -> Option<TokIx> {
        let used = toks.kind(TokIx(self.path.0 + 1)) == TokKind::Rw(Rw::Use);
        Some(TokIx(self.path.0 + 2)).filter(|star| used && toks.written(src, *star) == "*")
    }

    /// Whether the leaf's line has `package.` before its first path, so that the whole path begins at the libraries ([`crate::token::behind_package`]).
    pub fn rooted(&self, src: &str, toks: &Tokens) -> bool {
        let first = self.groups.first().unwrap_or(&self.path);
        crate::token::behind_package(src, toks.span(*first))
    }
}

impl UseTree {
    /// The tree's first and last tokens.
    pub fn span_tokens(&self) -> (TokIx, TokIx) {
        match self {
            UseTree::Leaf {
                syntax,
                path,
                alias,
            } => (syntax.unwrap_or(*path), alias.map_or(*path, |(_, a)| a)),
            UseTree::Group { path, close, .. } => (*path, *close),
        }
    }
}

impl UseDecl {
    /// The line's first and last tokens, its marks left out.
    pub fn span_tokens(&self) -> (TokIx, TokIx) {
        let last = match (&self.tree, self.from) {
            (UseTree::Leaf { alias: None, .. }, Some(used)) => TokIx(used.0 + 1),
            (tree, _) => tree.span_tokens().1,
        };
        (
            self.kw,
            (self.applied.iter()).fold(last, |last, it| last.max(it.close)),
        )
    }

    /// The tree at that place among those inside the line's groups.
    pub fn item(&self, i: UseIx) -> &UseTree {
        &self.below[i.0 as usize]
    }

    /// The line's leaves in written order. (By a worklist: groups nest as deep as the text likes.)
    pub fn leaves(&self, public: bool, unfoldable: bool) -> Vec<UseLeaf> {
        self.ends((public, unfoldable), false)
    }

    /// The groups whose braces are empty, each as a leaf with the group's path and no marks.
    pub(crate) fn empty_groups(&self) -> Vec<UseLeaf> {
        let is_empty =
            |it: &UseTree| matches!(it, UseTree::Group { items, .. } if items.is_empty());
        match self.below.iter().chain([&self.tree]).any(is_empty) {
            true => self.ends((false, false), true),
            false => Vec::new(),
        }
    }

    /// The leaves, or with `empty_groups` the empty groups instead.
    fn ends(&self, (public, unfoldable): (bool, bool), empty_groups: bool) -> Vec<UseLeaf> {
        let mut out = Vec::new();
        let mut work: Vec<(Vec<TokIx>, &UseTree)> = vec![(Vec::new(), &self.tree)];
        while let Some((groups, tree)) = work.pop() {
            match tree {
                UseTree::Leaf { .. } if empty_groups => {}
                UseTree::Group { path, items, .. } if empty_groups && items.is_empty() => {
                    out.push(UseLeaf {
                        public,
                        unfoldable,
                        groups,
                        syntax: false,
                        path: *path,
                        alias: None,
                    })
                }
                UseTree::Leaf {
                    syntax,
                    path,
                    alias,
                } => out.push(UseLeaf {
                    public,
                    unfoldable,
                    groups,
                    syntax: syntax.is_some(),
                    path: *path,
                    alias: alias.map(|(_, a)| a),
                }),
                UseTree::Group { path, items, .. } => {
                    let mut inner = groups;
                    inner.push(*path);
                    // (the list is copied for each item but one, so that a chain of groups costs its length once)
                    let (first, rest) = match items.split_first() {
                        Some(split) => split,
                        None => continue,
                    };
                    work.extend(rest.iter().rev().map(|i| (inner.clone(), self.item(*i))));
                    work.push((inner, self.item(*first)));
                }
            }
        }
        out
    }
}

/// `use {a, b as c, f.d, f.{…}}`, the list of an `open` line.
#[derive(Clone, Debug)]
pub struct UsingList {
    pub kw: TokIx,
    /// where the outer braces are not written, this is `kw`, and `close` is the list's last token
    pub open: TokIx,
    /// the names that the line brings, those in groups too, in written order: at least one
    pub items: Vec<UsingItem>,
    pub groups: Vec<FieldGroup>,
    pub close: TokIx,
}

/// `f.{…}`: its items are fields of the field `f`.
#[derive(Clone, Debug)]
pub struct FieldGroup {
    pub field: TokIx,
    pub open: TokIx,
    pub close: TokIx,
}

/// `a` or `a as b`: the field's own name and the unqualified name it gets here.
#[derive(Clone, Debug)]
pub struct UsingItem {
    /// the fields that lead to it, outermost first: `f` and `g` for the `a` of `f.{g.{a}}` and of `f.g.a`
    pub under: std::sync::Arc<[TokIx]>,
    pub name: TokIx,
    pub alias: Option<(TokIx, TokIx)>,
}

impl UsingItem {
    /// The name this item brings into scope unqualified.
    pub fn local(&self) -> TokIx {
        self.alias.map_or(self.name, |(_, b)| b)
    }
}

/// `open t use {a [as b], f.{…}, …}`: names, to the end of the block, for the listed fields of the record value `t`
/// (docs/surface-syntax.md §2.2 "record", open). The type of `t` says which record's they are.
#[derive(Clone, Debug)]
pub struct OpenDecl {
    pub kw: TokIx,
    pub value: ExprId,
    pub using: UsingList,
}

// ------------------------------------------------------------------------------- imports

impl Cst {
    /// The leaves of every `use` line of the file, in source order (the parser takes such a line in the header alone):
    /// what the loader goes by before anything is scoped
    /// (docs/packaging.md §3.2).
    pub fn uses(&self) -> Vec<UseLeaf> {
        let mut out = Vec::new();
        self.each_header_line(|public, unfoldable, d| {
            if let Decl::Use(u) = d {
                out.extend(u.leaves(public, unfoldable));
            }
        });
        out
    }

    /// The leaves of the `use` lines that stand among the declarations.
    pub fn uses_in_the_body(&self) -> Vec<UseLeaf> {
        let lines = self.decls.iter().filter_map(|d| match d {
            Decl::Use(line) if !d.is_of_the_header() => Some(line.leaves(false, false)),
            _ => None,
        });
        lines.flatten().collect()
    }

    pub(crate) fn use_lines(&self) -> impl Iterator<Item = &UseDecl> {
        let unmarked = |d: &DeclId| {
            let mut d = self.decl(*d);
            while let Decl::Marked { inner, .. } = d {
                d = self.decl(*inner);
            }
            d
        };
        (self.file.iter().map(unmarked))
            .take_while(|d| d.is_of_the_header())
            .filter_map(|d| match d {
                Decl::Use(u) => Some(u),
                _ => None,
            })
    }

    /// The paths' tokens of the leaves whose names may pass levels: their line gives a module other levels than just those of the `module` line, or one with a bound, or their path begins with a name that
    /// some leaf brings, in a file with such a line or with `..`. Behind `(a.b ..)`, those that go on through a name of `a.b`, which may stand for a module that is applied.
    pub(crate) fn leaves_that_may_pass(&self, src: &str, toks: &Tokens) -> Vec<TokIx> {
        let declared = match self.module_line() {
            Some(Decl::Module {
                levels: Some(it), ..
            }) => &it.names[..],
            _ => &[],
        };
        let text = |t: TokIx| toks.text(src, t);
        // (one with a bound is passed as its join with that)
        let as_declared = |(l, name): (&Level, &TokIx)| {
            matches!(l, Level::Var(t) if text(*t) == text(*name))
                && (self.bounds.binary_search_by_key(name, |it| it.0)).is_err()
        };
        let moves = |line: &UseDecl| {
            (line.applied.as_ref().filter(|it| it.rest.is_none())).is_some_and(|it| {
                (it.levels.as_ref()).is_none_or(|levels| {
                    levels.len() != declared.len() || !levels.iter().zip(declared).all(as_declared)
                })
            })
        };
        if !self.use_lines().any(moves) && !self.takes_anothers_parameters() {
            return Vec::new();
        }
        let last = |leaf: UseLeaf| text(leaf.local()).rsplit('.').next();
        let brought: crate::hash::TextSet<&str> =
            self.uses().into_iter().filter_map(last).collect();
        let through = |line: &UseDecl| {
            (text(line.tree.span_tokens().0).split('.').next())
                .is_some_and(|it| brought.contains(it))
        };
        let may_pass = |line: &UseDecl, leaf: &UseLeaf| {
            let goes_on = leaf.groups.len() > 1 || text(leaf.path).contains('.');
            let two_dots = line.applied.as_ref().is_some_and(|it| it.rest.is_some());
            moves(line) || through(line) || (two_dots && goes_on && !leaf.groups.is_empty())
        };
        let leaves = self.use_lines().flat_map(|line| {
            let leaves = line.leaves(false, false).into_iter();
            leaves.filter(move |leaf| may_pass(line, leaf))
        });
        leaves.map(|it| it.path).collect()
    }

    /// Whether a line of the header has the form `use (a.b ..)`.
    pub(crate) fn takes_anothers_parameters(&self) -> bool {
        (self.use_lines()).any(|line| line.applied.as_ref().is_some_and(|it| it.rest.is_some()))
    }

    /// The header's `module` line. The parser puts it last among the file's items.
    pub fn module_line(&self) -> Option<&Decl> {
        let last = self.decl(*self.file.last()?);
        last.is_the_module_line().then_some(last)
    }

    /// Every `mod` line in the file, found where [`Cst::uses`] looks: the child's name, and whether the line is
    /// marked `pub`.
    pub fn mods(&self) -> Vec<(TokIx, bool)> {
        let mut out = Vec::new();
        self.each_header_line(|public, _, d| {
            if let Decl::Mod { name, .. } = d {
                out.push((*name, public));
            }
        });
        out
    }

    /// The named blocks whose lines the loader reads with the header: each one's name, and its lines with their marks, `pub` and `unfoldable`.
    #[allow(clippy::type_complexity)]
    pub fn blocks_of_the_header(&self) -> Vec<(TokIx, Vec<(bool, bool, &UseDecl)>)> {
        let line = |d: &DeclId| {
            let (mut d, mut marks) = (self.decl(*d), (false, false));
            while let Decl::Marked { mark, inner, .. } = d {
                marks.0 |= matches!(mark, Mark::Pub);
                marks.1 |= matches!(mark, Mark::Unfoldable);
                d = self.decl(*inner);
            }
            let Decl::Use(line) = d else { return None };
            Some((marks.0, marks.1, line))
        };
        Vec::from_iter(self.decls.iter().filter_map(|d| match d {
            Decl::Module {
                name,
                in_the_header: true,
                body,
                ..
            } => Some(((*name)?, body.items.iter().filter_map(line).collect())),
            _ => None,
        }))
    }

    /// Whether `d` is such a block.
    pub(crate) fn is_scanned(&self, mut d: DeclId) -> bool {
        while let Decl::Marked { inner, .. } = self.decl(d) {
            d = *inner;
        }
        matches!(
            self.decl(d),
            Decl::Module {
                in_the_header: true,
                ..
            }
        )
    }

    /// The names that the file's declarations give the module, each by its token: at the top level (of a named block its name), in a `module _` body or in a `mutual` block. A definition's, a data type's
    /// with its constructors', a record's and a `ruleset`'s. Not what a `use`, `mod` or `open` line brings.
    pub fn declares(&self) -> Vec<TokIx> {
        self.declared_among(&self.file)
    }

    /// What named blocks declare or bring by name, and of the text's other names the blocks' and the constructors', in order.
    pub(crate) fn declared_in_blocks(&self, src: &str, toks: &Tokens) -> Vec<InABlock> {
        let (mut out, mut paths) = (Vec::new(), vec![String::new()]);
        let mut work = Vec::from_iter(self.file.iter().map(|d| (*d, 0, false)));
        while let Some((d, path, public)) = work.pop() {
            let (decl, below) = (self.decl(d), paths.len());
            let a_block = matches!(decl, Decl::Module { name: Some(_), .. });
            match decl {
                Decl::Marked { inner, mark, .. } => {
                    work.push((*inner, path, public || matches!(mark, Mark::Pub)));
                    continue;
                }
                Decl::Module { body, .. } | Decl::Mutual(body) => {
                    let to = if a_block { below } else { path };
                    work.extend(body.items.iter().map(|d| (*d, to, false)));
                }
                _ => {}
            }
            let names = match decl {
                Decl::Module { name, .. } => Vec::from_iter(*name),
                Decl::Mutual(_) => Vec::new(),
                Decl::Open(it) => it.using.items.iter().map(UsingItem::local).collect(),
                Decl::Use(it) => (it.leaves(false, false).iter())
                    .filter(|it| !it.glob(src, toks))
                    .map(|it| it.local())
                    .collect(),
                _ => self.declared_among(&[d]),
            };
            let brought = matches!(decl, Decl::Open(_) | Decl::Use(_));
            for (k, at) in names.into_iter().enumerate() {
                let last = toks.text(src, at).rsplit('.').next().unwrap_or_default();
                let name = [&*paths[path], last, if brought { " " } else { "" }].concat();
                paths.extend(a_block.then(|| format!("{name}.")));
                let kind = (a_block, public, k > 0 && !brought);
                out.extend((path > 0 || a_block || kind.2).then(|| (at, name.into(), kind)));
            }
        }
        out.sort();
        out
    }

    /// [`Self::declares`], of a block.
    pub(crate) fn declared_among(&self, all: &[DeclId]) -> Vec<TokIx> {
        let mut out = Vec::new();
        // (a worklist: blocks nest as deep as the text likes)
        let mut work: Vec<DeclId> = all.iter().rev().copied().collect();
        while let Some(d) = work.pop() {
            match self.decl(d) {
                Decl::Marked { inner, .. } => work.push(*inner),
                Decl::Module {
                    name: Some(name), ..
                } => out.push(*name),
                Decl::Module { body, .. } | Decl::Mutual(body) => {
                    work.extend(body.items.iter().rev())
                }
                Decl::Sig { name, .. } | Decl::Ruleset { name, .. } | Decl::Bundle { name, .. } => {
                    out.push(*name)
                }
                Decl::Data(data) => {
                    out.push(data.name);
                    for con in &data.cons.items {
                        match con {
                            ConDecl::Con { names, .. } => out.extend(names),
                            ConDecl::Fixity(_) => {}
                        }
                    }
                }
                Decl::Record(record) => out.push(record.name),
                Decl::Def { .. }
                | Decl::Fixity(_)
                | Decl::Unfolding { .. }
                | Decl::Use(_)
                | Decl::Mod { .. }
                | Decl::Open(_) => {}
            }
        }
        out
    }

    /// Call `f` on every `use` and `mod` of the file in source order, with whether it is marked `pub` and
    /// `unfoldable`.
    pub(crate) fn each_header_line<'c>(&'c self, mut f: impl FnMut(bool, bool, &'c Decl)) {
        // (a worklist: blocks nest as deep as the text likes)
        let mut work: Vec<(bool, bool, DeclId)> = (self.file.iter().rev())
            .map(|d| (false, false, *d))
            .collect();
        while let Some((public, unfoldable, d)) = work.pop() {
            match self.decl(d) {
                line if line.is_of_the_header() => f(public, unfoldable, line),
                Decl::Module { body, .. } => {
                    work.extend(body.items.iter().rev().map(|d| (false, false, *d)))
                }
                Decl::Mutual(b) => work.extend(b.items.iter().rev().map(|d| (false, false, *d))),
                Decl::Marked { mark, inner, .. } => work.push((
                    public || matches!(mark, Mark::Pub),
                    unfoldable || matches!(mark, Mark::Unfoldable),
                    *inner,
                )),
                _ => {}
            }
        }
    }
}

// --------------------------------------------------------------------------------- spans

impl Cof {
    /// First and last token of the formula.
    pub fn toks(&self) -> (TokIx, TokIx) {
        cof_toks(self)
    }

    /// The formula's source span.
    pub fn span(&self, toks: &Tokens) -> Span {
        let (a, b) = self.toks();
        toks.span(a).join(toks.span(b))
    }
}

impl Cst {
    /// The source span of an expression (first to last token).
    pub fn expr_span(&self, toks: &Tokens, e: ExprId) -> Span {
        let (a, b) = self.expr_toks(e);
        toks.span(a).join(toks.span(b))
    }

    /// Whether an [`Item::Action`], `(← t)`, stands in `e`, at any depth, under binders too. That is a nested action, or the one-entry list of a tactic's call,
    /// `rw (← e) t`: the tree does not tell the two apart. (It goes through the whole tree once, and not down `e`: an expression's tokens lie together.)
    pub fn holds_an_action(&self, e: ExprId) -> bool {
        let (first, last) = self.expr_toks(e);
        let within =
            |it: &Item| matches!(it, Item::Action { open, .. } if first <= *open && *open <= last);
        (self.exprs.iter()).any(|x| matches!(x, Expr::Seq(items) if items.iter().any(within)))
    }

    /// First and last token of an expression. O(1): recorded when the node was pushed.
    pub fn expr_toks(&self, e: ExprId) -> (TokIx, TokIx) {
        self.ends[e.0 as usize]
    }

    /// First and last token of a node about to be pushed, from its own tokens and the recorded
    /// ends of its sub-expressions (all already in the arena).
    fn ends_of(&self, e: &Expr) -> (TokIx, TokIx) {
        match e {
            Expr::Seq(items) => (
                self.item_toks(&items[0]).0,
                self.item_toks(items.last().expect("nonempty")).1,
            ),
            Expr::Lam { kw, body, .. }
            | Expr::Let { kw, body, .. }
            | Expr::Unfold { kw, body, .. } => (*kw, self.expr_toks(*body).1),
            Expr::Do(block) => (
                block.kw,
                self.stmt_toks(block.items.last().expect("nonempty")).1,
            ),
            Expr::Pi { binders, cod, .. } => (binder_toks(&binders[0]).0, self.expr_toks(*cod).1),
            Expr::Arrow { dom, cod, .. } => (self.expr_toks(*dom).0, self.expr_toks(*cod).1),
        }
    }

    /// First and last token of a statement.
    pub fn stmt_toks(&self, s: &Stmt) -> (TokIx, TokIx) {
        match s {
            Stmt::Bind { binder, val, .. } => {
                let first = match binder {
                    LamBinder::Name(t) | LamBinder::Underscore(t) => *t,
                    LamBinder::Implicit { open, .. }
                    | LamBinder::Tuple { open, .. }
                    | LamBinder::Annotated { open, .. } => *open,
                    LamBinder::Record { kw, .. } => *kw,
                    LamBinder::Typed(t) => t.open,
                };
                (first, self.expr_toks(*val).1)
            }
            Stmt::Let { kw, val, .. } => (*kw, self.expr_toks(*val).1),
            Stmt::Expr(e) => self.expr_toks(*e),
        }
    }

    pub fn item_toks(&self, it: &Item) -> (TokIx, TokIx) {
        match it {
            Item::Name(t)
            | Item::QName(t)
            | Item::Numeral(t)
            | Item::Text(t)
            | Item::Underscore(t)
            | Item::Hole(t)
            | Item::Proj(t)
            | Item::Times(t)
            | Item::I(t)
            | Item::F(t) => (*t, *t),
            Item::HoleFilled { open, close, .. }
            | Item::Syntax { open, close, .. }
            | Item::Paren { open, close, .. }
            | Item::Action { open, close, .. }
            | Item::Tuple { open, close, .. }
            | Item::List { open, close, .. }
            | Item::CofParen { open, close, .. }
            | Item::CofBrack { open, close, .. }
            | Item::NamedArg { open, close, .. }
            | Item::Levels { open, close, .. }
            | Item::InstancePun { open, close, .. }
            | Item::Sys(Sys { open, close, .. }) => (*open, *close),
            Item::SigmaBinder { binder, times } => (binder.open, *times),
            Item::Tail(e) => self.expr_toks(*e),
            Item::RecordLit { kw, close, .. }
            | Item::RecordUpdate { kw, close, .. }
            | Item::RecTy { kw, close, .. } => (*kw, *close),
            Item::Type { kw, level } => (*kw, level_toks(level).1),
            Item::Coe { kw, body, .. } => (*kw, self.expr_toks(*body).1),
            Item::Hcom { kw, tubes, .. } | Item::Com { kw, tubes, .. } => (*kw, tubes.close),
            Item::Elim { kw, cases, .. } => (*kw, cases.close),
        }
    }
}

impl Cst {
    /// Does a record that the tree declares have a field for whose name `is` holds?
    pub(crate) fn has_a_field(&self, is: impl Fn(TokIx) -> bool) -> bool {
        (self.decls.iter()).any(|d| match d {
            Decl::Record(record) => (record.fields.items.iter())
                .any(|f| matches!(f, FieldDecl::Field { name, .. } if is(*name))),
            _ => false,
        })
    }

    /// Does the tree somewhere bind a variable, or declare a name, for which `is` holds? Every binder and declaration of a term's name
    /// counts, except a `use` line's, which is in scope everywhere, and a record's field, which only the later fields see.
    /// A pattern is kept as an expression, so every token of a clause's left side, a case's pattern or a tuple pattern counts.
    pub(crate) fn binds(&self, is: impl Fn(TokIx) -> bool) -> bool {
        let is = |t: &TokIx| is(*t);
        let holds = |e: &ExprId| {
            let (first, last) = self.expr_toks(*e);
            (first.0..=last.0).any(|t| is(&TokIx(t)))
        };
        // (by a loop: a formula can be deeper than the stack)
        let cof = |c: &Cof| {
            let mut todo = vec![c];
            while let Some(c) = todo.pop() {
                match c {
                    Cof::Forall { name, .. } if is(name) => return true,
                    Cof::Forall { body: a, .. } | Cof::Paren { inner: a, .. } => todo.push(a),
                    Cof::Joined(a, _, b) => todo.extend([&**a, &**b]),
                    Cof::Eq(..) | Cof::Var(_) => {}
                }
            }
            false
        };
        let typed = |b: &TypedBinder| b.names.iter().any(is);
        let binder = |b: &Binder| match b {
            Binder::Typed(b) | Binder::Implicit(b) => typed(b),
            Binder::Cof { cof: c, .. } => cof(c),
        };
        let lam = |b: &LamBinder| match b {
            LamBinder::Name(t) => is(t),
            LamBinder::Underscore(_) => false,
            LamBinder::Implicit { name, rename, .. } => {
                is(rename.as_ref().map_or(name, |(_, variable)| variable))
            }
            LamBinder::Typed(b) => typed(b),
            LamBinder::Tuple { elems, .. } => elems.iter().any(holds),
            LamBinder::Record { fields, .. } => fields.iter().any(|f| holds(&f.val)),
            LamBinder::Annotated { pat, .. } => pat.parts().any(|e| holds(&e)),
        };
        let let_lhs = |lhs: &LetLhs| match lhs {
            LetLhs::Name(t) | LetLhs::Instance(t) => is(t),
            LetLhs::Tuple { elems, .. } => elems.iter().any(holds),
            LetLhs::Record { fields, .. } => fields.iter().any(|f| holds(&f.val)),
        };
        let stmt = |s: &Stmt| match s {
            Stmt::Bind { binder, .. } => lam(binder),
            Stmt::Let { lhs, .. } => let_lhs(lhs),
            Stmt::Expr(_) => false,
        };
        let tube = |ts: &Tubes| ts.tubes.iter().any(|t| is(&t.name) || cof(&t.cof));
        let item = |it: &Item| match it {
            Item::SigmaBinder { binder, .. } => typed(binder),
            Item::CofParen { cof: c, .. } | Item::CofBrack { cof: c, .. } => cof(c),
            Item::Sys(sys) => sys.faces.iter().any(|f| cof(&f.cof)),
            Item::Coe { line, .. } => is(&line.name),
            Item::Hcom { tubes, .. } => tube(tubes),
            Item::Com { line, tubes, .. } => is(&line.name) || tube(tubes),
            Item::Elim { cases, .. } => cases.cases.iter().any(|c| holds(&c.lhs)),
            Item::RecTy { fields, .. } => fields.iter().any(|f| is(&f.binder())),
            _ => false,
        };
        let expr = |e: &Expr| match e {
            Expr::Seq(items) => items.iter().any(item),
            Expr::Lam { binders, .. } => binders.iter().any(lam),
            Expr::Let { lhs, .. } => let_lhs(lhs),
            Expr::Do(block) => block.items.iter().any(stmt),
            Expr::Pi { binders, .. } => binders.iter().any(binder),
            Expr::Unfold { .. } | Expr::Arrow { .. } => false,
        };
        let con = |c: &ConDecl| match c {
            ConDecl::Con { names, .. } => names.iter().any(is),
            ConDecl::Fixity(_) => false,
        };
        let decl = |d: &Decl| match d {
            Decl::Sig { name, .. } | Decl::Ruleset { name, .. } | Decl::Bundle { name, .. } => {
                is(name)
            }
            Decl::Def { lhs, .. } => holds(lhs),
            Decl::Data(d) => {
                is(&d.name) || d.params.iter().any(binder) || d.cons.items.iter().any(con)
            }
            Decl::Record(r) => is(&r.name) || r.params.iter().any(binder),
            Decl::Module { params, .. } => params.iter().any(binder),
            Decl::Open(open) => open.using.items.iter().any(|i| is(&i.local())),
            _ => false,
        };
        self.exprs.iter().any(expr) || self.decls.iter().any(decl)
    }
}

pub fn binder_toks(b: &Binder) -> (TokIx, TokIx) {
    match b {
        Binder::Typed(t) | Binder::Implicit(t) => (t.open, t.close),
        Binder::Cof { open, close, .. } => (*open, *close),
    }
}

/// First and last token of a level expression. Two walks down its outer spines, not a
/// recursion: asked for at arbitrary depth (an error's location), of a `+` chain a loop built.
pub fn level_toks(l: &Level) -> (TokIx, TokIx) {
    let (mut first, mut last) = (l, l);
    let first = loop {
        match first {
            Level::Num(t) | Level::Var(t) => break *t,
            Level::Plus(a, _, _) | Level::Max(a, _, _) => first = a,
            Level::Paren { open, .. } => break *open,
        }
    };
    let last = loop {
        match last {
            Level::Num(t) | Level::Var(t) | Level::Plus(_, _, t) => break *t,
            Level::Max(_, _, b) => last = b,
            Level::Paren { close, .. } => break *close,
        }
    };
    (first, last)
}

/// First and last token of a formula; two walks down its outer spines, as [`level_toks`].
pub fn cof_toks(c: &Cof) -> (TokIx, TokIx) {
    let (mut first, mut last) = (c, c);
    let first = loop {
        match first {
            Cof::Eq(a, _, _) => break dim_tok(*a),
            Cof::Joined(a, _, _) => first = a,
            Cof::Forall { kw, .. } => break *kw,
            Cof::Paren { open, .. } => break *open,
            Cof::Var(t) => break *t,
        }
    };
    let last = loop {
        match last {
            Cof::Eq(_, _, b) => break dim_tok(*b),
            Cof::Joined(_, _, b) | Cof::Forall { body: b, .. } => last = b,
            Cof::Paren { close, .. } => break *close,
            Cof::Var(t) => break *t,
        }
    };
    (first, last)
}

pub fn dim_tok(d: Dim) -> TokIx {
    match d {
        Dim::End(t) | Dim::Var(t) => t,
    }
}
