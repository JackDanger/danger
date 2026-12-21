// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A reader of a small part of antt's surface text, for tests: declarations, signatures, clauses and
//! statements in; the model's tables, a [`Function`] with its bodies, and definitions out.
//!
//! It reads the form of the specification's run texts and of the fixtures under
//! `harness/terms/fx`: `data … where` with its constructors; `mod _ (x : A) … where`, whose binders
//! become variables of Γ; a signature `f : T` followed by its clauses. `pub`, `abbrev` and `use` lines
//! say nothing here. A definition whose one clause has variables alone is read as a λ (so a term
//! written by hand, with `elim x as P [ … ]`, J, J' and the derived definitions, is read to a value);
//! any other is handed, as a [`Function`], to the compiler that the test gives. A definition whose
//! type ends in an `Id` and whose body is `refl` is a *statement*, and is held by conversion.
//!
//! It is no elaborator. It infers nothing: an implicit argument that is not written, a `_` in a term,
//! a `where` block, a `let` and a local `elim` with no motive are each an error that says so, and a test skips
//! such a text.
//!
//! **Of the cubical forms it reads:** `𝕀`, `0`, `1`, `𝔽`; a face (`i = 0`, `i = j`, a cofibration variable, `∧`, `∨`,
//! brackets); `[ φ ] → T`; an extension type `(i j : 𝕀) → A [ φ ↦ u | … ]`, its `λ i j. t` and its application
//! `p i j`; a path constructor `c : … (i : 𝕀) → X [ φ ↦ u | … ]`, applied, as a pattern and as a case; a cubical
//! subtype `A [ φ ↦ u | … ]`, whose elements go in and out unwritten.

use std::collections::HashMap;
use std::rc::Rc;

use super::{ConId, ElimNode, Face, M, Model, Node, Prim, SortId, Term, Val, VarId, prelude};
use crate::sem::{Ask, Check, JForm, Leaf, Typed};
use crate::state::Nodes;
use crate::text::{
    Body, Call, CallArg, CallId, Clause, ClauseId, Function, FunctionId, Named, Pat, PatVar,
    Plicity,
};
use crate::why::Failed;

/// What the reader gives back: what it was to read, or why it could not.
pub type Read<R> = Result<R, String>;

// ---------------------------------------------------------------------------------------------
// The text as a tree
// ---------------------------------------------------------------------------------------------

/// A term as it is written.
#[derive(Clone, Debug)]
enum Sx {
    Name(String),
    Blank,
    Type(u8),
    /// An application: the head, and each argument with whether it stands in braces.
    App(Box<Sx>, Vec<(bool, Sx)>),
    Lam(Vec<String>, Box<Sx>),
    /// `(x y : A) {z : B} → C`: each binder with its name, how it is written and its type.
    Pi(Vec<(String, Plicity, Sx)>, Box<Sx>),
    /// `A × B`, `(x : A) × B x`: each field with its name, if it has one.
    Sigma(Vec<(Option<String>, Sx)>),
    Tuple(Vec<Sx>),
    Proj(Box<Sx>, usize),
    /// `elim e as P [ c x (y → h) ↦ t | … ]`; the motive is missing at the forms that are not read.
    Elim(Box<Sx>, Option<Box<Sx>>, Vec<(Sx, Sx)>),
    /// `{x = p}` in a pattern or among a call's arguments.
    NamedArg(String, Box<Sx>),
    /// A call of the function that is being defined, once [`mark_calls`] has numbered it.
    Call(u32, Vec<(bool, Sx)>),
    /// `A [ φ ↦ u | … ]`: a cubical subtype; right under binders `(ī : 𝕀) →`, and in no brackets of its own, an
    /// extension type's family with its boundary. The last part says whether it stands in brackets.
    Restricted(Box<Sx>, Vec<(Fx, Sx)>, bool),
    /// `[ φ ]`.
    Proofs(Fx),
}

/// A face as it is written.
#[derive(Clone, Debug)]
enum Fx {
    /// `r = s`.
    Eq(String, String),
    /// A cofibration variable.
    Var(String),
    And(Vec<Fx>),
    Or(Vec<Fx>),
}

fn tokens(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in text.lines() {
        let line = line.split("--").next().unwrap_or("");
        let mut word = String::new();
        let flush = |word: &mut String, out: &mut Vec<String>| {
            if word.is_empty() {
                return;
            }
            // `λ x y. t`: the dot that ends the binders clings to the last of them
            match word.strip_suffix('.') {
                Some(stem) if !stem.is_empty() => {
                    out.push(stem.to_owned());
                    out.push(".".to_owned());
                }
                // `p.0.1`: each numbered field is a token
                _ => {
                    let numbered = |k: &str| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit());
                    let mut fields: Vec<&str> =
                        word.rsplit('.').take_while(|k| numbered(k)).collect();
                    fields.truncate(word.matches('.').count());
                    let stem = word.len() - fields.iter().map(|k| k.len() + 1).sum::<usize>();
                    out.extend((stem > 0).then(|| word[..stem].to_owned()));
                    out.extend(fields.iter().rev().map(|k| format!(".{k}")));
                }
            }
            word.clear();
        };
        for ch in line.chars() {
            match ch {
                c if c.is_whitespace() => flush(&mut word, &mut out),
                '(' | ')' | '{' | '}' | '[' | ']' | ',' | '|' | 'λ' => {
                    flush(&mut word, &mut out);
                    out.push(ch.to_string());
                }
                c => word.push(c),
            }
        }
        flush(&mut word, &mut out);
    }
    out
}

struct Parser {
    toks: Vec<String>,
    at: usize,
}

const CLOSERS: [&str; 15] = [
    ")", "}", "]", ",", "|", "→", "↦", "=", ":", "×", ".", "as", "where", "∧", "∨",
];

impl Parser {
    fn new(text: &str) -> Parser {
        Parser {
            toks: tokens(text),
            at: 0,
        }
    }

    fn peek(&self) -> Option<&str> {
        self.toks.get(self.at).map(String::as_str)
    }

    fn eat(&mut self, tok: &str) -> bool {
        let yes = self.peek() == Some(tok);
        self.at += usize::from(yes);
        yes
    }

    fn expect(&mut self, tok: &str) -> Read<()> {
        if self.eat(tok) {
            return Ok(());
        }
        Err(format!(
            "expected `{tok}`, found `{}`",
            self.peek().unwrap_or("the end")
        ))
    }

    fn next(&mut self) -> Read<String> {
        let tok = self
            .toks
            .get(self.at)
            .cloned()
            .ok_or("the text ends too soon")?;
        self.at += 1;
        Ok(tok)
    }

    /// `(x y : A)` or `{x y : A}`, if that is what stands here.
    fn binder_group(&mut self) -> Read<Option<Vec<(String, Plicity, Sx)>>> {
        let (close, plicity) = match self.peek() {
            Some("(") => (")", Plicity::Explicit),
            Some("{") => ("}", Plicity::Implicit),
            _ => return Ok(None),
        };
        let mut k = self.at + 1;
        while self
            .toks
            .get(k)
            .is_some_and(|t| !CLOSERS.contains(&t.as_str()) && t != "(" && t != "{")
        {
            k += 1;
        }
        if k == self.at + 1 || self.toks.get(k).map(String::as_str) != Some(":") {
            return Ok(None);
        }
        let names = self.toks[self.at + 1..k].to_vec();
        self.at = k + 1;
        let ty = self.term()?;
        self.expect(close)?;
        Ok(Some(
            names
                .into_iter()
                .map(|n| (n, plicity, ty.clone()))
                .collect(),
        ))
    }

    /// `φ ∨ ψ`, `φ ∧ ψ`, `(φ)`, `r = s`, a cofibration variable.
    fn face(&mut self) -> Read<Fx> {
        let mut parts = vec![self.conjunction()?];
        while self.eat("∨") {
            parts.push(self.conjunction()?);
        }
        Ok(if parts.len() == 1 {
            parts.remove(0)
        } else {
            Fx::Or(parts)
        })
    }

    fn conjunction(&mut self) -> Read<Fx> {
        let mut parts = vec![self.face_atom()?];
        while self.eat("∧") {
            parts.push(self.face_atom()?);
        }
        Ok(if parts.len() == 1 {
            parts.remove(0)
        } else {
            Fx::And(parts)
        })
    }

    fn face_atom(&mut self) -> Read<Fx> {
        if self.eat("(") {
            let face = self.face()?;
            self.expect(")")?;
            return Ok(face);
        }
        let first = self.next()?;
        Ok(if self.eat("=") {
            Fx::Eq(first, self.next()?)
        } else {
            Fx::Var(first)
        })
    }

    /// What follows a type: `[ φ ↦ u | … ]`, if that stands here.
    fn restricted(&mut self, ty: Sx) -> Read<Sx> {
        if !self.eat("[") {
            return Ok(ty);
        }
        let mut rows = Vec::new();
        while !self.eat("]") {
            self.eat("|");
            let face = self.face()?;
            self.expect("↦")?;
            rows.push((face, self.term()?));
        }
        Ok(Sx::Restricted(Box::new(ty), rows, false))
    }

    fn term(&mut self) -> Read<Sx> {
        if self.eat("[") {
            let face = self.face()?;
            self.expect("]")?;
            let proofs = Sx::Proofs(face);
            if self.eat("→") {
                let binder = ("_".to_owned(), Plicity::Constraint, proofs);
                return Ok(Sx::Pi(vec![binder], Box::new(self.term()?)));
            }
            return Ok(proofs);
        }
        if self.eat("λ") {
            let mut names = Vec::new();
            while !self.eat(".") {
                names.push(self.next()?);
            }
            return Ok(Sx::Lam(names, Box::new(self.term()?)));
        }
        let start = self.at;
        let mut binders = Vec::new();
        while let Some(group) = self.binder_group()? {
            binders.extend(group);
        }
        if !binders.is_empty() {
            if self.eat("→") {
                return Ok(Sx::Pi(binders, Box::new(self.term()?)));
            }
            if binders.len() == 1 && self.eat("×") {
                let (name, _, ty) = binders.remove(0);
                return self.sigma(vec![(Some(name), ty)]);
            }
            self.at = start; // it was no binder after all
        }
        let first = self.application()?;
        let first = self.restricted(first)?;
        if self.eat("→") {
            let binder = ("_".to_owned(), Plicity::Explicit, first);
            return Ok(Sx::Pi(vec![binder], Box::new(self.term()?)));
        }
        if self.eat("×") {
            return self.sigma(vec![(None, first)]);
        }
        Ok(first)
    }

    /// After the first field and its `×`: the × type; and, since × binds tighter than →, the function
    /// type from it if an arrow follows.
    fn sigma(&mut self, mut fields: Vec<(Option<String>, Sx)>) -> Read<Sx> {
        self.sigma_rest(&mut fields)?;
        let sigma = Sx::Sigma(fields);
        if self.eat("→") {
            let binder = ("_".to_owned(), Plicity::Explicit, sigma);
            return Ok(Sx::Pi(vec![binder], Box::new(self.term()?)));
        }
        Ok(sigma)
    }

    /// What follows a `×`: the later fields, flat (`A × B × C` is one record of three fields).
    fn sigma_rest(&mut self, fields: &mut Vec<(Option<String>, Sx)>) -> Read<()> {
        loop {
            let start = self.at;
            match self.binder_group()? {
                Some(mut group) if group.len() == 1 && self.peek() == Some("×") => {
                    let (name, _, ty) = group.remove(0);
                    fields.push((Some(name), ty));
                }
                _ => {
                    self.at = start;
                    fields.push((None, self.application()?));
                }
            }
            if !self.eat("×") {
                return Ok(());
            }
        }
    }

    fn application(&mut self) -> Read<Sx> {
        let head = self.atom()?;
        let mut args = Vec::new();
        loop {
            match self.peek() {
                None => break,
                Some("{") => {
                    self.at += 1;
                    let arg = self.braced()?;
                    args.push((true, arg));
                }
                Some(t) if CLOSERS.contains(&t) || t == "[" => break,
                Some(_) => args.push((false, self.atom()?)),
            }
        }
        Ok(if args.is_empty() {
            head
        } else {
            Sx::App(Box::new(head), args)
        })
    }

    /// After a `{`: `x = t }` or `t }`.
    fn braced(&mut self) -> Read<Sx> {
        if self.toks.get(self.at + 1).map(String::as_str) == Some("=") {
            let name = self.next()?;
            self.at += 1;
            let t = self.term()?;
            self.expect("}")?;
            return Ok(Sx::NamedArg(name, Box::new(t)));
        }
        let t = self.term()?;
        self.expect("}")?;
        Ok(t)
    }

    fn atom(&mut self) -> Read<Sx> {
        let tok = self.next()?;
        let mut sx = match tok.as_str() {
            "(" => {
                let first = self.term()?;
                let mut parts = vec![first];
                while self.eat(",") {
                    parts.push(self.term()?);
                }
                self.expect(")")?;
                match (parts.len(), parts.remove(0)) {
                    (1, Sx::Restricted(ty, rows, _)) => Sx::Restricted(ty, rows, true),
                    (1, one) => one,
                    (_, first) => {
                        parts.insert(0, first);
                        Sx::Tuple(parts)
                    }
                }
            }
            "_" => Sx::Blank,
            "record"
                if self.peek() == Some("{")
                    && self.toks.get(self.at + 1).is_some_and(|t| t == "}") =>
            {
                self.at += 2;
                Sx::Tuple(Vec::new())
            }
            "Type" => Sx::Type(self.next()?.parse().map_err(|_| "a level is a number")?),
            "elim" => {
                let scrutinee = if self.peek() == Some("[") {
                    Sx::Blank
                } else {
                    self.atom()?
                };
                let motive = if self.eat("as") {
                    Some(Box::new(self.atom()?))
                } else {
                    None
                };
                self.expect("[")?;
                let mut cases = Vec::new();
                while !self.eat("]") {
                    self.eat("|");
                    let pattern = self.application()?;
                    self.expect("↦")?;
                    cases.push((pattern, self.term()?));
                }
                Sx::Elim(Box::new(scrutinee), motive, cases)
            }
            t if CLOSERS.contains(&t) || t == "[" => {
                return Err(format!("a term cannot begin with `{t}`"));
            }
            _ => Sx::Name(tok),
        };
        while let Some(k) = self
            .peek()
            .and_then(|t| t.strip_prefix('.'))
            .and_then(|k| k.parse().ok())
        {
            self.at += 1;
            sx = Sx::Proj(Box::new(sx), k);
        }
        Ok(sx)
    }
}

// ---------------------------------------------------------------------------------------------
// From the tree to the model's values
// ---------------------------------------------------------------------------------------------

/// How a test serves a call: [`crate::rec::serve`], or a stand-in for it. The last argument is t̄, the
/// values that a part `z t̄` of an infinitary field is applied to.
pub type Serve = Rc<
    dyn Fn(
        &mut Model,
        &Nodes<M>,
        &Call<M>,
        &[Typed<Val>],
        &[Typed<Val>],
    ) -> Ask<Result<Rc<Term>, Failed<M, ()>>>,
>;

/// A name that stands for a value: a variable of Γ, or a definition.
#[derive(Clone)]
struct Global {
    value: Val,
    ty: Val,
    binders: Vec<(String, Plicity)>,
}

/// The names that a text has declared so far.
#[derive(Clone, Default)]
pub struct Names {
    sorts: HashMap<String, SortId>,
    cons: HashMap<String, Vec<ConId>>,
    globals: HashMap<String, Global>,
}

/// What a body is read in: the leaf's handle, and the function's calls.
struct AtALeaf<'a> {
    nodes: &'a Nodes<M>,
    calls: &'a [Call<M>],
    members: &'a [MemberInfo],
    serve: &'a Serve,
}

/// What a call needs to know of the function that it calls: the function itself, or a member of its
/// `mutual` block.
#[derive(Clone)]
struct MemberInfo {
    name: String,
    ty: Val,
    binders: Vec<(String, Plicity)>,
    /// How many explicit patterns its clauses write, and how many columns that makes (3.8).
    explicit: usize,
    columns: usize,
}

struct Cx<'a> {
    names: &'a Names,
    locals: Vec<(String, Val, Option<Val>)>,
    leaf: Option<AtALeaf<'a>>,
}

fn ran<R>(answer: Ask<R>) -> Read<R> {
    answer.map_err(|_| "a judgment stopped".to_owned())
}

fn is_a_level(braced: bool, sx: &Sx) -> bool {
    braced && matches!(sx, Sx::Name(n) if n.parse::<u8>().is_ok())
}

fn pi_parts(m: &Model, ty: Option<Val>) -> Option<(Val, VarId, Val)> {
    match *m.node(ty?) {
        Node::Pi { dom, var, cod } => Some((dom, var, cod)),
        _ => None,
    }
}

/// What a type binds first, an extension type's first dimension among it: the binder's type, its variable,
/// and what is left. (What is left of an extension type of several dimensions is that type over the rest of
/// them: no type of antt's, and good enough to walk a spine along.)
fn binder_parts(m: &mut Model, ty: Option<Val>) -> Option<(Val, VarId, Val)> {
    match m.node(ty?).clone() {
        Node::Pi { dom, var, cod } => Some((dom, var, cod)),
        Node::Ext {
            mut dims,
            family,
            faces,
        } => {
            let first = dims.remove(0);
            let rest = if dims.is_empty() {
                family
            } else {
                m.ext_value(dims, family, faces)
            };
            Some((m.interval(), first, rest))
        }
        _ => None,
    }
}

/// `f` at values, along its type: an extension type takes all its dimensions at once.
fn app_along(m: &mut Model, mut f: Val, mut ty: Val, values: &[Val]) -> Read<Val> {
    let mut k = 0;
    while k < values.len() {
        match m.node(ty).clone() {
            Node::Ext { dims, family, .. } if k + dims.len() <= values.len() => {
                let at = &values[k..k + dims.len()];
                f = ran(m.ext_app_value(f, at))?;
                let map: Vec<(VarId, Val)> = dims.iter().copied().zip(at.iter().copied()).collect();
                ty = ran(m.subst(family, &map))?;
                k += dims.len();
            }
            Node::Ext { .. } => {
                return Err("an extension type takes all its dimensions at once".to_owned());
            }
            Node::Pi { var, cod, .. } => {
                f = ran(m.app_value(f, values[k]))?;
                ty = ran(m.subst(cod, &[(var, values[k])]))?;
                k += 1;
            }
            _ => {
                f = ran(m.app_value(f, values[k]))?;
                k += 1;
            }
        }
    }
    Ok(f)
}

fn face(m: &mut Model, cx: &mut Cx, fx: &Fx) -> Read<Face> {
    Ok(match fx {
        Fx::Eq(r, s) => {
            let interval = m.interval();
            let r = check(m, cx, &Sx::Name(r.clone()), Some(interval))?;
            let s = check(m, cx, &Sx::Name(s.clone()), Some(interval))?;
            m.face_eq(r, s)
        }
        Fx::Var(phi) => {
            let cofibrations = m.cofibrations();
            let phi = check(m, cx, &Sx::Name(phi.clone()), Some(cofibrations))?;
            m.face_of(phi)
        }
        Fx::And(parts) => {
            let parts = parts
                .iter()
                .map(|p| face(m, cx, p))
                .collect::<Read<Vec<_>>>()?;
            m.face_and(&parts)
        }
        Fx::Or(parts) => {
            let parts = parts
                .iter()
                .map(|p| face(m, cx, p))
                .collect::<Read<Vec<_>>>()?;
            m.face_or(&parts)
        }
    })
}

fn is_the_interval(sx: &Sx) -> bool {
    matches!(sx, Sx::Name(n) if n == "𝕀")
}

/// A term at the type that is expected. **What the surface text does not write is put in here:** an element of
/// `A [ φ ↦ u ]` where an `A` is wanted is taken out of the subtype, and an `A` where the subtype is wanted is put in.
/// (No boundary is checked: the reader is no elaborator.)
fn check(m: &mut Model, cx: &mut Cx, sx: &Sx, expected: Option<Val>) -> Read<Val> {
    let beneath = match expected.map(|ty| m.node(ty)) {
        Some(Node::Sub { ty, .. }) => Some(*ty),
        _ => None,
    };
    let value = check_as_written(m, cx, sx, beneath.or(expected))?;
    let at_a_subtype = match ran(m.type_of_neutral(value))? {
        Some(ty) => matches!(m.node(ty), Node::Sub { .. }),
        None => matches!(m.node(value), Node::InS(_)),
    };
    Ok(match (beneath.is_some(), at_a_subtype) {
        (true, false) => m.put(Node::InS(value)),
        (false, true) if expected.is_some() => ran(m.out_value(value))?,
        _ => value,
    })
}

fn check_as_written(m: &mut Model, cx: &mut Cx, sx: &Sx, expected: Option<Val>) -> Read<Val> {
    match sx {
        Sx::Type(l) => Ok(m.universe_value(*l)),
        Sx::Proofs(fx) => {
            let face = face(m, cx, fx)?;
            Ok(m.proofs(face))
        }
        Sx::Restricted(ty, rows, _) => {
            let ty = check(m, cx, ty, None)?;
            let mut faces = Vec::new();
            for (fx, value) in rows {
                faces.push((face(m, cx, fx)?, check(m, cx, value, Some(ty))?));
            }
            Ok(m.sub_value(ty, faces))
        }
        // `λ ī. t` at an extension type binds all its dimensions
        Sx::Lam(names, body) if matches!(expected.map(|ty| m.node(ty)), Some(Node::Ext { .. })) => {
            let Some(Node::Ext { dims, family, .. }) = expected.map(|ty| m.node(ty).clone()) else {
                unreachable!("just asked")
            };
            if names.len() < dims.len() {
                return Err("a λ at an extension type binds all its dimensions".to_owned());
            }
            let (interval, depth) = (m.interval(), cx.locals.len());
            let (mut vars, mut map) = (Vec::new(), Vec::new());
            for (name, i) in names.iter().zip(&dims) {
                let (x, x_value) = m.generic(name, interval);
                cx.locals.push((name.clone(), x_value, Some(interval)));
                vars.push(x);
                map.push((*i, x_value));
            }
            let family = ran(m.subst(family, &map))?;
            let rest = &names[dims.len()..];
            let inner = if rest.is_empty() {
                check(m, cx, body, Some(family))
            } else {
                check(m, cx, &Sx::Lam(rest.to_vec(), body.clone()), Some(family))
            };
            cx.locals.truncate(depth);
            Ok(m.ext_lam_value(vars, inner?))
        }
        Sx::Blank => Err("a `_` in a term: the reader infers nothing".to_owned()),
        Sx::Name(_) => applied(m, cx, sx, &[], expected),
        Sx::App(head, args) => applied(m, cx, head, args, expected),
        Sx::Lam(names, body) => {
            let (name, rest) = names.split_first().ok_or("a λ binds something")?;
            let parts = pi_parts(m, expected);
            let dom = parts.map_or_else(|| m.universe_value(0), |p| p.0);
            let (x, x_value) = m.generic(name, dom);
            let cod = match parts {
                Some((_, var, cod)) => Some(ran(m.subst(cod, &[(var, x_value)]))?),
                None => None,
            };
            cx.locals.push((name.clone(), x_value, Some(dom)));
            let inner = if rest.is_empty() {
                check(m, cx, body, cod)
            } else {
                check(m, cx, &Sx::Lam(rest.to_vec(), body.clone()), cod)
            };
            cx.locals.pop();
            Ok(m.lam_value(x, inner?))
        }
        Sx::Pi(binders, cod) => {
            let depth = cx.locals.len();
            let mut vars = Vec::new();
            for (name, _, ty) in binders {
                let ty = check(m, cx, ty, None)?;
                let (x, x_value) = m.generic(name, ty);
                cx.locals.push((name.clone(), x_value, Some(ty)));
                vars.push(x);
            }
            // `… (ī : 𝕀) → A [ φ ↦ u | … ]`: the binders at 𝕀 that stand last are the extension type's own
            let cod = match &**cod {
                Sx::Restricted(family, rows, false)
                    if binders.last().is_some_and(|b| is_the_interval(&b.2)) =>
                {
                    let own = binders
                        .iter()
                        .rev()
                        .take_while(|b| is_the_interval(&b.2))
                        .count();
                    let dims = vars.split_off(vars.len() - own);
                    (|| {
                        let family = check(m, cx, family, None)?;
                        let mut faces = Vec::new();
                        for (fx, value) in rows {
                            faces.push((face(m, cx, fx)?, check(m, cx, value, Some(family))?));
                        }
                        Ok(m.ext_value(dims, family, faces))
                    })()
                }
                cod => check(m, cx, cod, None),
            };
            cx.locals.truncate(depth);
            Ok(vars
                .into_iter()
                .rev()
                .fold(cod?, |cod, x| m.pi_value(x, cod)))
        }
        Sx::Sigma(fields) => {
            let depth = cx.locals.len();
            let mut out = Vec::new();
            for (name, ty) in fields {
                let ty = check(m, cx, ty, None)?;
                let name = name.clone().unwrap_or_else(|| "_".to_owned());
                let (x, x_value) = m.generic(&name, ty);
                cx.locals.push((name, x_value, Some(ty)));
                out.push((x, ty));
            }
            cx.locals.truncate(depth);
            Ok(m.put(Node::Sigma(out)))
        }
        Sx::Tuple(parts) => {
            let mut values = Vec::new();
            for part in parts {
                let ty = match expected.map(|ty| m.node(ty).clone()) {
                    Some(Node::Sigma(fields)) if values.len() < fields.len() => {
                        Some(ran(m.sigma_field(&fields, &values))?)
                    }
                    Some(Node::Record(r, ps)) => {
                        let base = m.params_of_record(r, &ps);
                        let tele = m.records[r.0 as usize].fields.clone();
                        Some(ran(m.entry_type(&tele, &base, &values))?)
                    }
                    _ => None,
                };
                values.push(check(m, cx, part, ty)?);
            }
            Ok(m.tuple_value(values))
        }
        Sx::Proj(of, k) => {
            let of = check(m, cx, of, None)?;
            Ok(m.proj_value(of, *k))
        }
        Sx::Elim(scrutinee, Some(motive), cases) => eliminator(m, cx, scrutinee, motive, cases),
        Sx::Elim(_, None, _) => Err("a local `elim` with no motive".to_owned()),
        Sx::NamedArg(..) => Err("`{x = t}` where no constructor takes it".to_owned()),
        Sx::Call(id, args) => call(m, cx, *id, args, expected),
    }
}

/// Values for arguments, along the head's type as far as it is known. Nothing is implicit here.
fn apply_to(
    m: &mut Model,
    cx: &mut Cx,
    mut f: Val,
    mut ty: Option<Val>,
    args: &[(bool, Sx)],
) -> Read<Val> {
    let written: Vec<&Sx> = (args.iter().filter(|(b, a)| !is_a_level(*b, a)))
        .map(|a| &a.1)
        .collect();
    let mut k = 0;
    while k < written.len() {
        // an extension type takes all its dimensions at once
        if let Some(Node::Ext { dims, family, .. }) = ty.map(|ty| m.node(ty).clone()) {
            if k + dims.len() > written.len() {
                return Err("an extension type takes all its dimensions at once".to_owned());
            }
            let interval = m.interval();
            let mut at = Vec::new();
            for arg in &written[k..k + dims.len()] {
                at.push(check(m, cx, arg, Some(interval))?);
            }
            f = ran(m.ext_app_value(f, &at))?;
            let map: Vec<(VarId, Val)> = dims.iter().copied().zip(at).collect();
            ty = Some(ran(m.subst(family, &map))?);
            k += dims.len();
            continue;
        }
        let parts = pi_parts(m, ty);
        let value = check(m, cx, written[k], parts.map(|p| p.0))?;
        ty = match parts {
            Some((_, var, cod)) => Some(ran(m.subst(cod, &[(var, value)]))?),
            None => None,
        };
        f = ran(m.app_value(f, value))?;
        k += 1;
    }
    Ok(f)
}

/// What stands at each binder of a head whose binders are known by name and plicity: the argument
/// that the text writes there, or nothing (an implicit that is left out). `columns` says how many
/// binders are filled; with none, as many as the explicit arguments reach. What is left over is
/// given back.
fn laid_out<'a>(
    binders: &[(String, Plicity)],
    columns: Option<usize>,
    args: &'a [(bool, Sx)],
) -> Read<(Vec<Option<&'a Sx>>, Vec<(bool, Sx)>)> {
    let mut explicit = args.iter().filter(|(b, _)| !b).map(|a| &a.1).peekable();
    let mut braced: Vec<&Sx> = args
        .iter()
        .filter(|(b, a)| *b && !is_a_level(*b, a))
        .map(|a| &a.1)
        .collect();
    let mut out = Vec::new();
    loop {
        let j = out.len();
        let implicit = binders.get(j).map(|b| b.1) == Some(Plicity::Implicit);
        let done = match columns {
            Some(c) => j == c,
            None => {
                j == binders.len()
                    || (explicit.peek().is_none() && (!implicit || braced.is_empty()))
            }
        };
        if done {
            break;
        }
        if !implicit {
            let arg = explicit
                .next()
                .ok_or("a call that does not write every explicit column")?;
            out.push(Some(arg));
            continue;
        }
        // by its name; or, if the first in braces has no name, that one
        let named = |a: &&Sx| matches!(a, Sx::NamedArg(n, _) if *n == binders[j].0);
        let at = braced.iter().position(named).or_else(|| {
            braced
                .first()
                .filter(|a| !matches!(a, Sx::NamedArg(..)))
                .map(|_| 0)
        });
        out.push(at.map(|k| match braced.remove(k) {
            Sx::NamedArg(_, t) => &**t,
            other => other,
        }));
    }
    Ok((out, explicit.map(|a| (false, a.clone())).collect()))
}

/// Values for the arguments of a head whose type and binders are known. **The one thing that the
/// reader works out for itself:** an argument that is not written (an implicit left out, a `_`) is
/// read off by first-order matching, from the expected type against the head's result type, or from
/// the type of a later argument against its binder's. It gives back the values with their types,
/// the result's type, and the arguments that are left over.
fn spine(
    m: &mut Model,
    cx: &mut Cx,
    head_ty: Val,
    binders: &[(String, Plicity)],
    columns: Option<usize>,
    args: &[(bool, Sx)],
    expected: Option<Val>,
) -> Read<(Vec<Typed<Val>>, Val, Vec<(bool, Sx)>)> {
    let (written, rest) = laid_out(binders, columns, args)?;
    // a hole for every binder; then what the expected type says of them
    let (mut holes, mut ty) = (Vec::new(), head_ty);
    for _ in &written {
        let (dom, var, cod) = binder_parts(m, Some(ty)).ok_or("applied to too much")?;
        let (h, h_value) = m.generic("?", dom);
        holes.push(h);
        ty = ran(m.subst(cod, &[(var, h_value)]))?;
    }
    let mut solved: Vec<(VarId, Val)> = Vec::new();
    if let (Some(expected), true) = (expected, rest.is_empty()) {
        read_off(m, ty, expected, &mut solved);
    }
    solved.retain(|(x, _)| holes.contains(x));
    // the written arguments, in order, each at its binder's type as far as that is decided
    for (j, arg) in written.iter().enumerate() {
        let Some(arg) = arg.filter(|a| !matches!(a, Sx::Blank)) else {
            continue;
        };
        let dom = ran(m.subst(m.vars[holes[j].0 as usize].ty, &solved))?;
        let open = m.mentions(dom, &holes);
        let value = check(m, cx, arg, (!open).then_some(dom))?;
        if open && let Some(actual) = ran(m.type_of_neutral(value))? {
            let mut found = Vec::new();
            read_off(m, dom, actual, &mut found);
            found.retain(|(x, _)| holes.contains(x) && !solved.iter().any(|(y, _)| x == y));
            solved.extend(found);
        }
        solved.retain(|(x, _)| *x != holes[j]);
        solved.push((holes[j], value));
    }
    if holes.iter().any(|h| !solved.iter().any(|(x, _)| x == h)) {
        return Err("an argument that is not written, and that nothing here decides".to_owned());
    }
    // a solution can stand over another hole: twice through is enough for what is read here
    let mut values = Vec::new();
    for h in &holes {
        let (value, ty) = (m.var_value(*h), m.vars[h.0 as usize].ty);
        let (value, ty) = (ran(m.subst(value, &solved))?, ran(m.subst(ty, &solved))?);
        values.push(Typed {
            value: ran(m.subst(value, &solved))?,
            ty: ran(m.subst(ty, &solved))?,
        });
    }
    let ty = ran(m.subst(ty, &solved))?;
    Ok((values, ran(m.subst(ty, &solved))?, rest))
}

/// Values along a declared telescope.
fn along(
    m: &mut Model,
    cx: &mut Cx,
    tele: &[VarId],
    base: &[(VarId, Val)],
    args: &[&Sx],
) -> Read<Vec<Val>> {
    let mut values = Vec::new();
    for arg in args {
        let ty = ran(m.entry_type(tele, base, &values))?;
        values.push(check(m, cx, arg, Some(ty))?);
    }
    Ok(values)
}

/// First-order matching of a declared target against an index's value: what an implicit field that
/// is not written must be, where the expected type says it outright.
fn read_off(m: &Model, declared: Val, value: Val, found: &mut Vec<(VarId, Val)>) {
    match (m.node(declared), m.node(value)) {
        (Node::Var(x), _) => found.push((*x, value)),
        (Node::Data(s, ps, is), Node::Data(t, qs, js)) if s == t => {
            ps.iter()
                .chain(is)
                .zip(qs.iter().chain(js))
                .for_each(|(x, y)| read_off(m, *x, *y, found));
        }
        (Node::Con(c, xs), Node::Con(d, ys)) if c == d => {
            xs.iter()
                .zip(ys)
                .for_each(|(x, y)| read_off(m, *x, *y, found));
        }
        (Node::Tuple(xs), Node::Tuple(ys)) => {
            xs.iter()
                .zip(ys)
                .for_each(|(x, y)| read_off(m, *x, *y, found));
        }
        _ => {}
    }
}

fn applied(
    m: &mut Model,
    cx: &mut Cx,
    head: &Sx,
    args: &[(bool, Sx)],
    expected: Option<Val>,
) -> Read<Val> {
    let Sx::Name(name) = head else {
        let f = check(m, cx, head, None)?;
        let ty = ran(m.type_of_neutral(f))?;
        return apply_to(m, cx, f, ty, args);
    };
    if let Some((_, value, ty)) = cx.locals.iter().rev().find(|l| l.0 == *name).cloned() {
        return apply_to(m, cx, value, ty, args);
    }
    let plain: Vec<&Sx> = args
        .iter()
        .filter(|(b, a)| !is_a_level(*b, a))
        .map(|a| &a.1)
        .collect();
    match name.as_str() {
        "𝕀" if plain.is_empty() => return Ok(m.interval()),
        "𝔽" if plain.is_empty() => return Ok(m.cofibrations()),
        "0" | "1" if plain.is_empty() => return Ok(m.end(name == "1")),
        "Id" if plain.len() == 3 => {
            let ty = check(m, cx, plain[0], None)?;
            let (a, b) = (
                check(m, cx, plain[1], Some(ty))?,
                check(m, cx, plain[2], Some(ty))?,
            );
            return Ok(m.data_value(prelude::ID, vec![ty, a], vec![b]));
        }
        "refl" if plain.is_empty() => return Ok(m.con_value(prelude::REFL, Vec::new())),
        "Prim.tr" if plain.len() >= 6 => {
            let ty = check(m, cx, plain[0], None)?;
            let a = check(m, cx, plain[1], Some(ty))?;
            let universe = m.universe_value(0);
            let family_ty = m.arrow(ty, universe);
            let family = check(m, cx, plain[2], Some(family_ty))?;
            let b = check(m, cx, plain[3], Some(ty))?;
            let e = check(m, cx, plain[4], None)?;
            let from = ran(m.app_value(family, b))?;
            let t = check(m, cx, plain[5], Some(from))?;
            let value = ran(m.tr_value(ty, a, family, b, e, t))?;
            let to = ran(m.app_value(family, a))?;
            let rest: Vec<(bool, Sx)> = plain[6..].iter().map(|a| (false, (*a).clone())).collect();
            return apply_to(m, cx, value, Some(to), &rest);
        }
        "Unit" if plain.is_empty() && !cx.names.sorts.contains_key("Unit") => {
            let level = args.iter().find(|(b, a)| is_a_level(*b, a));
            let level = level.and_then(|(_, a)| {
                if let Sx::Name(n) = a {
                    n.parse().ok()
                } else {
                    None
                }
            });
            return Ok(m.put(Node::Unit(level.unwrap_or(0))));
        }
        "J" | "J'" if plain.len() >= 6 => {
            let form = if name == "J" { JForm::J } else { JForm::JPrime };
            let ty = check(m, cx, plain[0], None)?;
            let a = check(m, cx, plain[1], Some(ty))?;
            // the motive's type: (b' : T) → Id T a b' → Type, or Id T b' a at J'
            let (end, end_value) = m.generic("b'", ty);
            let id = match form {
                JForm::J => m.data_value(prelude::ID, vec![ty, a], vec![end_value]),
                JForm::JPrime => m.data_value(prelude::ID, vec![ty, end_value], vec![a]),
            };
            let universe = m.universe_value(0);
            let over_q = m.arrow(id, universe);
            let motive_ty = m.pi_value(end, over_q);
            let motive = check(m, cx, plain[2], Some(motive_ty))?;
            let refl = m.con_value(prelude::REFL, Vec::new());
            let base_ty = ran(m.app_all(motive, &[a, refl]))?;
            let base = check(m, cx, plain[3], Some(base_ty))?;
            let b = check(m, cx, plain[4], Some(ty))?;
            let q = check(m, cx, plain[5], None)?;
            let value = m.j_value(form, ty, a, motive, base, b, q);
            let result_ty = ran(m.app_all(motive, &[b, q]))?;
            let rest: Vec<(bool, Sx)> = plain[6..].iter().map(|a| (false, (*a).clone())).collect();
            return apply_to(m, cx, value, Some(result_ty), &rest);
        }
        _ => {}
    }
    if let Some(&sort) = cx.names.sorts.get(name) {
        let (params, indices) = {
            let d = &m.data[sort.0 as usize];
            (d.params.clone(), d.indices.clone())
        };
        if plain.len() != params.len() + indices.len() {
            return Err(format!(
                "`{name}` is not applied to all its parameters and indices"
            ));
        }
        let ps = along(m, cx, &params, &[], &plain[..params.len()])?;
        let base = m.params_of_data(sort, &ps);
        let is = along(m, cx, &indices, &base, &plain[params.len()..])?;
        return Ok(m.data_value(sort, ps, is));
    }
    if let Some(candidates) = cx.names.cons.get(name) {
        return constructor(m, cx, name, candidates, args, expected);
    }
    if let Some(global) = cx.names.globals.get(name).cloned() {
        let (values, ty, rest) = spine(m, cx, global.ty, &global.binders, None, args, expected)?;
        let values: Vec<Val> = values.iter().map(|v| v.value).collect();
        let f = app_along(m, global.value, global.ty, &values)?;
        return apply_to(m, cx, f, Some(ty), &rest);
    }
    if let Some((sort, derived)) = name.rsplit_once('.')
        && let Some(&s) = cx.names.sorts.get(sort)
    {
        // `{κ}`, where it is written
        let level = args
            .iter()
            .find(|(b, a)| is_a_level(*b, a))
            .and_then(|(_, a)| {
                if let Sx::Name(n) = a {
                    n.parse().ok()
                } else {
                    None
                }
            })
            .unwrap_or(0);
        let prim = match derived {
            "no_confusion" => Prim::NoConfusion(level),
            "Below" => Prim::Below(level),
            "rec_below" => Prim::RecBelow(level),
            "below" => Prim::BelowValue(level),
            _ => {
                let con = derived
                    .strip_prefix("ap_")
                    .and_then(|c| cx.names.cons.get(c));
                let con = con.and_then(|cs| cs.iter().find(|c| m.cons[c.0 as usize].sort == s));
                Prim::Ap(*con.ok_or_else(|| format!("no derived definition `{name}`"))?)
            }
        };
        let f = ran(m.prim_value(prim, s, Vec::new()))?;
        return apply_to(m, cx, f, None, args);
    }
    Err(format!("`{name}` is not in scope"))
}

/// A constructor applied. Its name is resolved by the expected type, where there is one. An implicit
/// field that is not written is read off the expected type's indices, if it stands there outright.
fn constructor(
    m: &mut Model,
    cx: &mut Cx,
    name: &str,
    candidates: &[ConId],
    args: &[(bool, Sx)],
    expected: Option<Val>,
) -> Read<Val> {
    let at = expected.map(|ty| m.node(ty).clone());
    let (con, ps, indices) = match at {
        Some(Node::Data(s, ps, is)) => {
            let con = candidates.iter().find(|c| m.cons[c.0 as usize].sort == s);
            (
                *con.ok_or_else(|| format!("`{name}` is no constructor of the expected type"))?,
                ps,
                is,
            )
        }
        _ if candidates.len() == 1 => (candidates[0], Vec::new(), Vec::new()),
        _ => return Err(format!("`{name}` is overloaded, and no type is expected")),
    };
    let (sort, tele, implicit, target, dims) = {
        let info = &m.cons[con.0 as usize];
        (
            info.sort,
            info.fields.clone(),
            info.implicit.clone(),
            info.target.clone(),
            info.dims.clone(),
        )
    };
    let mut read = Vec::new();
    target
        .iter()
        .zip(&indices)
        .for_each(|(t, i)| read_off(m, *t, *i, &mut read));
    let base = m.params_of_data(sort, &ps);
    let mut binders: Vec<(String, Plicity)> = tele
        .iter()
        .zip(&implicit)
        .map(|(z, i)| {
            let plicity = if *i {
                Plicity::Implicit
            } else {
                Plicity::Explicit
            };
            (m.vars[z.0 as usize].name.clone(), plicity)
        })
        .collect();
    binders.extend(
        dims.iter()
            .map(|i| (m.vars[i.0 as usize].name.clone(), Plicity::Explicit)),
    );
    let (mut written, rest) = laid_out(&binders, Some(binders.len()), args)
        .map_err(|_| format!("`{name}` is not applied to all its fields"))?;
    let at = written.split_off(tele.len());
    if !rest.is_empty() {
        return Err(format!("`{name}` is applied to too much"));
    }
    let mut fields = Vec::new();
    for (z, written) in tele.iter().zip(written) {
        let ty = if ps.is_empty() && !m.data[sort.0 as usize].params.is_empty() {
            None
        } else {
            Some(ran(m.entry_type(&tele, &base, &fields))?)
        };
        fields.push(match written {
            Some(arg) if !matches!(arg, Sx::Blank) => check(m, cx, arg, ty)?,
            _ => read
                .iter()
                .find(|(x, _)| x == z)
                .map(|(_, v)| *v)
                .ok_or_else(|| format!("a field of `{name}` that is not written"))?,
        });
    }
    let interval = m.interval();
    for r in at {
        let r = r.ok_or_else(|| format!("a dimension of `{name}` that is not written"))?;
        fields.push(check(m, cx, r, Some(interval))?);
    }
    Ok(m.con_value(con, fields))
}

/// `elim e as P [ c x (y → h) ↦ t | … ]`: the kernel's eliminator (12.1), a flat case for each
/// constructor.
fn eliminator(
    m: &mut Model,
    cx: &mut Cx,
    scrutinee: &Sx,
    motive: &Sx,
    cases: &[(Sx, Sx)],
) -> Read<Val> {
    let x = check(m, cx, scrutinee, None)?;
    let ty = ran(m.type_of_neutral(x))?.map(|ty| m.node(ty).clone());
    let Some(Node::Data(sort, ps, indices)) = ty else {
        return Err("the scrutinee of an `elim … as` is a neutral at a data type".to_owned());
    };
    // the motive's type: (ȳ : I) → X ps ȳ → Type
    let base = m.params_of_data(sort, &ps);
    let tele = m.data[sort.0 as usize].indices.clone();
    let (mut vars, mut ys) = (Vec::new(), Vec::new());
    for _ in 0..tele.len() {
        let ty = ran(m.entry_type(&tele, &base, &ys))?;
        let (y, y_value) = m.generic("y", ty);
        vars.push(y);
        ys.push(y_value);
    }
    let at = m.data_value(sort, ps.clone(), ys);
    vars.push(m.generic("x'", at).0);
    let universe = m.universe_value(0);
    let motive_ty = vars
        .into_iter()
        .rev()
        .fold(universe, |cod, y| m.pi_value(y, cod));
    let motive = check(m, cx, motive, Some(motive_ty))?;
    let mut node = ElimNode {
        sort,
        ps,
        motive,
        siblings: Vec::new(),
        level: 0,
        methods: Vec::new(),
        indices,
        scrutinee: x,
    };
    for con in m.data[sort.0 as usize].cons.clone() {
        let (name, fields, implicit) = {
            let info = &m.cons[con.0 as usize];
            (
                info.name.clone(),
                info.fields.clone(),
                info.implicit.clone(),
            )
        };
        let heads = |p: &Sx| match p {
            Sx::Name(n) => *n == name,
            Sx::App(head, _) => matches!(&**head, Sx::Name(n) if *n == name),
            _ => false,
        };
        let (pattern, body) = cases
            .iter()
            .find(|(p, _)| heads(p))
            .ok_or_else(|| format!("no case for `{name}`"))?;
        let no_args = Vec::new();
        let args = if let Sx::App(_, args) = pattern {
            args
        } else {
            &no_args
        };
        let mut written = args.iter().filter(|a| !a.0).map(|a| &a.1);
        let mut binders = Vec::new();
        for (k, z) in fields.iter().enumerate() {
            let mut hypothesis = "_".to_owned();
            // an implicit field is bound by `{z = x}` or `{z}`, by its declared name, or not at all
            let by_name = args
                .iter()
                .filter(|a| a.0)
                .filter_map(|a| named_arg(&a.1))
                .find_map(|(n, p)| (*n == m.vars[z.0 as usize].name).then_some(p));
            match if implicit[k] { by_name } else { written.next() } {
                Some(Sx::Name(n)) => binders.push(n.clone()),
                Some(Sx::Blank) | None => binders.push("_".to_owned()),
                Some(Sx::Pi(b, h)) => match (&b[..], &**h) {
                    ([(_, _, Sx::Name(r))], Sx::Name(h)) => {
                        binders.push(r.clone());
                        hypothesis.clone_from(h);
                    }
                    _ => return Err("a case of `elim … as` is flat".to_owned()),
                },
                Some(_) => return Err("a case of `elim … as` is flat".to_owned()),
            }
            if m.ends_in(m.vars[z.0 as usize].ty, sort) {
                binders.push(hypothesis);
            }
        }
        for _ in 0..m.cons[con.0 as usize].dims.len() {
            match written.next() {
                Some(Sx::Name(i)) => binders.push(i.clone()),
                _ => binders.push("_".to_owned()),
            }
        }
        let method = if binders.is_empty() {
            body.clone()
        } else {
            Sx::Lam(binders, Box::new(body.clone()))
        };
        let ty = ran(m.method_type_value(&node, con))?;
        node.methods.push(check(m, cx, &method, Some(ty))?);
    }
    ran(m.elim_value(node))
}

/// A call of the function that is being defined, in a body: its arguments are read to values along
/// the declared type, and the test's [`Serve`] is run aside, as on an instance of its own (19.8).
fn call(
    m: &mut Model,
    cx: &mut Cx,
    id: u32,
    args: &[(bool, Sx)],
    expected: Option<Val>,
) -> Read<Val> {
    let (head_ty, columns, binders) = {
        let leaf = cx
            .leaf
            .as_ref()
            .ok_or("a call of the function outside its bodies")?;
        let text = leaf
            .calls
            .iter()
            .find(|c| c.id.0 == id)
            .ok_or("a call with no number")?;
        let callee = &leaf.members[text.of.0 as usize];
        (callee.ty, callee.columns, callee.binders.clone())
    };
    let (values, ty, rest) = spine(m, cx, head_ty, &binders, Some(columns), args, expected)?;
    // t̄ of a part `z t̄`
    let mut applied_to = Vec::new();
    for (_, arg) in args {
        if let Sx::App(head, ts) = arg
            && let Sx::Name(z) = &**head
            && let Some((_, _, Some(mut zty))) = cx.locals.iter().rev().find(|l| l.0 == *z).cloned()
        {
            for (_, t) in ts {
                let (dom, var, cod) = pi_parts(m, Some(zty)).ok_or("applied to too much")?;
                let value = check(m, cx, t, Some(dom))?;
                applied_to.push(Typed { value, ty: dom });
                zty = ran(m.subst(cod, &[(var, value)]))?;
            }
        }
    }
    let leaf = cx.leaf.as_ref().expect("asked above");
    let text = leaf
        .calls
        .iter()
        .find(|c| c.id.0 == id)
        .ok_or("a call with no number")?;
    // 13.6: with the function opaque no call is served.
    if m.reading_opaque {
        let f = (m.opaque.get(text.of.0 as usize)).ok_or("no opaque variable for the function")?;
        let f = f.1;
        let at: Vec<Val> = values.iter().map(|v| v.value).collect();
        let value = app_along(m, f, head_ty, &at)?;
        return apply_to(m, cx, value, Some(ty), &rest);
    }
    let (served, _) = m.aside(|m| (leaf.serve)(m, leaf.nodes, text, &values, &applied_to));
    let term = match ran(served)? {
        Ok(term) => term,
        Err(failed) => {
            m.refused_call = Some(failed);
            return Err("the call is refused".to_owned());
        }
    };
    let value = ran(m.eval_term(&term))?;
    apply_to(m, cx, value, Some(ty), &rest)
}

// ---------------------------------------------------------------------------------------------
// Left-hand sides and calls, as the crate's own text
// ---------------------------------------------------------------------------------------------

/// `{z}` or `{z = p}`: the name, and the pattern.
fn named_arg(arg: &Sx) -> Option<(&String, &Sx)> {
    match arg {
        Sx::NamedArg(z, p) => Some((z, p)),
        Sx::Name(z) => Some((z, arg)),
        _ => None,
    }
}

/// A name or a blank, where scope checking has bound it as a dimension.
fn as_a_dimension(pat: &mut Pat<M>) {
    match *pat {
        Pat::Variable { name, at } => {
            *pat = Pat::Dimension {
                name: Some(name),
                at,
            }
        }
        Pat::Blank { at, .. } => *pat = Pat::Dimension { name: None, at },
        _ => {}
    }
}

/// A left-hand side being read: the clause's variables, in the order in which they are met.
struct Lhs<'a> {
    m: &'a mut Model,
    names: &'a Names,
    vars: Vec<String>,
}

impl Lhs<'_> {
    fn var(&mut self, name: &str) -> PatVar {
        let k = self.vars.iter().position(|v| v == name).unwrap_or_else(|| {
            self.vars.push(name.to_owned());
            self.vars.len() - 1
        });
        PatVar(k as u32)
    }

    /// For each candidate, the position of its implicit field of that name.
    fn positions(&self, cons: &[ConId], name: &str) -> Vec<Option<usize>> {
        cons.iter()
            .map(|c| {
                let info = &self.m.cons[c.0 as usize];
                (0..info.fields.len()).find(|&k| {
                    info.implicit[k] && self.m.vars[info.fields[k].0 as usize].name == name
                })
            })
            .collect()
    }

    fn pat(&mut self, sx: &Sx) -> Read<Pat<M>> {
        let no_args = Vec::new();
        let (head, args) = match sx {
            Sx::App(head, args) => (&**head, args),
            other => (other, &no_args),
        };
        Ok(match head {
            Sx::Blank => Pat::blank(self.m.span("_")),
            Sx::Name(c) if self.names.cons.contains_key(c) => {
                let cons = self.names.cons[c].clone();
                let at = self.m.span(c);
                let (mut explicit, mut named) = (Vec::new(), Vec::new());
                for (braced, arg) in args {
                    if !braced {
                        explicit.push(self.pat(arg)?);
                        continue;
                    }
                    let (z, p) =
                        named_arg(arg).ok_or("`{…}` in a pattern is `{z}` or `{z = p}`")?;
                    named.push(Named {
                        positions: self.positions(&cons, z),
                        name_at: self.m.span(z),
                        pat: self.pat(p)?,
                        after: explicit.len(),
                        passed_over: false,
                    });
                }
                // a path constructor's dimensions stand last, and scope checking binds them as dimensions
                let dims = (cons.iter().map(|c| self.m.cons[c.0 as usize].dims.len()))
                    .max()
                    .unwrap_or(0);
                let from = explicit.len().saturating_sub(dims);
                for pat in &mut explicit[from..] {
                    as_a_dimension(pat);
                }
                Pat::Con {
                    cons,
                    explicit: explicit.into(),
                    named: named.into(),
                    at,
                }
            }
            Sx::Name(x) if args.is_empty() => Pat::Variable {
                name: self.var(x),
                at: self.m.span(x),
            },
            Sx::Tuple(parts) => {
                let at = self.m.span("tuple");
                let parts = parts
                    .iter()
                    .map(|p| self.pat(p))
                    .collect::<Read<Vec<_>>>()?;
                Pat::Tuple {
                    parts: parts.into(),
                    labels: crate::text::Labels::places(),
                    at,
                }
            }
            // `(r → h)` parses as a function type
            Sx::Pi(binder, h) => match (&binder[..], &**h) {
                ([(_, _, r)], Sx::Name(h)) => Pat::WithHypothesis {
                    field: Rc::new(self.pat(r)?),
                    hypothesis: Some(self.var(h)),
                    at: self.m.span(h),
                },
                ([(_, _, r)], Sx::Blank) => Pat::WithHypothesis {
                    field: Rc::new(self.pat(r)?),
                    hypothesis: None,
                    at: self.m.span("_"),
                },
                _ => return Err("no pattern".to_owned()),
            },
            _ => return Err("no pattern".to_owned()),
        })
    }

    /// A call's text at a place, as far as 11.1 reads it.
    fn call_arg(&self, sx: &Sx) -> CallArg<M> {
        let no_args = Vec::new();
        let (head, args) = match sx {
            Sx::App(head, args) => (&**head, args),
            other => (other, &no_args),
        };
        match head {
            Sx::Blank => CallArg::Blank,
            Sx::Name(x) if self.vars.contains(x) => {
                let k = self.vars.iter().position(|v| v == x).expect("just found");
                CallArg::Variable(PatVar(k as u32), args.len())
            }
            Sx::Name(c) if self.names.cons.contains_key(c) => {
                let cons = self.names.cons[c].clone();
                let explicit = args
                    .iter()
                    .filter(|a| !a.0)
                    .map(|a| self.call_arg(&a.1))
                    .collect();
                let named = args
                    .iter()
                    .filter_map(|a| match a {
                        (true, Sx::NamedArg(z, t)) => {
                            Some((self.positions(&cons, z), self.call_arg(t)))
                        }
                        _ => None,
                    })
                    .collect();
                CallArg::Con {
                    cons,
                    explicit,
                    named,
                }
            }
            Sx::Tuple(parts) => CallArg::Tuple(
                parts.iter().map(|p| self.call_arg(p)).collect(),
                crate::text::Labels::places(),
            ),
            _ => CallArg::Other,
        }
    }
}

/// A call that was found: its number, which member of the block it calls, and its arguments.
type Found = (u32, usize, Vec<(bool, Sx)>);

/// Numbers the calls of the block's members (of `f`, at a lone function) in a body, outermost first,
/// left to right.
fn mark_calls(sx: &Sx, fs: &[String], found: &mut Vec<Found>, next: &mut u32) -> Sx {
    let mut go = |sx: &Sx| mark_calls(sx, fs, found, next);
    let member = |head: &Sx| match head {
        Sx::Name(n) => fs.iter().position(|f| f == n),
        _ => None,
    };
    match sx {
        Sx::Name(_) if member(sx).is_some() => go(&Sx::App(Box::new(sx.clone()), Vec::new())),
        Sx::App(head, args) if member(head).is_some() => {
            let id = *next;
            *next += 1;
            found.push((id, member(head).expect("just asked"), args.clone()));
            let args = args
                .iter()
                .map(|(b, a)| (*b, mark_calls(a, fs, found, next)))
                .collect();
            Sx::Call(id, args)
        }
        Sx::App(head, args) => {
            let head = Box::new(go(head));
            Sx::App(
                head,
                args.iter()
                    .map(|(b, a)| (*b, mark_calls(a, fs, found, next)))
                    .collect(),
            )
        }
        Sx::Lam(names, body) if !names.iter().any(|n| fs.contains(n)) => {
            Sx::Lam(names.clone(), Box::new(go(body)))
        }
        Sx::Tuple(parts) => Sx::Tuple(
            parts
                .iter()
                .map(|p| mark_calls(p, fs, found, next))
                .collect(),
        ),
        Sx::Proj(of, k) => Sx::Proj(Box::new(go(of)), *k),
        Sx::Pi(binders, cod) => {
            let binders = binders
                .iter()
                .map(|(n, p, ty)| (n.clone(), *p, mark_calls(ty, fs, found, next)));
            let binders = binders.collect();
            Sx::Pi(binders, Box::new(mark_calls(cod, fs, found, next)))
        }
        Sx::Sigma(fields) => Sx::Sigma(
            fields
                .iter()
                .map(|(n, ty)| (n.clone(), mark_calls(ty, fs, found, next)))
                .collect(),
        ),
        Sx::Elim(scrutinee, motive, cases) => {
            let scrutinee = Box::new(mark_calls(scrutinee, fs, found, next));
            let motive = motive
                .as_ref()
                .map(|m| Box::new(mark_calls(m, fs, found, next)));
            let cases = cases
                .iter()
                .map(|(p, t)| (p.clone(), mark_calls(t, fs, found, next)))
                .collect();
            Sx::Elim(scrutinee, motive, cases)
        }
        other => other.clone(),
    }
}

// ---------------------------------------------------------------------------------------------
// A text, item by item
// ---------------------------------------------------------------------------------------------

/// How a test compiles a function by clauses: [`crate::tree::compile`], or a stand-in for it.
pub type Compile<'a> = &'a mut dyn FnMut(&mut Model, &Function<M>) -> Read<Rc<Term>>;

/// A model with what has been read into it.
pub struct Program {
    /// The model.
    pub m: Model,
    /// The names declared so far.
    pub names: Names,
    /// Every function by clauses that was read, by its name, in order.
    pub functions: Vec<(String, Rc<Function<M>>)>,
    /// Every statement that was read (a definition `s : … → Id T a b` with `s … = refl`), with whether
    /// its two sides convert at open arguments.
    pub statements: Vec<(String, bool)>,
    /// The text that was read, line for line (less its comments and blank lines), but that **the
    /// clauses of each function that was compiled are replaced by one line, `f = ` its emitted term**
    /// in surface text ([`Model::antt`]): what antt's kernel can be asked to judge. A test empties it
    /// between two files.
    pub echo: String,
    /// The two sides of the last statement that did not hold.
    pub differed: Option<(Val, Val)>,
    /// Where [`Model::states`] is set: every clause's question (13.7), by its function's name and its clause's number,
    /// with whether it holds of the compiled function, and how many binders its Λ has.
    pub confirmed: Vec<(String, u32, bool, usize)>,
    /// Where [`Model::tests_leaves`] is set: 20.7's test of every clause at its leaf, by its function's name and its clause's
    /// number, with whether it holds of the compiled function.
    pub leaves: Vec<(String, u32, bool)>,
    /// How a `mutual` block of functions is compiled: a test that reads one sets it.
    pub compile_block: Option<CompileBlock>,
    /// The binders of the file's `mod _ … where`, and what has been defined under it.
    module: Vec<(String, VarId)>,
    in_the_module: Vec<String>,
    /// The binders of the modules that are closed, and what was defined in them, as it stood inside.
    outers: HashMap<String, VarId>,
    inside: HashMap<String, (Val, Val)>,
}

/// A data type whose head has been read.
struct DataHead {
    name: String,
    sort: SortId,
    /// Its parameters, in scope in its constructors' types.
    locals: Vec<(String, Val, Option<Val>)>,
}

/// How a test compiles a `mutual` block of functions: [`crate::tree::compile_block`].
pub type CompileBlock = Rc<dyn Fn(&mut Model, &[Function<M>]) -> Read<Vec<Rc<Term>>>>;

/// A signature with the clauses that follow it.
struct Pending {
    name: String,
    ty: Sx,
    clauses: Vec<(Vec<(bool, Sx)>, Sx)>,
    /// How far the signature is indented, and the clauses' own lines: for [`Program::echo`].
    indent: usize,
    lines: String,
}

/// The lines of a text, gathered into items: a line that is indented more than the item's first
/// belongs to it. What follows a `mod _ … where` is indented once, and is read as if it were not.
fn items(text: &str) -> Vec<Vec<&str>> {
    let mut out: Vec<Vec<&str>> = Vec::new();
    let mut base = None; // the first line's own indentation
    for line in text.lines() {
        let code = line.split("--").next().unwrap_or("");
        if code.trim().is_empty() {
            continue;
        }
        let indent = code.len() - code.trim_start().len();
        let starts = base.is_none_or(|b| indent <= b);
        if starts {
            base = if ["module ", "mod _"]
                .iter()
                .any(|it| code.trim_start().starts_with(it))
            {
                None
            } else {
                Some(indent)
            };
            out.push(vec![code]);
        } else if let Some(item) = out.last_mut() {
            item.push(code);
        }
    }
    out
}

/// What a signature and its clauses say of a function, for whoever calls it.
fn member_info(p: &Pending, ty: Val) -> MemberInfo {
    let binders = leading_binders(&p.ty);
    let explicit = p.clauses[0].0.iter().filter(|a| !a.0).count();
    // the columns: the binders up to the last that the clauses' explicit patterns fill (3.8)
    let (mut columns, mut left) = (0, explicit);
    while left > 0 {
        let unwritten = matches!(
            binders.get(columns).map(|b| b.1),
            Some(Plicity::Implicit | Plicity::Constraint)
        );
        left -= usize::from(!unwritten);
        columns += 1;
    }
    MemberInfo {
        name: p.name.clone(),
        ty,
        binders,
        explicit,
        columns,
    }
}

/// Of the leading binders for which a clause writes an explicit pattern: whether each is written `(i : 𝕀)`.
fn explicit_dimensions(mut ty: &Sx) -> Vec<bool> {
    let mut out = Vec::new();
    while let Sx::Pi(binders, cod) = ty {
        let explicit = binders.iter().filter(|b| b.1 == Plicity::Explicit);
        out.extend(explicit.map(|b| is_the_interval(&b.2)));
        ty = cod;
    }
    out
}

fn leading_binders(mut ty: &Sx) -> Vec<(String, Plicity)> {
    let mut out = Vec::new();
    while let Sx::Pi(binders, cod) = ty {
        out.extend(binders.iter().map(|(n, p, _)| (n.clone(), *p)));
        ty = cod;
    }
    out
}

impl Program {
    /// A model in which `Id` alone is declared.
    pub fn new() -> Program {
        let mut m = Model::new();
        prelude::declare_id(&mut m);
        let mut names = Names::default();
        names.sorts.insert("Id".to_owned(), prelude::ID);
        names.cons.insert("refl".to_owned(), vec![prelude::REFL]);
        Program {
            m,
            names,
            functions: Vec::new(),
            statements: Vec::new(),
            echo: String::new(),
            differed: None,
            confirmed: Vec::new(),
            leaves: Vec::new(),
            compile_block: None,
            module: Vec::new(),
            in_the_module: Vec::new(),
            outers: HashMap::new(),
            inside: HashMap::new(),
        }
    }

    /// The value that a name stands for: a variable of Γ, or a definition. What was defined under a
    /// `mod _ (x : A) … where` is given as it stood INSIDE the module, over the module's binders as
    /// variables of Γ, so that [`Model::instance`] can put values for them (Law 2); to later text the
    /// name is a function of those binders.
    pub fn value(&self, name: &str) -> Option<Val> {
        (self.inside.get(name).map(|inside| inside.0))
            .or_else(|| self.names.globals.get(name).map(|g| g.value))
    }

    /// The type of what a name stands for, as [`Program::value`] gives it: inside its module.
    pub fn ty(&self, name: &str) -> Option<Val> {
        (self.inside.get(name).map(|inside| inside.1))
            .or_else(|| self.names.globals.get(name).map(|g| g.ty))
    }

    /// Every name that has been declared so far, but `Id` and `refl`: data types, constructors,
    /// definitions. An emitted term can name what its clauses did not: the constructor of a case that
    /// is refuted, say.
    pub fn declared_names(&self) -> Vec<String> {
        let names = &self.names;
        let mut all: Vec<String> = (names.sorts.keys().chain(names.cons.keys()))
            .chain(names.globals.keys())
            .filter(|n| *n != "Id" && *n != "refl")
            .cloned()
            .collect();
        all.sort();
        all.dedup();
        all
    }

    /// A variable of Γ, by its name: for [`Model::instance`].
    pub fn outer(&self, name: &str) -> Option<VarId> {
        if let Some(x) = self.outers.get(name) {
            return Some(*x);
        }
        match self.m.node(self.value(name)?) {
            Node::Var(x) => Some(*x),
            _ => None,
        }
    }

    /// A term, read in the scope of what has been declared; `ty` is its type, if it is wanted.
    pub fn term(&mut self, text: &str, ty: Option<Val>) -> Read<Val> {
        let sx = Parser::new(text).term()?;
        let mut cx = Cx {
            names: &self.names,
            locals: Vec::new(),
            leaf: None,
        };
        check(&mut self.m, &mut cx, &sx, ty)
    }

    /// Reads a text. A function by clauses goes to `compile`, and its term's value stands for its name
    /// in what follows; its bodies' calls go to `serve`.
    pub fn read(&mut self, text: &str, serve: &Serve, compile: Compile) -> Read<()> {
        let mut pending: Option<Pending> = None;
        let mut module_at: Option<usize> = None;
        for item in items(text) {
            // an item that is indented no more than the `mod _` line ends the module
            let indent = item[0].len() - item[0].trim_start().len();
            if module_at.is_some_and(|at| indent <= at) {
                if let Some(p) = pending.take() {
                    self.finish(p, serve, compile)?;
                }
                self.close_the_module();
                module_at = None;
            }
            let mut first = item[0].trim_start();
            while let Some(rest) = first.strip_prefix("pub ").or(first.strip_prefix("abbrev ")) {
                first = rest.trim_start();
            }
            let word = first.split_whitespace().next().unwrap_or("");
            let whole = std::iter::once(first).chain(item[1..].iter().copied());
            let whole = whole.collect::<Vec<_>>().join("\n");
            // a clause of the signature that stands before it
            if let Some(p) = &mut pending
                && p.name == word
                && !first[word.len()..].trim_start().starts_with(':')
            {
                let mut parser = Parser::new(&whole);
                let lhs = parser.application()?;
                parser.expect("=")?;
                let args = if let Sx::App(_, args) = lhs {
                    args
                } else {
                    Vec::new()
                };
                p.clauses.push((args, parser.term()?));
                p.lines.push_str(&(item.join("\n") + "\n"));
                continue;
            }
            if let Some(p) = pending.take() {
                self.finish(p, serve, compile)?;
            }
            self.echo.push_str(&(item.join("\n") + "\n"));
            match word {
                "use" | "from" => {}
                "mod" if !first.trim_start().starts_with("mod _") => {}
                "data" => self.data(first, &item[1..])?,
                "module" | "mod" => {
                    module_at = Some(indent);
                    let mut parser = Parser::new(&whole);
                    parser.at = 2; // `mod _`
                    while let Some(group) = parser.binder_group()? {
                        for (name, _, ty) in group {
                            // (its own variable: an earlier file's module may have had the name)
                            let x = self.declare_outer(&name, &ty)?;
                            self.module.push((name, x));
                        }
                    }
                }
                "mutual" => self.mutual(&item[1..], serve)?,
                "record" | "axiom" => return Err(format!("`{word}` is not read")),
                _ => {
                    let mut parser = Parser::new(&whole);
                    let name = parser.next()?;
                    parser.expect(":")?;
                    pending = Some(Pending {
                        name,
                        ty: parser.term()?,
                        clauses: Vec::new(),
                        indent: item[0].len() - item[0].trim_start().len(),
                        lines: String::new(),
                    });
                }
            }
        }
        if let Some(p) = pending {
            self.finish(p, serve, compile)?;
        }
        self.close_the_module();
        Ok(())
    }

    fn declare_outer(&mut self, name: &str, ty: &Sx) -> Read<VarId> {
        let binders = leading_binders(ty);
        let mut cx = Cx {
            names: &self.names,
            locals: Vec::new(),
            leaf: None,
        };
        let ty = check(&mut self.m, &mut cx, ty, None)?;
        let (x, value) = self.m.outer(name, ty);
        self.names
            .globals
            .insert(name.to_owned(), Global { value, ty, binders });
        Ok(x)
    }

    /// `data X (p : A) … : I → … → Type ℓ where`, and a line for each constructor.
    fn data(&mut self, head: &str, lines: &[&str]) -> Read<()> {
        let head = self.data_head(head)?;
        self.constructors(&head, lines)
    }

    /// The line `data X (p : A) … : I → … → Type ℓ where`: X is declared, with no constructor yet.
    fn data_head(&mut self, head: &str) -> Read<DataHead> {
        let mut parser = Parser::new(head);
        parser.expect("data")?;
        let name = parser.next()?;
        let mut cx = Cx {
            names: &self.names,
            locals: Vec::new(),
            leaf: None,
        };
        let mut params = Vec::new();
        while let Some(group) = parser.binder_group()? {
            for (p, _, ty) in group {
                let ty = check(&mut self.m, &mut cx, &ty, None)?;
                let (x, x_value) = self.m.generic(&p, ty);
                cx.locals.push((p, x_value, Some(ty)));
                params.push(x);
            }
        }
        parser.expect(":")?;
        let kind = parser.term()?;
        let mut indices = Vec::new();
        let mut end = &kind;
        while let Sx::Pi(binders, cod) = end {
            for (y, _, ty) in binders {
                let ty = check(&mut self.m, &mut cx, ty, None)?;
                let (x, x_value) = self.m.generic(y, ty);
                cx.locals.push((y.clone(), x_value, Some(ty)));
                indices.push(x);
            }
            end = cod;
        }
        let Sx::Type(level) = end else {
            return Err("a data type ends in `Type ℓ`".to_owned());
        };
        let locals: Vec<_> = cx.locals[..params.len()].to_vec();
        let sort = self.m.declare_data(&name, *level, params, indices);
        self.names.sorts.insert(name.clone(), sort);
        Ok(DataHead { name, sort, locals })
    }

    fn constructors(&mut self, head: &DataHead, lines: &[&str]) -> Read<()> {
        let DataHead { name, sort, locals } = head;
        let sort = *sort;
        // a constructor begins at each line that is indented as the first of them is
        let indent = |l: &str| l.len() - l.trim_start().len();
        let mut texts: Vec<String> = Vec::new();
        for line in lines {
            match texts.last_mut() {
                Some(last) if indent(line) > indent(lines[0]) => {
                    last.push('\n');
                    last.push_str(line);
                }
                _ => texts.push((*line).to_owned()),
            }
        }
        for text in texts {
            // `true false : Bool`: several names, one type
            let mut parser = Parser::new(&text);
            let mut cons = Vec::new();
            while !parser.eat(":") {
                cons.push(parser.next()?);
            }
            let ty = parser.term()?;
            for con in cons {
                let mut cx = Cx {
                    names: &self.names,
                    locals: locals.clone(),
                    leaf: None,
                };
                let mut fields = Vec::new();
                let mut end = &ty;
                while let Sx::Pi(binders, cod) = end {
                    for (z, plicity, ty) in binders {
                        let ty = check(&mut self.m, &mut cx, ty, None)?;
                        let (x, x_value) = self.m.generic(z, ty);
                        cx.locals.push((z.clone(), x_value, Some(ty)));
                        fields.push((x, *plicity == Plicity::Implicit));
                    }
                    end = cod;
                }
                // a path constructor: the binders at 𝕀 that stand last are its dimensions; its boundary follows
                let no_rows = Vec::new();
                let (end, rows) = match end {
                    Sx::Restricted(end, rows, _) => (&**end, rows),
                    end => (end, &no_rows),
                };
                let at_the_interval = |m: &Model, x: &(VarId, bool)| {
                    matches!(m.node(m.vars[x.0.0 as usize].ty), Node::Interval)
                };
                let own = (fields.iter().rev())
                    .take_while(|x| at_the_interval(&self.m, x))
                    .count();
                let dims: Vec<VarId> = (fields.split_off(fields.len() - own).into_iter())
                    .map(|x| x.0)
                    .collect();
                let whole = check(&mut self.m, &mut cx, end, None)?;
                let Node::Data(s, _, target) = self.m.node(whole).clone() else {
                    return Err(format!("`{con}`'s type does not end in `{name}`"));
                };
                if s != sort {
                    return Err(format!("`{con}`'s type does not end in `{name}`"));
                }
                let mut faces = Vec::new();
                for (fx, value) in rows {
                    let at = face(&mut self.m, &mut cx, fx)?;
                    faces.push((at, check(&mut self.m, &mut cx, value, Some(whole))?));
                }
                let id = self.m.declare_con(sort, &con, fields, target);
                if !dims.is_empty() {
                    self.m.declare_faces(id, dims, faces);
                }
                self.names.cons.entry(con).or_default().push(id);
            }
        }
        Ok(())
    }

    /// `mutual`, and what is indented under it: data types (one signature), or functions (one block,
    /// handed to [`Program::compile_block`]).
    fn mutual(&mut self, lines: &[&str], serve: &Serve) -> Read<()> {
        let text = lines.join("\n");
        let inner = items(&text);
        let stripped = |item: &Vec<&str>| {
            let mut first = item[0].trim_start().to_owned();
            while let Some(rest) = first.strip_prefix("pub ").or(first.strip_prefix("abbrev ")) {
                first = rest.trim_start().to_owned();
            }
            first
        };
        if inner.iter().all(|item| stripped(item).starts_with("data ")) {
            let mut heads = Vec::new();
            for item in &inner {
                heads.push(self.data_head(&stripped(item))?);
            }
            let sorts: Vec<SortId> = heads.iter().map(|h| h.sort).collect();
            self.m.declare_together(&sorts);
            for (head, item) in heads.iter().zip(&inner) {
                self.constructors(head, &item[1..])?;
            }
            return Ok(());
        }
        // functions: each signature, and each clause to the signature of its name
        let mut block: Vec<Pending> = Vec::new();
        for item in &inner {
            let first = stripped(item);
            let whole = std::iter::once(first.as_str()).chain(item[1..].iter().copied());
            let mut parser = Parser::new(&whole.collect::<Vec<_>>().join("\n"));
            let word = first.split_whitespace().next().unwrap_or("").to_owned();
            if first[word.len()..].trim_start().starts_with(':') {
                parser.next()?;
                parser.expect(":")?;
                let (ty, clauses) = (parser.term()?, Vec::new());
                block.push(Pending {
                    name: word,
                    ty,
                    clauses,
                    indent: 0,
                    lines: String::new(),
                });
                continue;
            }
            let p = block
                .iter_mut()
                .find(|p| p.name == word)
                .ok_or("a clause with no signature")?;
            let lhs = parser.application()?;
            parser.expect("=")?;
            let args = if let Sx::App(_, args) = lhs {
                args
            } else {
                Vec::new()
            };
            p.clauses.push((args, parser.term()?));
        }
        let mut members = Vec::new();
        for p in &block {
            let mut cx = Cx {
                names: &self.names,
                locals: Vec::new(),
                leaf: None,
            };
            let ty = check(&mut self.m, &mut cx, &p.ty, None)?;
            members.push(member_info(p, ty));
        }
        let members: Rc<[MemberInfo]> = members.into();
        self.m.bodies.clear();
        let (mut functions, mut next) = (Vec::new(), (0, 0));
        for (me, p) in block.iter().enumerate() {
            functions.push(self.function(p, me, &members, &mut next, serve)?);
        }
        let compile = self
            .compile_block
            .clone()
            .ok_or("no compiler of `mutual` blocks was given")?;
        let opaque: Vec<(VarId, Val)> = (members.iter())
            .map(|info| self.m.outer(&info.name, info.ty))
            .collect();
        self.m.opaque = opaque.clone();
        self.m.questions.clear();
        let terms = compile(&mut self.m, &functions)?;
        let mut admitted = Vec::new();
        for ((f, info), term) in functions.into_iter().zip(members.iter()).zip(terms) {
            self.functions.push((info.name.clone(), Rc::new(f)));
            let value = ran(self.m.eval_term(&term))?;
            admitted.push(value);
            let global = Global {
                value,
                ty: info.ty,
                binders: info.binders.clone(),
            };
            self.define(info.name.clone(), global);
        }
        // 13.7: each clause's question, the block's functions being what was compiled.
        let sigma: Vec<(VarId, Val)> = opaque.iter().map(|f| f.0).zip(admitted).collect();
        for (clause, stated, binders, check) in std::mem::take(&mut self.m.questions) {
            let stated = ran(self.m.eval_term(&stated))?;
            let stated = ran(self.m.instance(stated, &sigma))?;
            let holds = self.holds(stated)?;
            match check {
                Check::TheClause => {
                    (self.confirmed).push(("mutual".to_owned(), clause.0, holds, binders))
                }
                Check::TheLeaf => self.leaves.push(("mutual".to_owned(), clause.0, holds)),
            }
            if !holds {
                return Err(format!("clause {} is not confirmed", clause.0));
            }
        }
        Ok(())
    }

    /// A signature with its clauses: a variable of Γ (no clause), a definition or a statement (one
    /// clause, of variables alone, that does not call itself), or a function by clauses.
    fn finish(&mut self, p: Pending, serve: &Serve, compile: Compile) -> Read<()> {
        if p.clauses.is_empty() {
            return self.declare_outer(&p.name, &p.ty).map(|_| ());
        }
        let binders = leading_binders(&p.ty);
        let mut cx = Cx {
            names: &self.names,
            locals: Vec::new(),
            leaf: None,
        };
        let ty = check(&mut self.m, &mut cx, &p.ty, None)?;
        let (mut found, mut next) = (Vec::new(), 0);
        let echoed = self.echo.len();
        self.echo.push_str(&p.lines);
        // variables alone, each once (4.1's NonLinear is the crate's to refuse), and a body that is a
        // term: an `elim` with no motive is the tree's (4.8) or the local form's (section 12)
        let variables: Vec<&String> = p.clauses[0]
            .0
            .iter()
            .filter_map(|(_, a)| if let Sx::Name(n) = a { Some(n) } else { None })
            .collect();
        let plain = p.clauses.len() == 1
            && p.clauses[0].0.iter().all(|(_, a)| {
                matches!(a, Sx::Name(n) if !self.names.cons.contains_key(n))
                    || matches!(a, Sx::Blank)
            })
            && (1..variables.len()).all(|k| !variables[..k].contains(&variables[k]))
            && !matches!(p.clauses[0].1, Sx::Elim(_, None, _))
            && {
                mark_calls(
                    &p.clauses[0].1,
                    std::slice::from_ref(&p.name),
                    &mut found,
                    &mut next,
                );
                found.is_empty()
            };
        if plain {
            let (args, body) = &p.clauses[0];
            // an implicit binder that the clause does not write is bound under its own name
            let mut written = args.iter().peekable();
            let mut names = Vec::new();
            for (name, plicity) in &binders {
                let Some((braced, arg)) = written.peek() else {
                    break;
                };
                if *braced == (*plicity == Plicity::Implicit) {
                    names.push(if let Sx::Name(n) = arg {
                        n.clone()
                    } else {
                        "_".to_owned()
                    });
                    written.next();
                } else {
                    names.push(name.clone());
                }
            }
            if matches!(body, Sx::Name(n) if n == "refl") {
                let holds = self.holds(ty)?;
                self.statements.push((p.name, holds));
                return Ok(());
            }
            let lam = if names.is_empty() {
                body.clone()
            } else {
                Sx::Lam(names, Box::new(body.clone()))
            };
            let mut cx = Cx {
                names: &self.names,
                locals: Vec::new(),
                leaf: None,
            };
            let value = check(&mut self.m, &mut cx, &lam, Some(ty))?;
            self.define(p.name, Global { value, ty, binders });
            return Ok(());
        }
        self.echo.truncate(echoed);
        let members: Rc<[MemberInfo]> = vec![member_info(&p, ty)].into();
        self.m.bodies.clear();
        let f = Rc::new(self.function(&p, 0, &members, &mut (0, 0), serve)?);
        self.functions.push((p.name.clone(), f.clone()));
        let opaque = self.m.outer(&p.name, ty);
        self.m.opaque = vec![opaque];
        self.m.questions.clear();
        let term = compile(&mut self.m, &f)?;
        let pad = " ".repeat(p.indent);
        let (mut lhs, mut body): (String, &Term) = (p.name.clone(), &term);
        for (b, plicity) in &binders {
            let Term::Lam(x, inner) = body else { break };
            let x = self.m.antt(&Term::Var(*x));
            lhs.push_str(&match plicity {
                Plicity::Implicit => format!(" {{{b} = {x}}}"),
                _ => format!(" {x}"),
            });
            body = inner;
        }
        self.echo
            .push_str(&format!("{pad}{lhs} = {}\n", self.m.antt(body)));
        let value = ran(self.m.eval_term(&term))?;
        // 13.7: each clause's question, the function being what was compiled.
        for (clause, stated, binders, check) in std::mem::take(&mut self.m.questions) {
            let stated = ran(self.m.eval_term(&stated))?;
            let stated = ran(self.m.instance(stated, &[(opaque.0, value)]))?;
            let holds = self.holds(stated)?;
            match check {
                Check::TheClause => {
                    (self.confirmed).push((p.name.clone(), clause.0, holds, binders))
                }
                Check::TheLeaf => self.leaves.push((p.name.clone(), clause.0, holds)),
            }
            if !holds {
                return Err(format!("clause {} is not confirmed", clause.0));
            }
        }
        self.define(p.name, Global { value, ty, binders });
        Ok(())
    }

    fn define(&mut self, name: String, global: Global) {
        if !self.module.is_empty() {
            self.in_the_module.push(name.clone());
        }
        self.names.globals.insert(name, global);
    }

    /// A file's end closes its `mod _ (x : A) … where`: from outside, what was defined in it is a
    /// function of the module's binders (`tl A R rc m …`), and their names are out of scope. They stay
    /// variables of Γ, and [`Program::outer`] still finds them.
    fn close_the_module(&mut self) {
        let params = std::mem::take(&mut self.module);
        for name in std::mem::take(&mut self.in_the_module) {
            let Some(global) = self.names.globals.get_mut(&name) else {
                continue;
            };
            self.inside.insert(name.clone(), (global.value, global.ty));
            for (x_name, x) in params.iter().rev() {
                global.value = self.m.lam_value(*x, global.value);
                global.ty = self.m.pi_value(*x, global.ty);
                global
                    .binders
                    .insert(0, (x_name.clone(), Plicity::Explicit));
            }
        }
        for (name, x) in params {
            self.names.globals.remove(&name);
            self.outers.insert(name, x);
        }
    }

    /// Whether a statement's two sides convert, at variables of Γ for its binders.
    fn holds(&mut self, mut ty: Val) -> Read<bool> {
        while let Some((dom, var, cod)) = pi_parts(&self.m, Some(ty)) {
            let name = self.m.vars[var.0 as usize].name.clone();
            let (_, x) = self.m.outer(&name, dom);
            ty = ran(self.m.subst(cod, &[(var, x)]))?;
        }
        let Node::Data(prelude::ID, ps, is) = self.m.node(ty).clone() else {
            return Err("a statement's type ends in an `Id`".to_owned());
        };
        let holds = ran(self.m.conv(ps[1], is[0], ps[0]))?;
        if !holds {
            self.differed = Some((ps[1], is[0]));
        }
        Ok(holds)
    }

    /// The crate's own text of a function by clauses, with a body for each clause in the model.
    /// `me` is its place among `members`: 0 of one, at a lone function. `next` numbers the calls and the
    /// clauses through the whole block, so that a body is found by its clause's number alone.
    fn function(
        &mut self,
        p: &Pending,
        me: usize,
        members: &Rc<[MemberInfo]>,
        next: &mut (u32, u32),
        serve: &Serve,
    ) -> Read<Function<M>> {
        let MemberInfo { ty, explicit, .. } = members[me];
        let binder_names: Vec<String> = members[me].binders.iter().map(|b| b.0.clone()).collect();
        let member_names: Vec<String> = members.iter().map(|m| m.name.clone()).collect();
        let dimensions = explicit_dimensions(&p.ty);
        let names = Rc::new(self.names.clone());
        let mut clauses = Vec::new();
        for (args, body) in &p.clauses {
            let at = self.m.span(&p.name);
            let mut lhs = Lhs {
                m: &mut self.m,
                names: &self.names,
                vars: Vec::new(),
            };
            let (mut patterns, mut named) = (Vec::new(), Vec::new());
            for (braced, arg) in args {
                if !braced {
                    patterns.push(lhs.pat(arg)?);
                    continue;
                }
                let (x, q) = named_arg(arg).ok_or("`{…}` in a clause is `{x}` or `{x = p}`")?;
                named.push(Named {
                    positions: vec![binder_names.iter().position(|b| b == x)],
                    name_at: lhs.m.span(x),
                    pat: lhs.pat(q)?,
                    after: patterns.len(),
                    passed_over: false,
                });
            }
            for (pat, dimension) in patterns.iter_mut().zip(&dimensions) {
                if *dimension {
                    as_a_dimension(pat);
                }
            }
            let mut found = Vec::new();
            let marked = mark_calls(body, &member_names, &mut found, &mut next.0);
            let mut calls = Vec::new();
            for (id, callee, written) in found {
                let MemberInfo {
                    binders: named_binders,
                    columns,
                    ..
                } = &members[callee];
                let columns = *columns;
                let implicit =
                    |j: usize| named_binders.get(j).map(|b| b.1) == Some(Plicity::Implicit);
                // a column that the call leaves out: an implicit one is a blank; an explicit one is
                // the η-expansion's (11.1)
                let reach = written.iter().filter(|a| !a.0).count();
                let mut short = 0;
                let mut left = reach;
                while left > 0 && short < columns {
                    left -= usize::from(!implicit(short));
                    short += 1;
                }
                let (laid, _) = laid_out(named_binders, Some(short), &written)?;
                let args = (0..columns)
                    .map(|j| match laid.get(j) {
                        Some(Some(arg)) => lhs.call_arg(arg),
                        _ if implicit(j) => CallArg::Blank,
                        _ => CallArg::Other,
                    })
                    .collect();
                calls.push(Call {
                    id: CallId(id),
                    at: lhs.m.span("call"),
                    of: FunctionId(callee as u32),
                    args,
                });
            }
            let kind = match body {
                Sx::Elim(y, None, cases) if cases.is_empty() => match &**y {
                    Sx::Name(y) if lhs.vars.contains(y) => Body::ElimOfNoCase(lhs.var(y)),
                    _ => Body::Term,
                },
                _ => Body::Term,
            };
            let vars = lhs.vars;
            let id = ClauseId(next.1);
            next.1 += 1;
            let (names, serve, shared, texts) =
                (names.clone(), serve.clone(), members.clone(), calls.clone());
            self.m.bodies.push((
                id,
                Rc::new(move |m: &mut Model, leaf: &Leaf<M>| {
                    let locals = leaf
                        .names
                        .iter()
                        .map(|n| (vars[n.name.0 as usize].clone(), n.value, n.ty))
                        .collect();
                    let at_a_leaf = AtALeaf {
                        nodes: &leaf.nodes,
                        calls: &texts,
                        members: &shared,
                        serve: &serve,
                    };
                    let mut cx = Cx {
                        names: &names,
                        locals,
                        leaf: Some(at_a_leaf),
                    };
                    match check(m, &mut cx, &marked, Some(leaf.against)) {
                        Ok(value) => Ok(m.read_back(value)),
                        Err(why) => m.refuse_outside(why),
                    }
                }),
            ));
            clauses.push(Clause {
                id,
                at,
                explicit: patterns,
                named,
                body: kind,
                calls,
            });
        }
        let at = self.m.span(&p.name);
        Ok(Function {
            id: FunctionId(me as u32),
            at,
            ty,
            binders: members[me].binders.iter().map(|b| b.1).collect(),
            explicit,
            clauses,
        })
    }
}
