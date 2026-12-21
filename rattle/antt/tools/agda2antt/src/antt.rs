// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A small abstract syntax for the antt surface text the emitter writes, with a printer that
//! decides parentheses. Applications are printed prefix (operators as their full names, e.g.
//! '◌∙◌ p q'), which is always unambiguous; infix printing from the dumped fixities can come
//! later.

use std::fmt::Write;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Dim {
    Zero,
    One,
    Var(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cof {
    Eq(Dim, Dim),
    And(Box<Cof>, Box<Cof>),
    Or(Box<Cof>, Box<Cof>),
}

impl Cof {
    pub fn top() -> Cof {
        Cof::Eq(Dim::Zero, Dim::Zero)
    }
    pub fn bot() -> Cof {
        Cof::Eq(Dim::Zero, Dim::One)
    }
    pub fn and(a: Cof, b: Cof) -> Cof {
        Cof::And(Box::new(a), Box::new(b))
    }
    pub fn or(a: Cof, b: Cof) -> Cof {
        Cof::Or(Box::new(a), Box::new(b))
    }
    /// Syntactically the true cofibration (as 'top' builds it, or r = r).
    pub fn is_top(&self) -> bool {
        matches!(self, Cof::Eq(a, b) if a == b)
    }
    /// Syntactically a false cofibration: 0 = 1, 1 = 0, a conjunction with such a side, a
    /// disjunction of two.
    pub fn is_bot(&self) -> bool {
        match self {
            Cof::Eq(a, b) => matches!((a, b), (Dim::Zero, Dim::One) | (Dim::One, Dim::Zero)),
            Cof::And(a, b) => a.is_bot() || b.is_bot(),
            Cof::Or(a, b) => a.is_bot() && b.is_bot(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Lvl {
    Var(String),
    Lit(u64),
    /// l + n
    Plus(Box<Lvl>, u64),
    Max(Box<Lvl>, Box<Lvl>),
}

#[derive(Clone, Debug)]
pub enum EArg {
    Ex(Ex),
    /// {x = e}
    Imp(String, Ex),
    /// {l1, l2}
    Lvls(Vec<Lvl>),
    /// .f / .0
    Proj(String),
}

#[derive(Clone, Debug)]
pub enum LamB {
    Plain(String),
}

#[derive(Clone, Debug)]
pub struct PiB {
    /// empty = a non-dependent domain 'A ->'
    pub names: Vec<String>,
    pub ty: Ex,
    pub implicit: bool,
}

#[derive(Clone, Debug)]
pub enum Ex {
    Name(String),
    /// printed '?'; the text travels in a comment the declaration printer writes
    Hole(String),
    Under,
    App(Box<Ex>, Vec<EArg>),
    Lam(Vec<LamB>, Box<Ex>),
    Pi(Vec<PiB>, Box<Ex>),
    /// (a : A) × (b : B) × C ; a binder named "_" prints as a bare domain
    Sg(Vec<(String, Ex)>, Box<Ex>),
    Type(Lvl),
    I,
    Dim(Dim),
    Tuple(Vec<Ex>),
    Record(Vec<(String, Ex)>),
    /// (i j : I) -> A [ sys ]
    Ext(Vec<String>, Box<Ex>, Vec<(Cof, Ex)>),
    /// [ phi ] -> A
    Partial(Cof, Box<Ex>),
    /// A [ phi -> u | ... ]
    Sub(Box<Ex>, Vec<(Cof, Ex)>),
    Sys(Vec<(Cof, Ex)>),
    Coe(Dim, Dim, String, Box<Ex>, Box<Ex>),
    Hcom(Dim, Dim, Box<Ex>, Vec<(Cof, String, Ex)>),
    Com(Dim, Dim, String, Box<Ex>, Box<Ex>, Vec<(Cof, String, Ex)>),
    V(Dim, Box<Ex>, Box<Ex>, Box<Ex>),
    Vin(Dim, Box<Ex>, Box<Ex>),
    Vproj(Dim, Box<Ex>, Box<Ex>),
}

/// The name runs of a piece of antt text, cut as antt's lexer cuts them: what stands between
/// blanks and [`crate::names::DELIMITERS`].
/// Every name the text binds or mentions is a run; so are '=', 'λ', '[' and a field's, a module's
/// or a label's name, so a caller that takes every run for a name errs on the safe side.
pub fn name_runs(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| c.is_whitespace() || crate::names::DELIMITERS.contains(c))
        .filter(|t| !t.is_empty())
}

/// The names that a binder's text binds. A binder is one name, or a pattern: a pattern-matching
/// λ whose patterns cannot fail is printed 'λ (a , p). …' or 'λ (mk a {n = b}). …', the
/// pattern's text standing where the name would. Every name run of a pattern counts as bound,
/// a constructor's name among them: that errs on the safe side.
pub fn binder_names(binder: &str) -> impl Iterator<Item = &str> {
    name_runs(binder)
}

impl Ex {
    pub fn name(s: impl Into<String>) -> Ex {
        Ex::Name(s.into())
    }

    /// Does the expression mention the name free (conservatively: a rebinding counts as a
    /// mention)? Used to see that a line 'λ k. C' is constant.
    pub fn mentions(&self, n: &str) -> bool {
        // (a Name may carry packed text, "(elim x [ … ])", and a variable kept as a Dim is spelled as
        // text too, "(r).fst": scan the tokens)
        let text = |s: &str| {
            s.split(|c: char| c.is_whitespace() || "()[]{}|↦,;".contains(c))
                .any(|t| t == n || t.split('.').next_back() == Some(n))
        };
        let dim = |d: &Dim| matches!(d, Dim::Var(v) if text(v));
        let cof = |c: &Cof| {
            crate::antt::cof(c)
                .split(|ch: char| " ()=∧∨".contains(ch))
                .any(|t| t == n)
        };
        let faces = |fs: &[(Cof, Ex)]| fs.iter().any(|(c, e)| cof(c) || e.mentions(n));
        let tubes =
            |ts: &[(Cof, String, Ex)]| ts.iter().any(|(c, k, e)| cof(c) || k == n || e.mentions(n));
        match self {
            Ex::Name(s) => text(s),
            Ex::Hole(_) | Ex::Under | Ex::Type(_) | Ex::I => false,
            Ex::Dim(d) => dim(d),
            Ex::App(h, args) => {
                h.mentions(n)
                    || args.iter().any(|a| match a {
                        EArg::Ex(e) | EArg::Imp(_, e) => e.mentions(n),
                        EArg::Lvls(_) => false,
                        EArg::Proj(_) => false,
                    })
            }
            Ex::Lam(bs, b) => {
                bs.iter()
                    .any(|LamB::Plain(x)| binder_names(x).any(|t| t == n))
                    || b.mentions(n)
            }
            Ex::Pi(bs, b) => {
                bs.iter().any(|p| {
                    p.names.iter().any(|x| binder_names(x).any(|t| t == n)) || p.ty.mentions(n)
                }) || b.mentions(n)
            }
            Ex::Sg(bs, b) => {
                bs.iter()
                    .any(|(x, t)| binder_names(x).any(|w| w == n) || t.mentions(n))
                    || b.mentions(n)
            }
            Ex::Tuple(xs) => xs.iter().any(|e| e.mentions(n)),
            Ex::Record(fs) => fs.iter().any(|(_, e)| e.mentions(n)),
            Ex::Ext(ds, a, fs) => ds.iter().any(|d| d == n) || a.mentions(n) || faces(fs),
            Ex::Partial(c, a) => cof(c) || a.mentions(n),
            Ex::Sub(a, fs) => a.mentions(n) || faces(fs),
            Ex::Sys(fs) => faces(fs),
            Ex::Coe(r, s, k, a, e) => dim(r) || dim(s) || k == n || a.mentions(n) || e.mentions(n),
            Ex::Hcom(r, s, cap, ts) => dim(r) || dim(s) || cap.mentions(n) || tubes(ts),
            Ex::Com(r, s, k, a, cap, ts) => {
                dim(r) || dim(s) || k == n || a.mentions(n) || cap.mentions(n) || tubes(ts)
            }
            Ex::V(r, a, b, e) => dim(r) || a.mentions(n) || b.mentions(n) || e.mentions(n),
            Ex::Vin(r, a, b) | Ex::Vproj(r, a, b) => dim(r) || a.mentions(n) || b.mentions(n),
        }
    }

    /// This expression with the dimension variable 'k' replaced by 'd' — the β-reduct of
    /// '(λ k. self) d', which antt would not infer with the λ left in head position. None when
    /// the substitution cannot be done safely on this representation: a packed Name mentions
    /// 'k', or a binder inside would capture a variable 'd' (then the caller keeps the
    /// application). A binder that rebinds 'k' itself shadows it: nothing below is touched.
    pub fn subst_dim(&self, k: &str, d: &Dim) -> Option<Ex> {
        let captures = |x: &str| matches!(d, Dim::Var(v) if v == x);
        let dim = |x: &Dim| match x {
            Dim::Var(v) if v == k => d.clone(),
            other => other.clone(),
        };
        fn cof_subst(c: &Cof, f: &dyn Fn(&Dim) -> Dim) -> Cof {
            match c {
                Cof::Eq(a, b) => Cof::Eq(f(a), f(b)),
                Cof::And(a, b) => Cof::and(cof_subst(a, f), cof_subst(b, f)),
                Cof::Or(a, b) => Cof::or(cof_subst(a, f), cof_subst(b, f)),
            }
        }
        // (a face the substitution makes false is dropped with its body: antt refuses text under a
        // cofibration that cannot hold, docs/kernel/cubical.md "Dead positions")
        let faces = |fs: &[(Cof, Ex)]| -> Option<Vec<(Cof, Ex)>> {
            fs.iter()
                .map(|(c, e)| (cof_subst(c, &dim), e))
                .filter(|(c, _)| !c.is_bot())
                .map(|(c, e)| Some((c, e.subst_dim(k, d)?)))
                .collect()
        };
        let tubes = |ts: &[(Cof, String, Ex)]| -> Option<Vec<(Cof, String, Ex)>> {
            ts.iter()
                .map(|(c, x, e)| (cof_subst(c, &dim), x, e))
                .filter(|(c, _, _)| !c.is_bot())
                .map(|(c, x, e)| {
                    if x == k {
                        Some((c, x.clone(), e.clone()))
                    } else if captures(x) {
                        None
                    } else {
                        Some((c, x.clone(), e.subst_dim(k, d)?))
                    }
                })
                .collect()
        };
        Some(match self {
            Ex::Name(_) if self.mentions(k) => return None,
            Ex::Name(_) | Ex::Hole(_) | Ex::Under | Ex::Type(_) | Ex::I => self.clone(),
            Ex::Dim(x) => Ex::Dim(dim(x)),
            Ex::App(h, args) => Ex::App(
                Box::new(h.subst_dim(k, d)?),
                args.iter()
                    .map(|a| {
                        Some(match a {
                            EArg::Ex(e) => EArg::Ex(e.subst_dim(k, d)?),
                            EArg::Imp(n, e) => EArg::Imp(n.clone(), e.subst_dim(k, d)?),
                            other => other.clone(),
                        })
                    })
                    .collect::<Option<Vec<_>>>()?,
            ),
            Ex::Lam(bs, b) => {
                if bs
                    .iter()
                    .any(|LamB::Plain(x)| binder_names(x).any(|t| t == k))
                {
                    self.clone()
                } else if bs
                    .iter()
                    .any(|LamB::Plain(x)| binder_names(x).any(&captures))
                {
                    return None;
                } else {
                    Ex::Lam(bs.clone(), Box::new(b.subst_dim(k, d)?))
                }
            }
            Ex::Pi(bs, b) => {
                let mut out = Vec::new();
                let mut shadowed = false;
                for p in bs {
                    let ty = if shadowed {
                        p.ty.clone()
                    } else {
                        p.ty.subst_dim(k, d)?
                    };
                    if !shadowed && p.names.iter().any(|x| captures(x)) {
                        return None;
                    }
                    out.push(PiB {
                        names: p.names.clone(),
                        ty,
                        implicit: p.implicit,
                    });
                    if p.names.iter().any(|x| x == k) {
                        shadowed = true;
                    }
                }
                let b = if shadowed {
                    (**b).clone()
                } else {
                    b.subst_dim(k, d)?
                };
                Ex::Pi(out, Box::new(b))
            }
            Ex::Sg(bs, b) => {
                let mut out = Vec::new();
                let mut shadowed = false;
                for (x, t) in bs {
                    let t = if shadowed {
                        t.clone()
                    } else {
                        t.subst_dim(k, d)?
                    };
                    if !shadowed && captures(x) {
                        return None;
                    }
                    out.push((x.clone(), t));
                    if x == k {
                        shadowed = true;
                    }
                }
                let b = if shadowed {
                    (**b).clone()
                } else {
                    b.subst_dim(k, d)?
                };
                Ex::Sg(out, Box::new(b))
            }
            Ex::Tuple(xs) => Ex::Tuple(
                xs.iter()
                    .map(|e| e.subst_dim(k, d))
                    .collect::<Option<Vec<_>>>()?,
            ),
            Ex::Record(fs) => Ex::Record(
                fs.iter()
                    .map(|(f, e)| Some((f.clone(), e.subst_dim(k, d)?)))
                    .collect::<Option<Vec<_>>>()?,
            ),
            Ex::Ext(ds, a, fs) => {
                if ds.iter().any(|x| x == k) {
                    self.clone()
                } else if ds.iter().any(|x| captures(x)) {
                    return None;
                } else {
                    Ex::Ext(ds.clone(), Box::new(a.subst_dim(k, d)?), faces(fs)?)
                }
            }
            Ex::Partial(c, a) => Ex::Partial(cof_subst(c, &dim), Box::new(a.subst_dim(k, d)?)),
            Ex::Sub(a, fs) => Ex::Sub(Box::new(a.subst_dim(k, d)?), faces(fs)?),
            Ex::Sys(fs) => Ex::Sys(faces(fs)?),
            Ex::Coe(r, s, x, a, e) => {
                let a2 = if x == k {
                    (**a).clone()
                } else if captures(x) {
                    return None;
                } else {
                    a.subst_dim(k, d)?
                };
                Ex::Coe(
                    dim(r),
                    dim(s),
                    x.clone(),
                    Box::new(a2),
                    Box::new(e.subst_dim(k, d)?),
                )
            }
            Ex::Hcom(r, s, cap, ts) => {
                Ex::Hcom(dim(r), dim(s), Box::new(cap.subst_dim(k, d)?), tubes(ts)?)
            }
            Ex::Com(r, s, x, a, cap, ts) => {
                let a2 = if x == k {
                    (**a).clone()
                } else if captures(x) {
                    return None;
                } else {
                    a.subst_dim(k, d)?
                };
                Ex::Com(
                    dim(r),
                    dim(s),
                    x.clone(),
                    Box::new(a2),
                    Box::new(cap.subst_dim(k, d)?),
                    tubes(ts)?,
                )
            }
            Ex::V(r, a, b, e) => Ex::V(
                dim(r),
                Box::new(a.subst_dim(k, d)?),
                Box::new(b.subst_dim(k, d)?),
                Box::new(e.subst_dim(k, d)?),
            ),
            Ex::Vin(r, a, b) => Ex::Vin(
                dim(r),
                Box::new(a.subst_dim(k, d)?),
                Box::new(b.subst_dim(k, d)?),
            ),
            Ex::Vproj(r, a, b) => Ex::Vproj(
                dim(r),
                Box::new(a.subst_dim(k, d)?),
                Box::new(b.subst_dim(k, d)?),
            ),
        })
    }

    pub fn app(head: Ex, args: Vec<EArg>) -> Ex {
        if args.is_empty() {
            return head;
        }
        match head {
            // a hole in head position cannot be inferred; the whole application is the hole
            Ex::Hole(h) => Ex::Hole(h),
            // a projection of a pair or record literal is its component (antt cannot project a
            // bare literal, which has no type of its own; the emitter's Σ's are nested binary,
            // so only .0 / .1 occur on a pair)
            Ex::Tuple(mut xs)
                if xs.len() == 2
                    && let Some(EArg::Proj(p)) = args.first()
                    && (p == "0" || p == "1") =>
            {
                let picked = if p == "0" {
                    xs.swap_remove(0)
                } else {
                    xs.pop().unwrap()
                };
                Ex::app(picked, args[1..].to_vec())
            }
            Ex::Record(fs)
                if let Some(EArg::Proj(p)) = args.first()
                    && fs.iter().any(|(f, _)| f == p) =>
            {
                let picked = fs.into_iter().find(|(f, _)| f == p).unwrap().1;
                Ex::app(picked, args[1..].to_vec())
            }
            Ex::App(h, mut a) => {
                a.extend(args);
                Ex::App(h, a)
            }
            h => Ex::App(Box::new(h), args),
        }
    }
    pub fn apply(head: Ex, args: impl IntoIterator<Item = Ex>) -> Ex {
        Ex::app(head, args.into_iter().map(EArg::Ex).collect())
    }
    pub fn lam(binders: Vec<LamB>, body: Ex) -> Ex {
        if binders.is_empty() {
            return body;
        }
        match body {
            Ex::Lam(mut inner, b) => {
                let mut bs = binders;
                bs.append(&mut inner);
                Ex::Lam(bs, b)
            }
            b => Ex::Lam(binders, Box::new(b)),
        }
    }
    pub fn pi(binders: Vec<PiB>, body: Ex) -> Ex {
        if binders.is_empty() {
            return body;
        }
        match body {
            Ex::Pi(mut inner, b) => {
                let mut bs = binders;
                bs.append(&mut inner);
                Ex::Pi(bs, b)
            }
            b => Ex::Pi(binders, Box::new(b)),
        }
    }
}

pub fn dim(d: &Dim) -> String {
    match d {
        Dim::Zero => "0".into(),
        Dim::One => "1".into(),
        Dim::Var(v) => v.clone(),
    }
}

pub fn cof(c: &Cof) -> String {
    fn go(c: &Cof, parent: u8) -> String {
        // parent: 0 = top, 1 = inside or, 2 = inside and
        match c {
            Cof::Eq(a, b) => format!("{} = {}", dim(a), dim(b)),
            Cof::Or(a, b) => {
                let s = format!("{} ∨ {}", go(a, 1), go(b, 1));
                if parent == 2 { format!("({s})") } else { s }
            }
            Cof::And(a, b) => {
                let s = format!("{} ∧ {}", go(a, 2), go(b, 2));
                if parent == 1 { format!("({s})") } else { s }
            }
        }
    }
    go(c, 0)
}

pub fn lvl(l: &Lvl) -> String {
    match l {
        Lvl::Var(v) => v.clone(),
        Lvl::Lit(n) => n.to_string(),
        Lvl::Plus(l, n) => format!("{} + {n}", lvl_atom(l)),
        Lvl::Max(a, b) => format!("{} ⊔ {}", lvl_atom(a), lvl_atom(b)),
    }
}

fn lvl_atom(l: &Lvl) -> String {
    match l {
        Lvl::Var(_) | Lvl::Lit(_) => lvl(l),
        _ => format!("({})", lvl(l)),
    }
}

const BINDER: u8 = 0;
const APP: u8 = 1;
const ATOM: u8 = 2;

fn prec_of(e: &Ex) -> u8 {
    match e {
        Ex::Name(_)
        | Ex::Hole(_)
        | Ex::Under
        | Ex::I
        | Ex::Dim(_)
        | Ex::Tuple(_)
        | Ex::Record(_) => ATOM,
        // a system standing as an argument is parenthesized: 'f [ φ ↦ u ]' would read as the
        // cubical subtype 'f [ φ ↦ u ]' of the type 'f'
        Ex::App(_, args) if matches!(args.last(), Some(EArg::Proj(_))) => ATOM,
        Ex::App(..)
        | Ex::Sys(_)
        | Ex::Type(_)
        | Ex::Sub(..)
        | Ex::Coe(..)
        | Ex::Hcom(..)
        | Ex::Com(..)
        | Ex::V(..)
        | Ex::Vin(..)
        | Ex::Vproj(..) => APP,
        Ex::Lam(..) | Ex::Pi(..) | Ex::Sg(..) | Ext(..) | Ex::Partial(..) => BINDER,
    }
}

use Ex::Ext;

/// Print at a required minimum precedence: wrap in parentheses when the expression binds looser.
pub fn print(e: &Ex, min: u8) -> String {
    let s = print_raw(e);
    if prec_of(e) < min {
        format!("({s})")
    } else {
        s
    }
}

fn faces(sys: &[(Cof, Ex)]) -> String {
    if sys.is_empty() {
        return "[ ]".into();
    }
    let parts: Vec<String> = sys
        .iter()
        .map(|(c, u)| format!("{} ↦ {}", cof(c), print(u, BINDER)))
        .collect();
    format!("[ {} ]", parts.join(" | "))
}

fn tubes(sys: &[(Cof, String, Ex)]) -> String {
    if sys.is_empty() {
        return "[ ]".into();
    }
    let parts: Vec<String> = sys
        .iter()
        .map(|(c, j, u)| format!("{} ↦ {j}. {}", cof(c), print(u, BINDER)))
        .collect();
    format!("[ {} ]", parts.join(" | "))
}

fn print_raw(e: &Ex) -> String {
    match e {
        Ex::Name(n) => n.clone(),
        Ex::Hole(_) => "?".into(),
        Ex::Under => "_".into(),
        Ex::Type(l) => format!("Type {}", lvl_atom(l)),
        Ex::I => "𝕀".into(),
        Ex::Dim(d) => dim(d),
        Ex::Tuple(xs) => {
            let parts: Vec<String> = xs.iter().map(|x| print(x, BINDER)).collect();
            format!("({})", parts.join(" , "))
        }
        Ex::Record(fs) => {
            let parts: Vec<String> = fs
                .iter()
                .map(|(f, x)| format!("{f} = {}", print(x, BINDER)))
                .collect();
            format!("record {{ {} }}", parts.join(" ; "))
        }
        Ex::App(h, args) => {
            let mut s = print(h, ATOM);
            // a binder-level or application head needs parentheses; ATOM handles both
            let mut takes_a_dot = prec_of(h) < ATOM || matches!(**h, Ex::Tuple(_));
            for a in args {
                // (always behind a bracket: whether a bare name begins a path is not known here)
                match a {
                    EArg::Proj(_) if takes_a_dot => {}
                    EArg::Proj(_) => s = format!("({s})"),
                    _ => s.push(' '),
                }
                takes_a_dot = matches!(a, EArg::Proj(_));
                match a {
                    EArg::Ex(x) => s.push_str(&print(x, ATOM)),
                    // always by name with '=': a bare {x} at a call site is a level list
                    EArg::Imp(n, x) => {
                        s.push_str(&braced(&format!("{n} = {}", print(x, BINDER))));
                    }
                    EArg::Lvls(ls) => {
                        let parts: Vec<String> = ls.iter().map(lvl).collect();
                        s.push_str(&braced(&parts.join(", ")));
                    }
                    EArg::Proj(f) => {
                        let _ = write!(s, ".{f}");
                    }
                }
            }
            s
        }
        Ex::Lam(bs, body) => {
            let names: Vec<String> = bs
                .iter()
                .map(|b| match b {
                    LamB::Plain(x) => x.clone(),
                })
                .collect();
            format!("λ {}. {}", names.join(" "), print(body, BINDER))
        }
        Ex::Pi(bs, body) => {
            let mut s = String::new();
            for b in bs {
                if b.names.is_empty() {
                    let _ = write!(s, "{} → ", print(&b.ty, APP));
                } else if b.implicit {
                    let _ = write!(
                        s,
                        "{} → ",
                        braced(&format!("{} : {}", b.names.join(" "), print(&b.ty, BINDER)))
                    );
                } else {
                    let _ = write!(s, "({} : {}) → ", b.names.join(" "), print(&b.ty, BINDER));
                }
            }
            s.push_str(&print(body, BINDER));
            s
        }
        Ex::Sg(bs, last) => {
            let mut s = String::new();
            for (x, t) in bs {
                if x == "_" {
                    let _ = write!(s, "{} × ", print(t, APP));
                } else {
                    let _ = write!(s, "({x} : {}) × ", print(t, BINDER));
                }
            }
            s.push_str(&print(last, APP));
            s
        }
        Ext(dims, a, sys) => {
            format!(
                "({} : 𝕀) → {} {}",
                dims.join(" "),
                print(a, APP),
                faces(sys)
            )
        }
        Ex::Partial(c, a) => format!("[ {} ] → {}", cof(c), print(a, BINDER)),
        Ex::Sub(a, sys) => format!("{} {}", print(a, ATOM), faces(sys)),
        Ex::Sys(sys) => faces(sys),
        Ex::Coe(r, s_, i, a, x) => {
            format!(
                "coe {} {} ({i}. {}) {}",
                dim(r),
                dim(s_),
                print(a, BINDER),
                print(x, ATOM)
            )
        }
        Ex::Hcom(r, s_, cap, sys) => {
            format!(
                "hcom {} {} {} {}",
                dim(r),
                dim(s_),
                print(cap, ATOM),
                tubes(sys)
            )
        }
        Ex::Com(r, s_, i, a, cap, sys) => format!(
            "com {} {} ({i}. {}) {} {}",
            dim(r),
            dim(s_),
            print(a, BINDER),
            print(cap, ATOM),
            tubes(sys)
        ),
        Ex::V(r, a, b, eq) => {
            format!(
                "V {} {} {} {}",
                dim(r),
                print(a, ATOM),
                print(b, ATOM),
                print(eq, ATOM)
            )
        }
        Ex::Vin(r, a, b) => format!("vin {} {} {}", dim(r), print(a, ATOM), print(b, ATOM)),
        Ex::Vproj(r, v, eq) => format!("vproj {} {} {}", dim(r), print(v, ATOM), print(eq, ATOM)),
    }
}

/// Top-level printing entry: an expression on the right of '=' or ':'.
pub fn show(e: &Ex) -> String {
    print(e, BINDER)
}

/// 'inner' between braces: a hidden binder '{x : T}', a named hidden argument or pattern
/// '{x = v}', a level list '{ℓ ℓ'}'. antt reads '{-' as the start of a block comment, and a binder made from an Agda
/// operator begins with '-' ('_≟_' is written '-≟-', names.rs sanitize_binder), so a space
/// goes between the brace and such a name: '{ -≟- : T}'.
pub fn braced(inner: &str) -> String {
    if inner.starts_with('-') {
        format!("{{ {inner}}}")
    } else {
        format!("{{{inner}}}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parenthesizes_heads_and_arguments() {
        let f = Ex::apply(
            Ex::name("f"),
            [
                Ex::apply(Ex::name("g"), [Ex::name("x")]),
                Ex::lam(vec![LamB::Plain("i".into())], Ex::name("i")),
            ],
        );
        assert_eq!(show(&f), "f (g x) (λ i. i)");
        let pi = Ex::pi(
            vec![PiB {
                names: vec![],
                ty: Ex::pi(vec![], Ex::name("A")),
                implicit: false,
            }],
            Ex::name("B"),
        );
        assert_eq!(show(&pi), "A → B");
    }

    #[test]
    fn a_projection_of_a_literal_is_its_component() {
        let pair = Ex::Tuple(vec![Ex::name("a"), Ex::name("b")]);
        let e = Ex::app(
            pair.clone(),
            vec![EArg::Proj("1".into()), EArg::Ex(Ex::name("x"))],
        );
        assert_eq!(show(&e), "b x");
        assert_eq!(show(&Ex::app(pair, vec![EArg::Proj("0".into())])), "a");
        let rec = Ex::Record(vec![
            ("f".into(), Ex::name("a")),
            ("g".into(), Ex::name("c")),
        ]);
        assert_eq!(
            show(&Ex::app(rec.clone(), vec![EArg::Proj("g".into())])),
            "c"
        );
        // a field the literal lacks, or a one-element tuple (the subtype parenthesization), stay
        assert_eq!(
            show(&Ex::app(rec, vec![EArg::Proj("h".into())])),
            "(record { f = a ; g = c }).h"
        );
        let one = Ex::Tuple(vec![Ex::name("a")]);
        assert_eq!(show(&Ex::app(one, vec![EArg::Proj("0".into())])), "(a).0");
    }

    #[test]
    fn prints_levels_and_implicits() {
        let e = Ex::app(
            Ex::name("map"),
            vec![
                EArg::Lvls(vec![
                    Lvl::Var("ℓ".into()),
                    Lvl::Max(
                        Box::new(Lvl::Var("ℓ".into())),
                        Box::new(Lvl::Plus(Box::new(Lvl::Var("ℓ'".into())), 1)),
                    ),
                ]),
                EArg::Imp("A".into(), Ex::name("A")),
                EArg::Imp("B".into(), Ex::Type(Lvl::Lit(0))),
                EArg::Proj("0".into()),
            ],
        );
        assert_eq!(show(&e), "(map {ℓ, ℓ ⊔ (ℓ' + 1)} {A = A} {B = Type 0}).0");
    }

    /// Putting a constant for a dimension drops the faces and tubes it makes false, and no other.
    #[test]
    fn substituting_a_dimension_drops_the_faces_it_makes_false() {
        let i_is = |d: Dim| Cof::Eq(Dim::Var("i".into()), d);
        let j_is_0 = Cof::Eq(Dim::Var("j".into()), Dim::Zero);
        let tube = |c: Cof| (c, "z".to_string(), Ex::name("a"));
        let e = Ex::Hcom(
            Dim::Zero,
            Dim::One,
            Box::new(Ex::Sys(vec![
                (i_is(Dim::Zero), Ex::name("a")),
                (i_is(Dim::One), Ex::name("b")),
            ])),
            vec![
                tube(i_is(Dim::One)),
                tube(Cof::and(i_is(Dim::One), j_is_0.clone())),
                tube(Cof::or(i_is(Dim::One), j_is_0)),
            ],
        );
        let at_0 = e.subst_dim("i", &Dim::Zero).expect("nothing is captured");
        assert_eq!(
            show(&at_0),
            "hcom 0 1 ([ 0 = 0 ↦ a ]) [ 0 = 1 ∨ j = 0 ↦ z. a ]"
        );
    }
}
