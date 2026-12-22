// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A with-function's recursive calls on its own copy of a field, made in the clause instead.
//!
//! src/withs.rs lets a with-function g keep some of its parent clause's variables as arguments of
//! its own (a with-clause matches on one, its match determines one, or one's type mentions such a
//! variable). Where one of those is a recursive field y of the parent p's clause, a call 'p … y …'
//! inside g is on a COPY of the field, which is no part of the clause's pattern. But the call depends only on
//! g's arguments before the matched values and on what the with-clause supplies, so it can be made
//! where g is called, as a function of what the with-clause supplies, and passed to g:
//!
//!     p (c y z) a with e                       p (c y z) a = g y a (λ v. p y v) e
//!     ... | w = … p y t …          becomes       g y a rec w = … rec t …
//!
//! This pass rewrites g's type, its clauses and every mention of g so. 'rec' has the type of the
//! call, stated over g's arguments before it (rec_type; classify says which places vary). Where
//! that type mentions what the with-clause's match determines, the match refines it as it refines
//! the field's own type.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::emit::Library;
use crate::syntax::{Arg, ArgInfo, Binder, Clause, Defn, Pattern, QName, Term, db};

type Args = [Arg<Rc<Term>>];
/// A Π binder: its argument decoration and domain, and its name.
pub(crate) type PiBinder = (Arg<Rc<Term>>, String);

/// What the pass did, for emit-summary.txt.
#[derive(Debug, Default)]
pub struct Report {
    /// a with-function and how many arguments it was given
    pub lifted: Vec<(QName, usize)>,
    /// a with-function left as it is though it calls its parent on its copy of a field, and why
    pub declined: Vec<(QName, String)>,
}

impl Report {
    pub fn lines(&self) -> Vec<String> {
        let mut out = Vec::new();
        if !self.lifted.is_empty() {
            let names: Vec<String> = self
                .lifted
                .iter()
                .map(|(g, n)| format!("{} ({n})", g.text))
                .collect();
            out.push(format!(
                "with-functions that called their parent on a recursive field they have as an argument of their own: each such call is now made in the parent's clause and passed to the with-function as an extra argument ('rec', or 'rec1', 'rec2', … where there are several) that stands before the matched values, so their argument lists differ from Agda's. Nothing to do unless one of them is a hole, whose text then says why. In parentheses, the number of extra arguments: {}",
                names.join(", ")
            ));
        }
        for (g, why) in &self.declined {
            out.push(format!(
                "{} calls its parent on a recursive field that it has as an argument of its own, and the call could not be moved into the parent's clause, so the group stays holes (the hole's text says what can be done): {why}",
                g.text
            ));
        }
        out
    }
}

/// One argument place of a call of the parent inside g.
#[derive(Clone, Debug, PartialEq)]
enum Place {
    /// g's argument j, passed on as it is
    Fixed(usize),
    /// fixed by the declared type of an argument passed on: the term, over g's first q arguments
    Determined(Term),
    /// anything else: the s-th argument of 'rec'
    Varying(usize),
}

/// The rewrite of one with-function: where its new arguments go, and each one's places and type.
struct Lift {
    /// the new arguments stand before g's argument q
    q: usize,
    /// the parent's root split
    k: usize,
    recs: Vec<(Vec<Place>, Term)>,
}

pub fn apply(lib: &mut Library, partly: &[(QName, Vec<String>)]) -> Report {
    let mut report = Report::default();
    for (g, own) in partly {
        match plan(lib, g, own.len()) {
            Ok(None) => {}
            Ok(Some((p, ci, lift))) => {
                let n = lift.recs.len();
                if let Some((ty, gcs, others)) = rewrite(lib, g, &p, ci, &lift) {
                    if let Some(e) = lib.entries.get_mut(g) {
                        e.ty = Rc::new(ty);
                        e.defn = Defn::Function(gcs);
                    }
                    for (f, ty, clauses) in others {
                        if let Some(e) = lib.entries.get_mut(&f) {
                            e.ty = Rc::new(ty);
                            if let Some(cs) = clauses {
                                e.defn = Defn::Function(cs);
                            }
                        }
                    }
                    report.lifted.push((g.clone(), n));
                }
            }
            Err(why) => report.declined.push((g.clone(), why)),
        }
    }
    report
}

fn clauses_of<'l>(lib: &'l Library, q: &QName) -> Option<&'l [Clause]> {
    match lib.entries.get(q).map(|e| &e.defn) {
        Some(Defn::Function(cs)) => Some(cs.as_slice()),
        _ => None,
    }
}

pub(crate) fn spine(ty: &Term) -> (Vec<PiBinder>, &Term) {
    let mut binders = Vec::new();
    let mut t = ty;
    while let Term::Pi(dom, x, cod) = t {
        binders.push((dom.clone(), x.clone()));
        t = cod;
    }
    (binders, t)
}

/// An application of a function found inside a term.
pub(crate) struct Found<'t> {
    pub(crate) args: &'t Args,
    /// the number of binders between the root and it
    pub(crate) depth: usize,
    /// whether it stands inside a pattern-matching λ's clause (a binder even where the clause
    /// binds nothing)
    in_pattern_lambda: bool,
}

/// Every application of f inside t, which stands under 'depth' binders.
pub(crate) fn calls<'t>(t: &'t Term, f: &QName, depth: usize, out: &mut Vec<Found<'t>>) {
    fn walk<'t>(t: &'t Term, f: &QName, depth: usize, inside: bool, out: &mut Vec<Found<'t>>) {
        let args_of = |args: &'t Args, out: &mut Vec<Found<'t>>| {
            for a in args {
                walk(&a.value, f, depth, inside, out);
            }
        };
        match t {
            Term::Def(h, args) => {
                if h == f {
                    out.push(Found {
                        args,
                        depth,
                        in_pattern_lambda: inside,
                    });
                }
                args_of(args, out);
            }
            Term::Var(_, args) | Term::Con(_, args) | Term::Meta(_, args) => args_of(args, out),
            Term::Lam(_, _, b) => walk(b, f, depth + 1, inside, out),
            Term::Pi(a, _, b) => {
                walk(&a.value, f, depth, inside, out);
                walk(b, f, depth + 1, inside, out);
            }
            Term::PatLam(cs, args) => {
                for c in cs {
                    if let Some(b) = &c.body {
                        walk(b, f, depth + c.tel.len(), true, out);
                    }
                }
                args_of(args, out);
            }
            Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
        }
    }
    walk(t, f, depth, false, out);
}

/// Every definition that a clause applies or names in its body.
fn heads_of_clause(c: &Clause, out: &mut HashSet<QName>) {
    fn term(t: &Term, out: &mut HashSet<QName>) {
        let args =
            |xs: &Args, out: &mut HashSet<QName>| xs.iter().for_each(|a| term(&a.value, out));
        match t {
            Term::Def(f, xs) => {
                out.insert(f.clone());
                args(xs, out);
            }
            Term::Var(_, xs) | Term::Con(_, xs) | Term::Meta(_, xs) => args(xs, out),
            Term::Lam(_, _, b) => term(b, out),
            Term::Pi(a, _, b) => {
                term(&a.value, out);
                term(b, out);
            }
            Term::PatLam(cs, xs) => {
                cs.iter().for_each(|c| heads_of_clause(c, out));
                args(xs, out);
            }
            Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
        }
    }
    if let Some(b) = &c.body {
        term(b, out);
    }
}

/// The telescope position that a bare variable at depth 'under' (binders below the clause's
/// telescope of n entries) stands for.
pub(crate) fn bare(t: &Term, n: usize, under: usize) -> Option<usize> {
    match t {
        Term::Var(x, args) if args.is_empty() && *x >= under && *x - under < n => {
            Some(n - 1 - (*x - under))
        }
        _ => None,
    }
}

/// The parent's root split: the leftmost argument at which every clause has a data constructor's
/// pattern or a number (as emit/unlift.rs root_split reads it; antt's exact-split choice).
fn root_split(lib: &Library, cs: &[Clause]) -> Option<usize> {
    let data_constructor = |c: &QName| match lib.entries.get(c).map(|e| &e.defn) {
        Some(Defn::DataCons { data, .. }) => matches!(
            lib.entries.get(data).map(|e| &e.defn),
            Some(Defn::Data { .. })
        ),
        _ => false,
    };
    let width = cs.iter().map(|c| c.pats.len()).min()?;
    (0..width).find(|&k| {
        cs.iter().all(|c| match &c.pats[k].value {
            Pattern::Con(c, _) => data_constructor(c),
            Pattern::Lit(crate::syntax::Literal::Nat(_)) => true,
            _ => false,
        })
    })
}

/// The telescope positions of the FIELDS of the constructor that clause c matches at argument k:
/// the variables that are that pattern's own arguments.
fn fields_at(c: &Clause, k: usize) -> HashSet<usize> {
    let mut out = HashSet::new();
    if let Some(Pattern::Con(_, ps)) = c.pats.get(k).map(|a| &a.value) {
        for a in ps {
            if let Pattern::Var(x) = a.value
                && let Some(at) = c.tel.len().checked_sub(1 + x)
            {
                out.insert(at);
            }
        }
    }
    out
}

/// First-order matching of a parameter type of the parent ('pat', whose variables 0..depth are
/// the parent's earlier parameters) against the type of the argument that stands there ('target',
/// over g's first q arguments): what the parameters must be. Only through a data or record type's
/// arguments and constructors' (both injective); a parameter met twice keeps its first value.
fn pmatch(lib: &Library, pat: &Term, depth: usize, target: &Term, sol: &mut HashMap<usize, Term>) {
    match (pat, target) {
        (Term::Var(x, args), _) if args.is_empty() && *x < depth => {
            sol.entry(depth - 1 - x).or_insert_with(|| target.clone());
        }
        (Term::Def(f, xs), Term::Def(h, ys)) if f == h && xs.len() == ys.len() => {
            let injective = matches!(
                lib.entries.get(f).map(|e| &e.defn),
                Some(Defn::Data { .. } | Defn::Record { .. })
            );
            if injective {
                for (x, y) in xs.iter().zip(ys) {
                    pmatch(lib, &x.value, depth, &y.value, sol);
                }
            }
        }
        (Term::Con(c, xs), Term::Con(d, ys)) if c == d && xs.len() == ys.len() => {
            for (x, y) in xs.iter().zip(ys) {
                pmatch(lib, &x.value, depth, &y.value, sol);
            }
        }
        _ => {}
    }
}

/// The places of a call 'p args' that stands, not under a binder, in clause c of g: g has the
/// binders gb, its new arguments go before argument q, the parent has the binders pb and its
/// root split at k.
fn classify(
    lib: &Library,
    gb: &[PiBinder],
    pb: &[PiBinder],
    q: usize,
    k: usize,
    c: &Clause,
    args: &Args,
) -> Result<Vec<Place>, String> {
    let nc = c.tel.len();
    // g's argument that a bare variable of this clause stands for, if the clause binds it plainly
    let binder_of = |t: &Term| -> Option<usize> {
        let at = bare(t, nc, 0)?;
        (0..gb.len()).find(|j| match c.pats.get(*j).map(|a| &a.value) {
            Some(Pattern::Var(x)) => nc.checked_sub(1 + x) == Some(at),
            _ => false,
        })
    };
    let fixed: Vec<Option<usize>> = args
        .iter()
        .map(|a| binder_of(&a.value).filter(|j| *j < q))
        .collect();
    let mut determined: HashMap<usize, Term> = HashMap::new();
    for (i, f) in fixed.iter().enumerate() {
        if let Some(j) = f
            && let Some((dom, _)) = pb.get(i)
        {
            // g's argument j's type, over g's first q arguments
            let ty = db::shift(&gb[*j].0.value, (q - j) as isize, 0);
            pmatch(lib, &dom.value, i, &ty, &mut determined);
        }
    }
    // In the parent's order. What a type fixes is read off the DECLARED type even where the call
    // passes an argument on (so a call has the same places in every branch). An argument passed on
    // stays Fixed only if its declared type fits, since the parent's clause is not under the match.
    let mut places = Vec::new();
    let mut varying = 0;
    let mut values: Vec<(Term, usize)> = Vec::new();
    for (i, f) in fixed.iter().enumerate() {
        let depth = varying;
        let expected = pb
            .get(i)
            .map(|(dom, _)| db::subst(&dom.value, 0, &sigma(&values, i, depth)));
        let fits = |j: usize| {
            let have = db::shift(&gb[j].0.value, (q - j + depth) as isize, 0);
            expected.as_ref() == Some(&have)
        };
        match (f, determined.get(&i)) {
            (Some(j), _) if i == k => {
                // the copy itself: its declared type must be, word for word, the parameter's type
                // at the places read off it; otherwise the call cannot be stated here
                if !fits(*j) {
                    return Err(format!(
                        "the declared type of its copy {} is not, as written, the type its parent declares for that argument once the indices are filled in from it (an index may be inside a defined name, or be written differently in the two types)",
                        gb[*j].1
                    ));
                }
                values.push((Term::Var(q - 1 - j + depth, Vec::new()), depth));
                places.push(Place::Fixed(*j));
            }
            (_, Some(t)) => {
                values.push((db::shift(t, depth as isize, 0), depth));
                places.push(Place::Determined(t.clone()));
            }
            (Some(j), None) if fits(*j) => {
                values.push((Term::Var(q - 1 - j + depth, Vec::new()), depth));
                places.push(Place::Fixed(*j));
            }
            _ => {
                varying += 1;
                values.push((Term::Var(0, Vec::new()), depth + 1));
                places.push(Place::Varying(varying - 1));
            }
        }
    }
    // With nothing varying, the new argument would be the call itself, made in the clause whichever
    // branch is taken. So the call's LAST argument (no other's type mentions it) varies instead if
    // it stands after the matched one and is passed on as it is: the with-clause makes the call.
    if varying == 0
        && let Some(i) = places.len().checked_sub(1)
        && i > k
        && matches!(places[i], Place::Fixed(_))
    {
        places[i] = Place::Varying(0);
    }
    Ok(places)
}

/// Ok(None): g has no call of its parent on a copy of a recursive field that this pass can see
/// (none at all, or no clause that calls g fills one of its own arguments with a field of the
/// constructor matched at its function's root split): nothing is said, the hole's own text stands.
fn plan(lib: &Library, g: &QName, own: usize) -> Result<Option<(QName, usize, Lift)>, String> {
    let Some(gcs) = clauses_of(lib, g) else {
        return Ok(None);
    };
    let ge = &lib.entries[g];
    let (gb, _) = spine(&ge.ty);
    let n = gb.len();
    let plain = |c: &Clause, j: usize| match c.pats.get(j).map(|a| &a.value) {
        Some(Pattern::Var(x)) => c.tel.len().checked_sub(1 + x),
        _ => None,
    };
    // the parent's clause: among the clauses whose bodies call g, the first that fills one of g's
    // own arguments with a field of the constructor it matches at its function's root split
    let mut parent: Option<(QName, usize, usize, usize, Vec<usize>)> = None;
    'callers: for f in &lib.order {
        if f == g {
            continue;
        }
        let Some(fcs) = clauses_of(lib, f) else {
            continue;
        };
        for (ci, cl) in fcs.iter().enumerate() {
            let mut of_g = Vec::new();
            if let Some(b) = &cl.body {
                calls(b, g, 0, &mut of_g);
            }
            let Some(Found { args: first, .. }) = of_g.first() else {
                continue;
            };
            if first.len() < n {
                continue;
            }
            let nc = cl.tel.len();
            // how many leading arguments g takes from the clause: every clause of g binds them by
            // plain variables and the clause's call passes its own variables there, in its order;
            // then g's own arguments, 'own' of them
            let mut m = 0;
            let mut last: Option<usize> = None;
            while m < n
                && gcs.iter().all(|c| plain(c, m).is_some())
                && let Some(t) = bare(&first[m].value, nc, 0)
                && last.is_none_or(|l| l < t)
            {
                last = Some(t);
                m += 1;
            }
            let q = m + own;
            let Some(k) = root_split(lib, fcs) else {
                continue;
            };
            if q > n {
                continue;
            }
            let fields = fields_at(cl, k);
            let own_fields: Vec<usize> = (m..q)
                .filter(|j| bare(&first[*j].value, nc, 0).is_some_and(|t| fields.contains(&t)))
                .collect();
            if !own_fields.is_empty() {
                parent = Some((f.clone(), ci, q, k, own_fields));
                break 'callers;
            }
        }
    }
    let Some((p, ci, q, k, own_fields)) = parent else {
        return Ok(None);
    };
    let (p, ci) = (&p, &ci);
    let pe = &lib.entries[p];
    let (pb, pres) = spine(&pe.ty);
    let mut recs: Vec<(Vec<Place>, Term)> = Vec::new();
    let mut any = false;
    for c in gcs {
        let Some(body) = &c.body else { continue };
        let mut found = Vec::new();
        calls(body, p, 0, &mut found);
        for Found {
            args,
            depth: d,
            in_pattern_lambda,
        } in found
        {
            // g's argument that a bare variable of this clause stands for, if it binds it plainly
            let binder_of = |t: &Term| -> Option<usize> {
                let at = bare(t, c.tel.len(), d)?;
                (0..n).find(|j| plain(c, *j) == Some(at))
            };
            // a call ON a copy: the parent's matched argument is one of g's own that holds a field
            let on_copy = args
                .get(k)
                .is_some_and(|a| binder_of(&a.value).is_some_and(|j| own_fields.contains(&j)));
            if !on_copy {
                continue;
            }
            any = true;
            // a with-clause that matches on the field itself: the with-function's clauses then
            // split on its copy, and its calls on the parts have no hypothesis either
            let copy = args.get(k).and_then(|a| binder_of(&a.value));
            if gcs
                .iter()
                .any(|c| copy.is_some_and(|j| plain(c, j).is_none()))
            {
                return Err(
                    "one of its with-clauses matches on the field itself, or its match determines the field (as 'refl' does)"
                        .into(),
                );
            }
            // a 'with' nested in a with-clause of g (a with-function that g's clauses alone name):
            // it is arranged against g's clauses as they are (src/withs.rs), which one more
            // argument would upset
            let nested = |h: &QName| {
                h != g
                    && crate::withs::is_with_function(h)
                    && !lib.order.iter().any(|f| {
                        f != g
                            && f != h
                            && clauses_of(lib, f).unwrap_or(&[]).iter().any(|c| {
                                let mut called = HashSet::new();
                                heads_of_clause(c, &mut called);
                                called.contains(h)
                            })
                    })
            };
            if gcs.iter().any(|c| {
                let mut called = HashSet::new();
                heads_of_clause(c, &mut called);
                called.iter().any(nested)
            }) {
                return Err(format!("a 'with' is nested in a with-clause of {}", g.text));
            }
            if d != 0 || in_pattern_lambda {
                return Err(
                    "the call is inside a λ or a pattern-matching λ in one of its clauses".into(),
                );
            }
            if args.len() > pb.len() {
                return Err(format!(
                    "the call passes more arguments than {}'s type has",
                    p.text
                ));
            }
            let places = classify(lib, &gb, &pb, q, k, c, args)?;
            // a call at other universe levels than the arguments passed on: the new argument's
            // type would need level arithmetic that the dump does not spell
            let is_level = |t: &Term| matches!(t, Term::Def(l, xs) if xs.is_empty() && l.text.ends_with("Agda.Primitive.Level"));
            if args
                .iter()
                .zip(&pb)
                .any(|(a, (dom, _))| is_level(&dom.value) && binder_of(&a.value).is_none())
            {
                return Err(
                    "the call passes a universe level that is not simply one of its arguments (for instance 'lsuc ℓ' or 'ℓ ⊔ κ')"
                        .into(),
                );
            }
            // an irrelevant argument of the parent at a varying place: the printers never write
            // an irrelevant argument of a variable's application, which 'rec …' would be
            if places
                .iter()
                .zip(&pb)
                .any(|(pl, (dom, _))| matches!(pl, Place::Varying(_)) && !dom.info.relevant)
            {
                return Err(
                    "an argument of the call that the with-clause supplies is irrelevant in the parent's type ('.(x : A)')"
                        .into(),
                );
            }
            // likewise an interval variable or an 'IsOne' proof, which they write in their own ways
            let cubical = |t: &Term| matches!(t, Term::Def(d, _) if d.text.contains("Primitive.Cubical") || d.text.contains("Builtin.Cubical"));
            if places
                .iter()
                .zip(&pb)
                .any(|(pl, (dom, _))| matches!(pl, Place::Varying(_)) && cubical(&dom.value))
            {
                return Err(
                    "an argument of the call that the with-clause supplies is an interval variable or a cubical primitive's proof"
                        .into(),
                );
            }
            if recs.iter().any(|(ps, _)| *ps == places) {
                continue;
            }
            let ty = rec_type(&places, &pb, pres, q);
            recs.push((places, ty));
        }
    }
    if !any {
        return Ok(None);
    }
    Ok(Some((p.clone(), *ci, Lift { q, k, recs })))
}

/// σ for a term under the parent's first i parameters, where 'depth' varying places have been
/// bound: σ[k] replaces its variable k. 'values' has each parameter's value and the depth it was
/// made at.
fn sigma(values: &[(Term, usize)], i: usize, depth: usize) -> Vec<Rc<Term>> {
    (0..i)
        .map(|k| {
            let (t, made) = &values[i - 1 - k];
            Rc::new(db::shift(t, (depth - made) as isize, 0))
        })
        .collect()
}

/// The type of the call with these places, over g's first q arguments: a Π over the varying
/// places into the parent's type at them.
fn rec_type(places: &[Place], pb: &[PiBinder], pres: &Term, q: usize) -> Term {
    let mut values: Vec<(Term, usize)> = Vec::new();
    let mut pis: Vec<(ArgInfo, String, Term)> = Vec::new();
    for (i, place) in places.iter().enumerate() {
        let depth = pis.len();
        match place {
            Place::Fixed(j) => values.push((Term::Var(q - 1 - j + depth, Vec::new()), depth)),
            Place::Determined(t) => values.push((db::shift(t, depth as isize, 0), depth)),
            Place::Varying(_) => {
                let ty = db::subst(&pb[i].0.value, 0, &sigma(&values, i, depth));
                pis.push((pb[i].0.info, pb[i].1.clone(), ty));
                values.push((Term::Var(0, Vec::new()), depth + 1));
            }
        }
    }
    // what is left of the parent's type past the call's arguments
    let l = places.len();
    let rest = pb[l..].iter().rev().fold(pres.clone(), |acc, (dom, x)| {
        Term::Pi(dom.clone(), x.clone(), Rc::new(acc))
    });
    let result = db::subst(&rest, 0, &sigma(&values, l, pis.len()));
    pis.into_iter().rev().fold(result, |acc, (info, x, ty)| {
        Term::Pi(
            Arg {
                info,
                value: Rc::new(ty),
            },
            x,
            Rc::new(acc),
        )
    })
}

fn shift_pattern(p: &Pattern, by: usize) -> Pattern {
    match p {
        Pattern::Var(x) => Pattern::Var(x + by),
        Pattern::Absurd(x) => Pattern::Absurd(x + by),
        Pattern::Dot(t) => Pattern::Dot(Rc::new(db::shift(t, by as isize, 0))),
        Pattern::Con(c, ps) => Pattern::Con(
            c.clone(),
            ps.iter()
                .map(|a| Arg {
                    info: a.info,
                    value: shift_pattern(&a.value, by),
                })
                .collect(),
        ),
        other => other.clone(),
    }
}

/// 't' rebuilt from the inside out: every part first has its own parts rebuilt, then is handed to
/// 'leaf', whose answer stands in for it (a mention inside an argument of a mention is done first).
pub(crate) fn map_term(
    t: &Term,
    under: usize,
    leaf: &dyn Fn(&Term, usize) -> Option<Term>,
) -> Term {
    let go = |t: &Term, under: usize| map_term(t, under, leaf);
    let args = |xs: &Args, under: usize| -> Vec<Arg<Rc<Term>>> {
        xs.iter()
            .map(|a| Arg {
                info: a.info,
                value: Rc::new(go(&a.value, under)),
            })
            .collect()
    };
    let rebuilt = match t {
        Term::Var(x, xs) => Term::Var(*x, args(xs, under)),
        Term::Con(c, xs) => Term::Con(c.clone(), args(xs, under)),
        Term::Def(f, xs) => Term::Def(f.clone(), args(xs, under)),
        Term::Meta(m, xs) => Term::Meta(m.clone(), args(xs, under)),
        Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(go(b, under + 1))),
        Term::Pi(a, x, b) => Term::Pi(
            Arg {
                info: a.info,
                value: Rc::new(go(&a.value, under)),
            },
            x.clone(),
            Rc::new(go(b, under + 1)),
        ),
        Term::PatLam(cs, xs) => Term::PatLam(
            cs.iter()
                .map(|c| {
                    let n = c.tel.len();
                    fn pattern(
                        p: &Pattern,
                        under: usize,
                        go: &dyn Fn(&Term, usize) -> Term,
                    ) -> Pattern {
                        match p {
                            Pattern::Dot(t) => Pattern::Dot(Rc::new(go(t, under))),
                            Pattern::Con(c, ps) => Pattern::Con(
                                c.clone(),
                                ps.iter()
                                    .map(|a| Arg {
                                        info: a.info,
                                        value: pattern(&a.value, under, go),
                                    })
                                    .collect(),
                            ),
                            other => other.clone(),
                        }
                    }
                    Clause {
                        tel: c
                            .tel
                            .iter()
                            .enumerate()
                            .map(|(i, b)| Binder {
                                name: b.name.clone(),
                                ty: Rc::new(go(&b.ty, under + i)),
                            })
                            .collect(),
                        pats: c
                            .pats
                            .iter()
                            .map(|a| Arg {
                                info: a.info,
                                value: pattern(&a.value, under + n, &go),
                            })
                            .collect(),
                        body: c.body.as_ref().map(|b| Rc::new(go(b, under + n))),
                    }
                })
                .collect(),
            args(xs, under),
        ),
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
    };
    leaf(&rebuilt, under).unwrap_or(rebuilt)
}

/// Another entry that mentions g: its name, its new type, its new clauses if it is a function.
type Changed = (QName, Term, Option<Vec<Clause>>);

/// g's new type and clauses, and every other entry that mentions g with the mention completed.
fn rewrite(
    lib: &Library,
    g: &QName,
    p: &QName,
    ci: usize,
    lift: &Lift,
) -> Option<(Term, Vec<Clause>, Vec<Changed>)> {
    let q = lift.q;
    let k = lift.recs.len();
    let ge = &lib.entries[g];
    let pe = &lib.entries[p];
    let (pb, _) = spine(&pe.ty);
    let (gb, gres) = spine(&ge.ty);
    let n = gb.len();
    // a name for the new arguments that no argument of g has
    let mut name = String::from("rec");
    while gb.iter().any(|(_, x)| *x == name) {
        name.push('\'');
    }
    let names: Vec<String> = (0..k)
        .map(|i| {
            if k == 1 {
                name.clone()
            } else {
                format!("{name}{}", i + 1)
            }
        })
        .collect();
    // g's type: the new arguments stand before argument q
    let visible = ArgInfo {
        visibility: crate::syntax::Visibility::Visible,
        relevant: true,
        omega: true,
    };
    let mut binders: Vec<PiBinder> = gb[..q].to_vec();
    for (i, (_, ty)) in lift.recs.iter().enumerate() {
        binders.push((
            Arg {
                info: visible,
                value: Rc::new(db::shift(ty, i as isize, 0)),
            },
            names[i].clone(),
        ));
    }
    for (t, (dom, x)) in gb[q..].iter().enumerate() {
        binders.push((
            Arg {
                info: dom.info,
                value: Rc::new(db::shift(&dom.value, k as isize, t)),
            },
            x.clone(),
        ));
    }
    let result = db::shift(gres, k as isize, n - q);
    let ty = binders
        .into_iter()
        .rev()
        .fold(result, |acc, (dom, x)| Term::Pi(dom, x, Rc::new(acc)));
    // g's clauses: for each new argument one more telescope entry (last) and one more pattern
    let Defn::Function(gcs) = &ge.defn else {
        return None;
    };
    let new_clauses: Vec<Clause> = gcs
        .iter()
        .map(|c| {
            // which of the new arguments a call of the parent in this clause goes through, if any
            let through = |args: &Args| -> Option<usize> {
                let places = classify(lib, &gb, &pb, q, lift.k, c, args).ok()?;
                lift.recs.iter().position(|(ps, _)| *ps == places)
            };
            let body = c
                .body
                .as_ref()
                .map(|b| Rc::new(lift_in(b, 0, k, p, &through, &lift.recs)));
            let mut tel = c.tel.clone();
            for x in &names {
                tel.push(Binder {
                    name: x.clone(),
                    ty: Rc::new(Term::Unknown),
                });
            }
            let mut pats: Vec<Arg<Pattern>> = c
                .pats
                .iter()
                .map(|a| Arg {
                    info: a.info,
                    value: shift_pattern(&a.value, k),
                })
                .collect();
            for i in 0..k {
                pats.insert(
                    q + i,
                    Arg {
                        info: visible,
                        value: Pattern::Var(k - 1 - i),
                    },
                );
            }
            Clause { tel, pats, body }
        })
        .collect();
    // every mention of g elsewhere, in a body or in a type (Agda writes g into the type of another
    // with-function when a lemma about the parent has the same 'with'): completed with the calls
    // of the parent, each built from that mention's own arguments
    let complete = |t: &Term| -> Term {
        map_term(t, 0, &|t, _| {
            let Term::Def(f, args) = t else { return None };
            if f != g || args.len() < q {
                return None;
            }
            let mut out: Vec<Arg<Rc<Term>>> = args[..q].to_vec();
            for (places, _) in &lift.recs {
                let r = places
                    .iter()
                    .filter(|pl| matches!(pl, Place::Varying(_)))
                    .count();
                // g's first q arguments, as this call has them: σ[k'] replaces g's argument q-1-k'
                let sigma: Vec<Rc<Term>> =
                    (0..q).map(|k2| args[q - 1 - k2].value.clone()).collect();
                let call_args: Vec<Arg<Rc<Term>>> = places
                    .iter()
                    .enumerate()
                    .map(|(i, pl)| {
                        let value = match pl {
                            Place::Fixed(j) => db::shift(&args[*j].value, r as isize, 0),
                            Place::Determined(t) => {
                                db::shift(&db::subst(t, 0, &sigma), r as isize, 0)
                            }
                            Place::Varying(s) => Term::Var(r - 1 - s, Vec::new()),
                        };
                        Arg {
                            info: pb[i].0.info,
                            value: Rc::new(value),
                        }
                    })
                    .collect();
                let call = Term::Def(p.clone(), call_args);
                let lam = places
                    .iter()
                    .enumerate()
                    .filter(|(_, pl)| matches!(pl, Place::Varying(_)))
                    .rev()
                    .fold(call, |acc, (i, _)| {
                        Term::Lam(pb[i].0.info.visibility, pb[i].1.clone(), Rc::new(acc))
                    });
                out.push(Arg {
                    info: visible,
                    value: Rc::new(lam),
                });
            }
            out.extend(args[q..].iter().cloned());
            Some(Term::Def(g.clone(), out))
        })
    };
    fn complete_pattern(p: &Pattern, complete: &dyn Fn(&Term) -> Term) -> Pattern {
        match p {
            Pattern::Dot(t) => Pattern::Dot(Rc::new(complete(t))),
            Pattern::Con(c, ps) => Pattern::Con(
                c.clone(),
                ps.iter()
                    .map(|a| Arg {
                        info: a.info,
                        value: complete_pattern(&a.value, complete),
                    })
                    .collect(),
            ),
            other => other.clone(),
        }
    }
    let mut others: Vec<(QName, Term, Option<Vec<Clause>>)> = Vec::new();
    for f in &lib.order {
        if f == g {
            continue;
        }
        let e = &lib.entries[f];
        let new_ty = complete(&e.ty);
        let new_clauses = match &e.defn {
            Defn::Function(cs) => Some(
                cs.iter()
                    .map(|c| Clause {
                        tel: c
                            .tel
                            .iter()
                            .map(|b| Binder {
                                name: b.name.clone(),
                                ty: Rc::new(complete(&b.ty)),
                            })
                            .collect(),
                        pats: c
                            .pats
                            .iter()
                            .map(|a| Arg {
                                info: a.info,
                                value: complete_pattern(&a.value, &complete),
                            })
                            .collect(),
                        body: c.body.as_ref().map(|b| Rc::new(complete(b))),
                    })
                    .collect::<Vec<Clause>>(),
            ),
            _ => None,
        };
        let changed = new_ty != *e.ty
            || match (&new_clauses, &e.defn) {
                (Some(new), Defn::Function(old)) => new != old,
                _ => false,
            };
        if changed {
            others.push((f.clone(), new_ty, new_clauses));
        }
    }
    let _ = ci;
    Some((ty, new_clauses, others))
}

/// 't' (under 'under' binders below a clause's telescope) as it reads once the telescope has k
/// more entries at its end: every variable of the telescope moves up by k, and a call of the
/// parent that 'through' places, not under a binder, becomes the new argument applied to the
/// call's varying arguments.
fn lift_in(
    t: &Term,
    under: usize,
    k: usize,
    p: &QName,
    through: &dyn Fn(&Args) -> Option<usize>,
    recs: &[(Vec<Place>, Term)],
) -> Term {
    let go = |t: &Term, under: usize| lift_in(t, under, k, p, through, recs);
    let args = |xs: &Args, under: usize| -> Vec<Arg<Rc<Term>>> {
        xs.iter()
            .map(|a| Arg {
                info: a.info,
                value: Rc::new(go(&a.value, under)),
            })
            .collect()
    };
    match t {
        Term::Def(f, xs) if f == p && under == 0 => match through(xs) {
            Some(at) => {
                let varying: Vec<Arg<Rc<Term>>> = recs[at]
                    .0
                    .iter()
                    .zip(xs)
                    .filter(|(pl, _)| matches!(pl, Place::Varying(_)))
                    .map(|(_, a)| Arg {
                        info: a.info,
                        value: Rc::new(go(&a.value, under)),
                    })
                    .collect();
                Term::Var(k - 1 - at, varying)
            }
            None => Term::Def(f.clone(), args(xs, under)),
        },
        Term::Var(x, xs) => Term::Var(if *x >= under { x + k } else { *x }, args(xs, under)),
        Term::Con(c, xs) => Term::Con(c.clone(), args(xs, under)),
        Term::Def(f, xs) => Term::Def(f.clone(), args(xs, under)),
        Term::Meta(m, xs) => Term::Meta(m.clone(), args(xs, under)),
        Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(go(b, under + 1))),
        Term::Pi(a, x, b) => Term::Pi(
            Arg {
                info: a.info,
                value: Rc::new(go(&a.value, under)),
            },
            x.clone(),
            Rc::new(go(b, under + 1)),
        ),
        Term::PatLam(..) | Term::Sort(_) | Term::Lit(_) | Term::Unknown => {
            db::shift(t, k as isize, under)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The fixture's dump: three functions whose with-branch determines a variable that the type
    /// of the clause's recursive field mentions.
    const WITH_OWN_FIELD: &str = include_str!("../fixtures/slips/dumps/WithOwnField.dump");

    /// fixtures/with-named-type: 'deep', whose with-clauses match on the recursive field itself.
    const WITH_NAMED_TYPE: &str =
        include_str!("../fixtures/with-named-type/dumps/WithNamedType.dump");

    #[test]
    fn a_with_clause_that_matches_on_the_field_itself_is_left_alone_and_the_summary_says_so() {
        let mut lib = Library::parse(WITH_NAMED_TYPE).unwrap();
        let before = lib.entries.clone();
        let reordered = crate::withs::reorder(&mut lib);
        let after_withs = lib.entries.clone();
        let report = apply(&mut lib, &reordered.partly);
        assert!(report.lifted.is_empty(), "{:?}", report.lifted);
        let [(g, why)] = report.declined.as_slice() else {
            panic!("one with-function is declined: {:?}", report.declined)
        };
        assert!(g.text.ends_with(".with-140"), "{}", g.text);
        assert!(why.contains("matches on the field itself"), "{why}");
        assert!(
            report
                .lines()
                .iter()
                .any(|l| l.contains("so the group stays holes")),
            "{:?}",
            report.lines()
        );
        // and nothing in the library was touched by this pass
        assert_eq!(before.len(), lib.entries.len());
        for (q, e) in &after_withs {
            assert_eq!(e.ty, lib.entries[q].ty, "{}", q.text);
        }
    }

    #[test]
    fn a_call_on_a_copy_of_the_recursive_field_is_made_in_the_clause() {
        let mut lib = Library::parse(WITH_OWN_FIELD).unwrap();
        let named = |lib: &Library, last: &str| {
            lib.order
                .iter()
                .find(|q| q.text.ends_with(last))
                .cloned()
                .expect("the fixture's function")
        };
        let binder_names = |lib: &Library, q: &QName| -> Vec<String> {
            spine(&lib.entries[q].ty)
                .0
                .into_iter()
                .map(|(_, x)| x)
                .collect()
        };
        let reordered = crate::withs::reorder(&mut lib);
        let report = apply(&mut lib, &reordered.partly);
        assert!(report.declined.is_empty(), "{:?}", report.declined);
        let mut lifted: Vec<(String, usize)> = report
            .lifted
            .iter()
            .map(|(g, n)| (g.text.to_string(), *n))
            .collect();
        lifted.sort();
        // 'size' and 'both' have two fields whose types mention e; 'mixed' has one, beside one
        // that its with-function takes from the clause
        assert_eq!(
            lifted,
            [
                ("WithOwnField.with-160".to_string(), 2),
                ("WithOwnField.with-210".to_string(), 1),
                ("WithOwnField.with-96".to_string(), 2),
            ]
        );
        // the new argument stands after the with-function's own arguments, before the matched value
        let g = named(&lib, ".with-210");
        assert_eq!(
            binder_names(&lib, &g),
            ["a", "b", "H0", "k", "e", "H1", "rec", "w"]
        );
        // and no clause of the with-function calls 'mixed' on H1 any more: only on H0
        let mixed = named(&lib, "WithOwnField.mixed");
        let Defn::Function(cs) = &lib.entries[&g].defn else {
            panic!("a function")
        };
        for c in cs {
            let mut found = Vec::new();
            calls(c.body.as_ref().unwrap(), &mixed, 0, &mut found);
            assert_eq!(found.len(), 1, "one call of 'mixed' is left in each clause");
            // it is the call on H0, the with-function's third argument: 'mixed {a} {b} H0 …'
            let args = found[0].args;
            let Pattern::Var(h0) = c.pats[2].value else {
                panic!("H0 is bound by a plain variable")
            };
            assert_eq!(
                bare(&args[2].value, c.tel.len(), 0),
                c.tel.len().checked_sub(1 + h0)
            );
        }
    }
}
