// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! With-functions put into the shape of lifted where-helpers.
//!
//! src/passed.rs leaves a helper's leading arguments alone and adds its new ones after them, so
//! those leading arguments should be the parent clause's variables, in the clause's order. Agda lifts a
//! with-function ('f x̄ with e') over the clause's variables in another order: those the matched
//! values (the scrutinees) need, then the scrutinees, then the rest. This pass gives a
//! with-function that calls its parent back the clause's order, the scrutinees last: in its type,
//! in its clauses' patterns and telescopes, and in every call of it in the library, which is the
//! same function with its arguments in another order. Its clauses also get the parent clause's
//! names for its variables (a with-clause may name them afresh, and a lifted helper's clauses
//! carry the parent's names); one that is in the clause's order already gets only that.
//!
//! Where a with-clause matches on one of the parent clause's variables, or its match determines
//! one ('… | same refl'), the with-function has that variable, and every variable whose type
//! mentions it, after the clause's other variables and before the scrutinees (stays_own).
//!
//! A 'with' nested in a with-clause makes a function lifted over the OUTER with-function's clause:
//! it is arranged against that clause, after the outer function (callers_first, calls_back).

use crate::emit::Library;
use crate::syntax::{Arg, Binder, Clause, Defn, Pattern, QName, Term, db};
use crate::users::Users;
use std::collections::HashSet;
use std::rc::Rc;

type Args = Vec<Arg<Rc<Term>>>;

/// What the pass did: the with-functions now in the new order, those only renamed, those that have
/// some of the clause's variables as their own ('partly'), those that will still stay holes
/// ('halfway'), and those that call back but were left as Agda has them, each with the reason.
#[derive(Default)]
pub struct Report {
    pub moved: Vec<QName>,
    /// in the clause's order already; only given the clause's names for its variables
    pub renamed: Vec<QName>,
    /// takes only some of its parent clause's variables from the clause (they come first) and
    /// keeps the others, named here as the clause names them, as arguments of its own: a
    /// with-clause matches on one of those, or its match on the matched value determines one, or
    /// the type of one mentions such a variable
    pub partly: Vec<(QName, Vec<String>)>,
    /// in the clause's order (moved there, renamed, or already in that order), but a clause of it
    /// does not bind by plain variables what it would take from the parent clause (or there
    /// would be nothing left to take), so it will stay at the top level
    pub halfway: Vec<QName>,
    pub declined: Vec<(QName, &'static str)>,
}

impl Report {
    pub fn lines(&self) -> Vec<String> {
        let mut out = Vec::new();
        let sorted = |qs: &[QName]| {
            let mut names: Vec<&str> = qs.iter().map(|q| &*q.text).collect();
            names.sort();
            names.join(", ")
        };
        if !self.moved.is_empty() {
            out.push(format!(
                "with-functions re-ordered to take their clause's variables first and the matched values last (their argument order now differs from Agda's): {}",
                sorted(&self.moved)
            ));
        }
        if !self.renamed.is_empty() {
            out.push(format!(
                "with-functions left in Agda's argument order whose with-clauses named the parent clause's variables differently (their clauses now use the parent clause's names; nothing else differs from Agda): {}",
                sorted(&self.renamed)
            ));
        }
        if !self.partly.is_empty() {
            let mut each: Vec<String> = self
                .partly
                .iter()
                .map(|(g, own)| format!("{} (its own: {})", g.text, own.join(", ")))
                .collect();
            each.sort();
            out.push(format!(
                "with-functions that take only some of their clause's variables from the clause and have the rest as arguments of their own (a with-clause matches on such a variable, or its match determines it, as 'refl' does, or its type mentions one that is so). Nothing to do unless one of them is a hole, whose text then says why. Each is followed by its own arguments: {}",
                each.join("; ")
            ));
        }
        if !self.halfway.is_empty() {
            out.push(format!(
                "with-functions that stay holes with their parents, because agda2antt cannot put them under the parent clause's 'where'. A with-clause of each matches on variables of that clause, or its match determines them (as 'refl' does), and either no variable of the clause is free of them or the with-function's result is a function type; or the type of one of the clause's variables there depends on a variable the with-clause binds later. Each hole's text says what can be done: {}",
                sorted(&self.halfway)
            ));
        }
        let mut declined: Vec<&(QName, &'static str)> = self.declined.iter().collect();
        declined.sort_by(|a, b| a.0.text.cmp(&b.0.text));
        for (g, why) in declined {
            out.push(format!(
                "{} calls its parent back but is left as Agda has it: {why}",
                g.text
            ));
        }
        out
    }
}

/// Rewrites the library: every with-function that calls its parent back and can take the
/// clause's order and names gets them.
pub fn reorder(lib: &mut Library) -> Report {
    let withs: Vec<QName> = lib
        .order
        .iter()
        .filter(|q| is_with_function(q))
        .filter(|q| matches!(lib.entries.get(q).map(|e| &e.defn), Some(Defn::Function(_))))
        .cloned()
        .collect();
    // a 'with' nested in a with-clause: its function is planned against the OUTER with-function's
    // clause, which is re-ordered when the outer function is handled below: outer ones first
    let withs = callers_first(lib, withs);
    // (putting a function's arguments in another order changes no entry's set of mentioned
    // definitions, so one reading serves every with-function)
    let users = Users::of_library(lib);
    let mut report = Report::default();
    for g in withs {
        match plan(lib, &users, &g) {
            Ok(Some(p)) => match apply(lib, &users, &g, &p) {
                Ok(every_clause) => {
                    if !every_clause {
                        report.halfway.push(g.clone());
                    } else if !p.own.is_empty() {
                        report.partly.push((g.clone(), p.own.clone()));
                    }
                    if !p.binders.is_identity() {
                        report.moved.push(g);
                    } else if p.renames {
                        report.renamed.push(g);
                    }
                }
                Err(why) => report.declined.push((g, why)),
            },
            Ok(None) => {}
            Err(why) => report.declined.push((g, why)),
        }
    }
    report
}

/// Agda names a with-function 'with-N' in the module of its parent. The spelling is all there
/// is to go by: a user's own function of that spelling is treated alike. The function Agda
/// makes for 'rewrite' ('-rewriteN') has the same shape and is left alone: its clause matches
/// refl against an equation between a variable and a term, which the emitter cannot yet print
/// in a form antt takes, so taking it back would turn a hole into a refusal.
pub fn is_with_function(q: &QName) -> bool {
    q.text.rsplit('.').next().is_some_and(|last| {
        last.strip_prefix("with-")
            .is_some_and(|n| n.parse::<u64>().is_ok())
    })
}

/// An order of n binders: the old position that stands at each new one, and its inverse.
struct Permutation {
    order: Vec<usize>,
    new_pos: Vec<usize>,
}

impl Permutation {
    fn new(order: Vec<usize>) -> Permutation {
        let mut new_pos = vec![0; order.len()];
        for (i, o) in order.iter().enumerate() {
            new_pos[*o] = i;
        }
        Permutation { order, new_pos }
    }

    fn is_identity(&self) -> bool {
        self.order.iter().enumerate().all(|(i, o)| i == *o)
    }

    /// Does no binder's type mention a binder that comes after it in this order? 'ty(o)' is the
    /// type of the binder at old position o, standing under the o binders before it.
    fn allowed_by<'t>(&self, ty: impl Fn(usize) -> &'t Term) -> bool {
        (0..self.order.len()).all(|o| {
            (0..o).all(|j| self.new_pos[j] < self.new_pos[o] || !ty(o).mentions(o - 1 - j))
        })
    }

    /// A term that stood under the first 'o' binders of the old order, re-expressed under the
    /// first 'i' binders of this one: old binder j is index o-1-j there and index
    /// i-1-new_pos[j] here, and what lies outside the binders stays what it was. None: the term
    /// mentions a binder that is not among those first i.
    fn moved(&self, t: &Term, o: usize, i: usize) -> Option<Term> {
        const LATER: &str = "agda2antt.withs.later";
        let sigma: Vec<Rc<Term>> = (0..o)
            .map(|k| {
                let at = self.new_pos[o - 1 - k];
                Rc::new(if at < i {
                    Term::Var(i - 1 - at, Vec::new())
                } else {
                    Term::Meta(LATER.into(), Vec::new())
                })
            })
            .collect();
        let out = db::subst(&db::shift(t, i as isize, o), 0, &sigma);
        fn has_marker(t: &Term) -> bool {
            let args = |xs: &Args| xs.iter().any(|a| has_marker(&a.value));
            match t {
                Term::Meta(m, xs) => &**m == LATER || args(xs),
                Term::Var(_, xs) | Term::Con(_, xs) | Term::Def(_, xs) => args(xs),
                Term::Lam(_, _, b) => has_marker(b),
                Term::Pi(a, _, b) => has_marker(&a.value) || has_marker(b),
                Term::PatLam(clauses, xs) => {
                    args(xs)
                        || clauses.iter().any(|c| {
                            fn in_pattern(p: &Pattern) -> bool {
                                match p {
                                    Pattern::Dot(t) => has_marker(t),
                                    Pattern::Con(_, ps) => ps.iter().any(|a| in_pattern(&a.value)),
                                    _ => false,
                                }
                            }
                            c.tel.iter().any(|b| has_marker(&b.ty))
                                || c.pats.iter().any(|p| in_pattern(&p.value))
                                || c.body.as_ref().is_some_and(|b| has_marker(b))
                        })
                }
                Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => {
                    has_marker(l)
                }
                Term::Sort(_) | Term::Lit(_) | Term::Unknown => false,
            }
        }
        (!has_marker(&out)).then_some(out)
    }
}

/// A Π binder: its argument decoration and domain, and its name.
type PiBinder = (Arg<Rc<Term>>, String);

/// The binders of a Π-spine, outermost first, and the result under all of them.
fn spine(ty: &Term) -> (Vec<PiBinder>, &Term) {
    let mut binders = Vec::new();
    let mut t = ty;
    while let Term::Pi(dom, x, cod) = t {
        binders.push((dom.clone(), x.clone()));
        t = cod;
    }
    (binders, t)
}

/// Every application of 'g' inside 't', with the number of binders between the root and it.
fn calls<'t>(t: &'t Term, g: &QName, depth: usize, out: &mut Vec<(&'t Args, usize)>) {
    let args_of = |args: &'t Args, out: &mut Vec<(&'t Args, usize)>| {
        for a in args {
            calls(&a.value, g, depth, out);
        }
    };
    match t {
        Term::Def(f, args) => {
            if f == g {
                out.push((args, depth));
            }
            args_of(args, out);
        }
        Term::Var(_, args) | Term::Con(_, args) | Term::Meta(_, args) => args_of(args, out),
        Term::Lam(_, _, b) => calls(b, g, depth + 1, out),
        Term::Pi(a, _, b) => {
            calls(&a.value, g, depth, out);
            calls(b, g, depth + 1, out);
        }
        Term::PatLam(clauses, args) => {
            for c in clauses {
                clause_calls(c, g, depth, out);
            }
            args_of(args, out);
        }
        Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => {
            calls(l, g, depth, out)
        }
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
    }
}

fn clause_calls<'t>(c: &'t Clause, g: &QName, depth: usize, out: &mut Vec<(&'t Args, usize)>) {
    for (i, b) in c.tel.iter().enumerate() {
        calls(&b.ty, g, depth + i, out);
    }
    let under = depth + c.tel.len();
    fn in_pattern<'t>(p: &'t Pattern, g: &QName, under: usize, out: &mut Vec<(&'t Args, usize)>) {
        match p {
            Pattern::Dot(t) => calls(t, g, under, out),
            Pattern::Con(_, ps) => ps.iter().for_each(|a| in_pattern(&a.value, g, under, out)),
            _ => {}
        }
    }
    for p in &c.pats {
        in_pattern(&p.value, g, under, out);
    }
    if let Some(b) = &c.body {
        calls(b, g, under, out);
    }
}

/// The new order of g's binders and how many of them g takes from the parent clause (they come
/// first): all of that clause's variables, or, where a with-clause matches on one of them or
/// its match on the matched value determines one, those that neither are such a variable nor
/// have one in their type ('own' names the others, which come next and stay g's own).
struct Plan {
    binders: Permutation,
    telescope: usize,
    /// the parent clause's names for the variables g takes from it: a with-clause may name them
    /// afresh ('f n (y ∷ ys) | true = …'), and a lifted helper's clauses carry the parent's names
    names: Vec<String>,
    /// some clause of g names one of them differently
    renames: bool,
    /// the parent clause's variables that stay arguments of g's own, by the clause's names
    own: Vec<String>,
}

/// What to do with the with-function g. Ok(None): nothing (no clause of a function that g calls
/// back calls g with all of that clause's variables as bare arguments, or g's binders are in the
/// order already and its clauses bind the clause's variables by plain variables under the
/// clause's names). A plan whose order is the identity moves none of g's binders: apply only
/// puts the clause's variables first in each clause's telescope, under the parent clause's
/// names. Err: a function
/// that g calls back calls it, another order is wanted or cannot be told, and g cannot take it;
/// with the reason.
fn plan(lib: &Library, users: &Users, g: &QName) -> Result<Option<Plan>, &'static str> {
    let Some(entry) = lib.entries.get(g) else {
        return Ok(None);
    };
    let Defn::Function(clauses) = &entry.defn else {
        return Ok(None);
    };
    let (binders, _) = spine(&entry.ty);
    let n = binders.len();
    // which arguments are the telescope's is read off a call in the body of a clause of another
    // function, directly under that clause's telescope: the first bare occurrence of each of
    // the clause's variables (a scrutinee that is itself a clause variable comes after it)
    let mut short_call = false;
    let mut parent_call_short = false;
    // the parent clause's names, where its short call already gives its variables in order
    let mut short_in_order: Option<Vec<String>> = None;
    let mut telescope: Option<Vec<Option<usize>>> = None;
    let mut names: Vec<String> = Vec::new();
    // the parent clause's telescope, for what its variables' types mention
    let mut parent_tel: Vec<Binder> = Vec::new();
    // (users reads every place calls() reads, so an entry it leaves out has no call of g)
    for q in &users.in_order(lib, g) {
        let e = &lib.entries[q];
        let mut in_type = Vec::new();
        calls(&e.ty, g, 0, &mut in_type);
        short_call |= in_type.iter().any(|(args, _)| args.len() < n);
        let cs: &[Clause] = match &e.defn {
            Defn::Function(cs) => cs,
            _ => &[],
        };
        for c in cs {
            let mut found = Vec::new();
            clause_calls(c, g, 0, &mut found);
            short_call |= found.iter().any(|(args, _)| args.len() < n);
            if q == g || found.is_empty() || telescope.is_some() || !calls_back(lib, clauses, q) {
                continue;
            }
            let len = c.tel.len();
            for (args, depth) in &found {
                // (spine() cannot tell a result that is a function type from the with-function's
                // own binders, and the parent's call stops before them; if the call begins with
                // the clause's variables in order, only the clause's names can be wanted)
                if *depth == len && args.len() < n {
                    let in_order = args.len() >= len
                        && (0..len).all(|t| {
                            matches!(&*args[t].value, Term::Var(x, xs) if xs.is_empty() && *x == len - 1 - t)
                        });
                    if in_order {
                        short_in_order = Some(c.tel.iter().map(|b| b.name.clone()).collect());
                    } else {
                        parent_call_short = true;
                    }
                }
                if *depth != len || args.len() < n {
                    continue;
                }
                let mut seen = vec![false; len];
                let of: Vec<Option<usize>> = args[..n]
                    .iter()
                    .map(|a| match &*a.value {
                        Term::Var(x, xs) if xs.is_empty() && *x < len && !seen[len - 1 - x] => {
                            seen[len - 1 - x] = true;
                            Some(len - 1 - x)
                        }
                        _ => None,
                    })
                    .collect();
                if seen.iter().all(|s| *s) {
                    telescope = Some(of);
                    names = c.tel.iter().map(|b| b.name.clone()).collect();
                    parent_tel = c.tel.clone();
                    break;
                }
            }
        }
    }
    let Some(telescope) = telescope else {
        if parent_call_short {
            return Err(
                "its result is a function type, so its parent calls it with fewer arguments than it takes",
            );
        }
        // a function-typed result in the clause's order already: only the names can be wanted
        return Ok(short_in_order
            .filter(|names| names_afresh(clauses, names))
            .map(|names| Plan {
                binders: Permutation::new((0..n).collect()),
                telescope: names.len(),
                names,
                renames: true,
                own: Vec::new(),
            }));
    };
    if short_call {
        return Err("some call of it gives fewer arguments than it takes");
    }
    if clauses.iter().any(|c| c.pats.len() < n) {
        return Err("one of its clauses has fewer patterns than it takes arguments");
    }
    // (clause position t, g's binder j that stands for it); every position has one, so after
    // sorting first[t] is (t, j)
    let mut first: Vec<(usize, usize)> = telescope
        .iter()
        .enumerate()
        .filter_map(|(j, t)| t.map(|t| (t, j)))
        .collect();
    first.sort();
    let count = first.len();
    let own = stays_own(clauses, &binders, &parent_tel, &first);
    let order: Vec<usize> = (0..count)
        .filter(|t| !own[*t])
        .chain((0..count).filter(|t| own[*t]))
        .map(|t| first[t].1)
        .chain((0..n).filter(|j| telescope[*j].is_none()))
        .collect();
    let binders_in = Permutation::new(order);
    if binders_in.is_identity() {
        // already in the wanted order: all that can be wanted is the clause's names; a clause that
        // does not bind them by plain variables goes through too, so that the summary names the
        // function as it does a re-ordered one
        if !names_afresh(clauses, &names[..count]) && !matches_a_leading(clauses, count) {
            return Ok(None);
        }
    } else if !binders_in.allowed_by(|o| &*binders[o].0.value) {
        return Err(
            "the type of one of the clause's variables mentions a matched value ('with' abstracted it out of a later argument's type)",
        );
    }
    let renames = names_afresh(clauses, &names[..count.min(names.len())]);
    let (kept, own): (Vec<usize>, Vec<usize>) = (0..count).partition(|t| !own[*t]);
    let named = |ts: &[usize]| ts.iter().map(|t| names[*t].clone()).collect::<Vec<_>>();
    Ok(Some(Plan {
        binders: binders_in,
        telescope: kept.len(),
        names: named(&kept),
        renames,
        own: named(&own),
    }))
}

/// Which of the parent clause's variables stay g's own arguments, by clause position: those that
/// some clause of g does not bind by a plain variable, and those whose type (in g's type or in
/// the parent clause's telescope) mentions one that stays. 'first[t]' is (t, g's binder for
/// position t). All false where all would stay: g is then treated as if none did, and stays a hole.
fn stays_own(
    clauses: &[Clause],
    binders: &[PiBinder],
    parent_tel: &[Binder],
    first: &[(usize, usize)],
) -> Vec<bool> {
    let count = first.len();
    let mut own: Vec<bool> = first
        .iter()
        .map(|(_, j)| {
            clauses
                .iter()
                .any(|c| !matches!(c.pats[*j].value, Pattern::Var(_)))
        })
        .collect();
    if !own.iter().any(|o| *o) {
        return own;
    }
    loop {
        let mut grew = false;
        for t2 in 0..count {
            if own[t2] {
                continue;
            }
            let j2 = first[t2].1;
            let mentions_one = (0..count).any(|t| {
                let j = first[t].1;
                own[t]
                    && ((j < j2 && binders[j2].0.value.mentions(j2 - 1 - j))
                        || (t < t2
                            && parent_tel
                                .get(t2)
                                .is_some_and(|b| b.ty.mentions(t2 - 1 - t))))
            });
            if mentions_one {
                own[t2] = true;
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }
    if own.iter().all(|o| *o) {
        return vec![false; count];
    }
    own
}

/// Does some clause have something other than a variable among its first 'count' patterns?
fn matches_a_leading(clauses: &[Clause], count: usize) -> bool {
    clauses.iter().any(|c| {
        c.pats
            .iter()
            .take(count)
            .any(|p| !matches!(p.value, Pattern::Var(_)))
    })
}

/// Does some clause bind one of its leading variables under another name than 'names' has for
/// that position (a with-clause may name the parent clause's variables afresh)?
fn names_afresh(clauses: &[Clause], names: &[String]) -> bool {
    clauses.iter().any(|c| {
        (0..names.len().min(c.pats.len())).any(|t| match &c.pats[t].value {
            Pattern::Var(x) => c
                .tel
                .len()
                .checked_sub(1 + x)
                .is_some_and(|at| c.tel[at].name != names[t]),
            _ => false,
        })
    })
}

/// Every definition that a clause applies or names (in its telescope's types, its dot patterns
/// and its body).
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
            Term::PatLam(clauses, xs) => {
                clauses.iter().for_each(|c| heads_of_clause(c, out));
                args(xs, out);
            }
            Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => term(l, out),
            Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
        }
    }
    fn pattern(p: &Pattern, out: &mut HashSet<QName>) {
        match p {
            Pattern::Dot(t) => term(t, out),
            Pattern::Con(_, ps) => ps.iter().for_each(|a| pattern(&a.value, out)),
            _ => {}
        }
    }
    c.tel.iter().for_each(|b| term(&b.ty, out));
    c.pats.iter().for_each(|p| pattern(&p.value, out));
    if let Some(b) = &c.body {
        term(b, out);
    }
}

/// The definitions that the clauses of the function q mention (none for anything else).
fn heads(lib: &Library, q: &QName) -> HashSet<QName> {
    let mut out = HashSet::new();
    if let Some(Defn::Function(cs)) = lib.entries.get(q).map(|e| &e.defn) {
        cs.iter().for_each(|c| heads_of_clause(c, &mut out));
    }
    out
}

/// Do the with-function's clauses reach 'parent', the function whose clause calls it: directly, or
/// through with-functions ('f' calls with-1, with-1 calls with-2, with-2 calls 'f': with-1 calls
/// 'f' back)? Where 'parent' is itself a with-function the walk may also pass one function that
/// is not one (with-2 never calls its caller with-1: it calls 'f', whose clause calls with-1).
fn calls_back(lib: &Library, clauses: &[Clause], parent: &QName) -> bool {
    let mut called = HashSet::new();
    clauses.iter().for_each(|c| heads_of_clause(c, &mut called));
    if called.contains(parent) {
        return true;
    }
    let may_pass_one = is_with_function(parent);
    let step = |q: QName, passed: bool| match (is_with_function(&q), passed, may_pass_one) {
        (true, _, _) => Some((q, passed)),
        (false, false, true) => Some((q, true)),
        _ => None,
    };
    // reached: (a function, whether the walk to it has passed a function that is no with-function)
    let mut reached: Vec<(QName, bool)> =
        called.into_iter().filter_map(|q| step(q, false)).collect();
    let mut next = 0;
    while next < reached.len() {
        let (at, passed) = reached[next].clone();
        next += 1;
        let found = heads(lib, &at);
        if found.contains(parent) {
            return true;
        }
        for q in found {
            if let Some(state) = step(q, passed)
                && !reached.contains(&state)
            {
                reached.push(state);
            }
        }
    }
    false
}

/// 'withs' with every with-function after the with-functions whose clauses mention it (a 'with'
/// nested in a with-clause comes after the outer one); those that no other one mentions keep their
/// order among themselves.
fn callers_first(lib: &Library, withs: Vec<QName>) -> Vec<QName> {
    // (one walk of each: which of the others it mentions)
    let mentioned: Vec<HashSet<QName>> = withs.iter().map(|h| heads(lib, h)).collect();
    let mut left: Vec<usize> = (0..withs.len()).collect();
    let mut out: Vec<QName> = Vec::new();
    while !left.is_empty() {
        // ready: no with-function still waiting mentions it (the first one, if they form a circle)
        let at = left
            .iter()
            .position(|g| {
                !left
                    .iter()
                    .any(|h| h != g && mentioned[*h].contains(&withs[*g]))
            })
            .unwrap_or(0);
        out.push(withs[left.remove(at)].clone());
    }
    out
}

fn permuted<T: Clone>(items: &[T], order: &[usize]) -> Vec<T> {
    let mut out: Vec<T> = order.iter().map(|o| items[*o].clone()).collect();
    out.extend(items[order.len()..].iter().cloned());
    out
}

/// 't' with the arguments of every call of 'g' in the new order.
fn reordered(t: &Term, g: &QName, order: &[usize]) -> Term {
    let go = |t: &Term| reordered(t, g, order);
    let args = |xs: &Args| -> Args {
        xs.iter()
            .map(|a| Arg {
                info: a.info,
                value: Rc::new(go(&a.value)),
            })
            .collect()
    };
    match t {
        Term::Def(f, xs) if f == g => Term::Def(f.clone(), permuted(&args(xs), order)),
        Term::Def(f, xs) => Term::Def(f.clone(), args(xs)),
        Term::Var(x, xs) => Term::Var(*x, args(xs)),
        Term::Con(c, xs) => Term::Con(c.clone(), args(xs)),
        Term::Meta(m, xs) => Term::Meta(m.clone(), args(xs)),
        Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(go(b))),
        Term::Pi(a, x, b) => Term::Pi(
            Arg {
                info: a.info,
                value: Rc::new(go(&a.value)),
            },
            x.clone(),
            Rc::new(go(b)),
        ),
        Term::PatLam(clauses, xs) => Term::PatLam(
            clauses
                .iter()
                .map(|c| reordered_clause(c, g, order))
                .collect(),
            args(xs),
        ),
        Term::Sort(crate::syntax::Sort::Set(l)) => {
            Term::Sort(crate::syntax::Sort::Set(Rc::new(go(l))))
        }
        Term::Sort(crate::syntax::Sort::Prop(l)) => {
            Term::Sort(crate::syntax::Sort::Prop(Rc::new(go(l))))
        }
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
    }
}

fn reordered_clause(c: &Clause, g: &QName, order: &[usize]) -> Clause {
    fn pattern(p: &Pattern, g: &QName, order: &[usize]) -> Pattern {
        match p {
            Pattern::Dot(t) => Pattern::Dot(Rc::new(reordered(t, g, order))),
            Pattern::Con(c, ps) => Pattern::Con(
                c.clone(),
                ps.iter()
                    .map(|a| Arg {
                        info: a.info,
                        value: pattern(&a.value, g, order),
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
            .map(|b| Binder {
                name: b.name.clone(),
                ty: Rc::new(reordered(&b.ty, g, order)),
            })
            .collect(),
        pats: c
            .pats
            .iter()
            .map(|a| Arg {
                info: a.info,
                value: pattern(&a.value, g, order),
            })
            .collect(),
        body: c.body.as_ref().map(|b| Rc::new(reordered(b, g, order))),
    }
}

/// Returns 'c' with its telescope re-ordered: first the entries that its first 'n' patterns
/// bind, in the patterns' order, then the rest. Agda orders a clause's telescope by its patterns
/// from left to right, and the scrutinee's pattern stood in the middle; a lifted helper's
/// clause starts with the parent clause's telescope. None: the first n patterns are not distinct
/// variables, or the entries' types do not allow the order.
fn telescope_first(c: &Clause, n: usize) -> Option<Clause> {
    let len = c.tel.len();
    let mut order: Vec<usize> = Vec::new();
    for p in c.pats.iter().take(n) {
        let Pattern::Var(x) = p.value else {
            return None;
        };
        let at = len.checked_sub(1 + x)?;
        if order.contains(&at) {
            return None;
        }
        order.push(at);
    }
    if order.len() < n {
        return None;
    }
    let rest: Vec<usize> = (0..len).filter(|at| !order.contains(at)).collect();
    order.extend(rest);
    let entries = Permutation::new(order);
    if !entries.allowed_by(|o| &*c.tel[o].ty) {
        return None;
    }
    let under_all = |t: &Term| entries.moved(t, len, len);
    fn pattern(
        p: &Pattern,
        len: usize,
        new_pos: &[usize],
        under_all: &dyn Fn(&Term) -> Option<Term>,
    ) -> Option<Pattern> {
        let index = |x: usize| match len.checked_sub(1 + x) {
            Some(at) => len - 1 - new_pos[at],
            None => x,
        };
        Some(match p {
            Pattern::Var(x) => Pattern::Var(index(*x)),
            Pattern::Absurd(x) => Pattern::Absurd(index(*x)),
            Pattern::Dot(t) => Pattern::Dot(Rc::new(under_all(t)?)),
            Pattern::Con(k, ps) => Pattern::Con(
                k.clone(),
                ps.iter()
                    .map(|a| {
                        Some(Arg {
                            info: a.info,
                            value: pattern(&a.value, len, new_pos, under_all)?,
                        })
                    })
                    .collect::<Option<_>>()?,
            ),
            Pattern::Lit(_) | Pattern::Proj(_) => p.clone(),
        })
    }
    Some(Clause {
        tel: entries
            .order
            .iter()
            .enumerate()
            .map(|(i, o)| {
                Some(Binder {
                    name: c.tel[*o].name.clone(),
                    ty: Rc::new(entries.moved(&c.tel[*o].ty, *o, i)?),
                })
            })
            .collect::<Option<_>>()?,
        pats: c
            .pats
            .iter()
            .map(|a| {
                Some(Arg {
                    info: a.info,
                    value: pattern(&a.value, len, &entries.new_pos, &under_all)?,
                })
            })
            .collect::<Option<_>>()?,
        body: match &c.body {
            Some(b) => Some(Rc::new(under_all(b)?)),
            None => None,
        },
    })
}

/// Puts g into the planned order everywhere, or leaves the library untouched and says why.
/// Ok(false): done, but a clause of g could not take the parent clause's telescope first (its
/// leading patterns are not distinct variables, or its entries' types do not allow the
/// order).
fn apply(lib: &mut Library, users: &Users, g: &QName, plan: &Plan) -> Result<bool, &'static str> {
    // A clause of g with the parent clause's variables first in its telescope, under the
    // parent's names. A clause that cannot take that is returned as it is and clears
    // every_clause.
    let mut every_clause = true;
    let mut named = |c: Clause| match telescope_first(&c, plan.telescope) {
        Some(mut first) => {
            for (entry, name) in first.tel.iter_mut().zip(&plan.names) {
                entry.name = name.clone();
            }
            first
        }
        None => {
            every_clause = false;
            c
        }
    };
    if plan.binders.is_identity() {
        // nothing moves: only g's clauses get the names
        let e = lib
            .entries
            .get_mut(g)
            .expect("the with-function has its entry");
        let Defn::Function(clauses) = &mut e.defn else {
            return Err("it is not a function");
        };
        *clauses = clauses.iter().cloned().map(&mut named).collect();
        return Ok(every_clause);
    }
    let order = &plan.binders.order;
    let n = order.len();
    // g's own type and patterns in the new order, worked out before anything is written
    let entry = &lib.entries[g];
    let (binders, result) = spine(&entry.ty);
    const MENTIONS: &str =
        "the type of one of its arguments mentions a matched value inside a pattern-matching λ";
    let mut ty = plan.binders.moved(result, n, n).ok_or(MENTIONS)?;
    for i in (0..n).rev() {
        let o = order[i];
        let (dom, x) = &binders[o];
        ty = Term::Pi(
            Arg {
                info: dom.info,
                value: Rc::new(plan.binders.moved(&dom.value, o, i).ok_or(MENTIONS)?),
            },
            x.clone(),
            Rc::new(ty),
        );
    }
    let ty = reordered(&ty, g, order);
    let Defn::Function(clauses) = &entry.defn else {
        return Err("it is not a function");
    };
    let clauses: Vec<Clause> = clauses
        .iter()
        .map(|c| {
            let mut c = reordered_clause(c, g, order);
            c.pats = permuted(&c.pats, order);
            named(c)
        })
        .collect();
    for q in users.in_order(lib, g) {
        if q == *g {
            continue;
        }
        let e = lib
            .entries
            .get_mut(&q)
            .expect("every name of the order has its entry");
        e.ty = Rc::new(reordered(&e.ty, g, order));
        if let Defn::Function(cs) = &mut e.defn {
            *cs = cs.iter().map(|c| reordered_clause(c, g, order)).collect();
        }
    }
    let e = lib
        .entries
        .get_mut(g)
        .expect("the with-function has its entry");
    e.ty = Rc::new(ty);
    e.defn = Defn::Function(clauses);
    Ok(every_clause)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_term_moves_with_its_binders() {
        // binders A B C in that order become A C B: under all three, B (index 1) and C (index
        // 0) swap, A (index 2) and the outer variable (index 3) stay
        let p = Permutation::new(vec![0, 2, 1]);
        let var = |x| Term::Var(x, Vec::new());
        for (old, new) in [(0, 1), (1, 0), (2, 2), (3, 3)] {
            assert_eq!(p.moved(&var(old), 3, 3), Some(var(new)), "{old}");
        }
        // C's own type stood under A B and now stands under A alone: A, index 1 there, is
        // index 0 here, the outer variable, index 2 there, is index 1 here, and B cannot be
        // mentioned
        assert_eq!(p.moved(&var(1), 2, 1), Some(var(0)));
        assert_eq!(p.moved(&var(2), 2, 1), Some(var(1)));
        assert_eq!(p.moved(&var(0), 2, 1), None);
        // under a binder of the term's own the cutoff moves with it
        let lam = |b| Term::Lam(crate::syntax::Visibility::Visible, "x".into(), Rc::new(b));
        assert_eq!(p.moved(&lam(var(1)), 3, 3), Some(lam(var(2))));
        let mentions_b = Term::Var(0, Vec::new());
        assert!(!p.allowed_by(|o| if o == 2 { &mentions_b } else { &Term::Unknown }));
    }

    /// The fixture's dump: filterMap and its with-36, countZ and its with-68, countZ' and its
    /// with-94, downZ and its with-114.
    const WITH_HELPER: &str = include_str!("../fixtures/slips/dumps/WithHelper.dump");

    #[test]
    fn a_with_function_takes_its_clause_s_variables_first_or_says_why_not() {
        let named = |lib: &Library, last: &str| {
            lib.order
                .iter()
                .find(|q| q.text.ends_with(last))
                .cloned()
                .expect("the fixture's with-function")
        };
        let mut lib = Library::parse(WITH_HELPER).unwrap();
        // filterMap's, as Agda has it: A B f a w as, called 'with-36 A B f a (f a) as'
        let g = named(&lib, ".with-36");
        let p = plan(&lib, &Users::of_library(&lib), &g)
            .unwrap()
            .expect("a plan");
        assert_eq!(p.binders.order, [0, 1, 2, 3, 5, 4]);
        assert_eq!(p.telescope, 5);
        // countZ's: the scrutinee does not need the accumulator, so Agda has x w acc xs for the
        // clause's acc x xs
        let h = named(&lib, ".with-68");
        let p = plan(&lib, &Users::of_library(&lib), &h)
            .unwrap()
            .expect("a plan");
        assert_eq!(p.binders.order, [2, 0, 3, 1]);
        assert_eq!(p.telescope, 3);
        let report = reorder(&mut lib);
        // (countZ''s with-94 is the third; downZ's with-114 is in the clause's order already and
        // only gets its parent clause's name for the variable)
        assert_eq!(report.moved.len(), 3);
        assert_eq!(report.renamed.len(), 1);
        assert!(report.moved.contains(&g) && report.moved.contains(&h));
        assert!(report.halfway.is_empty() && report.declined.is_empty());
        let binder_names = |lib: &Library, q: &QName| -> Vec<String> {
            spine(&lib.entries[q].ty)
                .0
                .into_iter()
                .map(|(_, x)| x)
                .collect()
        };
        assert_eq!(binder_names(&lib, &g), ["A", "B", "f", "a", "as", "w"]);
        assert_eq!(binder_names(&lib, &h), ["acc", "x", "xs", "w"]);
        // where the type of 'as' mentioned the matched value, filterMap's would be left alone,
        // with the reason
        let abstracted = WITH_HELPER.replacen(
            r#"(pi vrw "as" (def ["WithHelper.List" 14 2773595166618115976] (arg vrw (var 4)))"#,
            r#"(pi vrw "as" (def ["WithHelper.List" 14 2773595166618115976] (arg vrw (var 0)))"#,
            1,
        );
        assert_ne!(abstracted, WITH_HELPER);
        let mut lib = Library::parse(&abstracted).unwrap();
        let report = reorder(&mut lib);
        assert_eq!(report.moved.len(), 2);
        assert!(report.moved.contains(&h) && !report.moved.contains(&g));
        assert_eq!(report.declined.len(), 1);
        assert_eq!(report.declined[0].0, g);
        assert!(report.declined[0].1.contains("abstracted it out of"));
        // where a with-clause of countZ's matched on the parent's 'x' (a constructor pattern in
        // place of the variable), 'x' would stay the with-function's own, after 'acc' and 'xs'
        let matched = WITH_HELPER.replacen(
            r#"(pats (arg vrw (pvar 2)) (arg vrw (pcon ["Base.Bool.true""#,
            r#"(pats (arg vrw (pcon ["Base.ℕ.zero" 4 11325685553391049916])) (arg vrw (pcon ["Base.Bool.true""#,
            1,
        );
        assert_ne!(matched, WITH_HELPER);
        let mut lib = Library::parse(&matched).unwrap();
        let p = plan(&lib, &Users::of_library(&lib), &h)
            .unwrap()
            .expect("a plan");
        assert_eq!(p.binders.order, [2, 3, 0, 1]);
        assert_eq!(
            (p.telescope, p.names.as_slice()),
            (2, &["acc".to_string(), "xs".to_string()][..])
        );
        let report = reorder(&mut lib);
        assert!(report.halfway.is_empty(), "{:?}", report.halfway);
        assert_eq!(report.partly, vec![(h.clone(), vec!["x".to_string()])]);
        assert_eq!(binder_names(&lib, &h), ["acc", "xs", "x", "w"]);
        // where that with-clause matched on 'acc' too and determined 'xs', nothing would be left
        // to take from the clause: re-ordered all the same, and named as one that stays a hole
        let zero = r#"(pcon ["Base.ℕ.zero" 4 11325685553391049916])"#;
        let all_matched = WITH_HELPER.replacen(
            r#"(pats (arg vrw (pvar 2)) (arg vrw (pcon ["Base.Bool.true" 12 11325685553391049916])) (arg vrw (pvar 1)) (arg vrw (pvar 0)))"#,
            &format!(
                r#"(pats (arg vrw {zero}) (arg vrw (pcon ["Base.Bool.true" 12 11325685553391049916])) (arg vrw {zero}) (arg vrw (pdot (var 0))))"#
            ),
            1,
        );
        assert_ne!(all_matched, WITH_HELPER);
        let mut lib = Library::parse(&all_matched).unwrap();
        let report = reorder(&mut lib);
        assert_eq!(report.halfway.as_slice(), std::slice::from_ref(&h));
        assert!(report.partly.is_empty(), "{:?}", report.partly);
    }

    /// The fixture's dump: six functions with a 'with' nested in a with-clause.
    const WITH_NESTED: &str = include_str!("../fixtures/slips/dumps/WithNested.dump");

    #[test]
    fn a_with_nested_in_a_with_clause_takes_the_outer_clause_s_variables_first() {
        let mut lib = Library::parse(WITH_NESTED).unwrap();
        let named = |lib: &Library, last: &str| {
            lib.order
                .iter()
                .find(|q| q.text.ends_with(last))
                .cloned()
                .expect("the fixture's with-function")
        };
        let binder_names = |lib: &Library, q: &QName| -> Vec<String> {
            spine(&lib.entries[q].ty)
                .0
                .into_iter()
                .map(|(_, x)| x)
                .collect()
        };
        // 'step': with-102 is the outer function, with-120 the one nested in its 'some k' clause
        let (outer, inner) = (named(&lib, ".with-102"), named(&lib, ".with-120"));
        let order = callers_first(&lib, vec![inner.clone(), outer.clone()]);
        assert_eq!(order, [outer.clone(), inner.clone()]);
        // with-120 calls 'step', never with-102, and still counts as calling with-102 back; in the
        // function named 'inner', with-248 (outer) calls it only through with-268 (nested)
        let clauses = |lib: &Library, q: &QName| match &lib.entries[q].defn {
            Defn::Function(cs) => cs.clone(),
            _ => Vec::new(),
        };
        assert!(calls_back(&lib, &clauses(&lib, &inner), &outer));
        let (f, w248) = (named(&lib, "WithNested.inner"), named(&lib, ".with-248"));
        assert!(calls_back(&lib, &clauses(&lib, &w248), &f));
        // 'only3': of these functions the middle with-378 calls only the innermost with-402, and
        // still reaches its caller with-354: through with-402 and 'only3'
        let (w354, w378) = (named(&lib, ".with-354"), named(&lib, ".with-378"));
        assert!(calls_back(&lib, &clauses(&lib, &w378), &w354));
        // another function's with-function is not called back
        assert!(!calls_back(&lib, &clauses(&lib, &inner), &w248));
        let report = reorder(&mut lib);
        assert!(
            report.halfway.is_empty() && report.declined.is_empty() && report.partly.is_empty(),
            "halfway {:?}, declined {:?}, partly {:?}",
            report.halfway,
            report.declined,
            report.partly
        );
        // the variables l r a of the clause of 'step', then k, which the outer with-clause binds,
        // then the matched value
        assert_eq!(binder_names(&lib, &inner), ["l", "r", "a", "k", "w"]);
        assert_eq!(binder_names(&lib, &outer), ["l", "r", "a", "w"]);
        // 'inner' and 'only3': every level takes the clause's variables first
        for last in [".with-248", ".with-268"] {
            assert_eq!(
                binder_names(&lib, &named(&lib, last)),
                ["l", "r", "a", "b", "w"]
            );
        }
        for last in [".with-354", ".with-378", ".with-402"] {
            assert_eq!(
                binder_names(&lib, &named(&lib, last)),
                ["l", "r", "a", "b", "c", "w"]
            );
        }
    }

    #[test]
    fn a_variable_stays_the_with_function_s_own_with_all_that_mention_it() {
        const INFO: crate::syntax::ArgInfo = crate::syntax::ArgInfo {
            visibility: crate::syntax::Visibility::Visible,
            relevant: true,
            omega: true,
        };
        let var = |x| Term::Var(x, Vec::new());
        let nat = || {
            Term::Def(
                QName {
                    text: "N".into(),
                    idx: 1,
                    module_hash: 1,
                },
                Vec::new(),
            )
        };
        let arg = |t: Term| Arg {
            info: INFO,
            value: Rc::new(t),
        };
        // n : N, i : N, d : N, h : P i (h's type mentions i, index 1 under n i d)
        let p_of = |x| {
            Term::Def(
                QName {
                    text: "P".into(),
                    idx: 2,
                    module_hash: 1,
                },
                vec![arg(var(x))],
            )
        };
        let binders: Vec<PiBinder> = vec![
            (arg(nat()), "n".into()),
            (arg(nat()), "i".into()),
            (arg(nat()), "d".into()),
            (arg(p_of(1)), "h".into()),
        ];
        let tel: Vec<Binder> = binders
            .iter()
            .map(|(a, x)| Binder {
                name: x.clone(),
                ty: a.value.clone(),
            })
            .collect();
        let first: Vec<(usize, usize)> = (0..4).map(|t| (t, t)).collect();
        let clause = |pats: Vec<Pattern>| Clause {
            tel: Vec::new(),
            pats: pats
                .into_iter()
                .map(|p| Arg {
                    info: INFO,
                    value: p,
                })
                .collect(),
            body: None,
        };
        let plain = clause(vec![
            Pattern::Var(3),
            Pattern::Var(2),
            Pattern::Var(1),
            Pattern::Var(0),
        ]);
        // a clause that determines i: i stays, and h with it; n and d are taken from the clause
        let dot_i = clause(vec![
            Pattern::Var(2),
            Pattern::Dot(Rc::new(var(2))),
            Pattern::Var(1),
            Pattern::Var(0),
        ]);
        assert_eq!(
            stays_own(&[plain.clone(), dot_i], &binders, &tel, &first),
            [false, true, false, true]
        );
        assert_eq!(
            stays_own(std::slice::from_ref(&plain), &binders, &tel, &first),
            [false; 4]
        );
        // h follows i whether i is mentioned in g's type alone or in the clause's telescope alone
        let no_tel: Vec<Binder> = Vec::new();
        let plain_binders: Vec<PiBinder> = binders
            .iter()
            .map(|(_, x)| (arg(nat()), x.clone()))
            .collect();
        let dot_i2 = clause(vec![
            Pattern::Var(2),
            Pattern::Dot(Rc::new(var(2))),
            Pattern::Var(1),
            Pattern::Var(0),
        ]);
        for (bs, tl) in [(&binders, &no_tel), (&plain_binders, &tel)] {
            assert_eq!(
                stays_own(std::slice::from_ref(&dot_i2), bs, tl, &first),
                [false, true, false, true]
            );
        }
        assert_eq!(
            stays_own(
                std::slice::from_ref(&dot_i2),
                &plain_binders,
                &no_tel,
                &first
            ),
            [false, true, false, false]
        );
        // one that determines n, on which nothing depends: n alone stays
        let dot_n = clause(vec![
            Pattern::Dot(Rc::new(var(2))),
            Pattern::Var(2),
            Pattern::Var(1),
            Pattern::Var(0),
        ]);
        assert_eq!(
            stays_own(&[plain, dot_n.clone()], &binders, &tel, &first),
            [true, false, false, false]
        );
        // where every variable would stay there is nothing to take: all false, and the caller
        // names the function as one that stays a hole
        let all: Vec<PiBinder> = vec![(arg(nat()), "n".into()), (arg(p_of(0)), "h".into())];
        let all_tel: Vec<Binder> = all
            .iter()
            .map(|(a, x)| Binder {
                name: x.clone(),
                ty: a.value.clone(),
            })
            .collect();
        let dot_first = clause(vec![Pattern::Dot(Rc::new(var(0))), Pattern::Var(0)]);
        assert_eq!(
            stays_own(&[dot_first], &all, &all_tel, &[(0, 0), (1, 1)]),
            [false, false]
        );
    }
}
