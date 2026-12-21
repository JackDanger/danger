// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A helper's calls of its parent, made in the parent's clause and passed in.
//!
//! antt has no recursion through a helper: a function's recursive calls stand in its own clauses.
//! Agda lifts a clause's 'where' definitions and its 'with' to functions of their own, which may
//! call the function they came from (their parent p). This pass takes each such call out of the
//! helper g. The call's text stays as Agda has it; the variables in it that g binds itself
//! (g's OWN variables) are abstracted; g gets one more argument, which stands where the call
//! stood; whoever mentions g supplies the call:
//!
//!     p (c y) a = g y a e                      p (c y) a = g y a (λ v. p y v) e
//!     g y a (d v) = … p y v …       becomes    g y a rec (d v) = … rec v …
//!
//! The new arguments stand after the arguments that every clause of g binds by plain variables and
//! every mention of g supplies (its first q). Those are not abstracted: the supplied call has the
//! mention's own arguments in their places. 'rec' has the call's type, which is the parent's type
//! at the call's arguments, under a Π for each own variable, with the type that g's clause
//! declares for it.
//!
//! A call supplied inside ANOTHER helper is a call of the parent there, so the helpers are done
//! callee first, and every call ends in a clause of the parent. A call in g's TYPE is taken out
//! likewise. Two kinds of helper go altogether: one that only names a call ('ih = p y') is replaced
//! by the call, and a plain 'with' is matched where its function was called (match_in_place).
//! Afterward no helper mentions the parent, and each is printed like any other lifted helper: at
//! the top level, before the parent.
//!
//! As designed the rewrite is β-expansion, which changes no value; pass_in checks that of each
//! clause it rewrites. Whether a supplied call is structural is antt's to say. Where the pass
//! cannot state a type it leaves the whole group as it was, which the emitter prints as holes with
//! the reason given here.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use crate::emit::Library;
use crate::lift::{map_term, spine};
use crate::lifted::{clauses_of, placed_in_where_of, plain_prefix, unfold_name};
use crate::syntax::{
    Arg, ArgInfo, Binder, Clause, Defn, Entry, Pattern, QName, Term, Visibility, db,
};
use crate::users::Users;

type Args = [Arg<Rc<Term>>];

/// What the pass did, for emit-summary.txt.
#[derive(Debug, Default)]
pub struct Report {
    /// a helper and how many arguments it was given
    pub passed: Vec<(QName, usize)>,
    /// a helper that only named a call of its parent, now written out where it was named
    pub written_out: Vec<QName>,
    /// a with-function whose match is now written in the clause that has the 'with'
    pub matched_in_place: Vec<QName>,
    /// a parent whose helpers call it and were left as they are, and why
    pub declined: Vec<(QName, String)>,
}

impl Report {
    pub fn lines(&self) -> Vec<String> {
        let mut out = Vec::new();
        if !self.passed.is_empty() {
            let names: Vec<String> = (self.passed.iter())
                .map(|(g, n)| format!("{} ({n})", g.text))
                .collect();
            out.push(format!(
                "where- and with-functions that called the function they belong to: antt has no recursion through a helper, so each such call is now made in that function's own clause and passed to the helper as an extra argument ('rec', or 'rec1', 'rec2', … where there are several; primed where the helper has an argument of that name), a function of the helper's own variables that the call mentions. Their argument lists differ from Agda's. In parentheses, the number of extra arguments: {}",
                names.join(", ")
            ));
        }
        if !self.written_out.is_empty() {
            let names: Vec<&str> = self.written_out.iter().map(|g| &*g.text).collect();
            out.push(format!(
                "where-definitions that only named a recursive call, and are gone: the call is written wherever the name stood: {}",
                names.join(", ")
            ));
        }
        if !self.matched_in_place.is_empty() {
            let names: Vec<&str> = self.matched_in_place.iter().map(|g| &*g.text).collect();
            out.push(format!(
                "with-functions that called the function they belong to, and are gone: the match on the one value is written as 'elim e [ … ]' in the clause that has the 'with', and the calls stand in its cases: {}",
                names.join(", ")
            ));
        }
        for (p, why) in &self.declined {
            out.push(format!(
                "{} is called by its own where- or with-functions, and a call could not be moved into its clause, so the group stays holes (fill them by hand in an override, or change the Agda so that the call stands in the function's own clause): {why}",
                p.text
            ));
        }
        out
    }
}

const VISIBLE: ArgInfo = ArgInfo {
    visibility: Visibility::Visible,
    relevant: true,
    omega: true,
};

/// What was overwritten, so that a group that cannot be finished is put back whole.
#[derive(Default)]
struct Saved {
    entries: Vec<(QName, Option<Entry>)>,
    order: Option<Vec<QName>>,
}

impl Saved {
    fn write(&mut self, lib: &mut Library, users: &mut Users, q: &QName, e: Option<Entry>) {
        let old = match e {
            Some(e) => lib.entries.insert(q.clone(), e),
            None => {
                self.order.get_or_insert_with(|| lib.order.clone());
                lib.order.retain(|o| o != q);
                lib.entries.remove(q)
            }
        };
        self.entries.push((q.clone(), old));
        users.refresh(lib, q);
    }

    fn put_back(self, lib: &mut Library, users: &mut Users) {
        if let Some(order) = self.order {
            lib.order = order;
        }
        for (q, old) in self.entries.into_iter().rev() {
            match old {
                Some(e) => lib.entries.insert(q.clone(), e),
                None => lib.entries.remove(&q),
            };
            users.refresh(lib, &q);
        }
    }
}

pub fn apply(lib: &mut Library, overridden: &dyn Fn(&QName) -> bool) -> Report {
    let mut report = Report::default();
    let mut users = Users::of_library(lib);
    for p in lib.order.clone() {
        if clauses_of(lib, &p).is_none() {
            continue;
        }
        let helpers = helpers_of(lib, &users, &p);
        if !helpers.iter().any(|h| users.mentions(h, &p)) {
            continue;
        }
        if overridden(&p) || helpers.iter().any(overridden) {
            continue;
        }
        // A type that is read off (past_the_record) can be poorer than the one that serves without
        // it: it may mention a variable that has no type, or hold what Agda left out. So a group is
        // first done without reading off, and only one that would stay holes is done again with it.
        let (passed, written) = (report.passed.len(), report.written_out.len());
        let matched = report.matched_in_place.len();
        let mut declined = None;
        for read_off in [false, true] {
            let mut saved = Saved::default();
            declined = group(
                lib,
                &mut users,
                &mut saved,
                &p,
                &helpers,
                read_off,
                &mut report,
            )
            .err();
            if declined.is_none() {
                break;
            }
            saved.put_back(lib, &mut users);
            report.passed.truncate(passed);
            report.written_out.truncate(written);
            report.matched_in_place.truncate(matched);
        }
        report.declined.extend(declined.map(|why| (p, why)));
    }
    report
}

/// The where- and with-functions that p's clauses reach through such functions alone and that lead
/// back to p, in the library's order. They are told by their names and by who mentions them.
fn helpers_of(lib: &Library, users: &Users, p: &QName) -> Vec<QName> {
    let mut found: HashSet<QName> = HashSet::new();
    let mut todo = vec![p.clone()];
    while let Some(f) = todo.pop() {
        for h in users.mentioned_by(&f) {
            let helper = crate::withs::is_with_function(h)
                || placed_in_where_of(h, p)
                || placed_in_where_of(h, &f);
            if helper && h != p && clauses_of(lib, h).is_some() && found.insert(h.clone()) {
                todo.push(h.clone());
            }
        }
    }
    // A where-helper is private to its clause. One that something else mentions is a public
    // definition of an anonymous module, whose argument list is not the converter's to change.
    loop {
        let public = (found.iter())
            .find(|h| {
                !crate::withs::is_with_function(h)
                    && users
                        .any_order(h)
                        .iter()
                        .any(|f| f != p && !found.contains(f))
            })
            .cloned();
        match public {
            Some(h) => found.remove(&h),
            None => break,
        };
    }
    // Only those that lead back to p matter; another may call itself as it likes.
    let mut back: HashSet<QName> = HashSet::new();
    while let Some(h) = (found.iter())
        .find(|h| {
            !back.contains(*h)
                && (users.mentions(h, p) || back.iter().any(|k| users.mentions(h, k)))
        })
        .cloned()
    {
        back.insert(h);
    }
    (lib.order.iter())
        .filter(|q| back.contains(*q))
        .cloned()
        .collect()
}

fn group(
    lib: &mut Library,
    users: &mut Users,
    saved: &mut Saved,
    p: &QName,
    helpers: &[QName],
    read_off: bool,
    report: &mut Report,
) -> Result<(), String> {
    // A later field's helper may name an earlier field as 'p ā .f', and its type may check only
    // because that field computes. A passed argument does not compute, so where p's own clause
    // gives the field, 'p x̄ .f = e', the field is replaced by its definition.
    for h in helpers {
        let given = |t: &Term| {
            map_term(t, 0, &|t, _| {
                let Term::Def(f, xs) = t else { return None };
                let crate::syntax::Principal::At(k) = lib.entries.get(f)?.principal else {
                    return None;
                };
                let Term::Def(q, args) = &*xs.get(k)?.value else {
                    return None;
                };
                let own = (clauses_of(lib, p)?.iter()).find(|c| {
                    c.pats.len() == args.len() + 1
                        && matches!(&c.pats[args.len()].value, Pattern::Proj(g) if g == f)
                })?;
                let mut sigma: Vec<Option<Rc<Term>>> = vec![None; own.tel.len()];
                for (pat, a) in own.pats.iter().zip(args) {
                    let Pattern::Var(x) = pat.value else {
                        return None;
                    };
                    sigma[x] = Some(a.value.clone());
                }
                let sigma: Vec<Rc<Term>> = sigma.into_iter().collect::<Option<_>>()?;
                let body = db::subst(own.body.as_ref()?, 0, &sigma);
                (q == p).then(|| db::apply(&body, &xs[k + 1..]))
            })
        };
        let e = map_entry(&lib.entries[h], &given);
        if !same_entry(&e, &lib.entries[h]) {
            saved.write(lib, users, h, Some(e));
        }
    }
    // A plain 'with': the match is written where the with-function was called, if that is in the
    // parent's clause or in a case of such a match (what stays a helper gets no call in a match).
    let inner_first = callee_first(users, helpers)?;
    let mut in_place: Vec<QName> = Vec::new();
    for h in inner_first.iter().rev() {
        if let [user] = users.in_order(lib, h).as_slice()
            && (user == p || in_place.contains(user))
            && plain_with(lib, h)
        {
            in_place.push(h.clone());
        }
    }
    let mut gone: Vec<QName> = Vec::new();
    for h in inner_first {
        // (one that leads to no call of the parent stays as it is)
        if in_place.contains(&h) && users.mentions(&h, p) && match_in_place(lib, users, saved, &h) {
            gone.push(h);
        }
    }
    let helpers: Vec<QName> = (helpers.iter())
        .filter(|h| !gone.contains(h))
        .cloned()
        .collect();
    report.matched_in_place.extend(gone);
    // a helper that only names a call
    let mut left: Vec<QName> = Vec::new();
    for h in &helpers {
        if names_a_call(lib, h, p) && write_out(lib, users, saved, h) {
            report.written_out.push(h.clone());
        } else {
            left.push(h.clone());
        }
    }
    for g in callee_first(users, &left)? {
        if users.mentions(&g, p) {
            let n = pass_in(lib, users, saved, &g, p, read_off)?;
            report.passed.push((g, n));
        }
    }
    // (what is left of the supplied calls stands in the parent's clauses, or in another entry's type)
    for f in users.in_order(lib, p) {
        let e = map_entry(&lib.entries[&f], &settled);
        if !same_entry(&e, &lib.entries[&f]) {
            saved.write(lib, users, &f, Some(e));
        }
    }
    match left.iter().find(|h| users.mentions(h, p)) {
        Some(h) => Err(format!(
            "{} still mentions {} afterward: in the type of one of its leading arguments, before which no new argument can stand, in the type of a field that would be passed, or in the type that the converter wrote for a new argument",
            h.text, p.text
        )),
        None => Ok(()),
    }
}

/// The shape that match_in_place takes.
fn plain_with(lib: &Library, h: &QName) -> bool {
    if !crate::withs::is_with_function(h) {
        return false;
    }
    let Some(cs) = clauses_of(lib, h) else {
        return false;
    };
    let (hb, res) = spine(&lib.entries[h].ty);
    let Some(m) = cs.first().and_then(|c| c.pats.len().checked_sub(1)) else {
        return false;
    };
    let over_variables = |c: &Clause| match &c.pats[m].value {
        Pattern::Con(_, ps) => {
            c.tel.len() == m + ps.len() && ps.iter().all(|a| matches!(a.value, Pattern::Var(_)))
        }
        _ => false,
    };
    cs.iter()
        .all(|c| c.pats.len() == m + 1 && c.body.is_some() && over_variables(c))
        && plain_prefix(lib, h) >= m
        && hb.len() > m
        && !(m + 1..hb.len()).any(|j| hb[j].0.value.mentions(j - m - 1))
        && !res.mentions(hb.len() - m - 1)
}

/// 'f x̄ with e' whose with-clauses only match e, by constructors over variables, at a type that does
/// not mention e: the one call 'with-N x̄ e' becomes the pattern-matching λ of those cases applied to
/// e, which the emitter prints as 'elim e [ c ȳ ↦ … ]', and the with-function's entry is removed.
/// The calls of the parent then stand in the clause itself, each in its case, so only the one of
/// the case taken is made. False, with nothing written, for any other shape.
fn match_in_place(lib: &mut Library, users: &mut Users, saved: &mut Saved, h: &QName) -> bool {
    if !plain_with(lib, h) {
        return false;
    }
    let cs = clauses_of(lib, h).expect("a function");
    let m = cs[0].pats.len() - 1;
    // one mention, in a body, with the matched value
    let mentioning = users.in_order(lib, h);
    let [user] = mentioning.as_slice() else {
        return false;
    };
    let (all, full) = (std::cell::Cell::new(0), std::cell::Cell::new(0));
    let in_place = |t: &Term| {
        map_term(t, 0, &|t, _| {
            let Term::Def(f, args) = t else { return None };
            if f != h {
                return None;
            }
            all.set(all.get() + 1);
            if args.len() <= m {
                return None;
            }
            full.set(full.get() + 1);
            let sigma: Vec<Rc<Term>> = (0..m).map(|i| args[m - 1 - i].value.clone()).collect();
            let cases = (cs.iter())
                .map(|c| Clause {
                    tel: (c.tel[m..].iter().enumerate())
                        .map(|(j, b)| Binder {
                            name: b.name.clone(),
                            ty: Rc::new(db::subst(&b.ty, j, &sigma)),
                        })
                        .collect(),
                    pats: vec![c.pats[m].clone()],
                    body: (c.body.as_ref()).map(|b| Rc::new(db::subst(b, c.tel.len() - m, &sigma))),
                })
                .collect();
            Some(Term::PatLam(cases, args[m..].to_vec()))
        })
    };
    if user == h {
        return false;
    }
    let old = &lib.entries[user];
    let mut new = old.clone();
    if let Defn::Function(ucs) = &old.defn {
        new.defn = Defn::Function(
            ucs.iter()
                .map(|c| Clause {
                    body: c.body.as_ref().map(|b| Rc::new(in_place(b))),
                    ..c.clone()
                })
                .collect(),
        );
    }
    // (a mention in a type, a telescope or a dot pattern is not counted above, and is still there)
    let mut still = HashSet::new();
    crate::users::heads_of_entry(&new, &mut still);
    if (all.get(), full.get()) != (1, 1) || still.contains(h) {
        return false;
    }
    saved.write(lib, users, user, Some(new));
    saved.write(lib, users, h, None);
    true
}

/// One clause, every pattern a variable, and the body a call of p.
fn names_a_call(lib: &Library, h: &QName, p: &QName) -> bool {
    matches!(clauses_of(lib, h), Some([c])
        if c.pats.iter().all(|a| matches!(a.value, Pattern::Var(_)))
            && matches!(c.body.as_deref(), Some(Term::Def(f, _)) if f == p))
}

/// Every mention of h replaced by its body there, and h's entry removed. False, with nothing
/// written, if some mention passes fewer arguments than h's clause binds.
fn write_out(lib: &mut Library, users: &mut Users, saved: &mut Saved, h: &QName) -> bool {
    let short = std::cell::Cell::new(false);
    let unfold = |t: &Term| {
        map_term(t, 0, &|t, _| match t {
            Term::Def(f, args) if f == h => {
                let body = unfold_name(lib, h, args);
                short.set(short.get() || body.is_none());
                body
            }
            _ => None,
        })
    };
    let changed: Vec<(QName, Entry)> = (users.in_order(lib, h).iter())
        .filter(|f| *f != h)
        .map(|f| (f.clone(), map_entry(&lib.entries[f], &unfold)))
        .collect();
    if short.get() {
        return false;
    }
    for (f, e) in changed {
        saved.write(lib, users, &f, Some(e));
    }
    saved.write(lib, users, h, None);
    true
}

/// An entry with 'f' applied to its type and, for a function, to every term of its clauses.
fn map_entry(e: &Entry, f: &dyn Fn(&Term) -> Term) -> Entry {
    fn pattern(p: &Pattern, f: &dyn Fn(&Term) -> Term) -> Pattern {
        match p {
            Pattern::Dot(t) => Pattern::Dot(Rc::new(f(t))),
            Pattern::Con(c, ps) => Pattern::Con(
                c.clone(),
                (ps.iter())
                    .map(|a| Arg {
                        info: a.info,
                        value: pattern(&a.value, f),
                    })
                    .collect(),
            ),
            other => other.clone(),
        }
    }
    let mut out = e.clone();
    out.ty = Rc::new(f(&e.ty));
    if let Defn::Function(cs) = &e.defn {
        out.defn = Defn::Function(
            cs.iter()
                .map(|c| Clause {
                    tel: (c.tel.iter())
                        .map(|b| Binder {
                            name: b.name.clone(),
                            ty: Rc::new(f(&b.ty)),
                        })
                        .collect(),
                    pats: (c.pats.iter())
                        .map(|a| Arg {
                            info: a.info,
                            value: pattern(&a.value, f),
                        })
                        .collect(),
                    body: c.body.as_ref().map(|b| Rc::new(f(b))),
                })
                .collect(),
        );
    }
    out
}

fn same_entry(a: &Entry, b: &Entry) -> bool {
    a.ty == b.ty
        && match (&a.defn, &b.defn) {
            (Defn::Function(x), Defn::Function(y)) => x == y,
            _ => true,
        }
}

/// The helpers, each after those it mentions.
fn callee_first(users: &Users, helpers: &[QName]) -> Result<Vec<QName>, String> {
    fn visit(
        g: &QName,
        users: &Users,
        helpers: &[QName],
        state: &mut HashMap<QName, bool>,
        out: &mut Vec<QName>,
    ) -> Result<(), String> {
        match state.get(g) {
            Some(true) => return Ok(()),
            Some(false) => {
                return Err(format!(
                    "the helper {} and another helper call each other, so neither can be given its arguments first",
                    g.text
                ));
            }
            None => {}
        }
        state.insert(g.clone(), false);
        // (one that mentions itself, as a definition by copatterns does its earlier fields, is
        // refused only if it is to get an argument: pass_in)
        for h in helpers {
            if h != g && users.mentions(g, h) {
                visit(h, users, helpers, state, out)?;
            }
        }
        state.insert(g.clone(), true);
        out.push(g.clone());
        Ok(())
    }
    let (mut state, mut out) = (HashMap::new(), Vec::new());
    for g in helpers {
        visit(g, users, helpers, &mut state, &mut out)?;
    }
    Ok(out)
}

/// A binder between a clause and a call in its body: its name, and its type, over the variables
/// before it, or why that is not known.
type Around = (String, Result<Term, String>);

/// The helper in hand.
struct Helper<'a> {
    lib: &'a Library,
    g: &'a QName,
    p: &'a QName,
    /// the new arguments stand before g's argument q
    q: usize,
    /// the argument places of p that g's calls are made general in
    general: Vec<bool>,
    /// the argument places of p at which some clause of p has more than a variable. An absurd
    /// pattern alone counts as a variable (not so in general_places): it is printed as one, and the
    /// clause's body is an `elim` on it with no cases
    matched: Vec<bool>,
    /// the group's second try (apply): a field's parameters are read off (past_the_record)
    read_off: bool,
}

/// One new argument of a helper, over its first q arguments: its type, and the call it stands for
/// under a λ for each variable it is abstracted over.
struct Rec {
    ty: Term,
    call: Term,
}

/// 't' with every binder's name forgotten: two calls that differ in those alone are one.
fn nameless(t: &Term) -> Term {
    map_term(t, 0, &|t, _| match t {
        Term::Lam(v, _, b) => Some(Term::Lam(*v, String::new(), b.clone())),
        Term::Pi(a, _, b) => Some(Term::Pi(a.clone(), String::new(), b.clone())),
        _ => None,
    })
}

/// A call that was supplied to a helper, as it stands until its group is done: the term and its
/// type, so that a helper in which it was supplied can pass the whole of it on.
const SUPPLIED: &str = "\u{2}";

fn supplied(call: Term, ty: Term) -> Term {
    let arg = |t| Arg {
        info: VISIBLE,
        value: Rc::new(t),
    };
    Term::Meta(SUPPLIED.into(), vec![arg(call), arg(ty)])
}

/// 't' with each supplied call as the term alone.
fn settled(t: &Term) -> Term {
    map_term(t, 0, &|t, _| match t {
        Term::Meta(m, xs) if m == SUPPLIED => Some((*xs[0].value).clone()),
        _ => None,
    })
}

/// The mark that stands for new argument j between the two walks over a clause's body.
fn mark(j: usize) -> String {
    format!("\u{1}{j}")
}

/// Takes g's calls of p out of it. Returns the number of arguments g was given.
fn pass_in(
    lib: &mut Library,
    users: &mut Users,
    saved: &mut Saved,
    g: &QName,
    p: &QName,
    read_off: bool,
) -> Result<usize, String> {
    let ge = lib.entries[g].clone();
    let Defn::Function(gcs) = &ge.defn else {
        return Err(format!("{} is no function", g.text));
    };
    if users.mentions(g, g) {
        return Err(format!(
            "the helper {} calls {} and also calls itself: the converter does not pass a call on through a helper's own recursion",
            g.text, p.text
        ));
    }
    let (gb, gres) = spine(&ge.ty);
    // the fewest arguments that a mention of g supplies
    let fewest = std::cell::Cell::new(usize::MAX);
    let mentioning = users.in_order(lib, g);
    for f in &mentioning {
        map_entry(&lib.entries[f], &|t| {
            map_term(t, 0, &|t, _| {
                if let Term::Def(h, args) = t
                    && h == g
                {
                    fewest.set(fewest.get().min(args.len()));
                }
                None
            })
        });
    }
    let q = plain_prefix(lib, g).min(fewest.get()).min(gb.len());
    // a place is made general only if g's calls differ there: not all have, as it stands, one and
    // the same of g's first q arguments
    let mut general = general_places(lib, p);
    let mut seen: Vec<Option<Option<usize>>> = vec![None; general.len()];
    let mut differ = vec![false; general.len()];
    for c in gcs {
        let mut found = Vec::new();
        if let Some(b) = &c.body {
            crate::lift::calls(b, p, 0, &mut found);
        }
        for call in found {
            for (i, a) in call.args.iter().enumerate().take(general.len()) {
                let it = crate::lift::bare(&a.value, c.tel.len(), call.depth).filter(|at| *at < q);
                differ[i] |= it.is_none() || seen[i].is_some_and(|other| other != it);
                seen[i] = Some(it);
            }
        }
    }
    for (may, differs) in general.iter_mut().zip(differ) {
        *may &= differs;
    }
    let pcs = clauses_of(lib, p).unwrap_or(&[]);
    let matched = (0..general.len())
        .map(|i| {
            (pcs.iter())
                .any(|c| matches!(c.pats.get(i), Some(a) if !matches!(a.value, Pattern::Var(_) | Pattern::Absurd(_))))
        })
        .collect();
    let cx = &Helper {
        lib,
        g,
        p,
        q,
        general,
        matched,
        read_off,
    };
    // Every term of g that stands after its first q arguments, with its calls taken out: a term over
    // the variables 'tel'. First those that are printed, the type's and the bodies.
    let mut recs: Vec<Rec> = Vec::new();
    let mentions_p = |t: &Term| {
        let mut heads = HashSet::new();
        crate::users::heads_of_term(t, &mut heads);
        heads.contains(p)
    };
    let taken = |tel: &[Binder], t: &Term, recs: &mut Vec<Rec>| -> Result<Term, String> {
        if !mentions_p(t) {
            return Ok(t.clone());
        }
        let over = Clause {
            tel: tel.to_vec(),
            pats: Vec::new(),
            body: None,
        };
        take_out(cx, &over, t, nowhere(), &mut Vec::new(), recs)
    };
    let signature: Vec<Binder> = (gb.iter())
        .map(|(dom, x)| Binder {
            name: x.clone(),
            ty: dom.value.clone(),
        })
        .collect();
    let mut domains: Vec<Term> = Vec::new();
    for t in q..gb.len() {
        domains.push(taken(&signature[..t], &gb[t].0.value, &mut recs)?);
    }
    let result = taken(&signature, gres, &mut recs)?;
    // (a body's type: what is left of g's type past the clause's patterns, where those are all plain
    // variables)
    let body_taken = |c: &Clause, body: &Term, recs: &mut Vec<Rec>| -> Result<Term, String> {
        if !mentions_p(body) {
            return Ok(body.clone());
        }
        let sigma: Option<Vec<Rc<Term>>> = (c.pats.iter().rev())
            .map(|p| match p.value {
                Pattern::Var(x) => Some(Rc::new(Term::Var(x, Vec::new()))),
                _ => None,
            })
            .collect();
        let expected = (sigma.filter(|s| s.len() <= gb.len()))
            .map(|sigma| {
                let rest = (gb[sigma.len()..].iter().rev()).fold(gres.clone(), |acc, (dom, x)| {
                    Term::Pi(dom.clone(), x.clone(), Rc::new(acc))
                });
                db::subst(&rest, 0, &sigma)
            })
            .ok_or_else(|| "a pattern of the clause is no plain variable".to_string());
        take_out(cx, c, body, expected, &mut Vec::new(), recs)
    };
    let mut bodies: Vec<Option<Term>> = Vec::new();
    for c in gcs {
        bodies.push(match &c.body {
            Some(b) => Some(body_taken(c, b, &mut recs)?),
            None => None,
        });
    }
    let k = recs.len();
    // What is not printed, a clause's telescope and its dot patterns, gets no argument of its own: a
    // call there that is none of those above (a match has refined it) leaves the term unknown.
    let unprinted = |tel: &[Binder], t: &Term| -> Term {
        let mut more: Vec<Rec> = (recs.iter())
            .map(|r| Rec {
                ty: r.ty.clone(),
                call: r.call.clone(),
            })
            .collect();
        match taken(tel, t, &mut more) {
            Ok(t) if more.len() == k => t,
            _ => Term::Unknown,
        }
    };
    // A term with its calls taken out, over 'scope' variables, as it reads with the new arguments
    // after the first q of them.
    let placed = |t: &Term, scope: usize| -> Term {
        map_term(
            &db::shift(t, k as isize, scope - q),
            0,
            &|t, under| match t {
                Term::Meta(m, own) => (0..k)
                    .find(|j| *m == mark(*j))
                    .map(|j| Term::Var(under + scope + k - 1 - (q + j), own.clone())),
                _ => None,
            },
        )
    };
    // The rewrite is β-expansion: with each call put for its argument, a term must read as it did.
    // (A slip in the renamings could give text that antt accepts and that means something else.)
    let sigma: Vec<Rc<Term>> = recs.iter().rev().map(|r| Rc::new(r.call.clone())).collect();
    let checked = |old: &Term, new: Term, scope: usize| -> Result<Term, String> {
        let back = settled(&db::subst(&new, scope - q, &sigma));
        if nameless(&back) == nameless(&settled(old)) {
            return Ok(new);
        }
        Err(format!(
            "agda2antt's own check failed on {}: with the calls put back, it does not read as it did (a fault in src/passed.rs, please report it)",
            g.text
        ))
    };
    // a name for the new arguments that no argument of g has
    let mut name = String::from("rec");
    while gb.iter().any(|(_, x)| x.starts_with(&name)) {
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
    let new_arguments = || {
        (recs.iter().enumerate()).map(|(j, r)| Binder {
            name: names[j].clone(),
            ty: Rc::new(db::shift(&r.ty, j as isize, 0)),
        })
    };
    // g's type
    let mut binders = gb[..q].to_vec();
    binders.extend(new_arguments().map(|b| {
        let dom = Arg {
            info: VISIBLE,
            value: b.ty,
        };
        (dom, b.name)
    }));
    for (t, dom) in (q..gb.len()).zip(&domains) {
        let value = Rc::new(checked(&gb[t].0.value, placed(dom, t), t)?);
        let info = gb[t].0.info;
        binders.push((Arg { info, value }, gb[t].1.clone()));
    }
    let result = checked(gres, placed(&result, gb.len()), gb.len())?;
    let ty =
        (binders.into_iter().rev()).fold(result, |acc, (dom, x)| Term::Pi(dom, x, Rc::new(acc)));
    // g's clauses
    let mut clauses: Vec<Clause> = Vec::new();
    for (c, body) in gcs.iter().zip(&bodies) {
        let n = c.tel.len();
        fn pattern(
            p: &Pattern,
            moved: &dyn Fn(usize) -> usize,
            dot: &dyn Fn(&Term) -> Term,
        ) -> Pattern {
            match p {
                Pattern::Var(x) => Pattern::Var(moved(*x)),
                Pattern::Absurd(x) => Pattern::Absurd(moved(*x)),
                Pattern::Dot(t) => Pattern::Dot(Rc::new(dot(t))),
                Pattern::Con(c, ps) => Pattern::Con(
                    c.clone(),
                    (ps.iter())
                        .map(|a| Arg {
                            info: a.info,
                            value: pattern(&a.value, moved, dot),
                        })
                        .collect(),
                ),
                other => other.clone(),
            }
        }
        let mut tel = c.tel[..q].to_vec();
        tel.extend(new_arguments());
        tel.extend((q..n).map(|t| Binder {
            name: c.tel[t].name.clone(),
            ty: Rc::new(placed(&unprinted(&c.tel[..t], &c.tel[t].ty), t)),
        }));
        let moved = |x: usize| if x >= n - q { x + k } else { x };
        let dot = |t: &Term| placed(&unprinted(&c.tel, t), n);
        let mut pats: Vec<Arg<Pattern>> = (c.pats.iter())
            .map(|a| Arg {
                info: a.info,
                value: pattern(&a.value, &moved, &dot),
            })
            .collect();
        for j in 0..k {
            let value = Pattern::Var(n + k - 1 - (q + j));
            pats.insert(
                q + j,
                Arg {
                    info: VISIBLE,
                    value,
                },
            );
        }
        let body = match (&c.body, body) {
            (Some(old), Some(b)) => Some(Rc::new(checked(old, placed(b, n), n)?)),
            _ => None,
        };
        clauses.push(Clause { tel, pats, body });
    }
    // every mention of g: completed with the calls, at the mention's own first q arguments
    let complete = |t: &Term| {
        map_term(t, 0, &|t, _| {
            let Term::Def(f, args) = t else { return None };
            if f != g {
                return None;
            }
            let sigma: Vec<Rc<Term>> = (0..q).map(|i| args[q - 1 - i].value.clone()).collect();
            let mut out = args[..q].to_vec();
            out.extend(recs.iter().map(|r| Arg {
                info: VISIBLE,
                value: Rc::new(supplied(
                    db::subst(&r.call, 0, &sigma),
                    db::subst(&r.ty, 0, &sigma),
                )),
            }));
            out.extend(args[q..].iter().cloned());
            Some(Term::Def(g.clone(), out))
        })
    };
    let changed: Vec<(QName, Entry)> = (mentioning.iter())
        .filter(|f| *f != g)
        .map(|f| (f.clone(), map_entry(&lib.entries[f], &complete)))
        .collect();
    for (f, e) in changed {
        saved.write(lib, users, &f, Some(e));
    }
    let mut new = ge.clone();
    new.ty = Rc::new(ty);
    new.defn = Defn::Function(clauses);
    saved.write(lib, users, g, Some(new));
    Ok(k)
}

/// 't', which stands in the body of clause c of g under the binders named in 'around', with each
/// outermost call of p replaced by the mark of the new argument it goes through, applied to the
/// own variables that the call was abstracted over. 'recs' gets the new arguments that it lacks.
/// 'expected' is t's type where that is known. It is there for one thing: the dump has no type for a
/// λ's variable, and a λ that a clause's body begins with, or that is an argument of a definition, of
/// a variable or of a field, has a function type that says it.
fn take_out(
    cx: &Helper,
    c: &Clause,
    t: &Term,
    expected: Result<Term, String>,
    around: &mut Vec<Around>,
    recs: &mut Vec<Rec>,
) -> Result<Term, String> {
    let (g, p) = (cx.g, cx.p);
    let n = c.tel.len();
    let scope = n + around.len();
    let variables = |own: &[usize]| -> Vec<Arg<Rc<Term>>> {
        (own.iter())
            .map(|o| Arg {
                info: VISIBLE,
                value: Rc::new(Term::Var(scope - 1 - o, Vec::new())),
            })
            .collect()
    };
    // the arguments of a head of type 'head'
    let mut each = |xs: &Args, mut head: Result<Term, String>, around: &mut Vec<Around>| {
        let mut out = Vec::new();
        for a in xs {
            let (dom, rest) = match head.map(|ty| function_type(cx.lib, ty)) {
                Ok(Term::Pi(dom, _, cod)) => {
                    (Ok((*dom.value).clone()), Ok(db::inst(&cod, &a.value)))
                }
                Ok(ty) => {
                    let why = format!(
                        "it is an argument of something whose type, as written, shows no argument there but {}",
                        head_of(&ty)
                    );
                    (Err(why.clone()), Err(why))
                }
                Err(why) => (Err(why.clone()), Err(why)),
            };
            head = rest;
            out.push(Arg {
                info: a.info,
                value: Rc::new(take_out(cx, c, &a.value, dom, around, recs)?),
            });
        }
        Ok::<_, String>(out)
    };
    Ok(match t {
        Term::Def(f, xs) if f == p => {
            let (j, own, general) = abstracted(cx, c, t, None, around, recs)?;
            let mut given = variables(&own);
            // (an argument at a place made general stays here, and may hold a call itself)
            for i in general {
                given.push(Arg {
                    info: VISIBLE,
                    value: Rc::new(take_out(cx, c, &xs[i].value, nowhere(), around, recs)?),
                });
            }
            Term::Meta(mark(j), given)
        }
        Term::Meta(m, xs) if m == SUPPLIED => {
            let ty = Some((*xs[1].value).clone());
            let (j, own, _) = abstracted(cx, c, &xs[0].value, ty, around, recs)?;
            Term::Meta(mark(j), variables(&own))
        }
        Term::Var(x, xs) => {
            // (a variable's type is stated over the variables before it)
            let o = scope - 1 - x;
            let ty = if o < n {
                Ok((*c.tel[o].ty).clone())
            } else {
                around[o - n].1.clone()
            };
            let ty = ty.map(|ty| db::shift(&ty, (scope - o) as isize, 0));
            Term::Var(*x, each(xs, ty, around)?)
        }
        // (a constructor's type begins with its data type's parameters, which a term leaves out)
        Term::Con(k, xs) => {
            let why = format!("it is an argument of the constructor {}", k.text);
            Term::Con(k.clone(), each(xs, Err(why), around)?)
        }
        // 'p ā .f', f a field or a function that Agda treats like one: that is what is passed, not the
        // whole 'p ā' (inside a definition by copatterns the emitter can print only its fields).
        Term::Def(f, xs)
            if let Some(k) = field_of_a_call(cx, f, xs)
                && let Some(ty) = field_type(cx, f, &xs[k]) =>
        {
            let field = Term::Def(f.clone(), xs[..=k].to_vec());
            let (j, own, _) = abstracted(cx, c, &field, Some(ty), around, recs)?;
            let mut given = variables(&own);
            for a in &xs[k + 1..] {
                given.push(Arg {
                    info: a.info,
                    value: Rc::new(take_out(cx, c, &a.value, nowhere(), around, recs)?),
                });
            }
            Term::Meta(mark(j), given)
        }
        Term::Def(f, xs) => {
            let ty = (cx.lib.entries.get(f).map(|e| (*e.ty).clone()))
                .ok_or_else(|| format!("it is an argument of {}, which no dump holds", f.text));
            match past_the_record(cx, c, f, xs, around) {
                Some((k, rest)) => {
                    let mut out = each(&xs[..=k], ty, around)?;
                    out.extend(each(&xs[k + 1..], Ok(rest), around)?);
                    Term::Def(f.clone(), out)
                }
                None => Term::Def(f.clone(), each(xs, ty, around)?),
            }
        }
        Term::Meta(m, xs) => Term::Meta(m.clone(), each(xs, nowhere(), around)?),
        Term::Lam(v, x, b) => {
            let (dom, cod) = match expected.map(|ty| function_type(cx.lib, ty)) {
                Ok(Term::Pi(dom, _, cod)) => (Ok((*dom.value).clone()), Ok((*cod).clone())),
                Ok(ty) => {
                    let why = format!(
                        "the λ's type, as written, is no function type but {}",
                        head_of(&ty)
                    );
                    (Err(why.clone()), Err(why))
                }
                Err(why) => (Err(why.clone()), Err(why)),
            };
            around.push((x.clone(), dom));
            let b = take_out(cx, c, b, cod, around, recs);
            around.pop();
            Term::Lam(*v, x.clone(), Rc::new(b?))
        }
        Term::Pi(a, x, b) => {
            let value = Rc::new(take_out(cx, c, &a.value, nowhere(), around, recs)?);
            around.push((x.clone(), Ok((*a.value).clone())));
            let b = take_out(cx, c, b, nowhere(), around, recs);
            around.pop();
            Term::Pi(
                Arg {
                    info: a.info,
                    value,
                },
                x.clone(),
                Rc::new(b?),
            )
        }
        Term::PatLam(..) => {
            let mut heads = HashSet::new();
            crate::users::heads_of_term(t, &mut heads);
            if heads.contains(p) {
                return Err(format!(
                    "a call in {} stands inside a pattern-matching λ",
                    g.text
                ));
            }
            t.clone()
        }
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
    })
}

/// The place among 'xs' of the argument that Agda treats f as a projection of, if that is a call of p.
fn field_of_a_call(cx: &Helper, f: &QName, xs: &Args) -> Option<usize> {
    let crate::syntax::Principal::At(k) = cx.lib.entries.get(f)?.principal else {
        return None;
    };
    matches!(&*xs.get(k)?.value, Term::Def(h, _) if h == cx.p).then_some(k)
}

/// The type of the field f of 'call', a call of p. (Agda leaves the record type's parameters out of
/// a projection's arguments: they are read off the call's own type.)
fn field_type(cx: &Helper, f: &QName, call: &Arg<Rc<Term>>) -> Option<Term> {
    let Term::Def(_, args) = &*call.value else {
        return None;
    };
    let Term::Def(_, parameters) = function_type(cx.lib, applied_type(cx.lib, cx.p, args)?) else {
        return None;
    };
    applied_type(
        cx.lib,
        f,
        &[parameters.as_slice(), std::slice::from_ref(call)].concat(),
    )
}

/// For 'r .f x̄', f a field or a function that Agda treats like one: r's place among 'xs', and the
/// type of 'r .f'. Agda leaves the record type's parameters out of f's arguments, so f's own type
/// shows the types of x̄ only where they mention no parameter: the parameters are read off r's
/// type. None where f is no such function or has its parameters, and where r's type is not at hand.
fn past_the_record(
    cx: &Helper,
    c: &Clause,
    f: &QName,
    xs: &Args,
    around: &[Around],
) -> Option<(usize, Term)> {
    // (as in params.rs: the number of leading unknowns is Agda's own count of what it left out)
    let left_out = |a: &&Arg<Rc<Term>>| matches!(*a.value, Term::Unknown);
    let k = xs.iter().take_while(left_out).count();
    if !cx.read_off || k == 0 || xs.len() <= k {
        return None;
    }
    let record = crate::params::principal_former(&cx.lib.entries.get(f)?.ty, k)?;
    let Term::Def(head, given) = function_type(cx.lib, written_type(cx, c, &xs[k].value, around)?)
    else {
        return None;
    };
    if head != *record || given.len() < k {
        return None;
    }
    let ty = applied_type(
        cx.lib,
        f,
        &[&given[..k], std::slice::from_ref(&xs[k])].concat(),
    )?;
    Some((k, ty))
}

/// The type of 't', a variable or a definition applied to arguments, as far as its head's type
/// shows them; it may hold what Agda left out. 't' stands in clause c under the binders 'around'.
fn written_type(cx: &Helper, c: &Clause, t: &Term, around: &[Around]) -> Option<Term> {
    match t {
        Term::Var(x, xs) => {
            let (n, scope) = (c.tel.len(), c.tel.len() + around.len());
            let o = scope - 1 - x;
            let ty = if o < n {
                (*c.tel[o].ty).clone()
            } else {
                around[o - n].1.clone().ok()?
            };
            let mut ty = db::shift(&ty, (scope - o) as isize, 0);
            for a in xs {
                let Term::Pi(_, _, cod) = function_type(cx.lib, ty) else {
                    return None;
                };
                ty = db::inst(&cod, &a.value);
            }
            Some(ty)
        }
        Term::Def(f, xs) => match past_the_record(cx, c, f, xs, around) {
            Some((k, mut ty)) => {
                for a in &xs[k + 1..] {
                    let Term::Pi(_, _, cod) = function_type(cx.lib, ty) else {
                        return None;
                    };
                    ty = db::inst(&cod, &a.value);
                }
                Some(ty)
            }
            None => applied_type(cx.lib, f, xs),
        },
        _ => None,
    }
}

/// The type of 'f xs', as far as f's type shows its arguments.
fn applied_type(lib: &Library, f: &QName, xs: &Args) -> Option<Term> {
    let mut ty = (*lib.entries.get(f)?.ty).clone();
    for a in xs {
        let Term::Pi(_, _, cod) = function_type(lib, ty) else {
            return None;
        };
        ty = db::inst(&cod, &a.value);
    }
    Some(ty)
}

/// What stands at the head of a type, for a reason's text.
fn head_of(ty: &Term) -> String {
    match ty {
        Term::Def(f, _) => format!("an application of {}", f.text),
        Term::Var(..) => "an application of a variable".into(),
        Term::Unknown => "something that the dump leaves out".into(),
        _ => "something else".into(),
    }
}

/// (for a term that is no λ's place to get a type from)
fn nowhere() -> Result<Term, String> {
    Err("the converter does not work out a type where it stands".into())
}

/// 'ty' with the one-clause names at its head unfolded ('Rel A = A → A → Set').
fn function_type(lib: &Library, mut ty: Term) -> Term {
    while let Term::Def(f, xs) = &ty
        && let Some(unfolded) = unfold_name(lib, f, xs)
    {
        ty = unfolded;
    }
    ty
}

/// The argument places of p that a call passed in may be made general in: 'λ a. p a y' is passed
/// and the helper says 'rec (suc a)'. A call passed as it stands can be made whichever clause of the
/// helper is taken: the README's "Evaluation" has the figures. antt takes a place for general only where no
/// clause of p matches on it; and the type of no later argument may mention it.
fn general_places(lib: &Library, p: &QName) -> Vec<bool> {
    let (pb, _) = spine(&lib.entries[p].ty);
    let cs = clauses_of(lib, p).unwrap_or(&[]);
    (0..pb.len())
        .map(|i| {
            let plain =
                |c: &Clause| matches!(c.pats.get(i), Some(a) if matches!(a.value, Pattern::Var(_)));
            cs.iter().all(plain)
                && pb[i].0.info.relevant
                && special(&pb[i].0.value).is_none()
                && !(i + 1..pb.len()).any(|j| pb[j].0.value.mentions(j - i - 1))
        })
        .collect()
}

/// Why antt has no function from this type, if it has none.
fn special(ty: &Term) -> Option<&'static str> {
    match ty {
        Term::Def(d, _) if d.text.ends_with("Agda.Primitive.Level") => {
            Some("a universe level: antt has no function of a level")
        }
        Term::Def(d, _)
            if ["I", "IsOne", "Partial", "PartialP"]
                .iter()
                .any(|x| *d.text == *format!("Agda.Primitive.Cubical.{x}"))
                || &*d.text == "Agda.Builtin.Cubical.Sub.Sub" =>
        {
            Some(
                "an interval variable, a face's proof, a partial element or an element of an extension type: antt writes those in ways of their own",
            )
        }
        _ => None,
    }
}

/// The new argument that the call 't' goes through (added to 'recs' if no equal one is there); the
/// own variables it is abstracted over, outermost first; and then the call's argument places that
/// it is made general in. 'ty' is its type if it was supplied. A variable is named by its PLACE:
/// the clause's telescope has the places 0..n, the binders 'around' the call the places after them,
/// and the variables that stand for the arguments made general the places after those.
fn abstracted(
    cx: &Helper,
    c: &Clause,
    t: &Term,
    ty: Option<Term>,
    around: &[Around],
    recs: &mut Vec<Rec>,
) -> Result<(usize, Vec<usize>, Vec<usize>), String> {
    let Helper { lib, g, p, q, .. } = *cx;
    let n = c.tel.len();
    let scope = n + around.len();
    // the call's arguments, unless it comes with its type
    let args: &Args = match (t, &ty) {
        (Term::Def(_, args), None) => args,
        _ => &[],
    };
    // The call's type, which is the parent's at the call's arguments. On the way: the type that the
    // parent declares for each argument, with the number of general places before it, over which
    // it is stated too; and the arguments with a variable at each general place.
    let mut ty = ty.unwrap_or_else(|| (*lib.entries[p].ty).clone());
    let mut declared: Vec<(Term, usize)> = Vec::new();
    let mut general: Vec<(usize, String)> = Vec::new();
    let mut written: Vec<(Arg<Rc<Term>>, usize)> = Vec::new();
    for (i, a) in args.iter().enumerate() {
        ty = function_type(lib, ty);
        let Term::Pi(dom, x, cod) = &ty else {
            return Err(format!(
                "a call in {} passes more arguments than {}'s type shows",
                g.text, p.text
            ));
        };
        // (A variable of g's own is bound by a λ in the call that is passed, and antt refuses such a
        // one at the place that the recursion goes down on: better a hole with this reason than
        // that refusal. Which place that is, is not known here: the test takes any place where p
        // has a constructor. At others of those antt may take the variable
        // (matches §11).)
        if let Some(o) = crate::lift::bare(&a.value, scope, 0).filter(|o| *o >= q)
            && cx.matched.get(i) == Some(&true)
        {
            return Err(format!(
                "a call in {} has the variable '{}', which {} binds itself, as argument {} of {}, which matches on that argument: the variable is no part of the pattern of the clause that the call would be made in",
                g.text,
                if o < n {
                    &c.tel[o].name
                } else {
                    &around[o - n].0
                },
                g.text,
                i + 1,
                p.text
            ));
        }
        let s = general.len();
        declared.push(((*dom.value).clone(), s));
        let (info, cod) = (a.info, cod.clone());
        if cx.general.get(i) == Some(&true) {
            general.push((i, x.clone()));
            let value = Rc::new(Term::Var(0, Vec::new()));
            written.push((Arg { info, value }, s + 1));
            ty = (*cod).clone();
        } else {
            let value = Rc::new(db::shift(&a.value, s as isize, 0));
            ty = db::inst(&cod, &value);
            written.push((Arg { info, value }, s));
        }
    }
    let r = general.len();
    let t = match t {
        Term::Def(f, _) if !args.is_empty() => Term::Def(
            f.clone(),
            (written.iter())
                .map(|(a, s)| Arg {
                    info: a.info,
                    value: Rc::new(db::shift(&a.value, (r - s) as isize, 0)),
                })
                .collect(),
        ),
        _ => t.clone(),
    };
    let all = scope + r;
    // A variable's type and the number of places that the type is stated over. The dump has no type
    // for a λ's variable: where it is an argument of the call as it stands, the parent declares one.
    let type_of = |o: usize| -> Option<(Term, usize)> {
        if o < n {
            return Some(((*c.tel[o].ty).clone(), o));
        }
        if o >= scope {
            return Some((declared[general[o - scope].0].0.clone(), o));
        }
        if let Ok(ty) = &around[o - n].1 {
            return Some((ty.clone(), o));
        }
        let it = Term::Var(scope - 1 - o, Vec::new());
        let (ty, s) = &declared[args.iter().position(|a| *a.value == it)?];
        Some((ty.clone(), scope + s))
    };
    let name_of = |o: usize| {
        if o < n {
            &c.tel[o].name
        } else if o < scope {
            &around[o - n].0
        } else {
            &general[o - scope].1
        }
    };
    // the own variables in the call, and those that the types mention
    let mut own: BTreeSet<usize> = (q..scope)
        .filter(|o| t.mentions(all - 1 - o) || ty.mentions(all - 1 - o))
        .collect();
    let mut todo: Vec<usize> = own.iter().copied().chain(scope..all).collect();
    while let Some(o) = todo.pop() {
        let said = |what: &str| {
            Err(format!(
                "a call in {}, or the type of a variable in it, mentions the variable '{}', {what}",
                g.text,
                name_of(o)
            ))
        };
        let Some((ty, over)) = type_of(o) else {
            let why = around[o - n].1.as_ref().err().cloned().unwrap_or_default();
            return said(&format!(
                "which a λ around the call binds: the dump holds no type for it, it is not simply an argument of the call, and the λ's own type is not at hand ({why})"
            ));
        };
        if matches!(ty, Term::Unknown) {
            return said("whose type the dump does not hold");
        }
        if let Some(what) = special(&ty) {
            return said(what);
        }
        for o2 in (q..over).filter(|o2| ty.mentions(over - 1 - o2)) {
            if o2 >= o {
                return said("whose type mentions a variable bound after it");
            }
            if o2 < scope && own.insert(o2) {
                todo.push(o2);
            }
        }
    }
    let own: Vec<usize> = own.into_iter().collect();
    let bound_here: Vec<usize> = own.iter().copied().chain(scope..all).collect();
    // A term over the first 'over' places, stated over g's first q arguments and the first 'bound'
    // of the variables bound here.
    let restate = |t: &Term, over: usize, bound: usize| -> Term {
        let sigma: Vec<Rc<Term>> = (0..over)
            .map(|i| {
                let at = over - 1 - i;
                Rc::new(match bound_here[..bound].iter().position(|o| *o == at) {
                    _ if at < q => Term::Var(bound + q - 1 - at, Vec::new()),
                    Some(j) => Term::Var(bound - 1 - j, Vec::new()),
                    // (not mentioned: 'own' is closed under the types' mentions)
                    None => Term::Unknown,
                })
            })
            .collect();
        db::subst(t, 0, &sigma)
    };
    let m = bound_here.len();
    let (mut ty, mut call) = (restate(&ty, all, m), restate(&t, all, m));
    for (j, &o) in bound_here.iter().enumerate().rev() {
        let (dom, over) = type_of(o).expect("asked above");
        let dom = Rc::new(restate(&dom, over, j));
        let x = name_of(o).clone();
        ty = Term::Pi(
            Arg {
                info: VISIBLE,
                value: dom,
            },
            x.clone(),
            Rc::new(ty),
        );
        call = Term::Lam(Visibility::Visible, x, Rc::new(call));
    }
    let same = |r: &Rec| nameless(&r.call) == nameless(&call) && nameless(&r.ty) == nameless(&ty);
    let j = recs.iter().position(same).unwrap_or_else(|| {
        recs.push(Rec { ty, call });
        recs.len() - 1
    });
    Ok((j, own, general.into_iter().map(|(i, _)| i).collect()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A fixture's dump after the passes that run before this one, and this one's report.
    fn passed(fixture: &str, module: &str) -> (Library, Report) {
        let dump = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join(format!("fixtures/{fixture}/dumps/{module}.dump"));
        let mut lib = Library::parse(&std::fs::read_to_string(dump).unwrap()).unwrap();
        let reordered = crate::withs::reorder(&mut lib);
        crate::lift::apply(&mut lib, &reordered.partly);
        let report = apply(&mut lib, &|_| false);
        (lib, report)
    }

    fn named(lib: &Library, last: &str) -> QName {
        let found = lib.order.iter().find(|q| q.text.ends_with(last));
        found.cloned().unwrap_or_else(|| panic!("no {last}"))
    }

    /// The binders of a function's type: each one's name, and whether its type is a function type.
    fn binders(lib: &Library, last: &str) -> Vec<(String, bool)> {
        (spine(&lib.entries[&named(lib, last)].ty).0.into_iter())
            .map(|(dom, x)| (x, matches!(&*dom.value, Term::Pi(..))))
            .collect()
    }

    /// Every dump of fixtures/slips: afterward no helper mentions the function it belongs to, and
    /// nothing was declined.
    #[test]
    fn every_call_ends_in_a_clause_of_the_parent() {
        let dumps = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/slips/dumps");
        let (mut groups, mut modules) = (0, 0);
        for file in std::fs::read_dir(dumps).unwrap() {
            let name = file.unwrap().file_name().into_string().unwrap();
            let Some(module) = name.strip_suffix(".dump") else {
                continue;
            };
            let (lib, report) = passed("slips", module);
            assert!(
                report.declined.is_empty(),
                "{module}: {:?}",
                report.declined
            );
            let users = Users::of_library(&lib);
            for p in &lib.order {
                for h in helpers_of(&lib, &users, p) {
                    assert!(!users.mentions(&h, p), "{module}: {} in {}", p.text, h.text);
                }
            }
            groups += report.passed.len() + report.written_out.len();
            groups += report.matched_in_place.len();
            modules += 1;
        }
        assert!(
            modules > 50 && groups > 60,
            "{modules} dumps, {groups} helpers rewritten"
        );
    }

    /// 'count (node l r) a' calls 'entries', which calls 'entry', which calls 'count l (suc x)' and
    /// 'count r y': l and r have one type, and so have x and y.
    #[test]
    fn a_call_is_passed_through_two_helpers_with_its_own_variables() {
        let (lib, report) = passed("slips", "RecordReflWhere");
        assert!(report.declined.is_empty(), "{:?}", report.declined);
        let names = |last: &str| -> Vec<String> {
            binders(&lib, last).into_iter().map(|(x, _)| x).collect()
        };
        assert_eq!(names("._.entry")[..5], ["l", "r", "a", "rec1", "rec2"]);
        assert_eq!(
            names("._.entries")[..6],
            ["l", "r", "a", "X", "rec1", "rec2"]
        );
        // in the parent's clause: the fifth and sixth arguments of 'entries' are 'λ x. count l x' and
        // 'λ x. count r x' (the place after the tree is made general: the two calls differ there)
        let count = named(&lib, "RecordReflWhere.count");
        let c = &clauses_of(&lib, &count).unwrap()[1];
        let Some(Term::Def(_, args)) = c.body.as_deref() else {
            panic!("a call of 'entries'")
        };
        for (at, tree) in [(4, "l"), (5, "r")] {
            let Term::Lam(_, _, call) = &*args[at].value else {
                panic!("a function: {:?}", args[at].value)
            };
            let Term::Def(f, xs) = &**call else {
                panic!("a call: {call:?}")
            };
            assert_eq!(*f, count);
            let on = crate::lift::bare(&xs[0].value, c.tel.len(), 1).expect("a variable");
            assert_eq!(c.tel[on].name, tree);
            assert_eq!(*xs[1].value, Term::Var(0, Vec::new()));
        }
        // and 'entry' gives the first 'suc x' and the second 'y'
        let e = &clauses_of(&lib, &named(&lib, "._.entry")).unwrap()[0];
        let text = format!("{:?}", e.body);
        let n = e.tel.len();
        let rec = |name: &str| n - 1 - e.tel.iter().position(|b| b.name == name).unwrap();
        assert!(
            text.contains(&format!("Var({}, [Arg", rec("rec1"))),
            "{text}"
        );
        assert!(
            text.contains(&format!("Var({}, [Arg", rec("rec2"))),
            "{text}"
        );
    }

    /// 'go1 z = deep z .back .back (λ x → u3 (h x z) …)' and 'go2 r z = r .back (λ x → u3 (h z x) …)':
    /// x is no argument of the call as it stands, so its type comes from the λ's, which the fields'
    /// own types do not show.
    #[test]
    fn a_lambda_handed_to_a_field_gets_its_type_from_what_the_field_is_taken_of() {
        let (lib, report) = passed("passed", "UnderAField");
        assert!(report.declined.is_empty(), "{:?}", report.declined);
        for helper in ["._.go1", "._.go2"] {
            let recs: Vec<_> = (binders(&lib, helper).into_iter())
                .filter(|(x, _)| x.starts_with("rec"))
                .collect();
            assert_eq!(recs, [("rec".to_string(), true)], "{helper}");
        }
    }

    #[test]
    fn a_place_is_made_general_only_where_a_helper_s_calls_differ_there() {
        let of = |lib: &Library, last: &str| -> Vec<(String, bool)> {
            let recs = binders(lib, last).into_iter();
            recs.filter(|(x, _)| x.starts_with("rec")).collect()
        };
        // 'weigh c (suc a)' and 'weigh c a': one function of the accumulator
        let (lib, _) = passed("slips", "WithDetermines");
        assert_eq!(of(&lib, ".with-238"), [("rec".to_string(), true)]);
        // 'dbl k' twice: one call, as it stands
        let (lib, _) = passed("slips", "DeepHelpers");
        assert_eq!(of(&lib, "._.entry"), [("rec".to_string(), false)]);
    }

    /// 'spine (node l r) with isLeaf l': '… | true = suc (spine r)', '… | false = suc (spine l)'.
    #[test]
    fn a_plain_with_is_matched_in_the_clause_that_has_it() {
        let (lib, report) = passed("slips", "TwoFields");
        let gone: Vec<&str> = report.matched_in_place.iter().map(|q| &*q.text).collect();
        assert_eq!(gone, ["TwoFields.with-74"]);
        assert!(lib.order.iter().all(|q| !q.text.contains(".with-74")));
        let spine_fn = named(&lib, "TwoFields.spine");
        let c = &clauses_of(&lib, &spine_fn).unwrap()[1];
        let Some(Term::PatLam(cases, on)) = c.body.as_deref() else {
            panic!("a match: {:?}", c.body)
        };
        assert!(matches!(&*on[0].value, Term::Def(f, _) if f.text.ends_with(".isLeaf")));
        for (case, (constructor, tree)) in cases.iter().zip([("true", "r"), ("false", "l")]) {
            let Pattern::Con(k, _) = &case.pats[0].value else {
                panic!("a constructor")
            };
            assert!(k.text.ends_with(constructor), "{}", k.text);
            let mut found = Vec::new();
            crate::lift::calls(case.body.as_ref().unwrap(), &spine_fn, 0, &mut found);
            let [call] = found.as_slice() else {
                panic!("one call")
            };
            let on = crate::lift::bare(&call.args[0].value, c.tel.len(), 0).expect("a variable");
            assert_eq!(c.tel[on].name, tree);
        }
    }

    #[test]
    fn a_helper_that_only_names_a_call_is_gone() {
        let (lib, report) = passed("slips", "DeepHelpers");
        let gone: Vec<&str> = report.written_out.iter().map(|q| &*q.text).collect();
        // (one of 'dbl', one of 'tri'; Agda gives both the one name)
        assert_eq!(gone, ["DeepHelpers._.ih", "DeepHelpers._.ih"]);
        assert!(lib.order.iter().all(|q| !q.text.contains(".ih")));
        assert!(lib.entries.keys().all(|q| !q.text.contains(".ih")));
    }

    /// fixtures/with-named-type's 'deep': a with-clause matches on the recursive field and calls the
    /// parent on a part of it.
    #[test]
    fn a_group_that_cannot_be_finished_is_left_as_it_was_and_the_report_says_why() {
        for (fixture, module, parent, why) in [(
            "with-named-type",
            "WithNamedType",
            "WithNamedType.deep",
            "binds itself",
        )] {
            let dump = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join(format!("fixtures/{fixture}/dumps/{module}.dump"));
            let mut before = Library::parse(&std::fs::read_to_string(dump).unwrap()).unwrap();
            let reordered = crate::withs::reorder(&mut before);
            crate::lift::apply(&mut before, &reordered.partly);
            let (after, report) = passed(fixture, module);
            let [(p, said)] = report.declined.as_slice() else {
                panic!("{module}: {:?}", report.declined)
            };
            assert!(
                &*p.text == parent && said.contains(why),
                "{}: {said}",
                p.text
            );
            let users = Users::of_library(&before);
            let mut group = helpers_of(&before, &users, p);
            group.push(p.clone());
            assert!(group.len() > 1);
            for q in group {
                assert!(
                    same_entry(&before.entries[&q], &after.entries[&q]) && after.order.contains(&q),
                    "{}",
                    q.text
                );
            }
        }
    }
}
