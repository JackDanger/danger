// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Plans for the printers of a function's clauses (decl.rs, term.rs). plan_infinitary switches off
//! the case-tree rewrite and the padding for a function that recurses through a function-valued
//! field; may_match_by_equations and root_split answer questions about a function's match.

use super::Emitter;
use super::sig::Slot;
use crate::syntax::{Arg, Clause, Defn, Pattern, QName, Term};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// Can this definition, applied to these arguments, certainly not compute to a variable or a
/// constructor form?
type StuckTest<'a> = dyn Fn(&QName, &[Arg<Rc<Term>>]) -> bool + 'a;

/// antt's induction hypothesis for one of the recursive fields of a clause's pattern. No clause
/// names it: what is read of it is whether antt makes the match by index equations ('eq_indices')
/// and 'name'.
#[derive(Clone, Debug)]
pub struct Hyp {
    /// f', the name that a clause once gave it. It is printed nowhere. function_clauses still keeps
    /// other names off it, only so that the output stays as it was
    pub name: String,
    /// the positions of f's signature the hypothesis takes as arguments, in order: like
    /// 'eq_indices', positions among the binders of Emitter::sig_unfolded(f, arity), which may have
    /// more binders than f's declared signature
    /// (no longer printed: a helper's call of its parent is printed as Agda has it; it goes, with 'arity'
    /// and all that works them out, in a follow-up)
    #[allow(dead_code)]
    pub keep: Vec<usize>,
    /// Some: antt makes this match by index equations (matches §7). The hypothesis then takes these
    /// positions (the index variables), the field and the part of 'keep' below 'arity', all in
    /// signature order; then one 'refl' per index and one for the field; then the rest of 'keep'.
    pub eq_indices: Option<Vec<usize>>,
    /// how many of f's arguments its clauses bind by patterns: the fewest over its clauses that
    /// have a body, which is the count function_clauses prints them with when it can print them
    /// alike. Only those are columns of antt's match; an argument past them stays in the goal,
    /// so in the equation form it comes after the 'refl's
    #[allow(dead_code)]
    pub arity: usize,
}

#[derive(Clone, Debug, Default)]
pub struct ClausePlan {
    /// the hypothesis of the field that the clause recurses through
    pub hyps: Vec<Hyp>,
}

/// What plan_infinitary found. The printers know a clause of the parent again by its telescope and
/// patterns (for_clause), so they leave the clauses of a function with a plan as they are.
#[derive(Clone, Debug)]
pub struct Plan {
    pub parent: QName,
    /// by clause index into the parent's Defn::Function clauses
    pub clauses: HashMap<usize, ClausePlan>,
}

impl Plan {
    /// The clause plan for a clause of the parent. The printers receive the parent's clauses as
    /// the entry's own slice (function_clauses) or as regrouped clones (the copattern field
    /// path), so the clause is identified by address when it is one of the entry's, else by
    /// structural equality of telescope and patterns — a clause's identity for this purpose
    /// (two clauses of one function with the same telescope and the same patterns would have the
    /// same helpers in scope; Agda does not produce such pairs).
    pub fn for_clause(&self, em: &Emitter<'_>, cl: &Clause) -> Option<(usize, ClausePlan)> {
        let e = em.entry(&self.parent)?;
        let Defn::Function(cs) = &e.defn else {
            return None;
        };
        let i = cs
            .iter()
            .position(|c| std::ptr::eq(c, cl))
            .or_else(|| cs.iter().position(|c| c.tel == cl.tel && c.pats == cl.pats))?;
        self.clauses.get(&i).map(|p| (i, p.clone()))
    }
}

type Args = [Arg<Rc<Term>>];
type Visit<'a> = dyn FnMut(&QName, &Args, usize, bool) + 'a;

/// Every application head inside t: (head, args, binders between the entry's root and it, is
/// this Def the receiver of a record projection).
fn walk(em: &Emitter<'_>, t: &Term, d: usize, f: &mut Visit<'_>) {
    walk_r(em, t, d, false, f)
}

/// 'recv': t stands as the receiver of a projection ('t .π', possibly '.π .π' …').
fn walk_r(em: &Emitter<'_>, t: &Term, d: usize, recv: bool, f: &mut Visit<'_>) {
    match t {
        Term::Var(_, args) | Term::Meta(_, args) => {
            args.iter().for_each(|a| walk(em, &a.value, d, f))
        }
        Term::Con(c, args) => {
            f(c, args, d, false);
            args.iter().for_each(|a| walk(em, &a.value, d, f))
        }
        Term::Def(p, args) => {
            if let Some(fi) = em.fields.get(p) {
                // a projection applied: its receiver may be 'parent v̄' (the copattern self),
                // or a projection of it in turn
                let npars = em.records.get(&fi.record).map_or(0, |r| r.npars);
                f(p, args, d, false);
                for (i, a) in args.iter().enumerate() {
                    walk_r(em, &a.value, d, i == npars, f);
                }
                return;
            }
            f(p, args, d, recv);
            args.iter().for_each(|a| walk(em, &a.value, d, f))
        }
        Term::Lam(_, _, b) => walk(em, b, d + 1, f),
        Term::PatLam(cs, args) => {
            cs.iter().for_each(|c| walk_clause(em, c, d, f));
            args.iter().for_each(|a| walk(em, &a.value, d, f))
        }
        Term::Pi(a, _, b) => {
            walk(em, &a.value, d, f);
            walk(em, b, d + 1, f);
        }
        Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => walk(em, l, d, f),
        _ => {}
    }
}

fn walk_pat(em: &Emitter<'_>, p: &Pattern, d: usize, f: &mut Visit<'_>) {
    match p {
        Pattern::Con(c, ps) => {
            f(c, &[], d, false);
            ps.iter().for_each(|a| walk_pat(em, &a.value, d, f));
        }
        Pattern::Dot(t) => walk(em, t, d, f),
        Pattern::Proj(q) => f(q, &[], d, false),
        _ => {}
    }
}

/// A clause standing under d outer binders: telescope entry i under d+i, patterns and body
/// under d+n. With d = 0 a telescope position t is Var(D-1-t) at any visit depth D.
fn walk_clause(em: &Emitter<'_>, c: &Clause, d: usize, f: &mut Visit<'_>) {
    let n = c.tel.len();
    for (i, b) in c.tel.iter().enumerate() {
        walk(em, &b.ty, d + i, f);
    }
    for p in &c.pats {
        walk_pat(em, &p.value, d + n, f);
    }
    if let Some(b) = &c.body {
        walk(em, b, d + n, f);
    }
}

// (the signs of a lifted where-helper in a dump: crate::lifted)
use crate::lifted::is_pos;

pub(super) fn clauses_of<'e>(em: &'e Emitter<'_>, q: &QName) -> Option<&'e [Clause]> {
    crate::lifted::clauses_of(em.lib, q)
}

/// f's root split: the leftmost position where every clause has a data-constructor or
/// literal pattern (antt's exact-split choice, matches §4.5). None for a copattern or split-free f.
pub fn root_split(em: &Emitter<'_>, cs: &[Clause]) -> Option<usize> {
    let width = cs.iter().map(|c| c.pats.len()).min()?;
    (0..width).find(|&k| {
        cs.iter().all(|c| match &c.pats[k].value {
            Pattern::Con(c, _) => em
                .ctors
                .get(c)
                .is_some_and(|(owner, _)| !em.records.contains_key(owner)),
            Pattern::Lit(crate::syntax::Literal::Nat(_)) => true,
            _ => false,
        })
    })
}

/// The positions of f's signature the hypothesis at root split k takes: every binder except k
/// itself, the matched type's index variables, levels, IsOne proofs, and what antt fixes: what the
/// parameters depend on and what those arguments' types depend on in turn (matches §5.1/(b)), not
/// what only an index variable's type mentions. Err with the reason where the dump does not settle
/// a dependence, or where binder k's type is no data type applied and mentions an earlier argument.
fn kept_positions(
    em: &Emitter<'_>,
    fname: &str,
    sig: &super::sig::Sig,
    k: usize,
) -> Result<Vec<usize>, String> {
    let nb = sig.binders.len();
    if k >= nb {
        return Err("the matched position is past the signature's binders".into());
    }
    // 'pinned': left out of the hypothesis's arguments
    let pinned: HashSet<usize> = match &*sig.binders[k].ty {
        Term::Def(dt, dargs)
            if matches!(em.entry(dt).map(|e| &e.defn), Some(Defn::Data { .. })) =>
        {
            let Some(Defn::Data { pars, .. }) = em.entry(dt).map(|e| &e.defn) else {
                unreachable!("tested by the guard")
            };
            let npars = (*pars).min(dargs.len());
            let params: Vec<Rc<Term>> = dargs[..npars].iter().map(|a| a.value.clone()).collect();
            let mut pinned = pinned_by_parameters(em, fname, sig, k, &params)?;
            // an index variable (or what a compound index depends on) is not an argument of the
            // plain hypothesis; nothing is pinned through it
            let cx = DepCx { em, sig, base: k };
            // (a doubt refuses only if nothing certain leaves that argument out after all)
            let mut doubts: Vec<(usize, String)> = Vec::new();
            for j in (0..k).filter(|j| counts(sig, *j)) {
                for a in &dargs[npars..] {
                    let dep = match &*a.value {
                        // (a bare variable is an index variable whatever its type: no η-law of
                        // its type is asked about)
                        Term::Var(x, xs) if xs.is_empty() => {
                            if *x == k - 1 - j {
                                Depends::Yes
                            } else {
                                Depends::No
                            }
                        }
                        t => cx.depends(t, k - 1 - j, &mut Vec::new()),
                    };
                    match dep {
                        Depends::Yes => {
                            pinned.insert(j);
                        }
                        Depends::Unsure(what) => doubts.push((
                            j,
                            doubt(
                                fname,
                                sig,
                                j,
                                "an index of the matched argument's type",
                                &what,
                            ),
                        )),
                        Depends::No => {}
                    }
                }
            }
            if let Some((_, why)) = doubts.into_iter().find(|(j, _)| !pinned.contains(j)) {
                return Err(why);
            }
            pinned
        }
        other => {
            if let Some(j) = (0..k).find(|j| counts(sig, *j) && other.mentions(k - 1 - j)) {
                return Err(format!(
                    "agda2antt cannot tell which of {fname}'s arguments antt's induction hypothesis takes, so it writes no hypothesis and the group stays holes. The hypothesis leaves out every argument that a parameter of the matched argument's data type depends on (matches §6.5), and {fname}'s signature writes that type through a definition, so it does not show which of the arguments the type mentions (argument {} is one) go into a parameter. Write the data type itself in {fname}'s signature in the Agda source and make the dump again, or fill the holes by hand or with an override (README, 'overrides')",
                    arg_name(sig, j)
                ));
            }
            HashSet::new()
        }
    };
    Ok((0..nb)
        .filter(|j| *j != k && !pinned.contains(j))
        .filter(|j| matches!(sig.binders[*j].slot, Slot::Implicit | Slot::Explicit))
        .collect())
}

/// Is position j an argument of antt's function at all (not a universe level, which is no
/// argument of a hypothesis, nor an IsOne proof, which antt does not write)?
fn counts(sig: &super::sig::Sig, j: usize) -> bool {
    matches!(sig.binders[j].slot, Slot::Implicit | Slot::Explicit)
}

/// How a refusal names argument j of a signature.
fn arg_name(sig: &super::sig::Sig, j: usize) -> String {
    match sig.binders[j].name.as_str() {
        "" | "_" => format!("number {} (hidden ones counted)", j + 1),
        name => format!("'{name}'"),
    }
}

/// The refusal for a dependence that cannot be read off the dump.
fn doubt(fname: &str, sig: &super::sig::Sig, j: usize, place: &str, what: &str) -> String {
    format!(
        "agda2antt cannot tell which of {fname}'s arguments antt's induction hypothesis takes, so it writes no hypothesis and the group stays holes. The hypothesis leaves out every argument that the parameters or indices of the matched argument's type depend on after definitions are unfolded (matches §10.1). From the dump agda2antt cannot tell whether {place} depends on argument {}: it occurs there inside {what}. Fill the holes by hand or with an override (README, 'overrides')",
        arg_name(sig, j)
    )
}

/// What the terms 'params' (the parameter arguments of the matched argument's type, binder k of
/// 'sig') depend on among the earlier binders, and what those binders' types depend on in turn:
/// the positions antt pins (matches §5). Err where a dependence cannot be read off the dump.
fn pinned_by_parameters(
    em: &Emitter<'_>,
    fname: &str,
    sig: &super::sig::Sig,
    k: usize,
    params: &[Rc<Term>],
) -> Result<HashSet<usize>, String> {
    let mut pins: HashSet<usize> = HashSet::new();
    let mut work: Vec<usize> = Vec::new();
    // A doubt refuses only if nothing certain fixes that argument after all: in 'Q (len n v)' with
    // 'v : Vec n' the function is stuck on v, and n is fixed through v's type whatever 'len' does
    // with it.
    let mut doubts: Vec<(usize, String)> = Vec::new();
    let cx = DepCx { em, sig, base: k };
    for p in (0..k).filter(|p| counts(sig, *p)) {
        match cx.any_term(params.iter().map(|a| &**a), k - 1 - p) {
            Depends::Yes => work.push(p),
            Depends::Unsure(what) => doubts.push((
                p,
                doubt(
                    fname,
                    sig,
                    p,
                    "a parameter of the matched argument's type",
                    &what,
                ),
            )),
            Depends::No => {}
        }
    }
    while let Some(p) = work.pop() {
        if pins.insert(p) {
            let cx = DepCx { em, sig, base: p };
            for j in (0..p).filter(|j| counts(sig, *j)) {
                match cx.depends(&sig.binders[p].ty, p - 1 - j, &mut Vec::new()) {
                    Depends::Yes => work.push(j),
                    Depends::Unsure(what) => doubts.push((
                        j,
                        doubt(
                            fname,
                            sig,
                            j,
                            &format!(
                                "the type of argument {}, which the hypothesis leaves out,",
                                arg_name(sig, p)
                            ),
                            &what,
                        ),
                    )),
                    Depends::No => {}
                }
            }
        }
    }
    match doubts.into_iter().find(|(j, _)| !pins.contains(j)) {
        Some((_, why)) => Err(why),
        None => Ok(pins),
    }
}

/// Does a term depend on a variable in antt's sense, as far as the dump shows? antt (matches §5;
/// lower.rs free_vars_exact) puts a fresh variable in the variable's place, evaluates again and
/// compares the two terms AT THEIR TYPE, so a variable that a definition computes away, or that
/// stands in a term of a type with one value only (η at a record), is not depended on.
/// Every Yes and No holds whether antt's copy of an unfolded name is whole or a hole (opaque).
#[derive(Clone, Debug, PartialEq, Eq)]
enum Depends {
    /// the variable does not occur, or only in a record's parameters at a projection, which antt's
    /// term lacks (one that a one-clause definition computes away is a doubt: 'depends_fuel')
    No,
    /// it occurs where neither computation nor an η-law can erase it
    Yes,
    /// it occurs, and whether antt finds a dependence cannot be read off the dump: what it
    /// stands in, for the refusal
    Unsure(String),
}

/// The signature whose binders a term asked about lives under.
struct DepCx<'a, 'e> {
    em: &'a Emitter<'e>,
    sig: &'a super::sig::Sig,
    /// how many of 'sig''s binders are in scope at the root of the term asked about
    base: usize,
}

/// The types of the variables bound INSIDE the term asked about, innermost last: a Π's domain;
/// None for a λ's, which the dump does not give.
type Locals = Vec<Option<Rc<Term>>>;

impl DepCx<'_, '_> {
    /// Over several terms of one context: Yes if any is, else the first doubt, else No.
    fn any_term<'t>(&self, ts: impl Iterator<Item = &'t Term>, x: usize) -> Depends {
        let mut doubt: Option<String> = None;
        for t in ts {
            match self.depends(t, x, &mut Vec::new()) {
                Depends::Yes => return Depends::Yes,
                Depends::Unsure(w) => {
                    doubt.get_or_insert(w);
                }
                Depends::No => {}
            }
        }
        doubt.map_or(Depends::No, Depends::Unsure)
    }

    /// Over the arguments of a head that antt compares argument by argument.
    fn any_arg<'t>(
        &self,
        args: impl Iterator<Item = &'t Arg<Rc<Term>>>,
        x: usize,
        locals: &mut Locals,
    ) -> Depends {
        let mut doubt: Option<String> = None;
        for a in args.filter(|a| a.value.mentions(x)) {
            // (what becomes of an irrelevant or an erased argument in the emitted text is not
            // looked at here)
            if !a.info.relevant || !a.info.omega {
                doubt.get_or_insert("an irrelevant or erased argument".into());
                continue;
            }
            match self.depends(&a.value, x, locals) {
                Depends::Yes => return Depends::Yes,
                Depends::Unsure(w) => {
                    doubt.get_or_insert(w);
                }
                Depends::No => {}
            }
        }
        doubt.map_or(Depends::No, Depends::Unsure)
    }

    /// The type of variable y as seen under 'locals'.
    fn type_of(&self, y: usize, locals: &Locals) -> Option<Term> {
        let ty = if y < locals.len() {
            locals[locals.len() - 1 - y].clone()?
        } else {
            let p = self.base.checked_sub(1 + (y - locals.len()))?;
            self.sig.binders.get(p)?.ty.clone()
        };
        // (the type lives where its binder stands, y + 1 binders out)
        Some(crate::syntax::db::shift(&ty, y as isize + 1, 0))
    }

    /// The type of a head of type 'ty' applied to 'args', all in one context. A one-clause name
    /// for a function type ('Op = ℕ → ℕ') is read through. None where 'ty' does not show that many
    /// binders.
    fn applied(&self, mut ty: Term, args: &Args) -> Option<Term> {
        for a in args {
            let mut fuel = 4;
            while let Term::Def(f, fargs) = &ty {
                if fuel == 0 {
                    return None;
                }
                ty = self.unfold_alias(f, fargs)?;
                fuel -= 1;
            }
            let Term::Pi(_, _, b) = &ty else { return None };
            ty = crate::syntax::db::subst(b, 0, std::slice::from_ref(&a.value));
        }
        Some(ty)
    }

    /// Is it certain that no η-law of antt's makes two terms of this type equal whatever they are
    /// (a type "with content")? A data type, a universe, a user's postulate or a variable, a type
    /// that a function by clauses or a record's field is stuck on, a function type into one of
    /// these, a record with a field of such a type. (Every record is taken to have η, which is
    /// antt's; in doubt, false.)
    fn has_content(&self, ty: &Term, fuel: usize) -> bool {
        match ty {
            Term::Pi(_, _, b) => self.has_content(b, fuel),
            Term::Sort(_) | Term::Var(..) => true,
            Term::Def(d, args) => match self.em.entry(d).map(|e| &e.defn) {
                Some(Defn::Data { .. }) => true,
                // (a user's postulate is opaque for antt; Agda's cubical built-ins, PathP and the
                // rest, are antt's own type formers with their own η-laws)
                Some(Defn::Axiom) => !has_override(self.em, d) && !cubical_builtin(d),
                Some(Defn::Record { fields, .. }) if fuel > 0 => {
                    let npars = self.em.records.get(d).map_or(args.len(), |r| r.npars);
                    let Some(pars) = args.get(..npars) else {
                        return false;
                    };
                    // the field's type at these parameters and an unknown record value
                    let mut with_self = pars.to_vec();
                    with_self.push(Arg {
                        info: crate::syntax::ArgInfo {
                            visibility: crate::syntax::Visibility::Visible,
                            relevant: true,
                            omega: true,
                        },
                        value: Rc::new(Term::Unknown),
                    });
                    fields.iter().any(|f| {
                        self.em
                            .entry(&f.value)
                            .and_then(|fe| self.applied((*fe.ty).clone(), &with_self))
                            .is_some_and(|fty| self.has_content(&fty, fuel - 1))
                    })
                }
                // a name for a type ('DecEq A = (x y : A) → Dec (x ≡ y)'): what it stands for; a
                // type that a function by clauses is stuck on ('El c') has no η-law at all
                Some(Defn::Function(_)) if fuel > 0 => match self.unfold_alias(d, args) {
                    Some(u) => self.has_content(&u, fuel - 1),
                    None => self.stuck(ty),
                },
                _ => false,
            },
            _ => false,
        }
    }

    /// One step of unfolding for a definition that antt unfolds just as the dump does, if its copy
    /// came out whole: one clause over variable or record patterns (Emitter::unfold_once) and no
    /// hand-written override, which may compute otherwise. Where the copy is a hole antt holds the
    /// name opaque, so only answers that hold either way are drawn from this (see its callers).
    fn unfold_alias(&self, f: &QName, args: &Args) -> Option<Term> {
        // (a record's field is a one-clause function over the record's pattern in the dump, and
        // unfolds to itself at a variable: it is no name for anything)
        if has_override(self.em, f) || self.em.fields.contains_key(f) {
            return None;
        }
        self.em.unfold_once(f, args)
    }

    /// The type of a variable or a definition applied, where the dump shows it. (At a record's
    /// field reflection gives 'unknown' for the record's parameters: they are read off the
    /// receiver's type.)
    fn type_of_applied(&self, t: &Term, locals: &Locals) -> Option<Term> {
        match t {
            Term::Var(y, args) => self.applied(self.type_of(*y, locals)?, args),
            Term::Def(f, args) => {
                let mut args = args.clone();
                if let Some(fi) = self.em.fields.get(f) {
                    let npars = self.em.records.get(&fi.record).map_or(0, |r| r.npars);
                    let mut at = self.type_of_applied(&args.get(npars)?.value, locals);
                    // (the receiver's type may be written through a name, 'BN = B2 ℕ ℕ')
                    for _ in 0..4 {
                        match &at {
                            Some(Term::Def(r, rargs)) if *r != fi.record => {
                                at = self.unfold_alias(r, rargs);
                            }
                            _ => break,
                        }
                    }
                    if let Some(Term::Def(r, rargs)) = at
                        && r == fi.record
                        && rargs.len() >= npars
                    {
                        for (a, p) in args.iter_mut().zip(&rargs[..npars]) {
                            a.value = p.value.clone();
                        }
                    }
                }
                self.applied((*self.em.entry(f)?.ty).clone(), &args)
            }
            _ => None,
        }
    }

    /// Is t certainly a term antt cannot compute further, whatever its variables stand for: a
    /// variable or a postulate applied, a record's field of such a term, a function by clauses
    /// applied to such a term at its first match (spine's terms, with no variable asked about)?
    fn stuck(&self, t: &Term) -> bool {
        match t {
            Term::Var(..) => true,
            Term::Def(f, args) if !has_override(self.em, f) => {
                match self.em.entry(f).map(|e| &e.defn) {
                    Some(Defn::Axiom) => !cubical_builtin(f),
                    Some(Defn::Function(cs)) => {
                        if let Some(fi) = self.em.fields.get(f) {
                            let npars = self.em.records.get(&fi.record).map_or(0, |r| r.npars);
                            return args.get(npars).is_some_and(|a| self.stuck(&a.value));
                        }
                        !cs.iter()
                            .any(|c| c.pats.iter().any(|p| matches!(p.value, Pattern::Proj(_))))
                            && root_split(self.em, cs)
                                .and_then(|r| args.get(r))
                                .is_some_and(|a| self.stuck(&a.value))
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// For a term antt cannot compute further (a variable or a postulate applied; a record's field
    /// of such a term; a function by clauses applied to such a term at its first match, antt's root
    /// split): does its head or any argument antt compares depend on x? None: not seen to be such a
    /// term. The caller asks whether the term's TYPE lets two such terms differ.
    fn spine(&self, t: &Term, x: usize, locals: &mut Locals) -> Option<Depends> {
        match t {
            Term::Var(y, _) if *y == x => Some(Depends::Yes),
            Term::Var(_, args) => Some(self.any_arg(args.iter(), x, locals)),
            Term::Def(f, args) if !has_override(self.em, f) => {
                match &self.em.entry(f)?.defn {
                    Defn::Axiom if cubical_builtin(f) => None,
                    Defn::Axiom => Some(self.any_arg(args.iter(), x, locals)),
                    Defn::Function(cs) => {
                        // a field: antt's term is the receiver projected (the record's
                        // parameters are no part of it), applied to what follows
                        if let Some(fi) = self.em.fields.get(f) {
                            let npars = self.em.records.get(&fi.record).map_or(0, |r| r.npars);
                            let recv = self.spine(&args.get(npars)?.value, x, locals)?;
                            if recv == Depends::Yes {
                                return Some(recv);
                            }
                            return Some(
                                match (recv, self.any_arg(args.iter().skip(npars + 1), x, locals)) {
                                    (_, Depends::Yes) => Depends::Yes,
                                    (u @ Depends::Unsure(_), _) | (_, u @ Depends::Unsure(_)) => u,
                                    _ => Depends::No,
                                },
                            );
                        }
                        if cs
                            .iter()
                            .any(|c| c.pats.iter().any(|p| matches!(p.value, Pattern::Proj(_))))
                        {
                            return None;
                        }
                        // stuck at antt's first match: the matched term decides; whether the
                        // function uses another argument at all is not looked into
                        let r = root_split(self.em, cs)?;
                        let at = self.spine(&args.get(r)?.value, x, locals)?;
                        if at == Depends::Yes {
                            return Some(at);
                        }
                        let elsewhere = args
                            .iter()
                            .enumerate()
                            .any(|(i, a)| i != r && a.value.mentions(x));
                        Some(if elsewhere {
                            Depends::Unsure(format!(
                                "an argument of the definition {}, which may or may not use it",
                                f.text
                            ))
                        } else {
                            at
                        })
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Does t, a term under 'locals' binders bound inside the term first asked about, depend on
    /// variable x (counted from the innermost binder there)?
    fn depends(&self, t: &Term, x: usize, locals: &mut Locals) -> Depends {
        self.depends_fuel(t, x, locals, 8)
    }

    /// 'fuel': how many definitions may still be unfolded on the way down.
    fn depends_fuel(&self, t: &Term, x: usize, locals: &mut Locals, fuel: usize) -> Depends {
        if !t.mentions(x) {
            return Depends::No;
        }
        if let Some(of_spine) = self.spine(t, x, locals) {
            if of_spine == Depends::No {
                return of_spine;
            }
            return match self.type_of_applied(t, locals) {
                Some(ty) if self.has_content(&ty, 4) => of_spine,
                Some(_) => Depends::Unsure(
                    "a term of a type that agda2antt cannot see to have more than one value (a record with no fields has one, and antt then finds no dependence)"
                        .into(),
                ),
                None => Depends::Unsure("a term whose type the dump does not show".into()),
            };
        }
        match t {
            // a constructor, and a data or record type applied: antt compares every argument
            Term::Con(_, args) => self.any_arg(args.iter(), x, locals),
            // (and Agda's path type, which is a type former of antt's)
            Term::Def(f, args)
                if matches!(
                    self.em.entry(f).map(|e| &e.defn),
                    Some(Defn::Data { .. } | Defn::Record { .. })
                ) || (f.is(PATHP) && f.genuine()) =>
            {
                self.any_arg(args.iter(), x, locals)
            }
            // a one-clause name is unfolded; but "computed away" is antt's to say: where its copy
            // of the name is a hole it holds the name opaque, and the argument stays
            Term::Def(f, args) => match self.unfold_alias(f, args) {
                Some(u) if fuel > 0 => match self.depends_fuel(&u, x, locals, fuel - 1) {
                    Depends::No => Depends::Unsure(format!(
                        "an application of the definition {}, which computes it away in Agda: whether antt finds a dependence turns on how its own copy of that definition came out",
                        f.text
                    )),
                    known => known,
                },
                _ => Depends::Unsure(format!(
                    "an application of the definition {}, which may compute it away",
                    f.text
                )),
            },
            Term::Lam(_, _, b) => {
                locals.push(None);
                let r = self.depends_fuel(b, x + 1, locals, fuel);
                locals.pop();
                r
            }
            Term::Pi(a, _, b) => {
                let l = self.depends_fuel(&a.value, x, locals, fuel);
                if l == Depends::Yes {
                    return l;
                }
                locals.push(Some(a.value.clone()));
                let r = self.depends_fuel(b, x + 1, locals, fuel);
                locals.pop();
                match (l, r) {
                    (_, Depends::Yes) => Depends::Yes,
                    (u @ Depends::Unsure(_), _) | (_, u @ Depends::Unsure(_)) => u,
                    _ => Depends::No,
                }
            }
            Term::Sort(_) => Depends::Unsure("a universe level".into()),
            _ => Depends::Unsure("a term agda2antt does not look into".into()),
        }
    }
}

/// Agda's path type, which the converter writes as antt's own.
const PATHP: &str = "Agda.Primitive.Cubical.PathP";

/// Is q one of Agda's cubical built-ins (PathP, Sub, Partial, I, IsOne, …)? The dump shows them
/// as postulates; for antt they are its own primitives, with computation and η-laws of their own.
fn cubical_builtin(q: &QName) -> bool {
    (q.text.starts_with("Agda.Primitive.Cubical.") || q.text.starts_with("Agda.Builtin.Cubical."))
        && q.genuine()
}

/// Has q a hand-written override (overrides/<Module>/<local>.antt)? antt's copy of q is then
/// whatever that file says: it may compute otherwise than the dump's clauses.
fn has_override(em: &Emitter<'_>, q: &QName) -> bool {
    em.overrides.as_ref().is_some_and(|dir| {
        em.names.get(q).is_some_and(|n| {
            dir.join(em.names.found_in(&n.module))
                .join(format!("{}.antt", n.local))
                .is_file()
        })
    })
}

/// Could 'f xs' compute to a term antt sees a pattern shape in (then antt may see one where
/// the declared type shows a definition)? False only where the dump shows that it cannot; in
/// doubt, true. 'own': the variables a match is stuck on for good; 'whole': 'f xs' is all of it.
fn may_unfold_to_a_shape(
    em: &Emitter<'_>,
    f: &QName,
    xs: &[Arg<Rc<Term>>],
    own: &dyn Fn(usize) -> bool,
    whole: bool,
    fuel: usize,
) -> bool {
    // a record's field applied to its record computes only if the record does: stuck on one of
    // the constructor's own variables, in doubt on anything else but a definition
    if let Some(fi) = em.fields.get(f) {
        let npars = em.records.get(&fi.record).map_or(0, |r| r.npars);
        return match xs.get(npars).map(|a| &*a.value) {
            Some(Term::Var(x, _)) => !own(*x),
            Some(Term::Def(g, ys)) if fuel > 0 => {
                may_unfold_to_a_shape(em, g, ys, own, false, fuel - 1)
            }
            _ => true,
        };
    }
    let Some(cs) = clauses_of(em, f) else {
        // a postulate or a type former is neutral; anything else without clauses is unknown
        return !matches!(
            em.entry(f).map(|e| &e.defn),
            Some(Defn::Axiom | Defn::Data { .. } | Defn::Record { .. })
        );
    };
    // (a function defined by copatterns computes field by field: which clause answers depends on
    // the projection applied outside, which is not looked at here)
    if cs
        .iter()
        .any(|c| c.pats.iter().any(|p| matches!(p.value, Pattern::Proj(_))))
    {
        return true;
    }
    for c in cs {
        for (i, p) in c.pats.iter().enumerate() {
            // (a record constructor pattern matches nothing: the function computes through η)
            let matches_here = match &p.value {
                Pattern::Con(k, _) => em
                    .ctors
                    .get(k)
                    .is_some_and(|(owner, _)| !em.records.contains_key(owner)),
                Pattern::Lit(_) => true,
                _ => false,
            };
            if matches_here {
                // stuck only on one of the constructor's own variables (applied or not); a
                // definition there may itself compute; anything else is in doubt
                return match xs.get(i).map(|a| &*a.value) {
                    Some(Term::Var(x, _)) => !own(*x),
                    Some(Term::Def(g, ys)) if fuel > 0 => {
                        may_unfold_to_a_shape(em, g, ys, own, false, fuel - 1)
                    }
                    _ => true,
                };
            }
        }
    }
    // no clause matches anything: f unfolds to its first clause's body, with f's arguments
    // put for the clause's variables (so that what is looked at next stands in the context 'own'
    // speaks of); a clause that binds a variable otherwise than by a variable pattern, or an
    // application that leaves arguments out, is in doubt
    // (no clause at all: in doubt; a first clause without a body: an absurd clause that matches
    // nothing, so the function's domain is empty and it never computes)
    let Some(c) = cs.first() else { return true };
    let Some(body) = &c.body else { return false };
    let n = c.tel.len();
    let mut sigma: Vec<Option<Rc<Term>>> = vec![None; n];
    for (p, a) in c.pats.iter().zip(xs) {
        if let Pattern::Var(x) = p.value
            && x < n
        {
            sigma[x] = Some(a.value.clone());
        }
    }
    let Some(sigma) = sigma.into_iter().collect::<Option<Vec<_>>>() else {
        return true;
    };
    // (arguments past the clause's patterns go on to the body: a module application's copy is
    // such a clause, 'M'.f = M.f a' for 'open M a')
    match crate::syntax::db::subst(body, 0, &sigma) {
        Term::Def(g, mut ys) if fuel > 0 => {
            ys.extend(xs.iter().skip(c.pats.len()).cloned());
            may_unfold_to_a_shape(em, &g, &ys, own, whole, fuel - 1)
        }
        // (as the whole term only: a projection of such a value, or a match on it, computes)
        Term::Con(k, _) if whole && declared_record_constructor(em, &k) => false,
        _ => true,
    }
}

/// Is 'c' the constructor of a record with named fields (any record but the built-in Σ)? antt
/// sees a pattern shape in a variable, a data constructor over shapes and a positional tuple
/// only: never in such a record's value.
fn declared_record_constructor(em: &Emitter<'_>, c: &QName) -> bool {
    em.ctors
        .get(c)
        .is_some_and(|(owner, _)| em.records.contains_key(owner) && !em.is_sigma(owner))
}

/// How sure agda2antt is that antt sees no pattern shape in a term of a declared index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NoShape {
    /// antt certainly sees none (a stuck definition, a constructor's own variable applied, a
    /// constructor short of its fields, a value of a record with named fields): the match goes
    /// by index equations
    Certain,
    /// agda2antt cannot vouch either way (for example a parameter not seen passed as a
    /// variable, a constructor that is not in the dump, a definition that may unfold)
    Unsure,
}

/// What in a declared index keeps it from being a variable or constructors applied to
/// variables: its description for a message, and how sure that is (make_hyp's 'culprit').
#[derive(Clone, Debug)]
struct Culprit {
    shown: String,
    sure: NoShape,
}

impl NoShape {
    fn certain_if(certain: bool) -> NoShape {
        if certain {
            NoShape::Certain
        } else {
            NoShape::Unsure
        }
    }
}

impl Culprit {
    fn new(shown: impl Into<String>, sure: NoShape) -> Culprit {
        Culprit {
            shown: shown.into(),
            sure,
        }
    }
    fn certain(&self) -> bool {
        self.sure == NoShape::Certain
    }
}

/// Of the culprits found in a declared index: a certain one if there is any, else the first.
fn certain_first(found: Vec<Culprit>) -> Option<Culprit> {
    found
        .iter()
        .find(|c| c.certain())
        .cloned()
        .or_else(|| found.into_iter().next())
}

/// The hypothesis of clause 'cl' of 'parent' for a recursive field of its pattern at the root split
/// 'k': what it takes as arguments, and whether antt makes the match by index equations. Err: why
/// that cannot be told.
#[allow(clippy::too_many_arguments)]
fn make_hyp(
    em: &Emitter<'_>,
    parent: &QName,
    plocal: &str,
    psig: &super::sig::Sig,
    cl: &Clause,
    k: usize,
    arity: usize,
    module_locals: &HashSet<String>,
    taken: &[String],
) -> Result<Hyp, String> {
    let keep = kept_positions(em, &parent.text, psig, k)?;
    // either form of the hypothesis written below wants the matched type's
    // indices in f's signature to be distinct variables; a compound or repeated
    // index there has equations of another shape, which are not written
    if let Some(b) = psig.binders.get(k)
        && let Term::Def(dt, dargs) = &*b.ty
        && let Some(Defn::Data { pars, .. }) = em.entry(dt).map(|e| &e.defn)
    {
        let mut seen: Vec<usize> = Vec::new();
        for a in dargs.iter().skip(*pars) {
            match &*a.value {
                Term::Var(x, xs) if xs.is_empty() && !seen.contains(x) => seen.push(*x),
                _ => {
                    return Err(format!(
                        "{}'s matched argument has a compound or repeated index in {}'s signature (its induction hypothesis takes index equations of another shape, which agda2antt does not write). Fill the holes by hand or with an override (README, 'overrides')",
                        parent.text, parent.text
                    ));
                }
            }
        }
    }
    // Rules 1–2 also want every constructor's TARGET index (the index at which the
    // constructor's own type ends) to be a variable or constructors applied to
    // variables; at anything else antt makes the whole split by index equations
    // (matches §10.1; rule3_forced
    // in split.rs) and every hypothesis of the match takes the equations. antt
    // tests the target with the parameters instantiated and definitions
    // unfolded; this reads the declared type, so it is an approximation: a
    // parameter inside a target is taken for a variable only where the matched
    // argument passes a variable for it, a record constructor is taken for a
    // constructor only for the built-in Σ, a constructor must be applied to all
    // its fields, and a definition that would unfold to a constructor form is
    // refused all the same. The data type is read off the clause's own pattern (the signature
    // may name it through an alias).
    let mut eq_indices: Option<Vec<usize>> = None;
    if let Some(Pattern::Con(pc, _)) = cl.pats.get(k).map(|p| &p.value)
        && let Some((dt, _)) = em.ctors.get(pc)
        && let Some(Defn::Data { pars, cons }) = em.entry(dt).map(|e| &e.defn)
    {
        // 'equations': some constructor's target certainly is no shape, so antt
        // makes the match by index equations; 'possible': the first reason why
        // it may
        let mut equations = false;
        let mut possible: Option<String> = None;
        // what the matched argument passes for each parameter, where the
        // signature shows it
        let passed: Option<&[Arg<Rc<Term>>]> = match psig.binders.get(k).map(|b| &*b.ty) {
            Some(Term::Def(d, dargs)) if d == dt => Some(dargs.as_slice()),
            _ => None,
        };
        let bare = |t: &Term| matches!(t, Term::Var(_, xs) if xs.is_empty());
        for c in cons {
            let Some(ce) = em.entry(c) else {
                return Err(format!(
                    "{} matches on an argument of type {}, whose constructor {} has no type in the dump, so agda2antt cannot tell which form antt's induction hypotheses take there. Fill the holes by hand or with an override (README, 'overrides')",
                    parent.text, dt.text, c.text
                ));
            };
            let mut depth: usize = 0;
            let mut t: &Term = &ce.ty;
            while let Term::Pi(_, _, cod) = t {
                t = cod;
                depth += 1;
            }
            // (a path constructor of a higher inductive type ends in a path
            // type, not in the data type: it has no target index; a point
            // constructor whose declared type ends in a definition that reduces
            // to the data type is skipped too: antt refuses that declaration)
            let Term::Def(d2, targs) = t else { continue };
            if d2 != dt {
                continue;
            }
            // what in 't' keeps it from being a variable or constructors applied to
            // variables, if anything, and whether antt certainly sees no shape
            // there either
            fn culprit(
                t: &Term,
                depth: usize,
                pars: usize,
                ok_par: &dyn Fn(usize) -> bool,
                fields_of: &dyn Fn(&QName) -> Option<usize>,
                declared_record: &dyn Fn(&QName) -> bool,
                stuck: &StuckTest<'_>,
            ) -> Option<Culprit> {
                match t {
                    Term::Var(x, xs) if xs.is_empty() => match depth.checked_sub(1 + x) {
                        Some(at) if at >= pars || ok_par(at) => None,
                        _ => Some(Culprit::new(
                            "a parameter of the type for which the matched argument is not seen to pass a variable",
                            NoShape::Unsure,
                        )),
                    },
                    // (a parameter applied may compute once antt instantiates it)
                    Term::Var(x, _) => Some(Culprit::new(
                        "a variable applied to arguments",
                        NoShape::certain_if(depth.checked_sub(1 + x).is_some_and(|at| at >= pars)),
                    )),
                    // (reflection shows a constructor's own parameters as
                    // 'unknown': they are no part of the shape; antt wants the
                    // constructor applied to all its fields)
                    Term::Con(c, xs) => {
                        let given: Vec<_> = xs
                            .iter()
                            .filter(|a| !matches!(&*a.value, Term::Unknown))
                            .collect();
                        // (antt sees no shape in a term any part of which is no shape, so a
                        // CERTAIN culprit decides wherever it stands: under a constructor
                        // agda2antt is unsure of, and after an unsure culprit found first)
                        let inside = |given: &[&Arg<Rc<Term>>]| -> Option<Culprit> {
                            certain_first(
                                given
                                    .iter()
                                    .filter_map(|a| {
                                        culprit(
                                            &a.value,
                                            depth,
                                            pars,
                                            ok_par,
                                            fields_of,
                                            declared_record,
                                            stuck,
                                        )
                                    })
                                    .collect(),
                            )
                        };
                        match fields_of(c) {
                            None if declared_record(c) => Some(Culprit::new(
                                format!("{}, the constructor of a record with named fields", c.text),
                                NoShape::Certain,
                            )),
                            None => inside(&given).filter(Culprit::certain).or_else(|| {
                                Some(Culprit::new(
                                    format!(
                                        "{}, which agda2antt does not know as a constructor of a data type",
                                        c.text
                                    ),
                                    NoShape::Unsure,
                                ))
                            }),
                            Some(n) if n != given.len() => Some(Culprit::new(
                                format!(
                                    "the constructor {} applied to {} argument(s) where its declared type takes {}",
                                    c.text,
                                    given.len(),
                                    n
                                ),
                                NoShape::certain_if(n > given.len() && given.len() == xs.len()),
                            )),
                            Some(_) => inside(&given),
                        }
                    }
                    Term::Lit(crate::syntax::Literal::Nat(_)) => None,
                    Term::Def(f, xs) => Some(Culprit::new(
                        format!("the definition {}", f.text),
                        NoShape::certain_if(stuck(f, xs)),
                    )),
                    _ => Some(Culprit::new(
                        "a term that is neither a variable nor a constructor",
                        NoShape::Unsure,
                    )),
                }
            }
            let own_variable = |x: usize| depth.checked_sub(1 + x).is_some_and(|at| at >= *pars);
            let stuck = |f: &QName, xs: &[Arg<Rc<Term>>]| {
                !may_unfold_to_a_shape(em, f, xs, &own_variable, true, 8)
            };
            // a data constructor's (or the built-in Σ's) number of fields; None for
            // any other record's constructor or a name not in the dump
            let fields_of = |c: &QName| -> Option<usize> {
                let (owner, owner_pars) = em.ctors.get(c)?;
                if em.records.contains_key(owner) && !em.is_sigma(owner) {
                    return None;
                }
                super::pi_arity(&em.entry(c)?.ty).checked_sub(*owner_pars)
            };
            let all: Vec<Culprit> = targs
                .iter()
                .skip(*pars)
                .filter_map(|a| {
                    culprit(
                        &a.value,
                        depth,
                        *pars,
                        &|j| passed.is_some_and(|p| p.get(j).is_some_and(|a| bare(&a.value))),
                        &fields_of,
                        &|c| declared_record_constructor(em, c),
                        &stuck,
                    )
                })
                .collect();
            let found = certain_first(all);
            if found.as_ref().is_some_and(Culprit::certain) {
                equations = true;
            } else if let Some(Culprit { shown, .. }) = found {
                possible.get_or_insert_with(|| format!(
                    "{} matches on an argument of type {}, and the type of its constructor {} ends in {} at an index that agda2antt, reading the declared type, cannot see to be a variable or a constructor applied to variables: it has {}. If antt agrees, it makes the match by index equations and its induction hypotheses take those equations as arguments; agda2antt writes that form of a hypothesis only where it is certain of it, so it does not put {}'s where-helpers or with-functions, which call it back, under its clauses. Fill the holes by hand or with an override (README, 'overrides')",
                    parent.text, dt.text, c.text, dt.text, shown, parent.text
                ));
            }
        }
        if equations {
            // the equation form of the hypothesis takes the matched type's index
            // variables as arguments too: their positions in f's signature
            let positions: Option<Vec<usize>> = passed.and_then(|dargs| {
                dargs
                    .iter()
                    .skip(*pars)
                    .map(|a| match &*a.value {
                        Term::Var(x, xs) if xs.is_empty() => k.checked_sub(1 + x),
                        _ => None,
                    })
                    .collect()
            });
            // antt pins every variable the parameters mention, and what their
            // types mention in turn: it does not generalize a pinned index
            // variable, and that variable's equations stay stuck
            let pinned: Option<usize> = match passed {
                Some(dargs) => {
                    let params: Vec<Rc<Term>> =
                        dargs.iter().take(*pars).map(|a| a.value.clone()).collect();
                    let pins = pinned_by_parameters(em, &parent.text, psig, k, &params)?;
                    positions
                        .as_ref()
                        .and_then(|ps| ps.iter().copied().find(|p| pins.contains(p)))
                }
                None => None,
            };
            match (positions, pinned) {
                (Some(p), None) => eq_indices = Some(p),
                (Some(_), Some(at)) => {
                    return Err(format!(
                        "antt makes {}'s match on an argument of type {} by index equations. {}'s signature uses its argument {} as an index of {} and also, directly or through another argument's type, in one of its parameters; antt keeps such a variable fixed, so every case is left with an equation that agda2antt cannot write. Fill the holes by hand or with an override (README, 'overrides')",
                        parent.text,
                        dt.text,
                        parent.text,
                        match psig.binders[at].name.as_str() {
                            "" | "_" => {
                                format!("number {} (hidden ones counted)", at + 1)
                            }
                            name => format!("'{name}'"),
                        },
                        dt.text
                    ));
                }
                (None, _) => {
                    return Err(format!(
                        "antt makes {}'s match on an argument of type {} by index equations, and its induction hypotheses then take that type's index variables as arguments. {}'s signature reaches {} through another definition, so agda2antt cannot tell which of {}'s arguments those are. Write {} itself in the signature, or fill the holes by hand or with an override (README, 'overrides')",
                        parent.text, dt.text, parent.text, dt.text, parent.text, dt.text
                    ));
                }
            }
        } else if let Some(why) = possible {
            return Err(why);
        }
    }
    let mut name = format!("{plocal}'");
    // ('taken': the names of the clause's hypotheses made before this one)
    while module_locals.contains(&name)
        || cl.tel.iter().any(|b| b.name == name)
        || taken.contains(&name)
    {
        name.push('\'');
    }
    Ok(Hyp {
        name,
        keep,
        eq_indices,
        arity,
    })
}

/// May antt make f's match at its root split by index equations? False only where make_hyp is
/// sure it does not (the matched type has no indices, or every constructor's result indices are
/// variables or constructors applied to variables), or where f has no root split.
pub fn may_match_by_equations(em: &Emitter<'_>, f: &QName) -> bool {
    let Some(cs) = clauses_of(em, f) else {
        return false;
    };
    let Some(k) = root_split(em, cs) else {
        return false;
    };
    let arity = cs
        .iter()
        .filter(|c| c.body.is_some())
        .map(|c| c.pats.len())
        .min()
        .unwrap_or(0);
    let Some(psig) = em.sig_unfolded(f, arity) else {
        return false;
    };
    cs.iter().any(|cl| {
        matches!(cl.pats.get(k).map(|p| &p.value), Some(Pattern::Con(..)))
            && !make_hyp(em, f, "f", &psig, cl, k, arity, &HashSet::new(), &[])
                .is_ok_and(|h| h.eq_indices.is_none())
    })
}

/// An infinitary field is a constructor field that is a function into the matched type ('h' in
/// 'lam : ((x : ℕ) → D (suc e) m) → D e (suc m)'). A function that calls itself through such a field,
/// 'size (lam h) = suc (size (h zero))', where antt makes the match by index equations gets a plan.
/// The call is printed as Agda has it. In a function with a plan, function_clauses does not rewrite
/// the clauses into a case tree, pad them or split them pointwise; it keeps a trailing pattern past
/// the Π-spine as a pattern; and it keeps other names off Hyp::name. None where no clause has such
/// a call in this shape: one such field used, the call with all the arguments the clauses bind, the
/// fixed arguments and levels the clause's own. None also for a function that cover.rs's
/// exact-clauses pass would rewrite.
pub fn plan_infinitary(
    em: &Emitter<'_>,
    parent: &QName,
    module_locals: &HashSet<String>,
) -> Option<Plan> {
    let pcs = clauses_of(em, parent)?;
    if super::decl::not_printed_as_clauses(em, pcs) {
        return None;
    }

    if pcs
        .iter()
        .any(|c| c.pats.iter().any(|p| matches!(p.value, Pattern::Proj(_))))
    {
        return None;
    }
    let k = root_split(em, pcs)?;
    let arity = pcs
        .iter()
        .filter(|c| c.body.is_some())
        .map(|c| c.pats.len())
        .min()
        .unwrap_or(0);
    let psig = em.sig_unfolded(parent, arity)?;
    let plocal = em
        .names
        .get(parent)
        .map(|n| n.local.clone())
        .unwrap_or_else(|| parent.text.to_string());
    let keep = kept_positions(em, &parent.text, &psig, k).ok()?;
    let index_pos: Vec<usize> = {
        let b = psig.binders.get(k)?;
        let Term::Def(dt, dargs) = &*b.ty else {
            return None;
        };
        let Some(Defn::Data { pars, .. }) = em.entry(dt).map(|e| &e.defn) else {
            return None;
        };
        dargs
            .iter()
            .skip(*pars)
            .filter_map(|a| match &*a.value {
                Term::Var(x, xs) if xs.is_empty() && *x < k => Some(k - 1 - x),
                _ => None,
            })
            .collect()
    };
    let mut clauses: HashMap<usize, ClausePlan> = HashMap::new();
    for (ci, cl) in pcs.iter().enumerate() {
        if cl.body.is_none() {
            continue;
        }
        let Some(Pattern::Con(c, ps)) = cl.pats.get(k).map(|p| &p.value) else {
            continue;
        };
        let (Some((owner_ty, npars)), Some(csig)) = (em.ctors.get(c), em.sig(c)) else {
            continue;
        };
        let big_n = cl.tel.len();
        // the pattern's infinitary recursive fields: (telescope position, own arguments)
        let mut fields: Vec<(usize, usize)> = Vec::new();
        for (i, a) in ps.iter().enumerate() {
            if let Pattern::Var(y) = a.value
                && let Some(b) = csig.binders.get(npars + i)
            {
                let mut t = &*b.ty;
                let mut n = 0;
                while let Term::Pi(_, _, body) = t {
                    n += 1;
                    t = body;
                }
                if n > 0 && matches!(t, Term::Def(d, _) if d == owner_ty) {
                    fields.push((big_n - 1 - y, n));
                }
            }
        }
        if fields.is_empty() {
            continue;
        }
        // every call of the parent in this clause: through one of those fields applied to all
        // its arguments (then it is that field's hypothesis), or not through one at all
        let mut used: Option<(usize, usize)> = None;
        let mut ok = true;
        walk_clause(em, cl, 0, &mut |x, args, d, _| {
            if x != parent {
                return;
            }
            let Some(Term::Var(v, us)) = args.get(k).map(|a| &*a.value) else {
                return;
            };
            let Some(&(t, n)) = fields.iter().find(|(t, _)| d > *t && *v == d - 1 - *t) else {
                return;
            };
            // (the equation form puts the index equalities after the arguments the clauses bind:
            // a call short of those has no such spelling)
            if us.len() != n || used.is_some_and(|u| u.0 != t) || args.len() < arity {
                ok = false;
                return;
            }
            // the universe levels and every argument the hypothesis fixes: the clause's own
            for (j, b) in psig.binders.iter().enumerate() {
                let fixed = match b.slot {
                    Slot::Level => true,
                    Slot::Dropped => false,
                    _ => j != k && !keep.contains(&j) && !index_pos.contains(&j),
                };
                if !fixed {
                    continue;
                }
                let own = match (cl.pats.get(j).map(|p| &p.value), args.get(j)) {
                    (Some(Pattern::Var(y)), Some(a)) => is_pos(&a.value, big_n - 1 - y, d),
                    (_, None) => true,
                    _ => false,
                };
                if !own {
                    ok = false;
                }
            }
            used = Some((t, n));
        });
        if used.is_none() || !ok {
            continue;
        }
        let h = match make_hyp(em, parent, &plocal, &psig, cl, k, arity, module_locals, &[]) {
            Ok(h) => h,
            // (no hypothesis can be written: the clause stays as Agda has it)
            Err(_) => continue,
        };
        // (where antt makes the match without index equations it resolves the call itself)
        if h.eq_indices.is_none() {
            continue;
        }
        clauses.insert(ci, ClausePlan { hyps: vec![h] });
    }
    if clauses.is_empty() {
        return None;
    }
    // function_clauses does not rewrite the first-match clauses of a function with a plan into
    // exact ones (cover.rs): a function that needs that rewrite gets no plan. (Asked last: it builds
    // the case tree, and almost no function comes this far.)
    if em.exact_clauses(pcs).is_some() {
        return None;
    }
    Some(Plan {
        parent: parent.clone(),
        clauses,
    })
}
