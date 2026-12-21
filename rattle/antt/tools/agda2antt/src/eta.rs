// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes out a one-clause definition whose body is another definition applied to fewer arguments
//! than it takes, where the converter writes one of the left-out arguments hidden in one of the two
//! signatures and explicit in the other. antt refuses such a clause when the FIRST left-out
//! argument is one that differs.
//!
//! Agda makes such clauses when a module application ('open import M a', 'module X = M a') copies
//! M's functions, postulates and type families: 'twice N okS M = Defs.twice N'. emit/sig.rs writes
//! a hidden argument explicit when another argument of that signature has its name, so the copy
//! can get '(okS' : …)' where the original keeps '{okS}'. The pass binds every left-out argument
//! and passes each as the ORIGINAL declares it, which is the same function:
//! 'twice N okS M okS' M' x = Defs.twice N {okS = okS'} M' x'. A clause whose two sides leave out
//! different NUMBERS of arguments (the module's argument is itself a function type) stays as it is.
//!
//! A second case: a definition WITHOUT a type signature, given as a λ with hidden binders, which Agda
//! stores as written: 'rule p q = λ {h} {k} x y → e' (p, q the enclosing module's parameters). antt
//! brings in a signature's hidden binders by itself, so in 'λ h k x y. e' the names h and k would bind
//! x and y. The pass binds the λs on the left, down to the last one that the converter's signature
//! does not write explicit: 'rule p q {h = h} {k = k} = λ x y. e'.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::emit::Library;
use crate::emit::sig::{self, Slot};
use crate::syntax::{
    Arg, Binder, Clause, Defn, Entry, Pattern, Principal, QName, Term, Visibility, db,
};

/// What the pass did, for emit-summary.txt.
#[derive(Debug, Default)]
pub struct Report {
    /// each function whose clause was written out, with how many more arguments the clause binds
    pub expanded: Vec<(QName, usize)>,
    /// each function whose body's leading λs were bound on the left, with how many
    pub bound: Vec<(QName, usize)>,
}

impl Report {
    pub fn lines(&self) -> Vec<String> {
        let names = |of: &[(QName, usize)]| -> String {
            let names: Vec<String> = of
                .iter()
                .map(|(f, n)| format!("{} ({n})", f.text))
                .collect();
            names.join(", ")
        };
        let mut out = Vec::new();
        if !self.bound.is_empty() {
            out.push(format!(
                "definitions given as a λ with hidden arguments ('f = λ {{x}} y → …'): nothing to do. antt brings in a definition's hidden arguments by itself, so a plain 'λ x y. …' would bind the wrong ones; each is printed with its arguments up to the last hidden one moved to the left of '=' ('f {{x = x}} = λ y. …'), which is the same function. In parentheses, how many arguments moved: {}",
                names(&self.bound)
            ));
        }
        if self.expanded.is_empty() {
            return out;
        }
        let names = names(&self.expanded);
        out.push(format!(
            "definitions that Agda defines as another definition applied to only some of its arguments (mostly module-application copies): each clause now also takes the remaining arguments and passes them on, because the converter writes one of them hidden in one of the two signatures and explicit in the other, which antt can refuse. Types and calls are unchanged; nothing to do. In parentheses, the number of arguments added: {names}"
        ));
        out
    }
}

fn spine(ty: &Term) -> Vec<(Arg<Rc<Term>>, String)> {
    let mut binders = Vec::new();
    let mut t = ty;
    while let Term::Pi(dom, x, cod) = t {
        binders.push((dom.clone(), x.clone()));
        t = cod;
    }
    binders
}

/// 'force_explicit' must be what the printer is given: the converter's --explicit-implicits.
/// 'refused' are the functions whose clause dropped.rs refused, which are printed as holes.
pub fn apply(lib: &mut Library, force_explicit: bool, refused: &HashSet<QName>) -> Report {
    let mut report = Report::default();
    let mut changed: Vec<(QName, Clause, usize)> = Vec::new();
    let mut bound: Vec<(QName, Clause, usize)> = Vec::new();
    let fields: HashSet<&QName> = lib
        .entries
        .values()
        .filter_map(|e| match &e.defn {
            Defn::Record { fields, .. } => Some(fields.iter().map(|f| &f.value)),
            _ => None,
        })
        .flatten()
        .collect();
    for f in &lib.order {
        let e = &lib.entries[f];
        let Defn::Function(cs) = &e.defn else {
            continue;
        };
        let [c] = cs.as_slice() else { continue };
        let Some(body) = &c.body else { continue };
        if !refused.contains(f)
            && let Some((clause, n)) = lambdas_bound(e, c, &lib.entries, force_explicit)
        {
            bound.push((f.clone(), clause, n));
            continue;
        }
        let Term::Def(o, args) = &**body else {
            continue;
        };
        let Some(oe) = lib.entries.get(o) else {
            continue;
        };
        let p = c.pats.len();
        if !c.binds_leading_binders() {
            continue;
        }
        let sf = spine(&e.ty);
        let so = spine(&oe.ty);
        let a = args.len();
        if sf.len() <= p || so.len() < a || sf.len() - p != so.len() - a {
            continue;
        }
        let r = sf.len() - p;
        let slots_f = sig::compute(&e.ty, &lib.entries, force_explicit);
        let slots_o = sig::compute(&oe.ty, &lib.entries, force_explicit);
        debug_assert_eq!(slots_f.binders.len(), sf.len());
        debug_assert_eq!(slots_o.binders.len(), so.len());
        // a record's field is declared with every binder of its own type explicit (antt has no
        // hidden binder nested in a field's type): the clause is written out where the FIRST
        // binder it leaves out is hidden in f's signature, which antt would introduce itself
        let agree = if fields.contains(o) {
            slots_f.binders[p].slot != Slot::Implicit
        } else {
            (0..r).all(|i| slots_f.binders[p + i].slot == slots_o.binders[a + i].slot)
        };
        if agree {
            continue;
        }
        // the left-out arguments: one more telescope entry and pattern each, and the original
        // applied to them with its own decorations
        let mut tel = c.tel.clone();
        for (dom, x) in &sf[p..] {
            tel.push(Binder {
                name: if x == "_" { "x".into() } else { x.clone() },
                ty: dom.value.clone(),
            });
        }
        // the clause's own patterns, renumbered past the r new variables, then one for each new one
        let mut pats: Vec<Arg<Pattern>> = c
            .pats
            .iter()
            .enumerate()
            .map(|(j, x)| Arg {
                info: x.info,
                value: Pattern::Var(p + r - 1 - j),
            })
            .collect();
        for (i, (dom, _)) in sf[p..].iter().enumerate() {
            pats.push(Arg {
                info: dom.info,
                value: Pattern::Var(r - 1 - i),
            });
        }
        let mut call: Vec<Arg<Rc<Term>>> = args
            .iter()
            .map(|x| Arg {
                info: x.info,
                value: Rc::new(db::shift(&x.value, r as isize, 0)),
            })
            .collect();
        for (i, (dom, _)) in so[a..].iter().enumerate() {
            call.push(Arg {
                info: dom.info,
                value: Rc::new(Term::Var(r - 1 - i, Vec::new())),
            });
        }
        changed.push((
            f.clone(),
            Clause {
                tel,
                pats,
                body: Some(Rc::new(Term::Def(o.clone(), call))),
            },
            r,
        ));
    }
    for (f, clause, r) in changed {
        if let Some(e) = lib.entries.get_mut(&f) {
            e.defn = Defn::Function(vec![clause]);
            report.expanded.push((f, r));
        }
    }
    for (f, clause, n) in bound {
        if let Some(e) = lib.entries.get_mut(&f) {
            e.defn = Defn::Function(vec![clause]);
            report.bound.push((f, n));
        }
    }
    report
}

/// 'f p̄ = λ x̄ → e' as 'f p̄ x₁ … xₙ = λ xₙ₊₁ … → e', and n, where xₙ is the last of the leading λs that f's
/// signature does not write explicit. None, and the clause stays as Agda has it, where:
/// - no leading λ is hidden (or an instance), or all are written explicit (a plain λ is then right);
/// - p̄ are not the type's leading binders (Clause::binds_leading_binders), or the n λs are not, one for
///   one and alike in hiding, the binders that follow them;
/// - the dump does not say that Agda takes f for no projection: the clause of one may leave
///   parameters out (dropped.rs), so that its λ is not the type's next binder.
fn lambdas_bound(
    e: &Entry,
    c: &Clause,
    entries: &HashMap<QName, Entry>,
    force_explicit: bool,
) -> Option<(Clause, usize)> {
    let mut lams = Vec::new();
    let mut unders = vec![c.body.as_ref()?];
    while let Term::Lam(v, x, inner) = &***unders.last()? {
        lams.push((*v, x));
        unders.push(inner);
    }
    if lams.iter().all(|(v, _)| *v == Visibility::Visible)
        || e.principal != Principal::None
        || !c.binds_leading_binders()
    {
        return None;
    }
    let p = c.pats.len();
    let slots = sig::compute(&e.ty, entries, force_explicit);
    let n = 1
        + (0..lams.len())
            .rposition(|i| (slots.binders.get(p + i)).is_some_and(|b| b.slot != Slot::Explicit))?;
    let sf = spine(&e.ty);
    let rest = sf.get(p..p + n)?;
    if !(lams.iter().zip(rest)).all(|((v, _), (dom, _))| *v == dom.info.visibility) {
        return None;
    }
    // Under the n λs, variable 0 is the last λ's and variable n-1 the first's, as if the λs' variables
    // were n more telescope entries. So the body under them needs no renumbering.
    let mut tel = c.tel.clone();
    let mut pats: Vec<Arg<Pattern>> = (c.pats.iter().enumerate())
        .map(|(j, x)| Arg {
            info: x.info,
            value: Pattern::Var(p + n - 1 - j),
        })
        .collect();
    for (i, ((_, x), (dom, _))) in lams.iter().zip(rest).enumerate() {
        tel.push(Binder {
            name: (*x).clone(),
            ty: dom.value.clone(),
        });
        pats.push(Arg {
            info: dom.info,
            value: Pattern::Var(n - 1 - i),
        });
    }
    let body = Some(unders[n].clone());
    Some((Clause { tel, pats, body }, n))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// fixtures/copies: FunCopy, whose module 'User' has a parameter okS of its own beside the
    /// hidden okS of the module it opens.
    const FUN_COPY: &str = include_str!("../fixtures/copies/dumps/FunCopy.dump");

    #[test]
    fn a_copy_is_written_out_only_where_its_signature_and_the_original_s_differ() {
        let mut lib = Library::parse(FUN_COPY).unwrap();
        let report = apply(&mut lib, false, &HashSet::new());
        let mut expanded: Vec<(String, usize)> = report
            .expanded
            .iter()
            .map(|(f, n)| (f.text.to_string(), *n))
            .collect();
        expanded.sort();
        // the copies in 'User' (explicit okS' against the original's hidden okS) and those of the
        // instance 'I' (hidden okS against 'User''s explicit okS'); the copies in 'Defs', whose
        // signatures agree with the originals', and 'User.S2', which agrees with 'User.Sem', stay
        assert_eq!(
            expanded,
            [
                ("FunCopy.I.S2.semOf".to_string(), 3),
                ("FunCopy.I.S2.twice".to_string(), 3),
                ("FunCopy.User._.Sem.semOf".to_string(), 3),
                ("FunCopy.User._.Sem.twice".to_string(), 3),
            ]
        );
        let clause_of = |last: &str| -> Clause {
            let q = lib
                .order
                .iter()
                .find(|q| &*q.text == last)
                .unwrap_or_else(|| panic!("{last} is not in the fixture's dump"));
            let Defn::Function(cs) = &lib.entries[q].defn else {
                panic!("{last} is not a function")
            };
            cs[0].clone()
        };
        // written out: N okS M okS' M' x; the original takes okS' as its hidden second argument
        let c = clause_of("FunCopy.User._.Sem.twice");
        assert_eq!(c.pats.len(), 6);
        let Some(Term::Def(o, args)) = c.body.as_deref() else {
            panic!("the written-out clause's body is not a call of a definition")
        };
        assert_eq!(&*o.text, "FunCopy.Defs._.Sem.twice");
        let hidden: Vec<bool> = args
            .iter()
            .map(|a| a.info.visibility != crate::syntax::Visibility::Visible)
            .collect();
        assert_eq!(hidden, [false, true, false, false]);
        // left as Agda has it
        assert_eq!(clause_of("FunCopy.Defs._.Sem.twice").pats.len(), 1);
    }

    /// fixtures/slips: HiddenLambda, definitions without a signature given as λs with hidden binders.
    const HIDDEN_LAMBDA: &str = include_str!("../fixtures/slips/dumps/HiddenLambda.dump");

    fn entry_of<'a>(lib: &'a Library, f: &str) -> (&'a QName, &'a Entry, &'a Clause) {
        let q = (lib.order.iter().find(|q| &*q.text == f))
            .unwrap_or_else(|| panic!("{f} is not in the fixture's dump"));
        let Defn::Function(cs) = &lib.entries[q].defn else {
            panic!("{f} is not a function")
        };
        (q, &lib.entries[q], &cs[0])
    }

    /// The body's leading λs, 'h' for a hidden one, 'i' for an instance, 'v' for a visible one, and the
    /// bodies under 0, 1, … of them.
    fn lambdas(c: &Clause) -> (String, Vec<Rc<Term>>) {
        let mut unders = vec![c.body.clone().unwrap()];
        let mut hiding = String::new();
        while let Term::Lam(v, _, inner) = &*unders.last().unwrap().clone() {
            hiding.push(match v {
                Visibility::Hidden => 'h',
                Visibility::Instance => 'i',
                Visibility::Visible => 'v',
            });
            unders.push(inner.clone());
        }
        (hiding, unders)
    }

    #[test]
    fn a_definition_given_as_a_lambda_binds_its_arguments_down_to_the_last_hidden_one() {
        // (the definition; its patterns and its λs as Agda stores it; how many λs are to move)
        let due = [
            ("HiddenLambda.top", 0, "hhvv", 2),
            ("HiddenLambda.M.first", 2, "hhvvv", 2),
            ("HiddenLambda.M.between", 2, "hvhv", 3),
            ("HiddenLambda.M.late", 2, "vhvv", 2),
            // u is written explicit and moves with the h after it
            ("HiddenLambda.M.loose", 2, "hhv", 2),
            // written explicit, all: for want of anything that determines them; for its name
            ("HiddenLambda.M.allLoose", 2, "hhv", 0),
            ("HiddenLambda.M.shadow", 2, "hv", 0),
            ("HiddenLambda.M.applied", 2, "hvhvv", 3),
            ("HiddenLambda.M.inst", 2, "ihv", 2),
            ("HiddenLambda.M.noName", 2, "hhv", 2),
            ("HiddenLambda.M.shared", 2, "hvv", 1),
            ("HiddenLambda.M.passes", 2, "hvv", 1),
            // (Agda stores 'λ {h} → late q {h}' as 'late q')
            ("HiddenLambda.M.short", 2, "", 0),
            // every λ moves
            ("HiddenLambda.M.shortOf", 2, "h", 1),
            ("HiddenLambda.M.whole", 2, "h", 1),
            // u, written explicit, comes after the last that is kept hidden, and stays a λ
            ("HiddenLambda.M.trailing", 2, "hvhv", 1),
            ("HiddenLambda.M.shadowMoved", 2, "hhv", 2),
        ];
        let stored = Library::parse(HIDDEN_LAMBDA).unwrap();
        let mut lib = Library::parse(HIDDEN_LAMBDA).unwrap();
        let report = apply(&mut lib, false, &HashSet::new());
        let mut bound: Vec<(&str, usize)> =
            report.bound.iter().map(|(f, n)| (&*f.text, *n)).collect();
        bound.sort();
        let mut moved: Vec<(&str, usize)> = (due.iter().filter(|d| d.3 > 0))
            .map(|d| (d.0, d.3))
            .collect();
        moved.sort();
        assert_eq!(bound, moved, "what the report says was bound");
        assert_eq!(report.expanded, [], "no call is written out");
        for (f, p, hiding, n) in due {
            let (_, e, was) = entry_of(&stored, f);
            let (lams, unders) = lambdas(was);
            assert_eq!(
                (was.pats.len(), &*lams),
                (p, hiding),
                "{f}: as Agda stores it"
            );
            let (_, _, got) = entry_of(&lib, f);
            assert!(got.binds_leading_binders(), "{f}: the patterns");
            assert_eq!(got.pats.len(), p + n, "{f}: how many patterns");
            let sf = spine(&e.ty);
            for (k, (a, b)) in got.pats.iter().zip(&got.tel).enumerate() {
                assert_eq!(a.info, sf[k].0.info, "{f}: the hiding of pattern {k}");
                assert_eq!(b.ty, sf[k].0.value, "{f}: the type of telescope entry {k}");
            }
            assert_eq!(got.body.as_ref(), Some(&unders[n]), "{f}: the body");
        }
        // (a moved variable whose type mentions the one before it: Box h)
        let (_, _, between) = entry_of(&lib, "HiddenLambda.M.between");
        assert!(between.tel[3].ty.mentions(0), "{:?}", between.tel[3].ty);
    }

    /// The definition 'f' of HiddenLambda after 'change' and the pass: was it bound?
    fn bound_after(f: &str, refused: bool, change: impl Fn(&mut Entry)) -> bool {
        let mut lib = Library::parse(HIDDEN_LAMBDA).unwrap();
        let q = entry_of(&lib, f).0.clone();
        change(lib.entries.get_mut(&q).unwrap());
        let refused = if refused {
            HashSet::from([q.clone()])
        } else {
            HashSet::new()
        };
        let before = format!("{:?}", lib.entries[&q].defn);
        let report = apply(&mut lib, false, &refused);
        let bound = report.bound.iter().any(|(g, _)| *g == q);
        assert!(
            bound || format!("{:?}", lib.entries[&q].defn) == before,
            "{f}: changed, and not reported"
        );
        bound
    }

    #[test]
    fn a_lambda_stays_where_it_may_not_be_the_type_s_next_binder() {
        let f = "HiddenLambda.M.first";
        assert!(bound_after(f, false, |_| {}), "the twin");
        // Agda has not said that it is no projection: an older dump; a name that Agda would not elaborate;
        // a projection
        for principal in [Principal::NotSaid, Principal::Unknown, Principal::At(2)] {
            let stays = !bound_after(f, false, |e| e.principal = principal);
            assert!(stays, "{principal:?}");
        }
        assert!(
            !bound_after(f, true, |_| {}),
            "a clause that dropped.rs refused"
        );
        // the second λ visible, where the type's binder is hidden
        let stays = !bound_after(f, false, |e| {
            let Defn::Function(cs) = &mut e.defn else {
                unreachable!()
            };
            let Some(Term::Lam(v, x, under)) = cs[0].body.as_deref().cloned() else {
                unreachable!()
            };
            let Term::Lam(_, y, inner) = &*under else {
                unreachable!()
            };
            let second = Rc::new(Term::Lam(Visibility::Visible, y.clone(), inner.clone()));
            cs[0].body = Some(Rc::new(Term::Lam(v, x, second)));
        });
        assert!(stays, "a λ that is not hidden as the type's binder is");
        let stays = !bound_after(f, false, |e| {
            let Defn::Function(cs) = &mut e.defn else {
                unreachable!()
            };
            cs[0].pats.swap(0, 1);
        });
        assert!(
            stays,
            "patterns that are not the type's first binders in order"
        );
    }

    #[test]
    fn with_every_hidden_argument_written_explicit_no_lambda_moves() {
        let mut lib = Library::parse(HIDDEN_LAMBDA).unwrap();
        assert_eq!(apply(&mut lib, true, &HashSet::new()).bound, []);
    }
}
