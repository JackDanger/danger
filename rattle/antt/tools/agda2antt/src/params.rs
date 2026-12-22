// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The arguments Agda drops from calls, read off the types the dump has.
//!
//! Agda may treat a function as projection-like when one of its arguments, the principal one,
//! has a data, record or postulated type applied to exactly the arguments before it and no
//! clause uses those (there are further conditions). It then drops those arguments from every
//! call of the function ('unknown' in the dump) and rebuilds them, when it needs them, from the
//! type of the principal argument. This pass writes them back where the dump still has that
//! type. A record's fields are left alone: they are printed as projections, without their
//! parameters.
//!
//! It runs BEFORE the copies pass, because inside a module with parameters a record opened from
//! another module is a copy that takes all of the module's parameters, and the copy's type is
//! the only place where a parameter that the original does not take is still written; and AGAIN
//! after it, because a value declared through another application of the module has another
//! copy of the record in its type, and only after the copies pass do that type and the
//! function's type name the same record.
//!
//! It gives them back where the principal argument is a bare variable with a binder type, a
//! closed definition, or a constructor term whose declared type shows the dropped arguments as
//! closed terms (for example the copy of a constructor that a module application makes: 'snd
//! (one zero)' of an applied module). Anything else stays '_' for antt to determine or refuse; so
//! does a call of a function on another module's copy of the record (Agda's term then has the
//! parameter nowhere). An argument it does give back is printed like any other: where its own translation
//! has no antt spelling, a '?' stands where '_' stood.

use crate::emit::Library;
use crate::syntax::{Arg, Binder, Clause, Defn, Pattern, QName, Sort, Term, db};
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

type Args = Vec<Arg<Rc<Term>>>;

/// The type of each variable in scope, innermost last, as its binder has it (standing under
/// the binders before it); None where the dump has none (a λ's variable).
type Context = Vec<Option<Rc<Term>>>;

/// What a run did, over calls of functions that are not record fields.
pub struct Report {
    /// calls whose leading unknown arguments were written back
    pub written: usize,
    /// calls that still begin with an unknown argument
    pub left: usize,
}

/// Rewrites every entry's type and clauses in place.
pub fn recover(lib: &mut Library) -> Report {
    let pass = Pass {
        declared: lib
            .order
            .iter()
            .map(|q| (q.clone(), lib.entries[q].ty.clone()))
            .collect(),
        formers: lib
            .order
            .iter()
            .filter(|q| {
                matches!(
                    lib.entries[*q].defn,
                    Defn::Data { .. } | Defn::Record { .. } | Defn::Axiom
                )
            })
            .cloned()
            .collect(),
        functions: {
            // (a record's fields are functions in the dump; they are printed as projections,
            // without their parameters, and the pass leaves them alone)
            let fields: HashSet<&QName> = lib
                .order
                .iter()
                .filter_map(|q| match &lib.entries[q].defn {
                    Defn::Record { fields, .. } => Some(fields.iter().map(|f| &f.value)),
                    _ => None,
                })
                .flatten()
                .collect();
            lib.order
                .iter()
                .filter(|q| {
                    matches!(lib.entries[*q].defn, Defn::Function(_)) && !fields.contains(q)
                })
                .cloned()
                .collect()
        },
        written: Cell::new(0),
        left: Cell::new(0),
    };
    for q in lib.order.clone() {
        let e = lib
            .entries
            .get_mut(&q)
            .expect("every name of the order has its entry");
        e.ty = Rc::new(pass.term(&e.ty, &mut Vec::new()));
        if let Defn::Function(cs) = &mut e.defn {
            *cs = cs.iter().map(|c| pass.clause(c, &mut Vec::new())).collect();
        }
    }
    Report {
        written: pass.written.get(),
        left: pass.left.get(),
    }
}

/// The type former R of binder k of 'ty', if that binder's type is 'R x̄ …' with x̄ exactly the k
/// binders before it, in order.
pub(crate) fn principal_former(ty: &Term, k: usize) -> Option<&QName> {
    let mut t = ty;
    for _ in 0..k {
        let Term::Pi(_, _, cod) = t else { return None };
        t = cod;
    }
    let Term::Pi(dom, _, _) = t else { return None };
    let Term::Def(r, over) = &*dom.value else {
        return None;
    };
    (over.len() >= k
        && (0..k).all(
            |j| matches!(&*over[j].value, Term::Var(v, vs) if vs.is_empty() && *v == k - 1 - j),
        ))
    .then_some(r)
}

struct Pass {
    declared: HashMap<QName, Rc<Term>>,
    /// data types, record types and postulates: what Agda takes for a principal argument's
    /// type former (a module-application copy of one is such an entry too)
    formers: HashSet<QName>,
    /// the functions that are not record fields
    functions: HashSet<QName>,
    written: Cell<usize>,
    left: Cell<usize>,
}

impl Pass {
    /// The call's arguments with its dropped ones written out, where the types give them. The
    /// number k of leading unknowns is Agda's own count of what it dropped; binder k of f must
    /// then be the principal one.
    fn recovered(&self, f: &QName, args: &Args, cx: &Context) -> Option<Args> {
        let k = args
            .iter()
            .take_while(|a| matches!(&*a.value, Term::Unknown))
            .count();
        if k == 0 || args.len() <= k || !self.functions.contains(f) {
            return None;
        }
        let r = principal_former(self.declared.get(f)?, k)?;
        if !self.formers.contains(r) {
            return None;
        }
        let ty = match &*args[k].value {
            Term::Var(x, xs) if xs.is_empty() => {
                let at = cx.len().checked_sub(1 + x)?;
                db::shift(cx[at].as_ref()?, (*x + 1) as isize, 0)
            }
            Term::Def(d, ds) if ds.is_empty() => (**self.declared.get(d)?).clone(),
            // A constructor term: the type its declared type ends in, where ALL the dropped
            // arguments stand there as closed terms (they mention none of the constructor's own
            // arguments, so whatever the term applies the constructor to, that is its type). That
            // is so for a module application's COPY of a constructor ('one : ℕ → T (suc (suc
            // zero))', the module's argument written in): 'snd (one zero)' of an applied module
            // is 'PV.snd _ (one zero)' in Agda's term, and the '_' is that argument; and for any
            // constructor whose type has closed leading arguments ('ez : Even zero'). The
            // original's constructor of a parameterized type has the parameter as a binder of its
            // own, and its term shows that argument only as 'unknown': nothing to read there.
            Term::Con(c, _) => {
                let mut t: &Term = self.declared.get(c)?;
                let mut own = 0;
                while let Term::Pi(_, _, cod) = t {
                    t = cod;
                    own += 1;
                }
                let Term::Def(head, given) = t else {
                    return None;
                };
                if given.len() < k
                    || given[..k]
                        .iter()
                        .any(|a| (0..own).any(|j| a.value.mentions(j)))
                {
                    return None;
                }
                Term::Def(
                    head.clone(),
                    given
                        .iter()
                        .take(k)
                        // (closed, so the shift out of the constructor's binders changes nothing)
                        .map(|a| Arg {
                            info: a.info,
                            value: Rc::new(db::shift(&a.value, -(own as isize), 0)),
                        })
                        .collect(),
                )
            }
            _ => return None,
        };
        let Term::Def(head, given) = ty else {
            return None;
        };
        if head != *r || given.len() < k {
            return None;
        }
        let mut out: Args = (0..k)
            .map(|j| Arg {
                info: args[j].info,
                value: given[j].value.clone(),
            })
            .collect();
        out.extend(args[k..].iter().cloned());
        Some(out)
    }

    fn args(&self, xs: &Args, cx: &mut Context) -> Args {
        xs.iter()
            .map(|a| Arg {
                info: a.info,
                value: Rc::new(self.term(&a.value, cx)),
            })
            .collect()
    }

    fn term(&self, t: &Term, cx: &mut Context) -> Term {
        match t {
            Term::Def(f, xs) => {
                let xs = self.args(xs, cx);
                let xs = match self.recovered(f, &xs, cx) {
                    Some(written) => {
                        self.written.set(self.written.get() + 1);
                        written
                    }
                    None => {
                        if self.functions.contains(f)
                            && xs
                                .first()
                                .is_some_and(|a| matches!(&*a.value, Term::Unknown))
                        {
                            self.left.set(self.left.get() + 1);
                        }
                        xs
                    }
                };
                Term::Def(f.clone(), xs)
            }
            Term::Var(x, xs) => Term::Var(*x, self.args(xs, cx)),
            Term::Con(c, xs) => Term::Con(c.clone(), self.args(xs, cx)),
            Term::Meta(m, xs) => Term::Meta(m.clone(), self.args(xs, cx)),
            Term::Lam(v, x, b) => {
                cx.push(None);
                let b = self.term(b, cx);
                cx.pop();
                Term::Lam(*v, x.clone(), Rc::new(b))
            }
            Term::Pi(a, x, b) => {
                let dom = Rc::new(self.term(&a.value, cx));
                cx.push(Some(dom.clone()));
                let b = self.term(b, cx);
                cx.pop();
                Term::Pi(
                    Arg {
                        info: a.info,
                        value: dom,
                    },
                    x.clone(),
                    Rc::new(b),
                )
            }
            Term::PatLam(clauses, xs) => {
                let clauses = clauses.iter().map(|c| self.clause(c, cx)).collect();
                Term::PatLam(clauses, self.args(xs, cx))
            }
            Term::Sort(Sort::Set(l)) => Term::Sort(Sort::Set(Rc::new(self.term(l, cx)))),
            Term::Sort(Sort::Prop(l)) => Term::Sort(Sort::Prop(Rc::new(self.term(l, cx)))),
            Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
        }
    }

    /// A clause, standing under 'cx': its telescope's entries come into scope one by one.
    fn clause(&self, c: &Clause, cx: &mut Context) -> Clause {
        let outer = cx.len();
        let tel: Vec<Binder> = c
            .tel
            .iter()
            .map(|b| {
                let ty = Rc::new(self.term(&b.ty, cx));
                cx.push(Some(ty.clone()));
                Binder {
                    name: b.name.clone(),
                    ty,
                }
            })
            .collect();
        fn pattern(pass: &Pass, p: &Pattern, cx: &mut Context) -> Pattern {
            match p {
                Pattern::Dot(t) => Pattern::Dot(Rc::new(pass.term(t, cx))),
                Pattern::Con(k, ps) => Pattern::Con(
                    k.clone(),
                    ps.iter()
                        .map(|a| Arg {
                            info: a.info,
                            value: pattern(pass, &a.value, cx),
                        })
                        .collect(),
                ),
                Pattern::Var(_) | Pattern::Absurd(_) | Pattern::Lit(_) | Pattern::Proj(_) => {
                    p.clone()
                }
            }
        }
        let pats = c
            .pats
            .iter()
            .map(|a| Arg {
                info: a.info,
                value: pattern(self, &a.value, cx),
            })
            .collect();
        let body = c.body.as_ref().map(|b| Rc::new(self.term(b, cx)));
        cx.truncate(outer);
        Clause { tel, pats, body }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const VISIBLE: crate::syntax::ArgInfo = crate::syntax::ArgInfo {
        visibility: crate::syntax::Visibility::Visible,
        relevant: true,
        omega: true,
    };

    fn q(s: &str, idx: u64) -> QName {
        QName {
            text: s.into(),
            idx,
            module_hash: 1,
        }
    }

    fn var(x: usize) -> Arg<Rc<Term>> {
        Arg {
            info: VISIBLE,
            value: Rc::new(Term::Var(x, Vec::new())),
        }
    }

    fn pi(dom: Term, cod: Term) -> Term {
        Term::Pi(
            Arg {
                info: VISIBLE,
                value: Rc::new(dom),
            },
            "x".into(),
            Rc::new(cod),
        )
    }

    fn set() -> Term {
        Term::Sort(Sort::Set(Rc::new(Term::Unknown)))
    }

    #[test]
    fn the_principal_binder_stands_over_exactly_the_binders_before_it() {
        // (A : Set) (B : Set) (r : R A B) → A
        let ty = pi(
            set(),
            pi(
                set(),
                pi(
                    Term::Def(q("R", 7), vec![var(1), var(0)]),
                    Term::Var(2, Vec::new()),
                ),
            ),
        );
        assert_eq!(principal_former(&ty, 2), Some(&q("R", 7)));
        // binder 1 is no such binder, and binder 3 does not exist
        assert_eq!(principal_former(&ty, 1), None);
        assert_eq!(principal_former(&ty, 3), None);
        // (A : Set) (B : Set) (r : R B A) → …: not in order
        let swapped = pi(
            set(),
            pi(
                set(),
                pi(
                    Term::Def(q("R", 7), vec![var(0), var(1)]),
                    Term::Var(2, Vec::new()),
                ),
            ),
        );
        assert_eq!(principal_former(&swapped, 2), None);
    }

    /// f : (A : Set) (B : Set) (r : R A B) → A, with R a record; 'known' are the type formers.
    fn pass_over(known: &[QName]) -> Pass {
        let f_ty = pi(
            set(),
            pi(
                set(),
                pi(
                    Term::Def(q("R", 7), vec![var(1), var(0)]),
                    Term::Var(2, Vec::new()),
                ),
            ),
        );
        Pass {
            declared: HashMap::from([(q("f", 9), Rc::new(f_ty))]),
            formers: known.iter().cloned().collect(),
            functions: HashSet::from([q("f", 9)]),
            written: Cell::new(0),
            left: Cell::new(0),
        }
    }

    fn unknown() -> Arg<Rc<Term>> {
        Arg {
            info: VISIBLE,
            value: Rc::new(Term::Unknown),
        }
    }

    /// The principal argument is a constructor applied: the dropped arguments are read off the
    /// end of the constructor's declared type where they mention none of its own arguments (a
    /// module application's copy of a constructor has the module's argument written there); the
    /// original's constructor, whose type's parameter is a binder of its own, gives nothing.
    #[test]
    fn dropped_arguments_come_from_an_applied_constructor_s_declared_type() {
        let mut pass = pass_over(&[q("R", 7)]);
        let n = |s: &str, i: u64| Term::Def(q(s, i), Vec::new());
        let arg = |t: Term| Arg {
            info: VISIBLE,
            value: Rc::new(t),
        };
        // a copy's constructor: mk' : (x : A₀) → R A₀ B₀, with A₀ and B₀ closed
        let copied = pi(
            n("A₀", 1),
            Term::Def(q("R", 7), vec![arg(n("A₀", 1)), arg(n("B₀", 2))]),
        );
        // the original's: mk : (A : Set) (B : Set) (x : A) → R A B
        let original = pi(
            set(),
            pi(
                set(),
                pi(
                    Term::Var(1, Vec::new()),
                    Term::Def(q("R", 7), vec![var(2), var(1)]),
                ),
            ),
        );
        // one whose type ends in another former
        let other = pi(
            n("A₀", 1),
            Term::Def(q("S", 8), vec![arg(n("A₀", 1)), arg(n("B₀", 2))]),
        );
        pass.declared.insert(q("mk'", 3), Rc::new(copied));
        pass.declared.insert(q("mk", 4), Rc::new(original));
        pass.declared.insert(q("mkS", 5), Rc::new(other));
        pass.declared.insert(
            q("mk″", 10),
            Rc::new(pi(
                set(),
                pi(
                    n("A₀", 1),
                    Term::Def(q("R", 7), vec![arg(n("A₀", 1)), var(1)]),
                ),
            )),
        );
        let call = |c: QName, cargs: Vec<Arg<Rc<Term>>>| {
            pass.recovered(
                &q("f", 9),
                &vec![unknown(), unknown(), arg(Term::Con(c, cargs))],
                &Vec::new(),
            )
        };
        let got = call(q("mk'", 3), vec![arg(n("a", 6))]).unwrap();
        assert_eq!(*got[0].value, n("A₀", 1));
        assert_eq!(*got[1].value, n("B₀", 2));
        assert!(matches!(&*got[2].value, Term::Con(c, _) if *c == q("mk'", 3)));
        assert!(call(q("mk", 4), vec![unknown(), unknown(), arg(n("a", 6))]).is_none());
        assert!(call(q("mkS", 5), vec![arg(n("a", 6))]).is_none());
        // ALL the dropped arguments must be closed: mk″ : (B : Set) (x : A₀) → R A₀ B has the
        // first closed and the second its own binder: nothing is written, not half
        assert!(call(q("mk″", 10), vec![unknown(), arg(n("a", 6))]).is_none());
    }

    #[test]
    fn dropped_arguments_come_from_the_variable_s_type_in_the_current_frame() {
        let pass = pass_over(&[q("R", 7)]);
        // context: X : Set, Y : Set, r : R Y X (stored under X and Y), then a λ's variable
        let cx: Context = vec![
            Some(Rc::new(set())),
            Some(Rc::new(set())),
            Some(Rc::new(Term::Def(q("R", 7), vec![var(0), var(1)]))),
            None,
        ];
        // 'f _ _ r' under all four: r is variable 1; its type, shifted by two, is R (Y) (X) with
        // Y = variable 2 and X = variable 3
        let got = pass
            .recovered(&q("f", 9), &vec![unknown(), unknown(), var(1)], &cx)
            .unwrap();
        assert_eq!(*got[0].value, Term::Var(2, Vec::new()));
        assert_eq!(*got[1].value, Term::Var(3, Vec::new()));
        assert_eq!(*got[2].value, Term::Var(1, Vec::new()));
        // untouched: the λ's variable has no type; only one of the two arguments is unknown; the
        // argument after the unknowns is missing; R is not known to be a type former
        assert!(
            pass.recovered(&q("f", 9), &vec![unknown(), unknown(), var(0)], &cx)
                .is_none()
        );
        assert!(
            pass.recovered(&q("f", 9), &vec![unknown(), var(2), var(1)], &cx)
                .is_none()
        );
        assert!(
            pass.recovered(&q("f", 9), &vec![unknown(), unknown()], &cx)
                .is_none()
        );
        assert!(
            pass_over(&[])
                .recovered(&q("f", 9), &vec![unknown(), unknown(), var(1)], &cx)
                .is_none()
        );
    }

    #[test]
    fn a_call_of_a_name_that_is_no_function_is_neither_rewritten_nor_counted() {
        // f is not among the functions (recover leaves a record's fields out of them)
        let mut pass = pass_over(&[q("R", 7)]);
        pass.functions.clear();
        let cx: Context = vec![
            Some(Rc::new(set())),
            Some(Rc::new(set())),
            Some(Rc::new(Term::Def(q("R", 7), vec![var(1), var(0)]))),
        ];
        let call = Term::Def(q("f", 9), vec![unknown(), unknown(), var(0)]);
        let out = pass.term(&call, &mut cx.clone());
        assert_eq!(out, call);
        assert_eq!((pass.written.get(), pass.left.get()), (0, 0));
        // and with f a function, the same call is rewritten and counted once
        let pass = pass_over(&[q("R", 7)]);
        assert_ne!(pass.term(&call, &mut cx.clone()), call);
        assert_eq!((pass.written.get(), pass.left.get()), (1, 0));
    }
}
