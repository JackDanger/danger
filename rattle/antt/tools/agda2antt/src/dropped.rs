// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes out the parameters that Agda leaves out of the clause of a copied projection.
//!
//! A field (or a function Agda treats like one) copied out of a module that is itself still to be
//! applied is stored as 'f p̄ = λ r → R.f r' or 'f p̄ = g ū', while its TYPE has the inner module's
//! parameters d̄ between p̄ and the record argument r. The dump says where r stands, as Agda has it
//! (Entry::principal). The pass binds d̄, 'f p̄ d̄ r = R.f r', or refuses the clause, which the
//! emitter then prints as a hole (README, Translation rules).

use std::rc::Rc;

use crate::emit::Library;
use crate::emit::sig::{self, Slot};
use crate::syntax::{Arg, Binder, Clause, Defn, Pattern, Principal, QName, Term, Visibility, db};

/// What the pass did, for emit-summary.txt and the emitter.
#[derive(Debug, Default)]
pub struct Report {
    /// each function written out: how many parameters its clause now also binds, and how many of
    /// those its signature writes explicit
    pub written: Vec<(QName, usize, usize)>,
    /// each function the pass refused, and why: the emitter prints a hole with this reason
    pub refused: Vec<(QName, String)>,
}

impl Report {
    pub fn lines(&self) -> Vec<String> {
        let mut out = Vec::new();
        if !self.written.is_empty() {
            let names: Vec<String> = self
                .written
                .iter()
                .map(|(f, n, e)| format!("{} ({n} bound, {e} explicit)", f.text))
                .collect();
            out.push(format!(
                "written out, nothing to do: copies of record fields (or of functions Agda treats like fields) out of an inner module that is itself still to be applied. Agda's clause for such a copy skips the parameters between the applying module's own and the record argument, and the clause now binds them. After each name, how many parameters were bound and how many of them its signature writes explicit: {}",
                names.join(", ")
            ));
        }
        out.extend(self.refused.iter().map(|(f, why)| {
            format!(
                "{}: its clause does not match the binders of its type ({why}); it is emitted as a hole",
                f.text
            )
        }));
        if self
            .refused
            .iter()
            .any(|(_, why)| !why.ends_with("dump its file again"))
        {
            out.push("for each function emitted as a hole above that does not say to dump its file again: the converter does not handle the shape; a hand-written override can stand in for the declaration (README, The port tree), and the converter's maintainers want to hear of it".into());
        }
        out
    }
}

type Spine = Vec<(Arg<Rc<Term>>, String)>;

fn spine(ty: &Term) -> Spine {
    let mut binders = Vec::new();
    let mut t = ty;
    while let Term::Pi(dom, x, cod) = t {
        binders.push((dom.clone(), x.clone()));
        t = cod;
    }
    binders
}

/// The body's leading λs, outermost first, and what is under them.
fn lambdas(body: &Rc<Term>) -> (Vec<Visibility>, &Rc<Term>) {
    let mut vs = Vec::new();
    let mut t = body;
    while let Term::Lam(v, _, inner) = &**t {
        vs.push(*v);
        t = inner;
    }
    (vs, t)
}

/// What a clause's body says of the record argument that is still to come.
struct Shape {
    /// whether the body is 'λ r → q ū r' (else it is 'g ū')
    lambda: bool,
    /// the fewest binders the function's type may have after the record argument
    after: usize,
}

/// Reads 'λ r → q ū r' (q's last argument the λ's variable) or 'g ū' (every one of ū left out by
/// Agda), against the called definition's own type.
fn shape(lib: &Library, lams: &[Visibility], inner: &Term) -> Result<Shape, String> {
    let Term::Def(q, args) = inner else {
        return Err("its body is not a call of a definition".into());
    };
    let Some(qe) = lib.entries.get(q) else {
        return Err(format!(
            "the dump has no entry for {} (dump the module that declares it too)",
            q.text
        ));
    };
    let sq = spine(&qe.ty);
    match lams {
        [_] => {
            let ends_in_the_variable =
                matches!(args.last().map(|a| &*a.value), Some(Term::Var(0, es)) if es.is_empty());
            if sq.len() < args.len() {
                return Err(format!(
                    "{} is given more arguments than its type has binders",
                    q.text
                ));
            }
            if !ends_in_the_variable {
                return Err(format!(
                    "its λ's variable is not the last argument of {}",
                    q.text
                ));
            }
            Ok(Shape {
                lambda: true,
                after: sq.len() - args.len(),
            })
        }
        [] => {
            if sq.len() <= args.len() {
                return Err(format!("{} takes no further argument", q.text));
            }
            if !args.iter().all(|a| matches!(&*a.value, Term::Unknown)) {
                return Err(format!("it passes {} an argument of its own", q.text));
            }
            Ok(Shape {
                lambda: false,
                after: sq.len() - args.len() - 1,
            })
        }
        _ => Err("its body has more than one λ".into()),
    }
}

/// Whether 'body' is 'g ū' with ū not empty and all of it left out by Agda.
fn left_out_call(body: &Term) -> bool {
    matches!(body, Term::Def(_, args)
        if !args.is_empty() && args.iter().all(|a| matches!(&*a.value, Term::Unknown)))
}

/// 'force_explicit' must be what the printer is given: the converter's --explicit-implicits.
pub fn apply(lib: &mut Library, force_explicit: bool) -> Report {
    let mut report = Report::default();
    let mut changed: Vec<(QName, Clause, usize, usize)> = Vec::new();
    for f in &lib.order {
        let e = &lib.entries[f];
        let Defn::Function(cs) = &e.defn else {
            continue;
        };
        let sf = spine(&e.ty);
        for c in cs {
            let Some(body) = &c.body else { continue };
            let p = c.pats.len();
            let (lams, inner) = lambdas(body);
            let plain = cs.len() == 1 && c.binds_leading_binders();
            // a λ of another visibility than the binder it would bind: the clause leaves parameters out
            let misplaced = lams
                .iter()
                .enumerate()
                .any(|(j, v)| sf.get(p + j).is_some_and(|b| b.0.info.visibility != *v));
            let m = match e.principal {
                // the clause leaves out the parameters from p up to the record argument
                Principal::At(m) if m > p => m,
                Principal::At(_) | Principal::None if !misplaced => continue,
                Principal::At(_) | Principal::None => {
                    report.refused.push((
                        f.clone(),
                        "a λ in its body is hidden where the binder of its type at that position is explicit, or the other way round, though by Agda's account its clause leaves no parameter out".into(),
                    ));
                    break;
                }
                // (an irrelevant definition, whose name Agda will not elaborate) any clause that could
                // be a copy's: with binders to spare, it has one of the two shapes
                Principal::Unknown => {
                    if plain && p < sf.len() && shape(lib, &lams, inner).is_ok() {
                        report.refused.push((
                            f.clone(),
                            "its clause may leave parameters out, and Agda did not say where its record argument stands".into(),
                        ));
                        break;
                    }
                    continue;
                }
                // In an older dump only two signs show: the misplaced λ, and 'g ū' with ū left out.
                // A clause that shows neither is printed as stored, right or wrong.
                Principal::NotSaid => {
                    if misplaced || (lams.is_empty() && left_out_call(inner) && p < sf.len()) {
                        report.refused.push((
                            f.clone(),
                            "its clause may leave parameters out, and its dump, made by an older agda2antt, does not say where its record argument stands: dump its file again".into(),
                        ));
                        break;
                    }
                    continue;
                }
            };
            if !plain {
                report.refused.push((
                    f.clone(),
                    "its clause leaves parameters out, and the function has more than one clause or a pattern that is not a plain variable".into(),
                ));
                break;
            }
            let sh = match shape(lib, &lams, inner) {
                Ok(sh) => sh,
                Err(why) => {
                    report.refused.push((f.clone(), why));
                    break;
                }
            };
            // one more telescope entry and pattern for each binder from p up to the record
            // argument (the λ form) or to g's last one (the call form, which passes those on)
            let upto = if sh.lambda { m + 1 } else { m + 1 + sh.after };
            if upto > sf.len() {
                report.refused.push((
                    f.clone(),
                    format!(
                        "Agda puts its record argument at binder {} of its type, and too few binders follow it ({} needed)",
                        m + 1,
                        sh.after
                    ),
                ));
                break;
            }
            let r = upto - p;
            let mut tel = c.tel.clone();
            for (dom, x) in &sf[p..upto] {
                tel.push(Binder {
                    name: if x == "_" { "x".into() } else { x.clone() },
                    ty: dom.value.clone(),
                });
            }
            let mut pats: Vec<Arg<Pattern>> = c
                .pats
                .iter()
                .enumerate()
                .map(|(j, x)| Arg {
                    info: x.info,
                    value: Pattern::Var(p + r - 1 - j),
                })
                .collect();
            for (i, (dom, _)) in sf[p..upto].iter().enumerate() {
                pats.push(Arg {
                    info: dom.info,
                    value: Pattern::Var(r - 1 - i),
                });
            }
            let new_body = match &**inner {
                // under the λ, variable 0 is the record argument and stays; the clause's own
                // variables move past the parameters now bound between
                t if sh.lambda => db::shift(t, (m - p) as isize, 1),
                Term::Def(g, args) => {
                    let sg = spine(&lib.entries[g].ty);
                    let mut call: Vec<Arg<Rc<Term>>> = args.clone();
                    // g's record argument and what follows it: f's binders from m on, in order
                    for (i, (dom, _)) in sg[args.len()..].iter().enumerate() {
                        call.push(Arg {
                            info: dom.info,
                            value: Rc::new(Term::Var(upto - 1 - (m + i), Vec::new())),
                        });
                    }
                    Term::Def(g.clone(), call)
                }
                _ => unreachable!("shape() takes only a call of a definition"),
            };
            let slots = sig::compute(&e.ty, &lib.entries, force_explicit);
            let explicit = (p..m)
                .filter(|&k| slots.binders[k].slot == Slot::Explicit)
                .count();
            changed.push((
                f.clone(),
                Clause {
                    tel,
                    pats,
                    body: Some(Rc::new(new_body)),
                },
                m - p,
                explicit,
            ));
        }
    }
    for (f, clause, n, explicit) in changed {
        if let Some(e) = lib.entries.get_mut(&f) {
            e.defn = Defn::Function(vec![clause]);
            report.written.push((f, n, explicit));
        }
    }
    report
}

#[cfg(test)]
mod tests {
    use super::*;

    /// fixtures/copies: UseInnerOpen re-exports InnerOpen with its inner modules still to be
    /// applied; InnerOpen's own dump holds the inner modules' own copies.
    const USE_INNER_OPEN: &str = include_str!("../fixtures/copies/dumps/UseInnerOpen.dump");
    const INNER_OPEN: &str = include_str!("../fixtures/copies/dumps/InnerOpen.dump");
    const NEIGHBOR: &str = include_str!("../fixtures/copies/dumps/Neighbor.dump");

    fn both() -> Library {
        let mut lib = Library::parse(USE_INNER_OPEN).unwrap();
        lib.merge(Library::parse(INNER_OPEN).unwrap());
        lib
    }

    fn run(lib: &mut Library) -> Report {
        apply(lib, false)
    }

    fn clause_of(lib: &Library, name: &str) -> Clause {
        let q = lib
            .order
            .iter()
            .find(|q| &*q.text == name)
            .unwrap_or_else(|| panic!("{name} is not in the dump"));
        let Defn::Function(cs) = &lib.entries[q].defn else {
            panic!("{name} is not a function")
        };
        cs[0].clone()
    }

    #[test]
    fn a_copied_field_s_clause_binds_the_parameters_before_its_record_argument() {
        let mut lib = both();
        // as Agda stores it: the applying module's n, then a λ over the record argument
        let stored = clause_of(&lib, "UseInnerOpen.Re._.Inner.get");
        assert_eq!(stored.pats.len(), 1);
        assert!(matches!(stored.body.as_deref(), Some(Term::Lam(..))));
        let report = run(&mut lib);
        let mut written: Vec<(String, usize, usize)> = report
            .written
            .iter()
            .map(|(f, n, e)| (f.text.to_string(), *n, *e))
            .collect();
        written.sort();
        // each binds one parameter, TwinL's two (x and c'): 'a' (hidden only in Packed.item, where
        // c's type names it), Sized's X, or an x whose type is a named type in the copy, a variable
        // in the original. 'got' stays: Agda copies it with its arguments written. ReF: the same.
        let copies_under = |re: &str| {
            [
                ("Celled.get", 1, 0),
                ("Celled.inner", 1, 0),
                ("Inner.get", 1, 1),
                ("Packed.item", 1, 0),
                ("Packed.same", 1, 1),
                ("Sized.get", 1, 0),
                ("Tagged.lab", 1, 0),
                ("Tagged.twin", 1, 1),
                ("Twin.get", 1, 0),
                ("Twin.inner", 1, 0),
                ("TwinL.get", 2, 1),
                ("TwinL.inner", 2, 1),
            ]
            .map(|(f, bound, explicit)| (format!("UseInnerOpen.{re}._.{f}"), bound, explicit))
        };
        assert_eq!(written, [copies_under("Re"), copies_under("ReF")].concat());
        assert!(report.refused.is_empty(), "{:?}", report.refused);
        // n, a, b, and the field at b: the last pattern's variable
        let c = clause_of(&lib, "UseInnerOpen.Re._.Inner.get");
        assert_eq!(c.pats.len(), 3);
        let Some(Term::Def(q, args)) = c.body.as_deref() else {
            panic!("the written-out clause's body is not a call of a definition")
        };
        assert_eq!(&*q.text, "Boxes.Box.get");
        assert_eq!(*args.last().unwrap().value, Term::Var(0, Vec::new()));
        // n, a, c, and the original at its two left-out arguments and c
        let c = clause_of(&lib, "UseInnerOpen.Re._.Packed.same");
        assert_eq!(c.pats.len(), 3);
        let Some(Term::Def(q, args)) = c.body.as_deref() else {
            panic!("the written-out clause's body is not a call of a definition")
        };
        assert_eq!(&*q.text, "InnerOpen.Packed.same");
        assert_eq!(args.len(), 3);
        assert_eq!(*args[2].value, Term::Var(0, Vec::new()));
        // under ReF the type has a fourth binder, the function's own argument, of the record's
        // type too: the clause still ends at c, the third
        let c = clause_of(&lib, "UseInnerOpen.ReF._.Packed.same");
        assert_eq!(c.pats.len(), 3);
        let Some(Term::Def(_, args)) = c.body.as_deref() else {
            panic!("the written-out clause's body is not a call of a definition")
        };
        assert_eq!(args.len(), 3);
        assert_eq!(*args[2].value, Term::Var(0, Vec::new()));
        assert_eq!(
            clause_of(&lib, "UseInnerOpen.ReF._.Inner.get").pats.len(),
            3
        );
        // Celled.get copies a definition of Cell's own module, whose record argument Agda names r
        // where the copy's is c: InnerOpen's own copy of it shows that c is the record
        let c = clause_of(&lib, "UseInnerOpen.Re._.Celled.get");
        assert_eq!(c.pats.len(), 3);
        let Some(Term::Def(q, args)) = c.body.as_deref() else {
            panic!("the written-out clause's body is not a call of a definition")
        };
        assert_eq!(&*q.text, "Boxes.Cell._.get");
        assert_eq!(*args.last().unwrap().value, Term::Var(0, Vec::new()));
        // InnerOpen's Twin {x} (c c' : Cell A x) opens c. The copies under Re name Twin's own 'get'
        // and 'inner' as their originals, which nothing else calls at a bound variable. They are
        // copies that Twin holds, so their own binders, Twin's parameters, show that c' follows c.
        for f in ["UseInnerOpen.Re._.Twin.get", "UseInnerOpen.Re._.Twin.inner"] {
            let c = clause_of(&lib, f);
            let Some(Term::Def(q, args)) = c.body.as_deref() else {
                panic!("{f}: the written-out clause's body is not a call of a definition")
            };
            assert!(q.text.starts_with("InnerOpen.Twin._."), "{f}: {}", q.text);
            // n, x, c and c': what follows the record is passed on
            assert_eq!(c.pats.len(), 4, "{f}");
            // A and x left out, then c, then c'
            assert_eq!(*args[2].value, Term::Var(1, Vec::new()), "{f}");
            assert_eq!(*args[3].value, Term::Var(0, Vec::new()), "{f}");
        }
    }

    #[test]
    fn the_dump_of_the_file_that_declares_the_inner_modules_is_not_needed() {
        // UseInnerOpen's dump alone says where each copy's record argument stands
        let mut lib = Library::parse(USE_INNER_OPEN).unwrap();
        let report = run(&mut lib);
        assert!(report.refused.is_empty(), "{:?}", report.refused);
        assert_eq!(report.written.len(), 24);
        // n, x, c', c
        assert_eq!(clause_of(&lib, "UseInnerOpen.Re._.TwinL.get").pats.len(), 4);
    }

    #[test]
    fn a_parameter_of_the_record_s_type_before_the_record_is_not_taken_for_it() {
        // fixtures/copies Neighbor: Inner (y : R …) (c : R …) opens c; the copies under Re (y
        // hidden) and ReV (y visible, so that the stored clause type-checks with y for the
        // record) both get n, y, c and app's own argument, and call R's app at c
        let mut lib = Library::parse(NEIGHBOR).unwrap();
        let report = run(&mut lib);
        assert!(report.refused.is_empty(), "{:?}", report.refused);
        for f in ["Neighbor.Re._.Inner.app", "Neighbor.ReV._.Inner.app"] {
            let c = clause_of(&lib, f);
            assert_eq!(c.pats.len(), 4, "{f}");
            let Some(Term::Def(q, args)) = c.body.as_deref() else {
                panic!("{f}: the written-out clause's body is not a call of a definition")
            };
            assert_eq!(&*q.text, "Neighbor.R._.app");
            // A and Z left out, then c (the last pattern but one), then app's own argument
            assert_eq!(args.len(), 4, "{f}");
            assert_eq!(*args[2].value, Term::Var(1, Vec::new()), "{f}");
            assert_eq!(*args[3].value, Term::Var(0, Vec::new()), "{f}");
        }
    }

    #[test]
    fn a_copy_whose_record_argument_comes_next_stays_as_stored() {
        // Neighbor's Alone opens its only parameter: under Re the record follows n at once
        let mut lib = Library::parse(NEIGHBOR).unwrap();
        let report = run(&mut lib);
        assert!(report.refused.is_empty(), "{:?}", report.refused);
        assert_eq!(clause_of(&lib, "Neighbor.Re._.Alone.app").pats.len(), 1);
    }

    /// The dump as an agda2antt older than '(principal K)' made it.
    fn older(dump: &str) -> String {
        dump.lines()
            .map(|l| match l.rfind(" (principal ") {
                Some(at) => format!("{})\n", &l[..at]),
                None => format!("{l}\n"),
            })
            .collect()
    }

    #[test]
    fn an_older_dump_s_clause_that_may_leave_parameters_out_is_refused() {
        let mut lib = Library::parse(&older(NEIGHBOR)).unwrap();
        let report = run(&mut lib);
        assert!(report.written.is_empty(), "{:?}", report.written);
        let why = |f: &str| {
            report
                .refused
                .iter()
                .find(|(q, _)| &*q.text == f)
                .map(|(_, why)| why.as_str())
        };
        // a call with every argument left out, whether or not it leaves parameters out; a field's
        // copy, whose λ is visible where the next binder is hidden
        for f in [
            "Neighbor.ReV._.Inner.app",
            "Neighbor.Re._.Alone.app",
            "Neighbor.Re._.Inner.fst0",
        ] {
            assert!(
                why(f).is_some_and(|w| w.contains("dump its file again")),
                "{f}: {:?}",
                why(f)
            );
        }
        // an ordinary function is untouched
        assert_eq!(why("Neighbor.v"), None);
    }
}
