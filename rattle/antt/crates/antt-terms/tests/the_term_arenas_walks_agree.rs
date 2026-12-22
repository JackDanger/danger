// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Several functions of the term arena (`Terms`) state one fact about a term in different ways. Each is
//! compared with a list written by hand from the documentation of `enum Tm` and of `children_under`,
//! or with the function that it repeats. The terms are not well typed: nothing here checks them.

use antt_terms::syntax::{Args, Ix, Terms, Tm, TmId};
use std::panic::{AssertUnwindSafe, catch_unwind};

/// Builds a form over leaves that differ from one another, so that a walk which drops, doubles or
/// swaps a part shows, and writes down by hand what a walk of the form is to list.
struct Leaves<'a> {
    ts: &'a Terms,
    next: u32,
    /// The parts made since the last form, each with the number of variables bound over it.
    parts: Vec<(TmId, u32)>,
}

impl<'a> Leaves<'a> {
    fn new(ts: &'a Terms) -> Self {
        let (next, parts) = (0, Vec::new());
        Leaves { ts, next, parts }
    }

    fn node(&mut self) -> TmId {
        self.next += 1;
        self.ts.add(Tm::Var(Ix(self.next)))
    }

    /// A part that the form binds nothing over.
    fn leaf(&mut self) -> TmId {
        let t = self.node();
        self.parts.push((t, 0));
        t
    }

    fn leaves(&mut self, n: usize) -> Vec<TmId> {
        (0..n).map(|_| self.leaf()).collect()
    }

    /// A part that lies under the form's own binder.
    fn under(&mut self) -> TmId {
        let t = self.node();
        self.parts.push((t, 1));
        t
    }

    /// `z. t`, a line or a tube: the walks look through the `Bind` and list `t` under one binder.
    fn bound(&mut self) -> TmId {
        let t = self.under();
        self.ts.add(Tm::Bind(self.ts.name("z"), t))
    }

    /// A head of `plain` leaves and then `groups` groups, each of whose parts is a leaf or, where
    /// `group` says `true`, a `Bind` over one.
    fn run(&mut self, plain: usize, groups: usize, group: &[bool]) -> Args {
        let mut parts = self.leaves(plain);
        for _ in 0..groups {
            for &binds in group {
                parts.push(if binds { self.bound() } else { self.leaf() });
            }
        }
        self.ts.args(&parts)
    }
}

/// Makes a form's parts and puts the form over them.
type Build<'b> = &'b dyn Fn(&mut Leaves) -> Tm;

/// A form, and its parts as [`Leaves`] wrote them down.
type Form = (String, TmId, Vec<(TmId, u32)>);

/// Every cubical form that has parts; those whose run can grow at several sizes, 0 among them where
/// the form allows it.
fn cubical_forms(ts: &Terms) -> Vec<Form> {
    let mut l = Leaves::new(ts);
    let x = ts.name("x");
    let mut forms = Vec::new();
    let mut form = |l: &mut Leaves, name: String, build: Build| {
        l.parts.clear();
        let t = ts.add(build(l));
        forms.push((name, t, std::mem::take(&mut l.parts)));
    };
    let fixed: [(&str, Build); 20] = [
        ("r = s", &|l| Tm::CofEq(l.leaf(), l.leaf())),
        ("φ ∧ ψ", &|l| Tm::CofAnd(l.leaf(), l.leaf())),
        ("φ ∨ ψ", &|l| Tm::CofOr(l.leaf(), l.leaf())),
        ("[φ]", &|l| Tm::PrfType(l.leaf())),
        ("x. t", &|l| Tm::Bind(x, l.under())),
        ("λ over 𝕀", &|l| Tm::ILam(x, l.under())),
        ("λ over 𝔽", &|l| Tm::CLam(x, l.under())),
        ("λ [φ]", &|l| Tm::LamP(l.leaf(), l.under())),
        ("Ext", &|l| Tm::Ext(x, l.under())),
        ("Ext's body", &|l| Tm::ExtBody(l.leaf(), l.leaf())),
        ("⟨x⟩ t", &|l| Tm::ExtLam(x, l.under())),
        ("A [φ ↦ u]", &|l| Tm::SubTy(l.leaf(), l.leaf(), l.leaf())),
        ("in_s", &|l| Tm::InS(l.leaf())),
        ("out_s", &|l| Tm::OutS(l.leaf())),
        ("coe", &|l| Tm::Coe(l.leaf(), l.leaf(), l.bound(), l.leaf())),
        ("fcoe", &|l| {
            Tm::FCoe(l.leaf(), l.leaf(), l.bound(), l.leaf())
        }),
        ("V", &|l| Tm::V(l.leaf(), l.leaf(), l.leaf(), l.leaf())),
        ("vin", &|l| Tm::VIn(l.run(6, 0, &[]))),
        ("vproj", &|l| Tm::VProj(l.run(5, 0, &[]))),
        ("a tcoe's line", &|l| Tm::Spec(l.run(3, 0, &[]))),
    ];
    for (name, build) in fixed {
        form(&mut l, name.into(), build);
    }
    for n in [0, 1, 2, 3] {
        form(&mut l, format!("a system of {n}"), &|l| {
            Tm::Sys(l.run(0, n, &[false, false]))
        });
        form(&mut l, format!("hcom, {n} tubes"), &|l| {
            Tm::HCom(l.run(4, n, &[false, true]))
        });
        form(&mut l, format!("cap, {n} tubes"), &|l| {
            Tm::Cap(l.run(4, n, &[false, true]))
        });
        form(&mut l, format!("box, {n} sides"), &|l| {
            Tm::Box(l.run(4, n, &[false, true, false]))
        });
        form(&mut l, format!("tcoe, {n} indices"), &|l| {
            let mut parts = vec![l.leaf(), l.leaf(), l.bound(), l.leaf()];
            parts.extend(l.leaves(n));
            Tm::TCoe(ts.args(&parts))
        });
    }
    // where a line or a tube is due and what stands there is no `Bind`, nothing is bound over it
    form(&mut l, "coe, no Bind for its line".into(), &|l| {
        Tm::Coe(l.leaf(), l.leaf(), l.leaf(), l.leaf())
    });
    form(&mut l, "tcoe, no Bind for its line".into(), &|l| {
        Tm::TCoe(l.run(5, 0, &[]))
    });
    form(&mut l, "hcom, no Bind for its tubes".into(), &|l| {
        Tm::HCom(l.run(8, 0, &[]))
    });
    form(&mut l, "box, no Bind in its sides".into(), &|l| {
        Tm::Box(l.run(10, 0, &[]))
    });
    for n in [1, 2, 3] {
        // e, n dimensions
        form(&mut l, format!("e @ {n} dimensions"), &|l| {
            Tm::ExtApp(l.run(1 + n, 0, &[]))
        });
    }
    forms
}

/// The three walks of a cubical form list its parts, in order, each with the number of variables
/// bound over it: `children_under`; `shape`, which marks the bound ones; and `map_shape`, which hands
/// them to its function and, given the identity, builds the form again.
#[test]
fn the_three_walks_of_a_cubical_form_list_its_parts() {
    let ts = &Terms::new();
    for (name, t, parts) in cubical_forms(ts) {
        let written = "(left) against the parts as written down";
        assert_eq!(
            ts.children_under(t),
            parts,
            "{name}: children_under {written}"
        );
        let (_, shown) = ts
            .shape(t)
            .unwrap_or_else(|| panic!("{name}: shape has no arm for it"));
        let shown: Vec<_> = (shown.iter())
            .map(|c| (c.tm, u32::from(c.binder.is_some())))
            .collect();
        assert_eq!(shown, parts, "{name}: shape {written}");
        let mut handed = Vec::new();
        let again = ts.map_shape(t, &mut |part, binders| {
            handed.push((part, binders));
            part
        });
        let again = again.unwrap_or_else(|| panic!("{name}: map_shape has no arm for it"));
        assert_eq!(handed, parts, "{name}: map_shape {written}");
        assert_eq!(
            std::mem::discriminant(&ts.get(again)),
            std::mem::discriminant(&ts.get(t)),
            "{name}: map_shape built another form"
        );
        assert_eq!(
            ts.children_under(again),
            parts,
            "{name}: map_shape built it with other parts"
        );
    }
}

/// What `add` says of `form` over a run of `n` leaves: `None` if it takes it.
fn refusal(ts: &Terms, form: fn(Args) -> Tm, n: usize) -> Option<String> {
    let run = Leaves::new(ts).run(n, 0, &[]);
    let refused = catch_unwind(AssertUnwindSafe(|| ts.add(form(run)))).err()?;
    Some(match refused.downcast_ref::<String>() {
        Some(words) => words.clone(),
        None => "(a panic without words)".into(),
    })
}

/// A form over a run: its name, the form, some lengths that it takes, some that it does not.
type OverARun = (
    &'static str,
    fn(Args) -> Tm,
    &'static [usize],
    &'static [usize],
);

/// Eight of the nine forms over a run take runs of some lengths only (a constructor takes any), and
/// `add` refuses the others. For each: the least lengths that it takes, and the wrong ones beside them.
/// The refusals are panics: a failure's output shows them all, and the failure last.
#[test]
fn add_refuses_a_run_of_a_length_that_the_form_does_not_take() {
    let forms: [OverARun; 9] = [
        ("a system", Tm::Sys, &[0, 2, 4], &[1, 3]),
        ("hcom", Tm::HCom, &[4, 6], &[0, 2, 3, 5]),
        ("cap", Tm::Cap, &[4, 6], &[0, 2, 3, 5]),
        ("box", Tm::Box, &[4, 7], &[1, 3, 5, 6]),
        ("vin", Tm::VIn, &[6], &[5, 7]),
        ("vproj", Tm::VProj, &[5], &[4, 6]),
        ("e @ r", Tm::ExtApp, &[2, 3], &[0, 1]),
        ("tcoe", Tm::TCoe, &[4, 5], &[0, 3]),
        ("a tcoe's line", Tm::Spec, &[1, 2], &[0]),
    ];
    let ts = &Terms::new();
    for (name, form, taken, refused) in forms {
        for &n in taken {
            let words = refusal(ts, form, n);
            assert_eq!(words, None, "add should take {name} over a run of {n}");
        }
        for &n in refused {
            let words = refusal(ts, form, n);
            assert!(
                words
                    .as_deref()
                    .is_some_and(|w| w.contains("not the length")),
                "add should refuse {name} over a run of {n} in the words \"not the length\", but: {words:?}"
            );
        }
    }
}

/// `n` `Ext` layers around `core`: the innermost binds `x0`.
fn ext_chain(ts: &Terms, n: usize, core: TmId) -> TmId {
    (0..n).fold(core, |t, k| ts.add(Tm::Ext(ts.name(&format!("x{k}")), t)))
}

/// `n` `Bind` layers around `core`: the innermost binds `x0`.
fn bind_chain(ts: &Terms, n: usize, core: TmId) -> TmId {
    (0..n).fold(core, |t, k| ts.add(Tm::Bind(ts.name(&format!("x{k}")), t)))
}

/// The readers of an extension type's and a boundary's parts, on what is well formed and on what is
/// not.
#[test]
fn the_readers_of_parts_answer_on_what_is_well_formed_and_on_what_is_not() {
    let ts = &Terms::new();
    let mut l = Leaves::new(ts);
    for clauses in [0, 1, 2, 5] {
        let system = ts.add(Tm::Sys(l.run(0, clauses, &[false, false])));
        assert_eq!(ts.sys_parts(system).len(), clauses, "a system of {clauses}");
        let family = l.leaf();
        let body = ts.add(Tm::ExtBody(family, system));
        for n in [1, 2, 3] {
            let ext = ext_chain(ts, n, body);
            let (names, a, s) = ts.ext_parts(ext).expect("an extension type");
            let due = (names_of(ts, n), family, system);
            assert_eq!((names, a, s), due, "Ext of {n}: ext_parts");
            assert_eq!(ts.bdry_parts(ext).1, system, "Ext of {n}: bdry_parts");
            let bound = bind_chain(ts, n, system);
            assert_eq!(
                ts.bdry_parts(bound),
                (names_of(ts, n), system),
                "{n} binders: bdry_parts"
            );
        }
    }
    // what is no extension type: no layer; a chain that ends in no body; a body over no system
    let system = ts.add(Tm::Sys(l.run(0, 2, &[false, false])));
    let (family, no_system) = (l.leaf(), l.leaf());
    let malformed = [
        ("a body under no layer", ts.add(Tm::ExtBody(family, system))),
        ("a chain that ends in a leaf", ext_chain(ts, 2, family)),
        ("a chain that ends in a system", ext_chain(ts, 2, system)),
        (
            "a body over what is no system",
            ext_chain(ts, 1, ts.add(Tm::ExtBody(family, no_system))),
        ),
        ("a leaf", family),
    ];
    for (name, t) in malformed {
        assert!(ts.ext_parts(t).is_none(), "{name}: ext_parts");
    }
    // an application: the head, then the dimensions
    for dimensions in [1, 3] {
        let (head, dims) = (l.leaf(), l.leaves(dimensions));
        let mut parts = vec![head];
        parts.extend(&dims);
        let read = ts.ext_app_parts(ts.args(&parts));
        assert_eq!(read, (head, dims), "ext_app_parts: {dimensions} dimensions");
    }
}

/// The names of [`ext_chain`] and [`bind_chain`], outermost first.
fn names_of(ts: &Terms, n: usize) -> Vec<antt_terms::syntax::Name> {
    (0..n).rev().map(|k| ts.name(&format!("x{k}"))).collect()
}

/// `pathp` and `papp` spell a path type and a path application as the unary extension forms, the
/// type's end points weakened under the binder.
#[test]
fn the_path_spellings_are_the_unary_extension_forms() {
    let ts = &Terms::new();
    let var = |i| ts.add(Tm::Var(Ix(i)));
    // (end points that mention index 0: weakened, they mention index 1)
    let (a0, a1) = (var(0), ts.add(Tm::App(var(0), var(3))));
    let weakened = |s: TmId, what: &str| {
        let (b0, b1) = ts
            .as_path_boundary(s)
            .unwrap_or_else(|| panic!("{what}: no path boundary"));
        assert_eq!(ts.get(b0), Tm::Var(Ix(1)), "{what}: the end point at 0");
        let Tm::App(f, u) = ts.get(b1) else {
            panic!("{what}: the end point at 1 is {:?}", ts.get(b1))
        };
        assert_eq!(
            (ts.get(f), ts.get(u)),
            (Tm::Var(Ix(1)), Tm::Var(Ix(4))),
            "{what}: the end point at 1"
        );
    };
    let (x, family) = (ts.name("x"), var(7));
    let (names, a, s) = ts
        .ext_parts(ts.pathp(x, family, a0, a1))
        .expect("an extension type");
    assert_eq!(
        (names, a),
        (vec![x], family),
        "pathp: the name and the family"
    );
    weakened(s, "pathp");

    let (p, r) = (var(5), var(6));
    let Tm::ExtApp(run) = ts.get(ts.papp(p, r)) else {
        panic!("papp builds no extension application")
    };
    assert_eq!(ts.arg_vec(run), [p, r], "papp: the run is p, r");
    assert_eq!(
        ts.ext_app_parts(run),
        (p, vec![r]),
        "papp, as ext_app_parts reads it"
    );
}
