// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names that stand in no text: what a front end generates as it translates,
//! through the public API as a front end uses it, and the tests' rig for records (`Entry::open_recording`).
//!
//! The "front end" here reads one line of a made-up language. Every generated name is anchored at
//! the bracket `[..]` of that line.

use antt_elab::ast::{BinderKind, GlobalId};
use antt_elab::build::{
    ArgPat, Argument, Bind, Group, LamBind, Level, Lhs, MisuseKind, Node, Pat, PatHead, Var,
};
use antt_elab::names::{NameTable, Origin, branded};
use antt_elab::session::entry::{Entry, Records, Submitted};
use antt_elab::session::{CheckOptions, DeclReport, NoModules, Status};
use antt_elab::span::Span;

/// The name that `text` spells in antt's own notation, or else the atom of those characters.
fn nm(text: &str) -> antt_elab::names::Name {
    use antt_elab::names::Name;
    (Name::read(text).or_else(|_| Name::atom(text))).unwrap_or_else(|e| panic!("{e}"))
}

const SRC: &str = "fn f A B x y = [..] aux N zero suc";
const BY: &str = "the test's front end";

fn at(what: &str) -> Span {
    let s = SRC
        .find(what)
        .unwrap_or_else(|| panic!("{what} is in the text"));
    Span::new(s, s + what.len())
}
fn anchor() -> Span {
    at("[..]")
}
fn whole() -> Span {
    Span::new(0, SRC.len())
}
fn open<'t>() -> Entry<'t> {
    Entry::open(
        "M",
        &[],
        &mut NoModules,
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
    )
    .expect("opens")
}
/// Call `test` with a new entry and a new name table over `SRC`.
fn front_end(test: impl for<'t> FnOnce(Entry<'t>, NameTable<'_, 't>)) {
    branded(|brand| test(open(), NameTable::new(SRC, brand)))
}
fn generated<'t>(names: &mut NameTable<'_, 't>, hint: &str) -> Var<'t> {
    Var::generated(names, &nm(hint), BY, anchor()).unwrap_or_else(|e| panic!("{hint}: {e}"))
}
fn explicit<'t>(name: Var<'t>, ty: Node) -> Bind<'t> {
    let kind = BinderKind::Explicit;
    Bind::Named { name, kind, ty }
}
fn type0(g: &mut Group<'_>) -> Node {
    g.universe(Level::num(0), whole())
}

/// `(A B : Type 0) → A → B → A`, by binders of its own.
fn first_of_two<'t>(names: &mut NameTable<'_, 't>, g: &mut Group<'t>) -> Node {
    let (a, b) = (generated(names, "A"), generated(names, "B"));
    let (p, q) = (generated(names, "p"), generated(names, "q"));
    let (ta, tb) = (type0(g), type0(g));
    let (pa, qb, cod) = (
        g.local(a, whole()),
        g.local(b, whole()),
        g.local(a, whole()),
    );
    let binds = vec![
        explicit(a, ta),
        explicit(b, tb),
        explicit(p, pa),
        explicit(q, qb),
    ];
    g.pi(binds, cod, whole())
}

/// Submit `name : (A B : Type 0) → A → B → A`, `name = λ A B first second. body`.
fn submit_choice<'t>(
    entry: &mut Entry<'t>,
    names: &mut NameTable<'_, 't>,
    [first, second]: [Var<'t>; 2],
    body: impl FnOnce(&mut Group<'t>) -> Node,
) -> Submitted<'t> {
    let f = names.name(&nm("f"), at("f")).expect("f");
    let (a, b) = (
        Var::named(names, &nm("A"), at("A")).expect("A"),
        Var::named(names, &nm("B"), at("B")).expect("B"),
    );
    let mut builder = entry.builder();
    let mut g = builder.group(&[], &[]);
    let ty = first_of_two(names, &mut g);
    let body = body(&mut g);
    let binds = [a, b, first, second].map(LamBind::Name).into();
    let lam = g.lam(binds, body, whole());
    g.clause(Lhs::Alias, lam, Vec::new(), whole());
    let built = g.function(f, ty).expect("well shaped");
    entry.submit(names, &built)
}

fn status(out: &Submitted<'_>) -> Status {
    assert!(out.refused.is_none(), "{:?}", out.refused);
    out.reports.last().expect("a report").status
}

/// A generated binder spelled like a written one around it captures no use of the written one, and
/// a use of the generated one means that one.
#[test]
fn a_generated_binder_captures_nothing_of_its_spelling() {
    for (use_generated, expected) in [(false, Status::Admitted), (true, Status::Rejected)] {
        front_end(|mut entry, mut names| {
            let x = Var::named(&mut names, &nm("x"), at("x")).expect("x");
            let inner = generated(&mut names, "x");
            let used = if use_generated { inner } else { x };
            // (λ A B x x. x : … → A → B → A holds only of the outer x)
            let out = submit_choice(&mut entry, &mut names, [x, inner], |g| {
                g.local(used, at("x"))
            });
            assert_eq!(status(&out), expected, "{:?}", out.reports);
        });
    }
}

/// Two generated binders of one hint at one anchor are two binders, each in the other's scope.
#[test]
fn two_generated_binders_share_a_hint_and_an_anchor() {
    for (use_inner, expected) in [(false, Status::Admitted), (true, Status::Rejected)] {
        front_end(|mut entry, mut names| {
            let (outer, inner) = (generated(&mut names, "v"), generated(&mut names, "v"));
            assert_ne!(outer, inner);
            assert_ne!(outer.id(), inner.id());
            assert_eq!((outer.name(), outer.id().place()), (None, None));
            let used = if use_inner { inner } else { outer };
            let out = submit_choice(&mut entry, &mut names, [outer, inner], |g| {
                g.local(used, anchor())
            });
            assert_eq!(status(&out), expected, "{:?}", out.reports);
        });
    }
}

/// A goal shows a generated binder by its hint, told apart from what else is so spelled, and as
/// out of the text's reach. The written binder of the same spelling around it stays in reach.
#[test]
fn a_goal_lists_a_generated_binder_as_one_that_cannot_be_written() {
    front_end(|mut entry, mut names| {
        let x = Var::named(&mut names, &nm("x"), at("x")).expect("x");
        let inner = generated(&mut names, "x");
        let out = submit_choice(&mut entry, &mut names, [x, inner], |g| {
            g.hole(None, None, anchor())
        });
        let report = out.reports.last().expect("a report");
        let [goal] = report.goals.as_slice() else {
            panic!("one goal: {:?}", report.goals)
        };
        let shown: Vec<(&str, bool)> =
            (goal.context.iter().map(|e| (e.name.as_str(), e.in_scope))).collect();
        assert_eq!(
            shown,
            [("A", true), ("B", true), ("x", true), ("x'", false)]
        );
    });
}

/// A clause's generated pattern variable is listed under its hint, not under the signature's name
/// for its argument place, and as out of reach: `f : (x : Type 0) → Type 1`, `f y = ?`.
#[test]
fn a_goal_lists_a_generated_pattern_variable_by_its_hint() {
    front_end(|mut entry, mut names| {
        let f = names.name(&nm("f"), at("f")).expect("f");
        let x = Var::named(&mut names, &nm("x"), at("x")).expect("x");
        let y = generated(&mut names, "y");
        let mut builder = entry.builder();
        let mut g = builder.group(&[], &[]);
        let (dom, cod) = (type0(&mut g), g.universe(Level::num(1), whole()));
        let ty = g.pi(vec![explicit(x, dom)], cod, whole());
        let body = g.hole(None, None, anchor());
        let lhs = Lhs::Patterns {
            pats: vec![ArgPat::explicit(Pat::var(y))],
            head_parts: vec![at("f")],
        };
        g.clause(lhs, body, Vec::new(), whole());
        let out = entry.submit(&names, &g.function(f, ty).expect("well shaped"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let context = &out.reports[0].goals[0].context;
        let shown: Vec<(&str, bool)> =
            (context.iter().map(|e| (e.name.as_str(), e.in_scope))).collect();
        assert_eq!(shown, [("y", false)]);
    });
}

/// A use of a generated binder outside its scope, and one bound inside its own scope, are refused
/// as a written one's are. The first refusal says whose name it is.
#[test]
fn the_scoping_checks_hold_a_generated_binder_too() {
    front_end(|mut entry, mut names| {
        let (p, q) = (generated(&mut names, "p"), generated(&mut names, "q"));
        let stray = generated(&mut names, "stray");
        let out = submit_choice(&mut entry, &mut names, [p, q], |g| g.local(stray, anchor()));
        let why = out.refused.expect("refused").message.finding();
        assert!(why.contains("`stray`") && why.contains(BY), "{why}");
    });

    front_end(|mut entry, mut names| {
        let p = generated(&mut names, "p");
        let out = submit_choice(&mut entry, &mut names, [p, p], |g| g.local(p, anchor()));
        let why = out.refused.expect("refused").message.finding();
        assert!(why.contains("inside the scope of the first"), "{why}");
    });
}

/// Where a binder's name is also a label, which text finds by its spelling, a generated one is a
/// misuse: an implicit binder, a record's field. (A product's named component is no label: its components are projected by `.0`, `.1`.
/// `shapes_that_no_text_gives_read_back` in src/tests/print.rs builds one under a generated name.)
#[test]
fn a_generated_name_is_no_label() {
    let refused = |build: &dyn for<'t> Fn(&mut NameTable<'_, 't>, &mut Group<'t>, Var<'t>)| {
        front_end(|entry, mut names| {
            let mut builder = entry.builder();
            let mut g = builder.group(&[], &[]);
            let x = generated(&mut names, "x");
            build(&mut names, &mut g, x);
            let misuse = g.misuse().expect("a misuse");
            assert!(
                matches!(misuse.kind, MisuseKind::WrongShape(why) if why.contains("generated name")),
                "{misuse}"
            );
        });
    };
    refused(&|_, g, x| {
        let (ty, cod) = (type0(g), type0(g));
        let kind = BinderKind::Implicit;
        let _ = g.pi(vec![Bind::Named { name: x, kind, ty }], cod, whole());
    });
    refused(&|_, g, x| {
        let ty = type0(g);
        g.field_decl(x, ty, None);
    });
}

/// What is refused as a hint or as an anchor, and what a generated name says of itself.
#[test]
fn a_hint_is_a_name_and_an_anchor_lies_in_the_text() {
    branded(|brand| {
        let mut names = NameTable::new(SRC, brand);
        // (a hint is a name by its type: what is none is refused where the name is made)
        for hint in ["", "_", "a b", "?h", "deriving", "@generated"] {
            assert!(antt_elab::names::Name::atom(hint).is_err(), "{hint}");
            assert!(antt_elab::names::Name::read(hint).is_err(), "{hint}");
        }
        let past = Span::new(SRC.len(), SRC.len() + 1);
        let why = names
            .generated(&nm("h"), BY, past)
            .expect_err("refused")
            .to_string();
        assert!(why.contains("anchor"), "{why}");
        // (the text at the anchor is not read: it need not spell the hint; a reserved word is a name
        // that antt's own text writes escaped)
        // (a hint with a hole that is no operator's name is the atom of its characters)
        for (given, hint) in [
            ("h", "h"),
            ("in", "in"),
            ("x₁", "x₁"),
            ("count_0", "count_0"),
        ] {
            let n = names
                .generated(&nm(given), BY, anchor())
                .unwrap_or_else(|e| panic!("{given}: {e}"));
            let (by, anchor) = (BY, anchor());
            assert_eq!(names.origin(n), Origin::Generated { hint, by, anchor });
        }
    });
}

/// `name : Type 1`, `name = Type 0`, or a mention of `of` in place of `Type 0`.
fn constant<'t>(
    entry: &mut Entry<'t>,
    names: &NameTable<'_, 't>,
    name: impl Into<antt_elab::build::Declaring<'t>>,
    of: Option<GlobalId>,
) -> Submitted<'t> {
    let mut builder = entry.builder();
    let mut g = builder.group(&[], &[]);
    let ty = g.universe(Level::num(1), whole());
    let body = match of {
        Some(id) => g.global(id, anchor()),
        None => type0(&mut g),
    };
    g.clause(Lhs::Alias, body, Vec::new(), whole());
    entry.submit(names, &g.function(name, ty).expect("well shaped"))
}

/// Declarations by generated names: two at one anchor and a written one spelled like the first
/// stand side by side; none of the generated is exported; a later group mentions one by its id;
/// and each report is tied to its own kernel item. A second declaration by one hint is a duplicate.
#[test]
fn a_generated_name_declares_what_no_text_can_cite() {
    front_end(|mut entry, mut names| {
        let (g0, g1) = (
            names.generated(&nm("aux"), BY, anchor()).expect("aux"),
            names.generated(&nm("aux₁"), BY, anchor()).expect("aux₁"),
        );
        let written = names.name(&nm("aux"), at("aux")).expect("aux");
        let first = constant(&mut entry, &names, g0, None);
        let [(n0, id0)] = first.generated.as_slice() else {
            panic!("one id: {:?}", first.generated)
        };
        assert!(first.minted.is_empty() && *n0 == g0);
        let second = constant(&mut entry, &names, g1, Some(*id0));
        let third = constant(&mut entry, &names, written, Some(second.generated[0].1));
        assert!(third.generated.is_empty() && third.minted[0].0 == written);
        let outs = [&first, &second, &third];
        let reports: Vec<_> = outs
            .iter()
            .flat_map(|o| o.reports.iter().cloned())
            .collect();
        let said: Vec<(&str, Status, Span)> =
            (reports.iter().map(|r| (r.name.as_str(), r.status, r.span))).collect();
        assert_eq!(
            said,
            [
                ("aux.@generated", Status::Admitted, anchor()),
                ("aux₁.@generated", Status::Admitted, anchor()),
                ("aux", Status::Admitted, at("aux")),
            ]
        );
        let held: Vec<String> = (entry.kernel_views(&reports).into_iter())
            .map(|v| v.expect("the kernel holds it").name)
            .collect();
        assert_eq!(held, ["M.aux.@generated", "M.aux₁.@generated", "M.aux"]);
        let exported: Vec<String> =
            (entry.exports().names.iter().map(|i| i.spelling.clone())).collect();
        assert_eq!(exported, ["aux"]);
        let again = names.generated(&nm("aux"), BY, anchor()).expect("aux");
        let fourth = constant(&mut entry, &names, again, None);
        assert_eq!(status(&fourth), Status::Rejected);
        let why = &fourth.reports[0].errors[0];
        assert_eq!(why.kind.name(), "DuplicateDefinition", "{why:?}");
    });
}

/// `data N : Type 0 where zero : N; suc : (x : N) → N`, by written names: the ids of the three.
fn declare_nat<'t>(entry: &mut Entry<'t>, names: &mut NameTable<'_, 't>) -> [GlobalId; 3] {
    let declared = ["N", "zero", "suc"].map(|n| names.name(&nm(n), at(n)).expect(n));
    let [nat, zero, suc] = declared;
    let x = Var::named(names, &nm("x"), at("x")).expect("x");
    let mut builder = entry.builder();
    let mut g = builder.group(&[], &[]);
    let ty = g.sibling(nat, at("N"));
    g.constructor_decl(&[zero], ty);
    let (dom, cod) = (g.sibling(nat, at("N")), g.sibling(nat, at("N")));
    let ty = g.pi(vec![explicit(x, dom)], cod, whole());
    g.constructor_decl(&[suc], ty);
    let ty = type0(&mut g);
    let data = g.data(nat, Vec::new(), ty).expect("well shaped");
    let out = entry.submit(names, &data);
    assert_eq!(status(&out), Status::Admitted);
    declared.map(|n| {
        (out.minted.iter().find(|(m, _)| *m == n))
            .expect("minted")
            .1
    })
}

/// Under a constructor pattern too a generated variable is listed under its hint, as out of reach:
/// `f : N → N`, `f zero = zero`, `f (suc y) = ?`, where the constructor calls its field `x`.
#[test]
fn a_goal_lists_a_generated_variable_under_a_constructor_pattern() {
    fn test<'t>(mut entry: Entry<'t>, mut names: NameTable<'_, 't>) {
        let [nat, zero, suc] = declare_nat(&mut entry, &mut names);
        let f = names.name(&nm("f"), at("f")).expect("f");
        let y = generated(&mut names, "y");
        let mut builder = entry.builder();
        let mut g = builder.group(&[], &[]);
        let clause = |pat: Pat<'t>| Lhs::Patterns {
            pats: vec![ArgPat::explicit(pat)],
            head_parts: vec![at("f")],
        };
        let pat = g.pat_con(PatHead::Con(vec![zero]), Vec::new(), anchor());
        let body = g.constructor_ref(vec![zero], anchor());
        g.clause(clause(pat), body, Vec::new(), whole());
        let pats = vec![ArgPat::explicit(Pat::var(y))];
        let pat = g.pat_con(PatHead::Con(vec![suc]), pats, anchor());
        let body = g.hole(None, None, anchor());
        g.clause(clause(pat), body, Vec::new(), whole());
        let (dom, cod) = (g.global(nat, anchor()), g.global(nat, anchor()));
        let (kind, marker) = (BinderKind::Explicit, at("N"));
        let ty = g.pi(
            vec![Bind::Domain {
                kind,
                ty: dom,
                marker,
            }],
            cod,
            whole(),
        );
        let out = entry.submit(&names, &g.function(f, ty).expect("well shaped"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let context = &out.reports[0].goals[0].context;
        let shown: Vec<(&str, bool)> =
            (context.iter().map(|e| (e.name.as_str(), e.in_scope))).collect();
        assert_eq!(shown, [("y", false)]);
    }
    front_end(test);
}

/// Two generated variables of one hint on one left-hand side are two variables, and the body names each by its binder, whatever they are
/// shown as: `f : N → (N → N) → N`, `f zero v = v zero`, `f (suc v) v = v v`, where the function is the second `v` and its argument the first.
#[test]
fn two_generated_variables_of_one_hint_stand_on_one_left_hand_side() {
    fn test<'t>(mut entry: Entry<'t>, mut names: NameTable<'_, 't>) {
        let [nat, zero, suc] = declare_nat(&mut entry, &mut names);
        let f = names.name(&nm("f"), at("f")).expect("f");
        let mut builder = entry.builder();
        let mut g = builder.group(&[], &[]);
        let clause = |first: Pat<'t>, second: Pat<'t>| Lhs::Patterns {
            pats: vec![ArgPat::explicit(first), ArgPat::explicit(second)],
            head_parts: vec![at("f")],
        };
        let v = generated(&mut names, "v");
        let pat = g.pat_con(PatHead::Con(vec![zero]), Vec::new(), anchor());
        let (function, argument) = (
            g.local(v, anchor()),
            g.constructor_ref(vec![zero], anchor()),
        );
        let body = g.app(function, Argument::Explicit(argument), anchor());
        g.clause(clause(pat, Pat::var(v)), body, Vec::new(), whole());
        let (field, second) = (generated(&mut names, "v"), generated(&mut names, "v"));
        let pats = vec![ArgPat::explicit(Pat::var(field))];
        let pat = g.pat_con(PatHead::Con(vec![suc]), pats, anchor());
        let (function, argument) = (g.local(second, anchor()), g.local(field, anchor()));
        let body = g.app(function, Argument::Explicit(argument), anchor());
        g.clause(clause(pat, Pat::var(second)), body, Vec::new(), whole());
        let (kind, marker) = (BinderKind::Explicit, at("N"));
        let domain = |ty: Node| Bind::Domain { kind, ty, marker };
        let (dom, cod) = (g.global(nat, anchor()), g.global(nat, anchor()));
        let endo = g.pi(vec![domain(dom)], cod, whole());
        let (dom, cod) = (g.global(nat, anchor()), g.global(nat, anchor()));
        let ty = g.pi(vec![domain(dom), domain(endo)], cod, whole());
        let out = entry.submit(&names, &g.function(f, ty).expect("well shaped"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let report = &out.reports[0];
        assert_eq!(report.status, Status::Admitted, "{:?}", report.errors);
    }
    front_end(test);
}

/// A recursive function by clauses, declared by a generated name, whose pattern variable is
/// generated. Each clause has a `where`-function of the same hint, with one nested in it, all at
/// the function's own anchor:
///
/// ```text
/// double zero    = twice zero       where twice = λ m. suc (next m) where next = λ m. suc m
/// double (suc n) = twice (double n) where twice = λ m. suc (next m) where next = λ m. suc m
/// ```
#[test]
fn clauses_recursion_and_where_functions_go_by_generated_names() {
    fn test<'t>(mut entry: Entry<'t>, mut names: NameTable<'_, 't>) {
        let [nat, zero, suc] = declare_nat(&mut entry, &mut names);
        let mut builder = entry.builder();
        let (kind, marker) = (BinderKind::Explicit, at("N"));

        let endo = |g: &mut Group<'t>| {
            let (dom, cod) = (g.global(nat, anchor()), g.global(nat, anchor()));
            g.pi(
                vec![Bind::Domain {
                    kind,
                    ty: dom,
                    marker,
                }],
                cod,
                anchor(),
            )
        };
        let apply = |g: &mut Group<'t>, f: Node, a: Node| g.app(f, Argument::Explicit(a), anchor());
        // λ m. suc (inner m), or λ m. suc m
        let successor = |names: &mut NameTable<'_, 't>, g: &mut Group<'t>, inner: Option<Node>| {
            let m = generated(names, "n");
            let mut body = g.local(m, anchor());
            if let Some(f) = inner {
                body = apply(g, f, body);
            }
            let s = g.constructor_ref(vec![suc], anchor());
            let body = apply(g, s, body);
            g.lam(vec![LamBind::Name(m)], body, anchor())
        };
        let double = names
            .generated(&nm("double"), BY, anchor())
            .expect("double");
        let mut g = builder.group(&[], &[]);
        for recursive in [false, true] {
            let twice = names.generated(&nm("twice"), BY, anchor()).expect("twice");
            let next = names.generated(&nm("next"), BY, anchor()).expect("next");
            let mut h = builder.group(&[], &[]);
            let lam = successor(&mut names, &mut h, None);
            h.clause(Lhs::Alias, lam, Vec::new(), anchor());
            let ty = endo(&mut h);
            let nested = h.where_function(next, ty).expect("well shaped");
            let mut w = builder.group(&[], &[]);
            let inner = w.where_ref(next, anchor());
            let lam = successor(&mut names, &mut w, Some(inner));
            w.clause(Lhs::Alias, lam, vec![nested], anchor());
            let ty = endo(&mut w);
            let helper = w.where_function(twice, ty).expect("well shaped");

            let (pat, arg) = if recursive {
                let n = generated(&mut names, "n");
                let pats = vec![ArgPat::explicit(Pat::var(n))];
                let (rec, n) = (g.sibling(double, anchor()), g.local(n, anchor()));
                let pat = g.pat_con(PatHead::Con(vec![suc]), pats, anchor());
                (pat, apply(&mut g, rec, n))
            } else {
                let pat = g.pat_con(PatHead::Con(vec![zero]), Vec::new(), anchor());
                (pat, g.constructor_ref(vec![zero], anchor()))
            };
            let head = g.where_ref(twice, anchor());
            let body = apply(&mut g, head, arg);
            let lhs = Lhs::Patterns {
                pats: vec![ArgPat::explicit(pat)],
                head_parts: vec![anchor()],
            };
            g.clause(lhs, body, vec![helper], anchor());
        }
        let ty = endo(&mut g);
        let out = entry.submit(&names, &g.function(double, ty).expect("well shaped"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        let said: Vec<(&str, Status)> =
            (out.reports.iter().map(|r| (r.name.as_str(), r.status))).collect();
        assert!(
            said.iter().all(|(_, s)| *s == Status::Admitted),
            "{:?}",
            out.reports
        );
        assert!(
            said.iter().any(|(n, _)| *n == "double.@generated"),
            "{said:?}"
        );
        assert_eq!(out.generated.len(), 1, "a where-function has no id");
        let fin = entry.finish(&names);
        for name in [
            "M.double.@generated",
            "M.double.@generated.@where.twice.@generated",
            "M.double.@generated.@where.twice.@generated.@where.next.@generated",
            "M.double.@generated.@where.twice.@generated.@again-2",
            "M.double.@generated.@where.twice.@generated.@again-2.@where.next.@generated",
        ] {
            assert!(fin.kernel().named(name).is_some(), "{name}");
        }
    }
    front_end(test);
}

/// A GIVEN name stands in no text and is a name like a written one. It declares and is exported
/// under its spelling, and a written declaration of that spelling is a duplicate. It may be an
/// implicit binder and the label that cites one. Two given binders at one anchor are two binders,
/// and a goal lists them as in scope, the outer one of a spelling as hidden by the inner.
#[test]
fn a_given_name_is_a_name_that_stands_nowhere() {
    front_end(|mut entry, mut names| {
        let pick = names.given(&nm("pick"), BY, anchor()).expect("pick");
        let (by, anchor_) = (BY, anchor());
        assert_eq!((names.text(pick), names.span(pick)), ("pick", anchor()));
        let origin = names.toks().origin(pick.tok());
        assert_eq!(
            origin,
            Origin::Given {
                name: "pick",
                by,
                anchor: anchor_
            }
        );
        // pick : {T : Type 0} → T → T → T ; pick = λ {T = T} v v. ?
        let t = Var::given(&mut names, &nm("T"), BY, anchor()).expect("T");
        let (outer, inner) = (
            Var::given(&mut names, &nm("v"), BY, anchor()).expect("v"),
            Var::given(&mut names, &nm("v"), BY, anchor()).expect("v"),
        );
        assert_ne!(outer.id(), inner.id());
        assert!(outer.id().nameable() && outer.id().place().is_none() && outer.name().is_some());
        let mut builder = entry.builder();
        let mut g = builder.group(&[], &[]);
        let (p, q) = (generated(&mut names, "p"), generated(&mut names, "q"));
        let ty = type0(&mut g);
        let [a, b, c] = [(); 3].map(|()| g.local(t, anchor()));
        let kind = BinderKind::Implicit;
        let binds = vec![
            Bind::Named { name: t, kind, ty },
            explicit(p, a),
            explicit(q, b),
        ];
        let ty = g.pi(binds, c, whole());
        let t2 = Var::given(&mut names, &nm("T"), BY, anchor()).expect("T");
        let field = names.given(&nm("T"), BY, anchor()).expect("T");
        let body = g.hole(None, None, anchor());
        let binds = vec![
            LamBind::Implicit { field, name: t2 },
            LamBind::Name(outer),
            LamBind::Name(inner),
        ];
        let lam = g.lam(binds, body, whole());
        g.clause(Lhs::Alias, lam, Vec::new(), whole());
        let out = entry.submit(&names, &g.function(pick, ty).expect("well shaped"));
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert!(out.generated.is_empty() && out.minted[0].0 == pick);
        assert_eq!(out.reports[0].name, "pick");
        let context = &out.reports[0].goals[0].context;
        let shown: Vec<(&str, bool)> =
            (context.iter().map(|e| (e.name.as_str(), e.in_scope))).collect();
        assert_eq!(shown, [("T", true), ("v'", false), ("v", true)]);
        let exported: Vec<String> =
            (entry.exports().names.iter().map(|i| i.spelling.clone())).collect();
        assert_eq!(exported, ["pick"]);

        let aux = names.given(&nm("aux"), BY, anchor()).expect("aux");
        let written = names.name(&nm("aux"), at("aux")).expect("aux");
        assert_eq!(
            status(&constant(&mut entry, &names, aux, None)),
            Status::Admitted
        );
        let second = constant(&mut entry, &names, written, None);
        assert_eq!(status(&second), Status::Rejected);
        assert_eq!(
            second.reports[0].errors[0].kind.name(),
            "DuplicateDefinition"
        );
    });
}

/// Given names declare a data type with its constructor and a record with its field, stand as the
/// labels that cite the field, and name what a front end refused itself.
///
/// ```text
/// data D : Type 0 where c : D          get : R → D ; get = λ x. x .fld
/// record R : Type 0 where fld : D      mk : R ; mk = record { fld = c }
/// ```
#[test]
fn given_names_declare_types_and_stand_as_labels() {
    use antt_elab::session::entry::{Declared, DeclaredKind};
    fn test<'t>(mut entry: Entry<'t>, mut names: NameTable<'_, 't>) {
        let give = |names: &mut NameTable<'_, 't>, n: &str| {
            names.given(&nm(n), BY, anchor()).expect("a name")
        };
        let mut builder = entry.builder();
        let admitted = |out: &Submitted<'t>, n| {
            assert_eq!(status(out), Status::Admitted, "{:?}", out.reports);
            (out.minted.iter().find(|(m, _)| *m == n))
                .expect("minted")
                .1
        };

        let (d, c) = (give(&mut names, "D"), give(&mut names, "c"));
        let mut g = builder.group(&[], &[]);
        let ty = g.sibling(d, anchor());
        g.constructor_decl(&[c], ty);
        let ty = type0(&mut g);
        let out = entry.submit(&names, &g.data(d, Vec::new(), ty).expect("well shaped"));
        let (d, c) = (admitted(&out, d), admitted(&out, c));

        let r = give(&mut names, "R");
        let fld = Var::given(&mut names, &nm("fld"), BY, anchor()).expect("fld");
        let mut g = builder.group(&[], &[]);
        let ty = g.global(d, anchor());
        g.field_decl(fld, ty, None);
        let ty = type0(&mut g);
        let out = entry.submit(&names, &g.record(r, Vec::new(), ty).expect("well shaped"));
        let r = admitted(&out, r);

        let get = give(&mut names, "get");
        let x = generated(&mut names, "x");
        let mut g = builder.group(&[], &[]);
        let (dom, cod) = (g.global(r, anchor()), g.global(d, anchor()));
        let (kind, marker) = (BinderKind::Explicit, anchor());
        let ty = g.pi(
            vec![Bind::Domain {
                kind,
                ty: dom,
                marker,
            }],
            cod,
            anchor(),
        );
        let of = g.local(x, anchor());
        let label = give(&mut names, "fld");
        let body = g.proj(of, label, anchor());
        let lam = g.lam(vec![LamBind::Name(x)], body, anchor());
        g.clause(Lhs::Alias, lam, Vec::new(), anchor());
        let out = entry.submit(&names, &g.function(get, ty).expect("well shaped"));
        admitted(&out, get);

        let mk = give(&mut names, "mk");
        let mut g = builder.group(&[], &[]);
        let ty = g.global(r, anchor());
        let value = g.constructor_ref(vec![c], anchor());
        let label = give(&mut names, "fld");
        let body = g.record_lit(vec![(label, value)], anchor());
        g.clause(Lhs::Alias, body, Vec::new(), anchor());
        let out = entry.submit(&names, &g.function(mk, ty).expect("well shaped"));
        admitted(&out, mk);

        let broken = give(&mut names, "broken");
        let declared = Declared {
            name: broken,
            kind: DeclaredKind::Def,
            private: false,
            fixity: None,
        };
        let err = antt_elab::scope::ScopeError {
            span: anchor(),
            message: "the front end's own refusal".into(),
            kind: Default::default(),
        };
        let out = entry.submit_refused(&names, &[declared], err);
        assert!(out.refused.is_none() && out.minted[0].0 == broken);
        assert_eq!(
            (out.reports[0].name.as_str(), out.reports[0].status),
            ("broken", Status::Rejected)
        );
        let exported: Vec<String> =
            (entry.exports().names.iter().map(|i| i.spelling.clone())).collect();
        assert_eq!(exported, ["D", "R", "broken", "c", "get", "mk"]);
    }
    front_end(test);
}

/// How the inner binder `y` of [`a_run`] is made.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Made {
    Written,
    Given,
    Generated,
}

/// What of a [`Submitted`] outlives the run's name table.
struct Out {
    installed: bool,
    /// the ids of the names generated to declare by
    generated: Vec<GlobalId>,
    reports: Vec<DeclReport>,
}

/// One run of a module with a generated declaration and, beneath two binders, a hole.
fn a_run(earlier: &[&[u8]], inner: Made) -> (Vec<Out>, Vec<Vec<u8>>) {
    branded(|brand| a_run_over(NameTable::new(SRC, brand), earlier, inner))
}

fn a_run_over(
    mut names: NameTable<'_, '_>,
    earlier: &[&[u8]],
    inner: Made,
) -> (Vec<Out>, Vec<Vec<u8>>) {
    let records = Records { earlier };
    // (a group with a hole is recorded only where it is admitted by its signature)
    let opts = CheckOptions {
        allow_holes: true,
        ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
    };
    let mut entry = Entry::open_recording("M", &[], &mut NoModules, opts, records).expect("opens");
    let aux = names.generated(&nm("aux"), BY, anchor()).expect("aux");
    let mut outs = vec![constant(&mut entry, &names, aux, None)];
    assert_eq!(outs[0].generated[0].0, aux);
    let x = Var::named(&mut names, &nm("x"), at("x")).expect("x");
    // (all three at the place of the written `y`, so that nothing but the origin differs)
    let inner = match inner {
        Made::Written => Var::named(&mut names, &nm("y"), at("y")),
        Made::Given => Var::given(&mut names, &nm("y"), BY, at("y")),
        Made::Generated => Var::generated(&mut names, &nm("y"), BY, at("y")),
    }
    .expect("y");
    outs.push(submit_choice(&mut entry, &mut names, [x, inner], |g| {
        g.hole(None, None, anchor())
    }));
    let packs = (entry.finish(&names).records.into_iter())
        .map(|r| r.bytes.expect("a pack"))
        .collect();
    let outs = (outs.into_iter())
        .map(|o| Out {
            installed: o.installed,
            generated: o.generated.iter().map(|(_, id)| *id).collect(),
            reports: o.reports,
        })
        .collect();
    (outs, packs)
}

/// The rule on private names holds texts alone: a front end's public function may have a private type.
#[test]
fn what_is_built_may_show_a_private_type() {
    front_end(|mut entry, mut names| {
        let [q, con, f] = ["Q", "q", "f"].map(|it| names.given(&nm(it), BY, anchor()).expect(it));
        let mut builder = entry.builder();
        let mut g = builder.group(&[], &[]);
        let (itself, universe) = (g.sibling(q, whole()), type0(&mut g));
        g.constructor_decl(&[con], itself);
        g.set_private();
        let built = g.data(q, Vec::new(), universe).expect("well shaped");
        let out = entry.submit(&names, &built);
        let mut builder = entry.builder();
        let mut g = builder.group(&[], &[]);
        let ty = g.global(out.minted[0].1, whole());
        let body = g.constructor_ref(vec![out.minted[1].1], whole());
        g.clause(Lhs::Alias, body, Vec::new(), whole());
        let built = g.function(f, ty).expect("well shaped");
        assert_eq!(status(&entry.submit(&names, &built)), Status::Admitted);
    });
}

/// A second run installs the first run's records and reports the same, goals and all. And a
/// name's origin is in the key: those records do not serve the same tree over the same text with
/// that binder of another origin, in the same spelling at the same place.
#[test]
fn records_serve_the_next_run_and_no_tree_of_another_origin() {
    let all = [Made::Written, Made::Given, Made::Generated];
    for made in all {
        let (fresh, packs) = a_run(&[], made);
        let slices: Vec<&[u8]> = packs.iter().map(|p| &p[..]).collect();
        same_reports_from_records(&fresh, &a_run(&slices, made).0);
        for other in all.into_iter().filter(|o| *o != made) {
            let (outs, _) = a_run(&slices, other);
            assert!(outs[0].installed, "the same declaration");
            assert!(
                !outs[1].installed,
                "{other:?} where the record's was {made:?}"
            );
            let in_scope = outs[1].reports[0].goals[0]
                .context
                .last()
                .map(|e| e.in_scope);
            assert_eq!(in_scope, Some(other != Made::Generated), "{other:?}");
        }
    }
}

fn same_reports_from_records(fresh: &[Out], warm: &[Out]) {
    for (f, w) in fresh.iter().zip(warm) {
        assert!(
            !f.installed && w.installed,
            "{:?}\n{:?}",
            f.reports,
            w.reports
        );
        assert_eq!(f.generated, w.generated);
        let said = |o: &Out| -> Vec<_> {
            (o.reports.iter())
                .map(|r| {
                    (
                        r.name.clone(),
                        r.status,
                        r.span,
                        r.goals.clone(),
                        r.errors.clone(),
                    )
                })
                .collect()
        };
        assert_eq!(said(f), said(w));
    }
}
