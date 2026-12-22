// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `CheckOptions::allow_holes` — `antt check --allow-holes` (docs/elaborator/s5 §5.7):
//! a definition whose signature stood on its own and whose body has holes
//! is admitted BY its signature, as a kernel definition with no body, and its users are checked
//! against it; off, it is not admitted and its users are skipped. The same source both ways, so
//! that the two modes are seen to differ exactly on the holed definition's users.

use crate::session::{
    CheckOptions, Checked, DeclReport, ModuleReport, Status, Verdict, check_file_with,
};

const SRC: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev half : ℕ → ℕ
half n = ?

abbrev quarter : ℕ → ℕ
quarter n = half (half n)

abbrev idOn : (P : ℕ → Type 0) → P (half zero) → P (half zero)
idOn P p = p

abbrev P : ℕ → Type 0
P n = ℕ

abbrev inSig : P ?
inSig = zero

abbrev usesInSig : ℕ
usesInSig = suc inSig
";

fn check(allow_holes: bool) -> Checked {
    check_src(SRC.to_string(), allow_holes)
}

fn check_src(src: String, allow_holes: bool) -> Checked {
    antt_terms::with_large_stack(move |stack| {
        check_file_with(
            &src,
            CheckOptions {
                allow_holes,
                ..CheckOptions::on(stack)
            },
        )
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c crate::session::DeclReport {
    c.decls
        .iter()
        .find(|d| d.name == name)
        .unwrap_or_else(|| panic!("no declaration `{name}`"))
}

#[test]
fn without_the_flag_a_holed_definition_is_not_admitted_and_its_users_are_skipped() {
    let c = check(false);
    assert_eq!(decl(&c, "half").status, Status::HasHoles);
    assert!(!decl(&c, "half").assumed);
    assert_eq!(decl(&c, "quarter").status, Status::Skipped);
    assert_eq!(
        decl(&c, "quarter").depends_on_unadmitted,
        vec!["half".to_string()]
    );
    assert_eq!(decl(&c, "idOn").status, Status::Skipped);
    assert_eq!(c.verdict(), Verdict::RejectedUser);
    // nothing under the holed name reached the kernel
    assert!(c.globals.lookup("half").is_none());
}

/// What rests on a hole names it at every remove: through a body, through a type, through a
/// definition that is itself assumed, through a data type's constructor and a record's field.
/// What rests on none names none, so an admitted declaration's empty list means that no hole
/// stands under it.
#[test]
fn what_rests_on_a_hole_names_it_at_every_remove() {
    let c = check_src(
        "\
data Two : Type 0 where
  ff : Two
  tt : Two

abbrev a : Two
a = ?

abbrev b : Two
b = a

abbrev c : Two
c = b

abbrev z : Two
z = ?

abbrev pick : Two → Two → Two
pick x y = x

abbrev both : Two
both = pick z c

abbrev typed : Id Two c c
typed = refl

abbrev assumed : Id Two c c
assumed = ?

abbrev above : Id Two c c
above = assumed

abbrev first : Type 0 → Type 0 → Type 0
first A B = A

abbrev K : Two → Type 0
K x = first Two (Id Two a a)

abbrev q : (x : Two) → K x
q x = ?

abbrev u : Two
u = q tt

abbrev T : Type 0
T = ?

abbrev T1 : Type 0
T1 = T

data D : Type 0 where
  mk : T1 → D

record R : Type 0 where
  f : T1

abbrev overD : Type 0
overD = D

abbrev overR : Type 0
overR = R

abbrev apart : Two
apart = pick tt ff
"
        .to_string(),
        true,
    );
    assert_eq!(c.verdict(), Verdict::AcceptedWithHoles);
    for (name, rests_on) in [
        ("Two", &[][..]),
        ("a", &[]),
        ("b", &["a"]),
        ("c", &["a"]),
        ("z", &[]),
        ("pick", &[]),
        ("both", &["a", "z"]),
        ("typed", &["a"]),
        ("assumed", &["a"]),
        ("above", &["a", "assumed"]),
        // (`u` mentions `q`, `Two` and `tt` alone: `a` stands under `q`'s signature)
        ("K", &["a"]),
        ("q", &["a"]),
        ("u", &["a", "q"]),
        ("T", &[]),
        ("T1", &["T"]),
        ("D", &["T"]),
        ("R", &["T"]),
        ("overD", &["T"]),
        ("overR", &["T"]),
        ("apart", &[]),
    ] {
        assert_eq!(decl(&c, name).depends_on_holes, rests_on, "{name}");
    }
}

#[test]
fn with_the_flag_it_is_admitted_by_its_signature_and_its_users_are_checked() {
    let c = check(true);
    let half = decl(&c, "half");
    // as without the flag, it has a hole and is NOT admitted …
    assert_eq!(half.status, Status::HasHoles);
    assert_eq!(half.goals.len(), 1);
    // … but its signature went to the kernel, with no body
    assert!(half.assumed);
    let d = c
        .globals
        .lookup(&super::own("half"))
        .expect("half is a kernel definition");
    assert!(c.globals.def(d).unwrap().body.is_assumed());
    assert!(
        half.steps.kernel > 0,
        "the type's check is the declaration's kernel cost"
    );
    // its users are elaborated and kernel-checked on their own merits, and name it
    for user in ["quarter", "idOn"] {
        let u = decl(&c, user);
        assert_eq!(u.status, Status::Admitted, "{user}: {:?}", u.errors);
        assert_eq!(u.depends_on_holes, vec!["half".to_string()], "{user}");
        assert!(u.depends_on_unadmitted.is_empty());
    }
    // a hole in a SIGNATURE is never admitted: `inSig` stays unadmitted, its user skipped
    assert_eq!(decl(&c, "inSig").status, Status::HasHoles);
    assert!(!decl(&c, "inSig").assumed);
    assert_eq!(decl(&c, "usesInSig").status, Status::Skipped);
    // so this file's verdict is still a rejection (a skipped declaration); without the last two
    // declarations it is accepted-with-holes
    assert_eq!(c.verdict(), Verdict::RejectedUser);
    let trimmed = check_src(SRC[..SRC.find("\nabbrev P :").unwrap()].to_string(), true);
    assert_eq!(trimmed.verdict(), Verdict::AcceptedWithHoles);
    assert!(trimmed.verdict().builds());
    assert_eq!(trimmed.hole_counts().declarations, 1);
    assert_eq!(trimmed.hole_counts().goals, 1);
}

/// A holed definition stands by its type, so the type alone goes to the kernel. Where the kernel
/// refuses it the report's `signature` says so. (That `vin`'s two components agree is a premise
/// that only the kernel checks.)
#[test]
fn a_signature_that_the_kernel_refuses_is_reported_as_rejected() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
Fib A B f b = (a : A) × Path B (f a) b

abbrev Contr : (C : Type 0) → Type 0
Contr C = (c : C) × ((x : C) → Path C x c)

abbrev Eqv : (A B : Type 0) → Type 0
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))

abbrev K : (A : Type 0) → A → Type 0
K A a = ℕ

abbrev glue : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) (b : B) → K (V i A B e) (vin i a (honest (e.0 a) b))
glue A B e i a b = ?

abbrev user : ℕ
user = zero
";
    let c = antt_terms::with_large_stack(move |stack| {
        let _only = super::TheDoorLies::here();
        let limits = antt_terms::store::Limits::on(stack);
        check_file_with(
            &format!("{}{src}", super::HONEST_AND_LIAR),
            CheckOptions {
                allow_holes: true,
                ..CheckOptions::under(limits)
            },
        )
    });
    let glue = decl(&c, "glue");
    assert_eq!(glue.status, Status::Rejected, "{:?}", glue.errors);
    assert_eq!(glue.signature, crate::report::Signature::Rejected);
    assert!(!glue.assumed);
    assert_eq!(glue.errors[0].kind, super::KERNELS_KIND);
    assert!(
        glue.errors[0]
            .message
            .finding()
            // (a refusal of the kernel's own names the item whole)
            .contains(&format!("in the type of `{}`", super::own("glue"))),
        "{}",
        glue.errors[0].message.finding()
    );
    assert_eq!(decl(&c, "user").status, Status::Admitted);
}

#[test]
fn an_assumed_definition_does_not_compute_for_its_users() {
    // `idOn`'s type mentions `half zero` on both sides: convertible with itself. A user that
    // needs `half zero` to BE something is rejected, honestly (not skipped).
    let src = format!(
        "{}\nabbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev bad : Path ℕ (half zero) zero\nbad i = zero\n",
        &SRC[..SRC.find("\nabbrev P :").unwrap()]
    );
    let c = check_src(src, true);
    let bad = decl(&c, "bad");
    assert_eq!(bad.status, Status::Rejected);
    assert_eq!(
        bad.errors[0].kind,
        crate::elab::error::ElabErrorKind::BoundaryMismatch,
        "{:?}",
        bad.errors
    );
    assert_eq!(c.verdict(), Verdict::RejectedUser);
}

/// What the flag does NOT promise: the kernel
/// term admitted for a dependent stays derivable for any body written later, but re-elaborating
/// the dependent's SOURCE against the filled tree can come back `unsolved` — the unifier compares
/// two spines under one assumed head as under a rigid head and so solves a metavariable through
/// the assumed definition's apparent injectivity, which a computing body need not keep. Pinned so
/// that the docs' caveat stays true to the build (and is noticed if the unifier ever postpones
/// there instead).
#[test]
fn a_dependent_admitted_under_the_flag_can_come_back_unsolved_once_the_hole_is_filled() {
    let src = |body: &str| {
        format!(
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub f : ℕ → ℕ\nf n = {body}\n\nabbrev pub apF : (n : ℕ) → Path ℕ (f n) (f n)\napF n i = f n\n\nabbrev pub «use» : Path ℕ (f zero) (f zero)\n«use» = apF _\n"
        )
    };
    // holed `f` under the flag: `apF _ : Path ℕ (f ?n) (f ?n)` against `Path ℕ (f zero) (f zero)`
    // solves ?n := zero through the rigid assumed head — `use` admitted
    let holed = check_src(src("?"), true);
    assert!(decl(&holed, "f").assumed);
    assert_eq!(
        decl(&holed, "use").status,
        Status::Admitted,
        "{:?}",
        decl(&holed, "use").errors
    );
    assert_eq!(holed.verdict(), Verdict::AcceptedWithHoles);
    // the hole filled with a body that forgets its argument: `f ?n ≡ f zero` holds for every ?n,
    // nothing forces it — `use` is now unsolved (an implicit to write), never wrongly admitted
    let filled = check_src(src("zero"), false);
    assert_eq!(decl(&filled, "f").status, Status::Admitted);
    assert_eq!(
        decl(&filled, "use").status,
        Status::Unsolved,
        "{:?}",
        decl(&filled, "use")
    );
}

/// A DEPENDENCY library's module counts in a dependent's verdict as a module of the file's own
/// library does: its holes, its rejections, and which rejected class the file is in.
#[test]
fn a_dependencys_module_counts_in_the_dependents_verdict() {
    use crate::report::DeclKind;
    use crate::span::Span;
    let decl = |name: &str, status: Status, assumed: bool| {
        let mut d = DeclReport::new(
            name.into(),
            DeclKind::Definition,
            Span { start: 0, end: 0 },
            status,
        );
        d.assumed = assumed;
        d
    };
    let module = |decls: Vec<DeclReport>| ModuleReport {
        library: Some("dep".into()),
        decls,
        ..ModuleReport::new("dep.M".into())
    };
    // a declaration that stands in by its signature: the file may rest on that hole
    let m = module(vec![
        decl("holed", Status::HasHoles, true),
        decl("ok", Status::Admitted, false),
    ]);
    assert_eq!(
        Verdict::of_file(&[], None, &[m]),
        Verdict::AcceptedWithHoles
    );
    // a rejection, beside such a hole or alone, and a hole that does not stand in (it is in the
    // signature): the file is rejected, though it has no declaration that could use them
    for decls in [
        vec![
            decl("holed", Status::HasHoles, true),
            decl("bad", Status::Rejected, false),
        ],
        vec![
            decl("bad", Status::Rejected, false),
            decl("ok", Status::Admitted, false),
        ],
        vec![decl("sigHole", Status::HasHoles, false)],
    ] {
        assert_eq!(
            Verdict::of_file(&[], None, &[module(decls)]),
            Verdict::RejectedUser
        );
    }
    // which rejected class a file is in is read over a dependency's module too; a stop in one for an
    // error in its text makes it the user's, and a stop on a bug in antt counts like a declaration's
    let error = |kind| crate::elab::error::ElabError::new(kind, Span { start: 0, end: 0 }, "x");
    let mut bug = decl("bug", Status::Rejected, false);
    bug.errors = vec![error(crate::elab::error::ElabErrorKind::Internal)];
    let mut wrong = decl("wrong", Status::Rejected, false);
    wrong.errors = vec![error(crate::elab::error::ElabErrorKind::TypeMismatch)];
    let mut waits = decl("waits", Status::Skipped, false);
    waits.errors = vec![error(
        crate::elab::error::ElabErrorKind::DependsOnUnadmitted,
    )];
    let own = [bug.clone(), waits.clone()];
    let bugs = Verdict::RejectedElaboratorBug;
    assert_eq!(Verdict::of_file(&own, None, &[]), bugs);
    assert_eq!(
        Verdict::of_file(&own, None, &[module(vec![wrong.clone()])]),
        Verdict::RejectedUser
    );
    assert_eq!(
        Verdict::of_file(&own, None, &[module(vec![bug.clone()])]),
        bugs
    );
    for (kind, verdict) in [
        (
            crate::elab::error::ElabErrorKind::Scope,
            Verdict::RejectedUser,
        ),
        (crate::elab::error::ElabErrorKind::Internal, bugs),
    ] {
        let mut stopped = module(Vec::new());
        stopped.stopped = Some(error(kind));
        assert_eq!(Verdict::of_file(&own, None, &[stopped]), verdict);
    }
    assert_eq!(
        Verdict::of_file(&[], None, &[module(vec![wrong])]),
        Verdict::RejectedUser
    );
    // a module of the file's own library whose declarations only wait on another's
    let mut waiting = module(vec![waits.clone()]);
    waiting.library = None;
    assert!(waiting.only_waiting());
    assert_eq!(waiting.verdict(), Verdict::RejectedUser);
    let mut hit = module(vec![bug]);
    hit.library = None;
    assert!(!hit.only_waiting());
    assert_eq!(Verdict::of_file(&[], None, &[hit, waiting]), bugs);
    // and the dependent's fold: own Accepted ∧ dep-with-holes ⇒ WithHoles; own Rejected stays
    assert_eq!(
        Verdict::Accepted.and(Verdict::AcceptedWithHoles),
        Verdict::AcceptedWithHoles
    );
    assert_eq!(
        Verdict::RejectedUser.and(Verdict::AcceptedWithHoles),
        Verdict::RejectedUser
    );
}

/// The texts whose check waits for a hole are listed with its goal, in the data, the text and the
/// JSON (s5 §5.2). In `branches` the hole is elaborated once in
/// each branch of `i = 0 ∨ i = 1`; the goals read alike and are reported as one.
#[test]
fn the_texts_whose_check_waits_for_a_hole_are_listed_with_its_goal() {
    const TEXT: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

abbrev idf : {A : Type 0} → A → A
idf x = x

abbrev cast : ℕ
cast = idf {A = ?} true

abbrev plain : ℕ → ℕ
plain n = suc ?

abbrev branches : (i : 𝕀) → ℕ
branches i = hcom 0 1 zero [ i = 0 ∨ i = 1 ↦ j. idf {A = ?} zero ]
";
    let c = check_src(TEXT.to_string(), true);
    let one_goal = |name: &str| -> crate::report::Goal {
        let [g] = &decl(&c, name).goals[..] else {
            panic!("{name}: {:?}", decl(&c, name).goals)
        };
        g.clone()
    };
    // (each with the source at its place)
    let texts = |g: &crate::report::Goal| -> Vec<(String, String)> {
        let at = |w: &crate::report::Waiting| {
            TEXT[w.site.start as usize..w.site.end as usize].to_string()
        };
        g.waiting.iter().map(|w| (w.text.clone(), at(w))).collect()
    };
    let twice = |t: &str| (t.to_string(), t.to_string());
    let json = |g| crate::report::goal_json(g, &|_| serde_json::Value::Null);
    let g = one_goal("cast");
    assert_eq!(decl(&c, "cast").status, Status::HasHoles);
    assert_eq!(texts(&g), [twice("idf {A = ?} true"), twice("true")]);
    assert!(
        crate::report::goal_text(&g).ends_with(
            "  ⊢ Type 0\n  accepted for now, checked again when this hole is filled: `idf {A = ?} true`, `true`\n"
        ),
        "{}",
        crate::report::goal_text(&g)
    );
    assert_eq!(json(&g)["waiting"][1]["text"], "true");
    // nothing waits: nothing is said
    let g = one_goal("plain");
    assert!(g.waiting.is_empty() && json(&g).get("waiting").is_none());
    assert!(!crate::report::goal_text(&g).contains("accepted for now"));
    // (the composition too: its tube's comparison with the cap waits for `idf {A = ?} zero`, which waits for the hole)
    assert_eq!(
        texts(&one_goal("branches")),
        [
            twice("hcom 0 1 zero [ i = 0 ∨ i = 1 ↦ j. idf {A = ?} zero ]"),
            twice("idf {A = ?} zero"),
            twice("zero")
        ]
    );
}

/// The text shown for a place: parentheses that the place cuts through are put back, at both ends; a
/// comment stops that; a long text is read at its two ends alone, in time that does not grow with it;
/// a place that is not of the source shows nothing.
#[test]
fn the_text_at_a_place() {
    // (the place is where `part` stands in `src`)
    let shown = |src: &str, part: &str| {
        let start = src.find(part).expect("the part stands in the source");
        let site = crate::span::Span::new(start, start + part.len());
        crate::report::Waiting::at(src, site).text
    };
    for (src, part, text) in [
        ("f (g (h x) ) y", "f (g (h x", "f (g (h x) )"),
        ("f (g\n  x) y", "f (g\n  x", "f (g x)"),
        ("f x) y", "f x", "f x"),
        (
            "idf ((n + n) + (n + n))",
            "n + n) + (n + n",
            "(n + n) + (n + n)",
        ),
        ("w = (idf idf) v", "idf idf) v", "(idf idf) v"),
        ("((suc) ((zero)))", "suc) ((zero", "(suc) ((zero))"),
        (
            "idf (suc {- ( ( -} (suc zero))",
            "suc {- ( ( -} (suc zero",
            "suc {- ( ( -} (suc zero",
        ),
    ] {
        assert_eq!(shown(src, part), text, "{src}");
    }
    // (6 MB, 2,000 times: going over the whole of it even once each time would take far longer)
    let long = format!("f {} é", "(g ".repeat(2_000_000));
    let site = crate::span::Span::new(0, long.len());
    let started = std::time::Instant::now();
    for _ in 0..2_000 {
        let text = crate::report::Waiting::at(&long, site).text;
        assert!(
            text.starts_with("f (g (g ") && text.ends_with("(g é"),
            "{text}"
        );
        assert!(text.contains(" bytes]…") && text.len() < 100, "{text}");
    }
    assert!(
        started.elapsed().as_secs() < 5,
        "[needs a calm machine] {:?}",
        started.elapsed()
    );
    let not_of_it = crate::span::Span::new(1, 99);
    assert_eq!(crate::report::Waiting::at("é", not_of_it).text, "");
}

/// The printed line: each different text once, with how many places have it; five at most.
#[test]
fn the_line_under_a_goal() {
    let c = check_src(
        "data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev f : ℕ\nf = ?\n".to_string(),
        true,
    );
    let mut g = decl(&c, "f").goals[0].clone();
    let at = |text: &str| crate::report::Waiting {
        site: g.span,
        text: text.to_string(),
    };
    g.waiting = ["v", "a", "v", "b", "c", "d", "v", "e", "f"]
        .map(at)
        .to_vec();
    assert!(
        crate::report::goal_text(&g).ends_with(
            "  accepted for now, checked again when this hole is filled: `v` (3 places), `a`, `b`, `c`, `d`, and 2 more (antt's JSON report has them all, under `waiting`)\n"
        ),
        "{}",
        crate::report::goal_text(&g)
    );
}

/// A goal's `waiting` comes back from a record with its places moved as the text has moved: a second
/// run, with a line added above, installs the declaration and lists the same texts at their new
/// places.
#[test]
fn what_waits_for_a_hole_is_kept_in_the_record() {
    let root = std::env::temp_dir().join(format!("antt-holes-waiting-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    const TEXT: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev idf : {A : Type 0} → A → A
idf x = x

abbrev later : ℕ → ℕ
later n = idf {A = ?} n
";
    let moved = format!("-- a line above\n{TEXT}");
    let dir = root.join("cache");
    let texts = [TEXT.to_string(), moved.clone()];
    let runs = antt_terms::with_large_stack(move |stack| {
        texts.map(|text| {
            crate::session::check_with(
                &text,
                "M",
                &mut crate::session::NoModules,
                CheckOptions {
                    allow_holes: true,
                    cache: Some(crate::session::Cache {
                        dir: dir.clone(),
                        threads: 0,
                    }),
                    ..CheckOptions::on(stack)
                },
            )
        })
    });
    // (each listed text, and the source at its place)
    let listed = |c: &Checked, src: &str| -> Vec<(String, String)> {
        let at = |w: &crate::report::Waiting| {
            src[w.site.start as usize..w.site.end as usize].to_string()
        };
        let waiting = decl(c, "later").goals[0].waiting.iter();
        waiting.map(|w| (w.text.clone(), at(w))).collect()
    };
    let twice = |t: &str| (t.to_string(), t.to_string());
    assert!(decl(&runs[1], "later").reused, "the second run installs it");
    assert_eq!(listed(&runs[0], TEXT), [twice("idf {A = ?} n"), twice("n")]);
    assert_eq!(listed(&runs[1], &moved), listed(&runs[0], TEXT));
    let _ = std::fs::remove_dir_all(&root);
}

/// `open t use …` admits `t` as a hidden definition of its block (here `star.@generated`), whose type the headers of the
/// `mod _` blocks around it lead. Where such a header has a hole, for a type or in one, the `open`'s signature has holes, as a
/// function's there has: nothing of it is put to the kernel, with the flag or without, and whether the header's implicit parameters are
/// determined is not judged yet. Guards against a refusal with `MetaInKernel`.
#[test]
fn an_open_under_a_header_with_a_hole_has_holes() {
    const OPS: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev idT : Type 0 → Type 0\nidT A = A\n\nrecord Ops (A : Type 0) : Type 0 where\n  op : A → A → A\n\nmk : {A : Type 0} → (A → A → A) → Ops A\nmk f = record { op = f }\n\n";
    const BLOCK: &str = " where\n  open mk {A = ℕ} (λ a b. a) use op as star\n\n  tw : ℕ\n  tw = star zero zero\n\nafter : ℕ\nafter = zero\n";
    for header in [
        "mod _ (X : ?)",
        "mod _ (X : idT ?)",
        "mod _ {B : Type 0} (X : ?)",
    ] {
        for allow_holes in [false, true] {
            let tag = format!("{header}, allow_holes={allow_holes}");
            let c = check_src(format!("{OPS}{header}{BLOCK}"), allow_holes);
            let star = decl(&c, "star.@generated");
            assert_eq!(
                (star.status, star.assumed),
                (Status::HasHoles, false),
                "{tag}"
            );
            assert!(star.errors.is_empty(), "{tag}: {:?}", star.errors);
            assert_eq!(star.signature, crate::report::Signature::HasHoles, "{tag}");
            assert_eq!(decl(&c, "tw").status, Status::Skipped, "{tag}");
            assert_eq!(decl(&c, "after").status, Status::Admitted, "{tag}");
        }
    }
    // with no hole in the header the `open` is admitted, also beside an implicit parameter that nothing determines
    let c = check_src(format!("{OPS}mod _ (X : ℕ){BLOCK}"), true);
    assert_eq!(decl(&c, "star.@generated").status, Status::Admitted);
    assert_eq!(decl(&c, "tw").status, Status::Admitted);
    let c = check_src(format!("{OPS}mod _ {{B : Type 0}} (X : ℕ){BLOCK}"), true);
    assert_eq!(decl(&c, "star.@generated").status, Status::Admitted);
}

/// A note on a term that waits counts no lines and no columns. What the term waits for has a note of its own, AT ITS OWN PLACE: whoever
/// shows the report finds the line, and a program that made the text from a file of its user's can carry the place back to that file
/// (s7 §7.2). A place in the header of a `mod _` round the declaration has none, and is said in words that count nothing.
#[test]
fn what_a_term_waits_for_has_a_note_at_its_own_place() {
    const TEXT: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev idf : {A : Type 0} → A → A
idf x = x

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev len : {n : ℕ} → Vec ℕ n → ℕ
len {n = n} v = n

abbrev hole : ℕ
hole =
  let x : ℕ = idf
        {A = ?}
        zero in
  ?

abbrev blank : ℕ
blank =
  let n : ℕ = _ in
  let v : Vec ℕ (dbl n) =
    cons zero (cons zero nil) in
  ?

abbrev mk : {n : ℕ} → Vec ℕ n
mk {n = zero} = nil
mk {n = suc n} = cons zero (mk {n = n})

abbrev implicit : ℕ
implicit =
  let v : Vec ℕ (dbl (len mk)) =
    cons zero (cons zero nil) in
  ?

mod _ (u : Vec ℕ (let x : ℕ = idf {A = ?} zero in x)) where
  header : ℕ
  header = let w : Vec ℕ zero = u in ?
";
    let c = check_src(TEXT.to_string(), false);
    // (the two notes on the one term that waits, each with the source at its place)
    let notes = |name: &str| -> Vec<(&str, String)> {
        let of_a_term = |n: &&(crate::span::Span, String)| {
            let kind = crate::report::note_kind(&n.1);
            matches!(kind, Some("waiting-term" | "waited-for"))
        };
        (decl(&c, name).notes.iter().filter(of_a_term))
            .map(|(at, n)| (&TEXT[at.start as usize..at.end as usize], n.clone()))
            .collect()
    };
    for (name, term, act, at, there) in [
        (
            "hole",
            "idf\n        {A = ?}\n        zero",
            "fill the hole (",
            "?",
            "this hole.",
        ),
        (
            "blank",
            "cons zero (cons zero nil",
            "put a term in place of the `_` (",
            "_",
            "this `_`.",
        ),
    ] {
        let [(first_at, first), (second_at, second)] = &notes(name)[..] else {
            panic!("{name}: {:#?}", decl(&c, name).notes)
        };
        let n = crate::report::waiting_note(first).expect("a number");
        assert_eq!((*first_at, *second_at), (term, at), "{name}");
        assert!(
            first.contains(&format!(
                "which waits: {act}another note on ?{n} marks the place). Until then "
            )),
            "{first}"
        );
        assert_eq!(*second, format!("?{n} waits for {there}"), "{name}");
        for counted in ["line", "column"] {
            assert!(
                !first.contains(counted) && !second.contains(counted),
                "{first} {second}"
            );
        }
    }
    // (what the user does not write is described, and stands where it was introduced)
    let [(_, first), (second_at, second)] = &notes("implicit")[..] else {
        panic!("{:#?}", decl(&c, "implicit").notes)
    };
    let it = "the implicit argument {n} of `len`";
    assert!(
        first.contains(&format!("which waits: write out {it} (another note on ?")),
        "{first}"
    );
    assert!(
        second.ends_with(&format!(" waits for {it}, introduced here.")),
        "{second}"
    );
    assert!(second_at.starts_with("len"), "{second_at}");
    let header = notes("header");
    let in_words = "fill the hole in the header of a `mod _` round this declaration.";
    assert!(
        !header.is_empty() && header.iter().all(|(_, n)| n.contains(in_words)),
        "{header:#?}"
    );
}

/// The same where the notes are many. Two terms that wait for one `_` have a pair of notes each, and both second notes stand at that `_`.
/// Of nine terms eight have their pair, and one note counts the ninth. In a `mutual` block each member gets the pairs of what its
/// own goals show.
#[test]
fn each_term_that_waits_has_its_own_note_at_what_it_waits_for() {
    const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev idf : {A : Type 0} → A → A
idf x = x

abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))
";
    // `k` terms that wait for one `_`, and a goal that shows them all
    let on_one_blank = |name: &str, k: usize| {
        let lets: String = (0..k)
            .map(|i| format!("  let v{i} : Vec ℕ (dbl n) = cons zero (cons zero nil) in\n"))
            .collect();
        format!("\nabbrev {name} : ℕ\n{name} =\n  let n : ℕ = _ in\n{lets}  ?\n")
    };
    let text = format!(
        "{HEAD}{}{}
mutual
  data Tree : Type 0 where
    node : Forest → Tree
  data Forest : Type 0 where
    none : Forest
    more : Tree → Forest → Forest

abbrev mutual
  p : Tree → ℕ
  p (node f) = let x : ℕ = idf {{A = ?}} zero in ?

  q : Forest → ℕ
  q none = let y : ℕ = idf {{A = ?}} (suc zero) in ?
  q (more t f) = p t
",
        on_one_blank("two", 2),
        on_one_blank("nine", 9)
    );
    let c = check_src(text.clone(), false);
    // (each note's kind, the number in it, and the source at its place)
    let notes = |name: &str| -> Vec<(&'static str, Option<u32>, &str)> {
        (decl(&c, name).notes.iter())
            .filter_map(|(at, n)| {
                let kind = crate::report::note_kind(n)?;
                let here = &text[at.start as usize..at.end as usize];
                Some((kind, crate::report::waiting_note(n), here))
            })
            .filter(|(kind, ..)| matches!(*kind, "waiting-term" | "waited-for"))
            .collect()
    };
    let pairs = |name: &str, k: usize, at: &str| {
        let got = notes(name);
        assert!(got.len() >= 2 * k, "{name}: {got:#?}");
        for pair in got[..2 * k].chunks(2) {
            let [first, second] = pair else {
                unreachable!()
            };
            assert_eq!(
                (first.0, second.0),
                ("waiting-term", "waited-for"),
                "{name}"
            );
            assert!(first.1.is_some() && first.1 == second.1, "{name}: {got:#?}");
            assert_eq!(second.2, at, "{name}");
        }
        let numbers: crate::hash::Set<_> = got[..2 * k].iter().map(|n| n.1).collect();
        assert_eq!(numbers.len(), k, "{name}: {got:#?}");
        got[2 * k..].to_vec()
    };
    assert_eq!(pairs("two", 2, "_"), []);
    // (the note that counts the rest has no number, and stands at the ninth term)
    let rest = pairs("nine", 8, "_");
    assert_eq!(
        rest,
        [("waiting-term", None, "cons zero (cons zero nil")],
        "nine"
    );
    for (name, term) in [("p", "idf {A = ?} zero"), ("q", "idf {A = ?} (suc zero")] {
        assert_eq!(pairs(name, 1, "?"), [], "{name}");
        assert_eq!(notes(name)[0].2, term, "{name}");
    }
}

/// The name that a case gives to a field's hypothesis, `suc (n → hn)`, is the hypothesis's binder's own name: a goal lists `hn : ℕ`, and a face's refusal says `hu base`. It is no definition
/// `hn ≔ hn'` beside a binder `hn'` that no text can write (the matches specification, 12.4; 20.7a).
#[test]
fn a_hypothesis_that_a_case_names_is_listed_under_that_name() {
    let nat = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let text = format!("{nat}d : ℕ → ℕ\nd = elim [ zero ↦ zero | suc (n → hn) ↦ ? ]\n");
    let c = check_src(text, true);
    assert_eq!(decl(&c, "d").goals[0].context_text(), "n : ℕ\nhn : ℕ");
    let text = format!(
        "{nat}data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\ndata T : Type 0 where\n  pt : ℕ → T\n  nd : T → T\n\nw : T → S¹ → ℕ\nw = elim [ pt n ↦ λ s. n | nd (u → hu) ↦ λ s. elim s [ base ↦ hu base | loop j ↦ suc (hu base) ] ]\n"
    );
    let c = check_src(text, false);
    let said = decl(&c, "w").errors[0].message.finding();
    assert!(
        said.contains("gives `suc (hu base)`, where `hu base` is wanted"),
        "{said}"
    );
}

/// When the hole of `s≤ ?` is met the constructor's implicit fields are open, and their arguments name the whole context: the matched
/// arguments, the fields before a later match refined them, the induction hypotheses. Once they are solved the context is what a bare
/// `?` has. Where a blank stays open, the context is the same: what only its arguments name, and no text can write, is left out of them.
#[test]
fn a_goals_context_drops_what_only_a_blank_solved_since_mentioned() {
    let shown = |body: &str| {
        let text = format!(
            "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Le : ℕ → ℕ → Type 0 where
  z≤ : {{n : ℕ}} → Le zero n
  s≤ : {{m n : ℕ}} → Le m n → Le (suc m) (suc n)

abbrev ign : {{k : ℕ}} → Le k k → ℕ
ign p = zero

abbrev cst : {{a b : ℕ}} → ℕ → Le a b → Le a b
cst k p = p

trans≤ : {{a b c : ℕ}} → Le a b → Le b c → Le a c
trans≤ z≤ q = z≤
trans≤ (s≤ p) (s≤ q) = {body}
"
        );
        let c = check_src(text, true);
        let [g] = &decl(&c, "trans≤").goals[..] else {
            panic!("one goal: {:?}", decl(&c, "trans≤").goals)
        };
        (g.context_text(), g.goal_text())
    };
    let few = "m : ℕ  (not in scope)\nn : ℕ  (not in scope)\nn' : ℕ  (not in scope)\np : Le m n\nq : Le n n'";
    assert_eq!(
        shown("?"),
        (few.to_string(), "Le (suc m) (suc n')".to_string())
    );
    assert_eq!(shown("s≤ ?"), (few.to_string(), "Le m n'".to_string()));
    // (the `{k}` of `ign` hangs on the hole, and is open at the end; it stands twice, so it is bound once)
    let (context, goal) = shown("cst (ign ?) (s≤ (trans≤ p q))");
    assert!(
        goal.starts_with("let b' : ℕ = ?1 p q in Le b' b'  ("),
        "{goal}"
    );
    // (the same five lines; with a recursive call in the body the match is made in another order, and `p` stands before `n'`)
    assert_eq!(
        context,
        "m : ℕ  (not in scope)\nn : ℕ  (not in scope)\np : Le m n\nn' : ℕ  (not in scope)\nq : Le n n'"
    );
}

/// `x`'s type is a blank that the next argument decides, as a type that doubles with each `dup`: its solutions share their parts, and
/// written out it has 2^n leaves. Ten deep it is filled in. Sixteen deep it is larger than a display may cost, the line says how it
/// begins, and the declaration pays not a step more than it takes to elaborate.
#[test]
fn a_line_is_filled_in_unless_that_costs_more_than_a_display_may() {
    let line_and_steps = |deep: usize| {
        let text = format!(
            "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Pr (A B : Type 0) : Type 0 where
  mk : A → B → Pr A B

abbrev dup : {{A : Type 0}} → A → Pr A A
dup a = mk a a

abbrev on : {{A : Type 0}} → (A → ℕ) → A → ℕ
on g a = zero

abbrev f : ℕ → ℕ
f n = on (λ x. ?) ({}zero{})
",
            "dup (".repeat(deep),
            ")".repeat(deep)
        );
        let c = check_src(text, true);
        let d = decl(&c, "f");
        // (a wide type is filled over lines: the first of them stands behind the name)
        let context = d.goals[0].context_text();
        let line = (context.lines().rfind(|l| l.starts_with("x : "))).expect("x's line");
        (line.to_string(), d.steps.elaboration)
    };
    let (ten, _) = line_and_steps(10);
    assert!(ten.starts_with("x : Pr (Pr (Pr "), "{ten}");
    // (a blank has an argument for each binder of its context: a variable, which adds two nodes and multiplies nothing)
    let binders: Vec<String> = (0..40).map(|k| format!("a{k}")).collect();
    let many = format!(
        "data ℕ : Type 0 where
  zero : ℕ

abbrev on : {{A : Type 0}} → (A → ℕ) → A → ℕ
on g a = zero

abbrev f : ({} : ℕ) → ℕ
f {} = on (λ x. ?) zero
",
        binders.join(" "),
        binders.join(" ")
    );
    let c = check_src(many, true);
    let context = decl(&c, "f").goals[0].context_text();
    assert_eq!(context.lines().last(), Some("x : ℕ"), "{context}");
    let ((_, before), (sixteen, after)) = (line_and_steps(15), line_and_steps(16));
    assert!(
        sixteen.starts_with("x : (its type begins `Pr (Pr "),
        "{sixteen}"
    );
    assert!(after - before < 200, "{before} {after}");
}

/// A `where` function's signature hands an earlier one an argument that it drops.
#[test]
fn a_where_signature_may_hand_a_hole_to_a_function_that_drops_it() {
    let row = |name: &str, second: &str, argument: &str| {
        format!(
            "{name} : ℕ → ℕ\n{name} x = go x rf\n  where\n    first : ℕ → {second} → ℕ\n    first a b = a\n    \
             go : (w : ℕ) → Eq w (first x {argument}) → ℕ\n    go w rf = w\n\n"
        )
    };
    let text = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n\ndata Eq {{A : Type 0}} (x : A) : A → Type 0 where\n  rf : Eq x x\n\n\
         record Unit : Type 0 where\n\nabbrev any : {{A : Type 0}} → A → ℕ\nany a = zero\n\n{}{}{}\
         inner : ℕ → ℕ\ninner x = x\n  where\n    first : ℕ → ℕ → ℕ\n    first a b = a\n    second : ℕ → ℕ\n    \
         second a = first a (any ?)\n    go : (w : ℕ) → Eq w (second x) → ℕ\n    go w e = w\n\n\
         beside : ℕ → ℕ\nbeside x = x\n  where\n    first : ℕ → ℕ → ℕ\n    first a b = a\n    \
         go : (w : ?) → Eq x (first x (any w)) → ℕ\n    go w e = x\n",
        row("hole", "ℕ", "?"),
        row("unit", "Unit", "_"),
        row("blank", "ℕ", "_"),
    );
    let c = check_src(text, true);
    let status = |name| decl(&c, name).status;
    assert_eq!(status("hole"), Status::HasHoles);
    assert_eq!(status("unit"), Status::Admitted);
    // (a blank that hangs on a hole, in a function's body or in the signature)
    assert_eq!(status("inner"), Status::HasHoles);
    assert_eq!(status("beside"), Status::HasHoles);
    let said = decl(&c, "blank").errors[0].message.finding();
    assert!(
        said.contains("must be determined where it stands"),
        "{said}"
    );
}

/// A blank that hangs on a hole waits for it (spec §5.7). It stands under the hole's goal, as data and in the printed goal, and is no obligation of
/// the declaration's, which is admitted by its signature. A blank that no text written for the hole can decide is an obligation as ever, and
/// the declaration is then not admitted.
#[test]
fn a_blank_that_hangs_on_a_hole_stands_under_its_goal() {
    let fixture = include_str!(
        "../../../../fixtures/surface/accept/holes/ABlankThatHangsOnAHoleWaitsForIt.antt"
    );
    let text = format!(
        "{fixture}\n-- the `_` stands in no hole's type or context, and no comparison with it waits for the hole\n\
         abbrev apart : ℕ\napart = plus (ign (px _)) ?\n\
         mod _ (y : ?) where\n  abbrev m1 : ℕ → ℕ\n  m1 zero = ign y\n  m1 (suc n) = m1 n\n"
    );
    let c = check_src(text, true);
    let under = |name: &str| -> Vec<String> {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::HasHoles, "{name}");
        assert!(
            d.assumed && d.obligations.is_empty(),
            "{name}: {:?}",
            d.obligations
        );
        let [g] = &d.goals[..] else {
            panic!("{name}: {:?}", d.goals)
        };
        let json = crate::report::goal_json(g, &|_| serde_json::Value::Null);
        assert!(
            !g.decides.is_empty(),
            "{name}: {}",
            crate::report::goal_text(g)
        );
        assert_eq!(
            json["decides"].as_array().map(Vec::len),
            Some(g.decides.len()),
            "{name}"
        );
        for blank in &g.decides {
            let line = format!(
                "  waits for this hole: {} ({})\n",
                blank.origin.describe, blank.id
            );
            assert!(
                crate::report::goal_text(g).contains(&line),
                "{name}: {}",
                crate::report::goal_text(g)
            );
        }
        g.decides
            .iter()
            .map(|b| b.origin.describe.clone())
            .collect()
    };
    assert_eq!(under("in-the-goal").len(), 1);
    assert_eq!(under("in-a-let").len(), 1);
    let k2 = under("k2");
    assert!(k2.len() == 1 && k2[0].contains("{b}"), "{k2:?}");
    // (both blanks of its second call are filled as where nothing is carried, from the induction hypothesis, matches §11.2, §11.8: nothing is left to wait)
    let f = decl(&c, "f");
    assert!(f.status == Status::HasHoles && f.assumed && f.obligations.is_empty());
    // a hole in the header of the block around it is no hole of the body's: the blank is an obligation, and nothing breaks
    let m1 = decl(&c, "m1");
    assert!(
        !m1.assumed && m1.obligations.len() == 1,
        "{:?}",
        m1.obligations
    );
    assert!(m1.errors.is_empty(), "{:?}", m1.errors);
    assert!(m1.goals.iter().all(|g| g.decides.is_empty()));
    let apart = decl(&c, "apart");
    assert_eq!(apart.status, Status::HasHoles);
    assert!(
        apart.stands_in_refused() && apart.obligations.len() == 1,
        "{:?}",
        apart.obligations
    );
    assert!(apart.goals.iter().all(|g| g.decides.is_empty()));
}

/// The parts of one blank that wait for a hole share a line.
#[test]
fn the_parts_of_a_blank_that_wait_share_a_line() {
    let text = "data N : Type 0 where\n  z : N\n\nrecord R : Type 0 where\n  a : N\n  b : N\n  c : N\n\n\
                data P (x y : N) : Type 0 where\n\nf : {r s : R} → Id N r.a z → Id N s.a z → (P r.b r.c → P s.b s.c) → N\nf e d p = z\n\ng : N\ng = f refl refl ?\n";
    let c = check_src(text.to_string(), true);
    let goal = &decl(&c, "g").goals[0];
    let shown = crate::report::goal_text(goal);
    let waits: Vec<&str> = (shown.lines())
        .filter(|line| line.contains("waits for this hole"))
        .collect();
    assert_eq!((goal.decides.len(), waits.len()), (4, 2), "{shown}");
    for blank in &goal.decides {
        assert!(waits.iter().any(|it| it.contains(&blank.id)), "{shown}");
    }
}

/// What stands in a term that waits hangs on the hole only where something is compared with the term (spec §5.7). In each declaration the hole is the first
/// argument of a call whose type names it, so the call waits until that type is known to be the one expected. In the first group nothing is
/// compared with the call, and no filling of the hole decides the blank that stands in it, or in its type: the blank is told, as where no
/// hole stands. (In `only-a-universe-waits-for-the-term` a wrapper's implicit type holds the call, and whether that type lies in its universe waits
/// for the call: that is no comparison with the call.) In the second group a later argument's type, an equation or a path case's face is compared with the call. That comparison may
/// decide the blank (`the-comparison-decides-it`, whose filled twin is admitted) or throw it away (`the-comparison-drops-it`, whose filled
/// twin is told): antt does not tell the two apart, as with a blank on a side of a comparison that waits for the hole itself, so the blank is
/// listed under the goal, and in the second case it is told a round later.
#[test]
fn a_term_that_waits_counts_only_where_something_is_compared_with_it() {
    let text = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Px : ℕ → Type 0 where
  px : (n : ℕ) → Px n

data Q : ℕ → Type 0 where
  q : (n : ℕ) → Q n

abbrev K : (A : Type 0) → ℕ → ℕ
K A n = n

abbrev g : (n : ℕ) → {k : ℕ} → Px k → Q n
g n p = q n

abbrev g2 : (n : ℕ) → ℕ → Q n
g2 n m = q n

abbrev h : Q (suc zero) → ℕ
h x = zero

abbrev g3 : (n : ℕ) → (ℕ → ℕ) → Q n
g3 n f = q n

data R : ℕ → Type 0 where
  r : (n : ℕ) → R n

abbrev evq : {n : ℕ} → Q n → ℕ
evq (q n) = n

abbrev g6 : (x : Q (suc zero)) → ℕ → R (evq x)
g6 x m = r (evq x)

abbrev hr : R (suc zero) → ℕ
hr y = zero

data R2 : ℕ → ℕ → Type 0 where
  r2 : (a b : ℕ) → R2 a b

abbrev dq : (x : Q (suc zero)) → Px (evq x) → ℕ
dq x p = zero

abbrev cz : {n : ℕ} → Q n → ℕ
cz (q n) = zero

abbrev dc : (x : Q (suc zero)) → Px (cz x) → ℕ
dc x p = zero

data EQ (a : Q (suc zero)) : Q (suc zero) → Type 0 where
  rfq : EQ a a

abbrev eqq : (x y : Q (suc zero)) → EQ x y → ℕ
eqq x y e = zero

abbrev pick : {k : ℕ} → R2 (suc zero) k → ℕ
pick p = zero

record Rc : Type 0 where
  a : ℕ
  b : ℕ

abbrev g9 : (n : ℕ) → Rc → Q n
g9 n x = q n

data Qf : ℕ → Type 0 where
  qf : (n k : ℕ) → Qf n

abbrev gk : (n : ℕ) → {k : ℕ} → Px k → Qf n
gk n {k} p = qf n k

data EQf (a : Qf (suc zero)) : Qf (suc zero) → Type 0 where
  rff : EQf a a

abbrev eqf : (x y : Qf (suc zero)) → EQf x y → ℕ
eqf x y e = zero

data T2 (k : ℕ) : ℕ → Type 0 where
  mk2 : (n : ℕ) → T2 k n

abbrev gt : (n : ℕ) → {j : ℕ} → T2 j n
gt n = mk2 n

abbrev pk : {k : ℕ} → T2 k (suc zero) → ℕ
pk p = zero

abbrev tf : ℕ → Type 0
tf zero = ℕ
tf (suc n) = ℕ

abbrev kk : (b : ℕ) → tf b
kk zero = zero
kk (suc n) = zero

abbrev usea : (a : ℕ) → Px a → ℕ
usea a p = a

data S : Type 0 where
  base : S
  loop : (i : 𝕀) → S [ i = 0 ↦ base | i = 1 ↦ base ]

record Rr (k n : ℕ) : Type 0 where
  f : ℕ

abbrev gr : (n : ℕ) → {j : ℕ} → Rr j n
gr n {j} = record { f = j }

data Eqn (a : ℕ) : ℕ → Type 0 where
  rfe : Eqn a a

abbrev hd : {k : ℕ} → (x : Rr k (suc zero)) → (m : ℕ) → Eqn m (suc x.f) → ℕ
hd x m e = zero

abbrev hd2 : {k : ℕ} → (m : ℕ) → (x : Rr k (suc zero)) → Eqn m (suc x.f) → ℕ
hd2 m x e = zero

abbrev idz : {A : Type 0} → A → A
idz x = x

abbrev g7 : (x : Q (suc zero)) → R (evq x)
g7 x = r (evq x)

abbrev in-another-argument : ℕ
in-another-argument = h (g ? (px _))

abbrev only-a-universe-waits-for-the-term : ℕ
only-a-universe-waits-for-the-term = let z = idz (g7 (g ? (px _))) in zero

abbrev filled-under-the-wrapper : ℕ
filled-under-the-wrapper = let z = idz (g7 (g (suc zero) (px _))) in zero

abbrev the-whole-clause : Q (suc zero)
the-whole-clause = g ? (px _)

abbrev under-a-lambda : Q (suc zero)
under-a-lambda = g3 ? (λ y. K _ y)

abbrev in-an-elims-case : ℕ → Q (suc zero)
in-an-elims-case x = g2 ? (elim x [ zero ↦ K _ zero | suc m ↦ zero ])

abbrev in-a-records-field : Q (suc zero)
in-a-records-field = g9 ? (record { a = K _ zero; b = zero })

abbrev in-the-outer-term : ℕ
in-the-outer-term = hr (g6 (g2 ? zero) (K _ zero))

abbrev a-term-waits-for-it : Q (suc zero)
a-term-waits-for-it = g2 ? (let b : ℕ = _ in usea (kk b) (px b))

abbrev in-the-terms-type : ℕ
in-the-terms-type = pk (gt ?)

abbrev in-the-terms-type-too : ℕ
in-the-terms-type-too = pick (r2 ? _)

abbrev the-comparison-decides-it : ℕ
the-comparison-decides-it = eqf (gk ? (px _)) (qf (suc zero) (suc zero)) rff

abbrev the-comparison-drops-it : ℕ
the-comparison-drops-it = dq (g2 ? (K _ zero)) (px (suc zero))

abbrev a-head-drops-the-term : ℕ
a-head-drops-the-term = dc (g2 ? (K _ zero)) (px zero)

abbrev two-terms-that-wait : ℕ
two-terms-that-wait = eqq (g2 ? (K _ zero)) (g2 ? zero) rfq

abbrev on-a-side-of-a-later-holes : ℕ
on-a-side-of-a-later-holes = hd (gr ?) ? rfe

abbrev on-a-side-of-an-earlier-holes : ℕ
on-a-side-of-an-earlier-holes = hd2 ? (gr ?) rfe

abbrev both-filled : ℕ
both-filled = hd (gr (suc zero)) (suc (suc zero)) rfe

abbrev filled-and-decided : ℕ
filled-and-decided = eqf (gk (suc zero) (px _)) (qf (suc zero) (suc zero)) rff

abbrev filled-and-told : ℕ
filled-and-told = h (g (suc zero) (px _))

abbrev filled-and-dropped : ℕ
filled-and-dropped = dq (g2 (suc zero) (K _ zero)) (px (suc zero))

abbrev in-a-helper : Q (suc zero)
in-a-helper = helper
  where
    helper : Q (suc zero)
    helper = g2 ? (K _ zero)

abbrev across-a-face : S → Q (suc zero)
across-a-face base = g2 ? zero
across-a-face (loop i) = g2 (suc zero) (K _ zero)
";
    let c = check_src(text.to_string(), true);
    for name in [
        "in-another-argument",
        "only-a-universe-waits-for-the-term",
        "the-whole-clause",
        "under-a-lambda",
        "in-an-elims-case",
        "in-a-records-field",
        "in-a-helper",
        "in-the-outer-term",
        "a-term-waits-for-it",
        "in-the-terms-type",
        "in-the-terms-type-too",
    ] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::HasHoles, "{name}");
        assert!(
            d.stands_in_refused() && d.obligations.len() == 1,
            "{name}: {:?}",
            d.obligations
        );
        assert!(d.goals.iter().all(|g| g.decides.is_empty()), "{name}");
    }
    for name in [
        "the-comparison-decides-it",
        "the-comparison-drops-it",
        "a-head-drops-the-term",
        "two-terms-that-wait",
        "across-a-face",
        // (These two stood before the rule: the term that waits for the one hole stands on a side of a comparison that waits for the other, and the
        // blank in its type. A form of the rule lost the first of them, and not the second: which hole comes first must not matter.)
        "on-a-side-of-a-later-holes",
        "on-a-side-of-an-earlier-holes",
    ] {
        let d = decl(&c, name);
        assert_eq!(d.status, Status::HasHoles, "{name}");
        assert!(
            d.assumed && d.obligations.is_empty(),
            "{name}: {:?}",
            d.obligations
        );
        let listed: usize = d.goals.iter().map(|g| g.decides.len()).sum();
        assert_eq!(listed, 1, "{name}");
    }
    assert_eq!(decl(&c, "filled-and-decided").status, Status::Admitted);
    assert_eq!(decl(&c, "both-filled").status, Status::Admitted);
    for name in [
        "filled-and-told",
        "filled-and-dropped",
        "filled-under-the-wrapper",
    ] {
        let d = decl(&c, name);
        assert_ne!(d.status, Status::Admitted, "{name}");
        assert_eq!(d.obligations.len(), 1, "{name}: {:?}", d.obligations);
    }
}

/// A blank stands under the hole in whose goal it stands, though another hole reaches it first. In the block below, the face of
/// `h2`'s path case is compared with `h1`'s case, and that comparison waits for `h1`'s hole, which comes first in the text and whose
/// filling decides nothing of `{X}`. With probes around the two, the blank is told as well: the run that judges a probe keeps the goals
/// inside the probe alone. A blank of the contents that goes with a hole outside them is told with the probe. (That a COMPARISON of that run waits for the other probe's hole is told with the probe too,
/// in other words: docs/elaborator/s4 §4.7, `owed`.)
#[test]
fn a_blank_stands_under_the_hole_whose_goal_holds_it() {
    // the goals of the block: whether the goal stands in `h2`'s path case, what waits for it, and what its probe leaves unchecked
    type Told = Vec<(bool, Vec<String>, Option<String>)>;
    let told = |first: &str, second: &str| -> Told {
        let text = format!(
            "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev cst : {{X : Type 0}} → X → ℕ → ℕ
cst x y = y

abbrev cst2 : {{X Y : Type 0}} → X → Y → ℕ → ℕ
cst2 x w y = y

mutual
  data S1 (A : Type 0) : Type 0 where
    s1 : A → S1 A
  data S2 (A : Type 0) : Type 0 where
    s2 : S1 A → S2 A
    s2p : (k : A) (i : 𝕀) → S2 A [ i = 0 ↦ s2 (s1 k) | i = 1 ↦ s2 (s1 k) ]

abbrev mutual
  h1 : (A : Type 0) → S1 A → ℕ → ℕ
  h1 A (s1 k) y = {first}
  h2 : (A : Type 0) → S2 A → ℕ → ℕ
  h2 A (s2 x) y = h1 A x y
  h2 A (s2p k i) y = {second}
"
        );
        let path_case = text.find("h2 A (s2p").expect("the path case") as u32;
        let c = check_src(text, true);
        let mut goals = Told::new();
        for name in ["h1", "h2"] {
            let d = decl(&c, name);
            assert_eq!(d.status, Status::HasHoles, "{name}: {:?}", d.errors);
            assert!(d.obligations.is_empty(), "{name}: {:?}", d.obligations);
            for g in &d.goals {
                let waits = g.decides.iter().map(|b| b.origin.describe.clone());
                let unchecked = g.probe.as_ref().and_then(|p| p.unchecked.clone());
                goals.push((g.span.start > path_case, waits.collect(), unchecked));
            }
        }
        goals.sort();
        goals.dedup();
        goals
    };
    let plain = told("?", "cst ? y");
    let probes = told("{! cst k y !}", "{! cst ? y !}");
    for goals in [&plain, &probes] {
        let of_cst = |waits: &[String]| waits.len() == 1 && waits[0].contains("{X}");
        assert!(
            (goals.iter()).any(|(there, waits, _)| *there && of_cst(waits))
                && (goals.iter()).all(|(there, waits, _)| *there || waits.is_empty())
                && (goals.iter()).all(|(.., unchecked)| {
                    let of_a_comparison =
                        "with the contents in place not everything is checked yet";
                    (unchecked.as_ref()).is_none_or(|u| u.starts_with(of_a_comparison))
                }),
            "{plain:?}; {probes:?}"
        );
    }
    assert_eq!(plain.len(), 2, "{plain:?}");
    let beside = told("{! cst k y !}", "{! cst2 ? _ y !}");
    assert!(
        (beside.iter()).any(|(there, _, unchecked)| {
            *there
                && (unchecked.as_ref()).is_some_and(|u| {
                    u.contains("waits for a hole outside them: the implicit argument {Y} of `cst2`")
                })
        }),
        "{beside:?}"
    );
}

/// A variable that a hole may not use is listed at its type, also if a blank or another hole stands in that.
#[test]
fn a_variable_out_of_a_holes_reach_is_listed_at_its_type() {
    let text = "data N : Type 0 where\n  z : N\n\ninfixl 5 ◌⊗◌\ndata Q (B : Type 0) : Type 0 where\n  ◌⊗◌ : N → B → Q B\n\n\
                mp : {X Y : Type 0} → (X → Y) → X → N\nmp g x = z\n\nf : N\nf = mp (? ⊗◌) ?\n\n\
                g : N\ng = let h : ? → Q N = (? ⊗◌) in z\n";
    let c = check_src(text.to_string(), true);
    for name in ["f", "g"] {
        let lines = decl(&c, name).goals.iter().flat_map(|it| &it.context);
        let types = Vec::from_iter(lines.filter_map(|it| Some(&it.ty.as_ref()?.glued)));
        assert!(
            matches!(types[..], [it] if it.starts_with('?')),
            "{name}: {types:?}"
        );
    }
}

/// In a `where` function, as in a clause, a type that names the `let` of a hole is determined for a tactic.
#[test]
fn in_a_helper_a_type_names_the_let_of_a_hole() {
    let text = |end: &str| {
        format!(
            "data N : Type 0 where\n  z : N\n\nt : (g h : N → N) → ((x : N) → Path N (g x) (h x)) → N\nt g h up = w\n  where\n    \
             w : N\n    w = let x : N = ? in let a = up x in let c : Path N (g x) {end} = assumption in z\n"
        )
    };
    for (end, status) in [("(h x)", Status::HasHoles), ("z", Status::Rejected)] {
        assert_eq!(
            decl(&check_src(text(end), true), "t").status,
            status,
            "{end}"
        );
    }
}

/// A blank of an entry that the `let` of a hole decides is that `let` to the tactic, as if it were written.
#[test]
fn a_blank_of_an_entry_takes_the_let_of_a_hole() {
    let text = |left: &str, b: &str| {
        format!(
            "data N : Type 0 where\n  z : N\n  s : N → N\n\ndata P (k : N) : Type 0 where\n  p : P k\n\n\
             t : (g : N) → ((m : N) → P m) → ((b : N) → P b → Path N g b) → N\n\
             t g all eq = let x : N = ? in let e : Path N {left} x = rw (eq {b} (all x)) in z\n"
        )
    };
    for b in ["x", "_"] {
        for (left, status) in [("g", Status::HasHoles), ("(s g)", Status::Rejected)] {
            assert_eq!(
                decl(&check_src(text(left, b), true), "t").status,
                status,
                "{left} {b}"
            );
        }
    }
}

/// A named hole keeps its name where another node has its place, as a statement of a `do` block does.
#[test]
fn a_named_hole_that_is_a_statement_keeps_its_name() {
    let text = "data N : Type 0 where\n  z : N\n\ninfixl 10 ◌>>◌\n◌>>◌ : N → N → N\na >> b = b\n\nh : N\nh = do\n  ?c\n  (?d)\n  ?\n  ?e\n";
    let c = check_src(text.to_string(), true);
    let names = Vec::from_iter(decl(&c, "h").goals.iter().map(|g| g.name.as_deref()));
    assert_eq!(names, [Some("c"), Some("d"), None, Some("e")]);
}

/// A blank of the body that waits for a hole in the signature is that hole's; another is owed.
#[test]
fn a_blank_of_the_body_waits_for_a_hole_in_the_signature() {
    let text = "data N : Type 0 where\n  z : N\n\ndata W : N → Type 0 where\n  w : (n : N) → W n\n\n\
                wF : {n : N} → N → W n\nwF {n = n} x = w n\n\nf : N → W ?\nf = wF\n\n\
                g : N → W ?\ng x = let y = wF x in wF x\n";
    let c = check_src(text.to_string(), true);
    let (f, g) = (decl(&c, "f"), decl(&c, "g"));
    assert_eq!((f.status, f.obligations.len()), (Status::HasHoles, 0));
    assert_eq!(f.goals[0].decides.len(), 1, "{:?}", f.goals);
    assert_eq!(g.obligations.len(), 1, "{:?}", g.obligations);
}

/// A probe that fits says which blank of its contents waits for a hole outside them; one that does not fit says only why.
#[test]
fn a_probe_tells_of_a_blank_that_waits_for_a_hole_outside_it_only_if_it_fits() {
    let probe = |t: &str| {
        let text = format!(
            "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Px : ℕ → Type 0 where
  px : (n : ℕ) → Px n

data P2 : ℕ → ℕ → Type 0 where
  p2 : (n m : ℕ) → P2 n m

data Eqv : ℕ → ℕ → Type 0 where
  rf : {{n : ℕ}} → Eqv n n

abbrev plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

abbrev px2 : {{m : ℕ}} → Px (suc m)
px2 {{m = m}} = px (suc m)

abbrev need : (n : ℕ) → Px n → ℕ
need n p = zero

abbrev mk2 : {{m : ℕ}} → (n : ℕ) → P2 n (suc m)
mk2 {{m = m}} n = p2 n (suc m)

abbrev need6 : {{b : ℕ}} → (a : ℕ) → P2 (plus b zero) a → Eqv b zero → ℕ
need6 a p e = zero

abbrev t : ℕ
t = {t}
"
        );
        let c = check_src(text, true);
        let probes = decl(&c, "t").goals.iter().filter_map(|g| g.probe.clone());
        let [p] = &probes.collect::<Vec<_>>()[..] else {
            panic!("one probe: {:?}", decl(&c, "t").goals)
        };
        p.clone()
    };
    let right = probe("need ? {! px2 !}");
    assert!(right.fits && right.error.is_none(), "{right:?}");
    assert_eq!(
        right.unchecked.as_deref(),
        Some(
            "with the contents in place something waits for a hole outside them: the implicit argument {m} of `px2`"
        ),
    );
    let wrong = probe("need6 ? {! mk2 (suc zero) !} rf");
    assert!(
        !wrong.fits && wrong.error.is_some() && wrong.unchecked.is_none(),
        "{wrong:?}"
    );
}

/// A blank that stands in no hole's goal stands under the first hole from which it is reached. Filling the first hole of each `t` below decides
/// `{b}`, through the comparison that waits for that hole. The second hole reaches `{b}` too: through a comparison that waits for `{x}`,
/// which stands in its goal, or, in the third text, through the type of `p` in its context; its filling need not decide `{b}`.
#[test]
fn a_blank_in_no_goal_stands_under_the_first_hole_that_reaches_it() {
    let waits = |g: &str, t: &str| -> Vec<Vec<String>> {
        let text = format!(
            "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Px : ℕ → Type 0 where
  px : (n : ℕ) → Px n

data Eqv : ℕ → ℕ → Type 0 where
  rf : {{n : ℕ}} → Eqv n n

abbrev plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

abbrev cstb : ℕ → ℕ → ℕ
cstb b n = n

abbrev g : {g}

abbrev t : ℕ
t = {t}
"
        );
        let c = check_src(text, true);
        let d = decl(&c, "t");
        assert_eq!(d.status, Status::HasHoles, "{:?}", d.errors);
        assert!(d.obligations.is_empty(), "{:?}", d.obligations);
        let names = |g: &crate::report::Goal| {
            (g.decides.iter())
                .map(|b| b.origin.describe.clone())
                .collect()
        };
        d.goals.iter().map(names).collect()
    };
    let (b, x) = (
        "the implicit argument {b} of `g`".to_string(),
        "the implicit argument {x} of `g`".to_string(),
    );
    for last in ["cstb b (suc zero)", "suc b"] {
        let g = format!(
            "{{b x : ℕ}} → (a : ℕ) → Eqv (plus a zero) (suc b) → Px x → Eqv (plus x zero) ({last}) → ℕ\ng a e p f = zero"
        );
        assert_eq!(
            waits(&g, "g ? rf ? rf"),
            [vec![b.clone()], vec![x.clone()]],
            "{last}"
        );
    }
    let g = "{b : ℕ} → (a : ℕ) → Eqv (plus a zero) (suc b) → (Px b → ℕ) → ℕ\ng a e f = zero";
    assert_eq!(waits(g, "g ? rf (λ p. ?)"), [vec![b], vec![]]);
}

/// A hole that stands for a whole body has the declared type for its goal, and there an implicit position that is not leading is shown as an explicit
/// binder: a function type that is shown as a term has no braces. A note says which binders those are, since a λ that is written for the hole
/// goes by the signature. What the note says is run: the λ that leaves `m` out and the one that writes
/// `{m}` at its place are admitted, and the one that goes by the goal alone, and one with the braces at another place, are refused.
#[test]
fn a_note_says_which_binders_of_a_whole_bodys_goal_are_implicit() {
    const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data P : ℕ → Type 0 where
  p : (n : ℕ) → P n

";
    let decl = |src: String, name: &'static str| {
        let c = check_src(format!("{PRE}{src}"), false);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        c.decls.into_iter().find(|d| d.name == name).expect(name)
    };
    let notes = |d: &DeclReport| d.notes.iter().map(|(_, n)| n.clone()).collect::<Vec<_>>();
    let one = |x: &str| {
        format!(
            "in this goal, the binder `{x}` is the signature's implicit argument: a λ here leaves it out, or writes `{{{x}}}` at its place"
        )
    };
    const G: &str = "g : (n : ℕ) → {m : ℕ} → P m → ℕ\n";
    let d = decl(format!("{G}g = ?h\n"), "g");
    let goal = d.goals[0].goal.as_ref().expect("a goal");
    assert_eq!(goal.glued, "ℕ → (m : ℕ) → P m → ℕ");
    assert_eq!(notes(&d), [one("m")]);
    assert_eq!(d.noted[0].kind, crate::report::NoteKind::ImplicitBinders);
    // (it explains nothing but the goal, so it goes where the goal goes)
    assert_eq!(d.notes_without_goals(), []);
    for (body, status) in [
        ("λ n q. n", Status::Admitted),
        ("λ n {m} q. m", Status::Admitted),
        ("λ n m q. n", Status::Rejected),
        ("λ {m} n q. n", Status::Rejected),
    ] {
        assert_eq!(
            decl(format!("{G}g = {body}\n"), "g").status,
            status,
            "{body}"
        );
    }
    // a probe is a hole too
    assert_eq!(
        notes(&decl(format!("{G}g = {{! λ n q. n !}}\n"), "g")),
        [one("m")]
    );
    // several; and under a λ or after a pattern, those that are still ahead past an explicit position
    const K: &str = "k : (n : ℕ) → {m : ℕ} → P m → {j : ℕ} → P j → ℕ\n";
    assert_eq!(
        notes(&decl(format!("{K}k = ?\n"), "k")),
        [
            "in this goal, the binders `m`, `j` are the signature's implicit arguments: a λ here leaves them out, or writes each in braces at its place"
        ]
    );
    for body in ["k = λ n. ?", "k n = ?"] {
        assert_eq!(
            notes(&decl(format!("{K}{body}\n"), "k")),
            [one("j")],
            "{body}"
        );
    }
    // once, though under a disjunction the hole's text is read once in each branch
    let d = decl(
        "d : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → (n : ℕ) → {m : ℕ} → P m → ℕ\nd = λ i. ?\n".to_string(),
        "d",
    );
    assert_eq!(notes(&d), [one("m")], "{:?}", d.goals);
    // a record's field, against its declared type, and a `where` function
    let d = decl(
        "record R : Type 0 where\n  f : (n : ℕ) → {m : ℕ} → P m → ℕ\n\nr : R\nr = record { f = ? }\n".to_string(),
        "r",
    );
    assert_eq!(notes(&d), [one("m")], "{:?}", d.errors);
    let d = decl(
        "w : ℕ\nw = zero\n  where\n    go : (n : ℕ) → {m : ℕ} → P m → ℕ\n    go = ?\n".to_string(),
        "w",
    );
    assert_eq!(notes(&d), [one("m")], "{:?}", d.errors);
    // no note where no implicit position is ahead past an explicit one: what comes next is in the hole's context by then
    for src in [
        "l : (n : ℕ) → {m : ℕ} → P m → ℕ\nl = λ n. ?\n",
        "l : (n : ℕ) → {m : ℕ} → P m → ℕ\nl n = ?\n",
        "l : {m : ℕ} → P m → ℕ\nl = ?\n",
        "l : (n : ℕ) → P n → ℕ\nl = ?\n",
    ] {
        assert_eq!(notes(&decl(src.to_string(), "l")), [] as [&str; 0], "{src}");
    }
}

/// The texts of these tests: `idn` has an implicit argument, whose metavariable is made before a hole's; `f`'s second argument has a type that names the first.
const NUMBERED: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev idn : {A : Type 0} → A → A
idn x = x

abbrev f : (n : ℕ) → Vec ℕ n → ℕ
f n v = n

u : ℕ
u = idn (f ? ?)

named : ℕ
named = idn (f ?len ?vec)

w : ℕ
w = idn (f ? ?)
  where
    g : ℕ
    g = idn (f ? ?)

mutual
  a : ℕ → ℕ
  a zero = ?
  a (suc n) = b n
  b : ℕ → ℕ
  b zero = idn (f ? ?)
  b (suc n) = a n

blank : ℕ
blank = f _ vnil'
  where
    vnil' : {n : ℕ} → Vec ℕ n
    vnil' = ?

closed : ℕ
closed = f _ (idn _)

data Eq {A : Type 0} (x : A) : (x' : A) → Type 0 where
  rfl : Eq {A = A} x x

waits : (n : ℕ) → Vec ℕ n → ℕ
waits n v = let z : ℕ = idn ? in let w : Vec ℕ ? = v in let q : ℕ → Eq w w = λ w. ? in let y : ℕ = ? in let x : ℕ = ? in ?

quoted : ℕ
quoted = let a : ℕ = idn {A = ?} (suc ?1) in ?
";

/// A hole that a goal is said to show: its number, its name and the source text at its place.
type Shown = (u32, Option<String>, String);

/// Of each goal of `name`: its id, its type as stated, and the holes that it is said to show.
fn numbered(c: &Checked, name: &str) -> Vec<(String, String, Vec<Shown>)> {
    (decl(c, name).goals.iter())
        .map(|g| {
            let shows = (g.shows.iter())
                .map(|h| {
                    let there = &NUMBERED[h.at.start as usize..h.at.end as usize];
                    (h.number, h.name.clone(), there.to_string())
                })
                .collect();
            let stated = g.goal.as_ref().expect("reachable").glued.clone();
            (g.id.clone(), stated, shows)
        })
        .collect()
}

/// A hole is shown in a term by the number that its goal's id ends in: its rank by its place among the holes of its declaration's text. Until
/// then the second goal read `Vec ℕ ?1`, the metavariable's own number, of the hole whose goal is `u/?0`. And the goal says which hole it shows, as data.
#[test]
fn a_hole_is_shown_by_its_goals_number() {
    let c = check_src(NUMBERED.to_string(), true);
    let hole = |number, name: Option<&str>, text: &str| {
        (number, name.map(str::to_string), text.to_string())
    };
    assert_eq!(
        numbered(&c, "u"),
        [
            ("u/?0".to_string(), "ℕ".to_string(), vec![]),
            (
                "u/?1".to_string(),
                "Vec ℕ ?0".to_string(),
                vec![hole(0, None, "?")]
            ),
        ]
    );
    // (A named hole too is shown by its number: pasted back, `?0` is a blank, and `?len` would be another hole of that name. The name is in the data.)
    assert_eq!(
        numbered(&c, "named")[1],
        (
            "named/?1".to_string(),
            "Vec ℕ ?0".to_string(),
            vec![hole(0, Some("len"), "?len")]
        )
    );
    let line =
        crate::report::holes_shown_text(&decl(&c, "named").goals[1], |at| format!("{}", at.start));
    assert!(
        line.starts_with("  here ?0 is the hole ?len at ") && line.ends_with('\n'),
        "{line}"
    );
    assert_eq!(
        crate::report::holes_shown_text(&decl(&c, "named").goals[0], |_| String::new()),
        ""
    );
}

/// The numbering is the top-level group's. A `where` function's holes are its function's goals, and are counted with them by their places. A `mutual` block has one numbering, since
/// a text of one member can show another member's hole.
#[test]
fn the_holes_of_a_top_level_group_have_one_numbering() {
    let c = check_src(NUMBERED.to_string(), true);
    let of = |name: &str| -> Vec<(String, String)> {
        (numbered(&c, name).into_iter())
            .map(|(id, stated, _)| (id, stated))
            .collect()
    };
    let pair = |id: &str, stated: &str| (id.to_string(), stated.to_string());
    assert_eq!(
        of("w"),
        [
            pair("w/?0", "ℕ"),
            pair("w/?1", "Vec ℕ ?0"),
            pair("w/?2", "ℕ"),
            pair("w/?3", "Vec ℕ ?2")
        ]
    );
    assert_eq!(of("a"), [pair("a/?0", "ℕ")]);
    assert_eq!(of("b"), [pair("b/?1", "ℕ"), pair("b/?2", "Vec ℕ ?1")]);
}

/// What is no hole has a number past the holes', so that no number can be taken for a goal's that is not one. Where the text has no hole, a metavariable is shown by its own number,
/// as before.
#[test]
fn what_is_no_hole_is_numbered_past_the_holes() {
    let c = check_src(NUMBERED.to_string(), true);
    let ids = |name: &str| -> Vec<String> {
        decl(&c, name)
            .obligations
            .iter()
            .map(|o| o.id.clone())
            .collect()
    };
    // (one hole: the numbers of the others begin at 1)
    assert_eq!(decl(&c, "blank").goals[0].id, "blank/?0");
    assert!(
        !ids("blank").is_empty() && ids("blank").iter().all(|id| id != "?0"),
        "{:?}",
        ids("blank")
    );
    // (no hole: they begin at 0)
    assert!(
        ids("closed").contains(&"?0".to_string()),
        "{:?}",
        ids("closed")
    );
}

/// What is said of a goal's normal form goes by the numbers too. `w` stands for a term that waits, and is no hole: its number is past the six holes', the sentence names that number, and
/// the notes are on it. (Guards against the sentence having the metavariable's own number, 4, which is a hole's here, so that the goal is said to show that hole.)
#[test]
fn the_sentence_on_a_term_that_waits_names_it_as_the_type_shows_it() {
    let c = check_src(NUMBERED.to_string(), true);
    let d = decl(&c, "waits");
    assert_eq!(d.goals.len(), 6, "{:?}", d.goals);
    let g = &d.goals[2];
    let note = g.normal_note.as_deref().expect("no normal form");
    let n: u32 = (note.strip_prefix("the type mentions ?"))
        .and_then(|rest| rest.split(',').next()?.parse().ok())
        .unwrap_or_else(|| panic!("{note}"));
    assert!(n >= 6, "{note}");
    assert!(note.ends_with(&format!("(see the note on ?{n})")), "{note}");
    let stated = &g.goal.as_ref().expect("reachable").glued;
    assert!(stated.contains(&format!("?{n} n v")), "{stated}");
    let on_it = format!("?{n} stands for ");
    assert!(
        d.noted.iter().any(|note| note.words().starts_with(&on_it)),
        "{:?}",
        d.noted
    );
    // (it shows the first two holes, and no other)
    let shows: Vec<u32> = g.shows.iter().map(|h| h.number).collect();
    assert_eq!(shows, [0, 1], "{stated}");
}

/// Which holes a goal shows is read off the terms that antt printed for it, and not off what is quoted from the source: there `?1` is a blank that the author wrote.
#[test]
fn a_blank_that_is_quoted_from_the_source_is_no_hole_that_the_goal_shows() {
    let c = check_src(NUMBERED.to_string(), true);
    let d = decl(&c, "quoted");
    let quotes = |g: &crate::report::Goal| g.waiting.iter().any(|w| w.text.contains("?1"));
    let g = d
        .goals
        .iter()
        .find(|g| quotes(g))
        .expect("PREMISE: a goal quotes the blank");
    assert!(g.shows.iter().all(|h| h.number != 1), "{:?}", g.shows);
    // (what goes on with a character of a name is a hole's name, and no number)
    let mut shown = crate::hash::Set::default();
    crate::report::metavariables_shown("Vec (?1z k) (?2 k) ⟨?3⟩ [i = 0 ↦ ?4]", &mut shown);
    assert_eq!(shown.into_sorted().collect::<Vec<u32>>(), [2, 3, 4]);
}

/// What a goal shows of a recursive call's value can be READ BACK (docs/elaborator/matches/ §20.7a): it is the call, as it is written, and not the induction hypothesis, or the component of the
/// recursion's memo, that stands for it in the term. Each goal's type is pasted into the text, as the type of a `let` in the hole's own place with a hole of its own: the text is read, no refusal is
/// made, and the new goal shows the very same type. (It is pasted as a TYPE: nothing is asked of the call as a body.)
#[test]
fn what_a_goal_shows_of_a_recursive_calls_value_pastes_back() {
    const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata P2 : Type 0 where\n  mk2 : ℕ → ℕ → P2\n\
         data Q : ℕ → Type 0 where\n  q1 : Q (suc zero)\ndata T : Type 0 where\n  lf : T\n  nd : T → T → T\n\n";
    let goals = |src: &str| {
        let c = check_src(format!("{PRE}{src}"), true);
        let d = c.decls.iter().find(|d| d.name == "g").expect("g");
        assert!(d.errors.is_empty(), "{src}: {:?}", d.errors);
        let shown: Vec<String> = d.goals.iter().map(|g| g.goal_text().to_string()).collect();
        // (no line of any goal is a variable that the text cannot write)
        let unwritable: Vec<String> = (d.goals.iter())
            .flat_map(|g| {
                g.context
                    .iter()
                    .filter(|e| !e.in_scope)
                    .map(|e| e.name.clone())
            })
            .collect();
        (shown, unwritable)
    };
    for (text, wanted) in [
        (
            "g : ℕ → ℕ\ng zero = zero\ng (suc n) = let r : Q (g n) = ? in zero\n",
            "Q (g n)",
        ),
        (
            "g : ℕ → ℕ → ℕ\ng zero m = m\ng (suc n) m = let r : Q (g n (suc m)) = ? in zero\n",
            "Q (g n (suc m))",
        ),
        (
            "g : ℕ → ℕ\ng zero = zero\ng (suc zero) = zero\ng (suc (suc n)) = let r : Q (g n) = ? in zero\n",
            "Q (g n)",
        ),
        (
            "g : T → ℕ\ng lf = zero\ng (nd l r) = let w : Q (suc (g l)) = ? in zero\n",
            "Q (suc (g l))",
        ),
        (
            "g : P2 → ℕ → ℕ\ng (mk2 zero y) zero = zero\ng (mk2 zero y) (suc k) = zero\ng (mk2 (suc a) y) zero = zero\n\
             g (mk2 (suc a) y) (suc k) = let r : Q (g (mk2 zero zero) k) = ? in zero\n",
            "Q (g (mk2 0 0) k)",
        ),
    ] {
        let (shown, unwritable) = goals(text);
        assert_eq!(shown, [wanted], "{text}");
        assert!(unwritable.is_empty(), "{text}: {unwritable:?}");
        let pasted = text.replace(
            "= ? in zero",
            &format!("= (let again : {wanted} = ? in again) in zero"),
        );
        assert_ne!(pasted, text);
        let (shown, unwritable) = goals(&pasted);
        assert_eq!(shown, [wanted], "{pasted}");
        assert!(unwritable.is_empty(), "{pasted}: {unwritable:?}");
    }
}

/// A probe is not told more than was checked (docs/elaborator/s4 §4.7, `unchecked`, `owed`). A face of a path constructor's case is ONE comparison for all the clauses beneath its node
/// (docs/elaborator/matches/ §14.4): with `suc n` in the place of `u`'s probe it meets the other clauses' holes, waits, and is owed. The
/// text is not rejected, so `fits` is true in its documented sense; the record says that not everything is checked, and what waits. A clash, `0` against `suc n`, is found behind the holes as
/// with the holes filled; and a probe beside which nothing waits has a plain record.
#[test]
fn a_probe_beside_which_a_comparison_waits_is_not_told_that_it_fits() {
    const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
         data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\n";
    let probe_of = |src: &str| {
        let c = check_src(format!("{PRE}{src}"), true);
        let d = c.decls.iter().find(|d| d.name == "u").expect("u");
        let probes: Vec<_> = d.goals.iter().filter_map(|g| g.probe.clone()).collect();
        let [probe] = &probes[..] else {
            panic!("one probe: {probes:?}")
        };
        let printed: Vec<String> = (d.goals.iter().filter(|g| g.probe.is_some()))
            .map(crate::report::goal_text)
            .collect();
        (probe.clone(), printed.concat())
    };
    let (probe, printed) = probe_of(
        "u : S¹ → ℕ → ℕ\nu base zero = ?\nu base (suc n) = suc n\nu (loop i) zero = ?\nu (loop i) (suc n) = {! suc n !}\n",
    );
    assert!(
        probe.fits && probe.error.is_none() && probe.refusal.is_none(),
        "{probe:?}"
    );
    let texts: Vec<&str> = probe.owed.iter().map(|w| &*w.text).collect();
    assert_eq!(texts, ["u (loop i) zero = ?"], "{probe:?}");
    assert_eq!(
        probe.unchecked.as_deref(),
        Some(
            "with the contents in place not everything is checked yet: these wait for a hole outside them: `u (loop i) zero = ?`"
        )
    );
    assert!(
        printed.contains("the term in the hole is not refused; with the contents in place not everything is checked yet")
            && !printed.contains("fits"),
        "{printed}"
    );
    // wrong contents are refused, beside the holes and with them filled
    for other in ["?", "zero"] {
        let (probe, _) = probe_of(&format!(
            "u : S¹ → ℕ → ℕ\nu base zero = {other}\nu base (suc n) = suc n\nu (loop i) zero = {other}\nu (loop i) (suc n) = {{! zero !}}\n",
        ));
        assert!(
            !probe.fits && probe.unchecked.is_none() && probe.owed.is_empty(),
            "{probe:?}"
        );
    }
    // … and right contents, beside which nothing waits, have a plain record
    let (probe, _) = probe_of(
        "u : S¹ → ℕ → ℕ\nu base zero = zero\nu base (suc n) = suc n\nu (loop i) zero = zero\nu (loop i) (suc n) = {! suc n !}\n",
    );
    assert!(
        probe.fits && probe.unchecked.is_none() && probe.owed.is_empty(),
        "{probe:?}"
    );
}

const RECORDS: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record Q (n : ℕ) : Type 0 where
  k : ℕ
  same : Id ℕ n k

abbrev At : ℕ → Type 0
At = λ n. Q n

record P : Type 1 where
  T : Type 0
  a : T
  inner : At zero

";

/// The lines that the goal of `name` shows under its context.
fn beside_the_context(text: &str, name: &str) -> Vec<String> {
    let c = check_src(format!("{RECORDS}{text}"), true);
    crate::report::lines_beside_the_context(&decl(&c, name).goals[0])
}

#[test]
fn a_goal_lists_the_names_that_open_lines_brought_and_nothing_hides() {
    let text = "mod _ (c : P) where
  open c use T, a
  open c.inner use same as eq

  f : T → T
  f x = ?

  g : T → T
  g a = ?

  mk : ℕ → Q zero
  mk n = c.inner

  mod _ (m : ℕ) where
    open mk m use k
    h : ℕ
    h = ?h
";
    let (ty, eq) = ("T ≔ c.T : Type 0", "eq ≔ c.inner.same : Id ℕ 0 c.inner.k");
    assert_eq!(beside_the_context(text, "f"), [ty, "a ≔ c.a : T", eq]);
    assert_eq!(beside_the_context(text, "g"), [ty, eq]);
    assert_eq!(beside_the_context(text, "h")[3], "k ≔ (mk m).k : ℕ");
}

#[test]
fn a_goal_lists_the_fields_of_the_records_that_its_own_text_binds() {
    let text = "mod _ (d : P) where
  need : (c : P) (p : ℕ × ℕ) → c.T
  need c p = ?
";
    assert_eq!(
        beside_the_context(text, "need"),
        [
            "c.inner : At 0",
            "c.inner.k : ℕ",
            "c.inner.same : Id ℕ 0 c.inner.k",
            "c.a : c.T",
            "c.T : Type 0",
        ]
    );
}

#[test]
fn a_goal_counts_the_fields_that_it_leaves_out() {
    let fields: String = (0..100).map(|k| format!("  f{k} : ℕ\n")).collect();
    let text = format!("record W : Type 0 where\n{fields}\nneed : W → ℕ\nneed c = ?\n");
    let lines = beside_the_context(&text, "need");
    assert_eq!((lines.len(), &*lines[0]), (97, "c.f99 : ℕ"));
    assert_eq!(lines[96], "… and 4 more fields");
}

#[test]
fn the_next_goal_does_not_repeat_the_fields() {
    let text = format!("{RECORDS}two : P → ℕ × ℕ\ntwo c = (?, ?)\n");
    let c = check_src(text, true);
    let goals = &decl(&c, "two").goals;
    assert_eq!(
        crate::report::goal_text_after(&goals[1], Some(&goals[0])),
        "    c : P\n    (opened names and fields as in the goal above)\n  ⊢ ℕ\n"
    );
}

#[test]
fn a_goal_lists_what_its_clauses_where_block_opens() {
    let text = "f : ℕ → P → ℕ
f zero c = ?
  where
    open c use a as first
    open c.inner use k
    g : ℕ → ℕ
    g first = ?
f (suc n) c = ?
";
    let c = check_src(format!("{RECORDS}{text}"), true);
    let opened = |k: usize| -> Vec<String> {
        let goal = &decl(&c, "f").goals[k];
        goal.opened.iter().map(crate::report::entry_text).collect()
    };
    let k = "k ≔ c.inner.k : ℕ";
    assert_eq!(opened(0), ["first ≔ c.a : c.T", k]);
    assert_eq!(opened(1), [k]);
    assert_eq!(opened(2), [""; 0]);
}

#[test]
fn a_goal_says_which_module_declares_each_listed_record() {
    let low = "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub record Far : Type 0 where\n  pub k : ℕ\n  hidden : ℕ\n";
    let text = "from Deep.Low use ℕ, Far as Other

record Near : Type 0 where
  far : Other

f : Near → (o : Other) → Other [ 0 = 0 ↦ o ] → ℕ
f n o s = ?
";
    let c = super::modules::run_as(&[("Deep.Low", low)], "Top", text);
    let shown: Vec<_> = (decl(&c, "f").goals[0].records.iter())
        .map(|r| {
            let labels: Vec<String> = r.fields.iter().map(|f| f.labels.join("/")).collect();
            (&*r.variable, &*r.module, &*r.record, labels.join(" "))
        })
        .collect();
    assert_eq!(
        shown,
        [
            ("s", "Deep.Low", "Far", "k".to_string()),
            ("o", "Deep.Low", "Far", "k".to_string()),
            ("n", "Top", "Near", "far far/k".to_string()),
        ]
    );
}

#[test]
fn a_goal_lists_the_fields_of_a_variable_whose_type_names_a_record() {
    let text = "record W (n : ℕ) : Type 0 where
  f : ℕ

abbrev Open : ℕ → Type 0
Open n = let m = n in W m

Shut : ℕ → Type 0
Shut n = W n

abbrev OverOpen : ℕ → Type 0
OverOpen n = Open n

abbrev OverShut : ℕ → Type 0
OverShut n = Shut n

need : (n : ℕ) → Open n → Shut n → OverOpen n → OverShut n → ℕ
need n c d e g = ?
";
    assert_eq!(beside_the_context(text, "need"), ["e.f : ℕ", "c.f : ℕ"]);
}

/// A record type with no name is listed where a definition states it, and goes by that definition. Written out, or a tuple, it shows its parts in its own line.
#[test]
fn a_goal_lists_the_fields_of_a_record_type_that_a_definition_states() {
    let text = "abbrev In : ℕ → Type 0
In n = record { lo : ℕ ; hi : ℕ }

abbrev Out : ℕ → Type 0
Out n = record { at : ℕ ; args : In n }

Shut : Type 0
Shut = record { no : ℕ }

abbrev Two : Type 0
Two = ℕ × ℕ

need : (n : ℕ) → Out n → Shut → Two → record { seen : ℕ } → ℕ
need n c d e f = ?
";
    assert_eq!(
        beside_the_context(text, "need"),
        [
            "c.args : In n",
            "c.args.lo : ℕ",
            "c.args.hi : ℕ",
            "c.at : ℕ"
        ]
    );
}

#[test]
fn a_fields_type_is_computed_as_a_goals_is() {
    let wide = "(suc ".repeat(40) + "n" + &")".repeat(40);
    let text = format!(
        "record Kind : Type 1 where
  Of : ℕ → Type 0

abbrev nat : Kind
nat = record {{ Of = λ _. ℕ }}

Shut : ℕ → Type 0
Shut n = ℕ

abbrev twice : ℕ → ℕ
twice zero = zero
twice (suc n) = suc (suc (twice n))

abbrev power : ℕ → ℕ
power zero = suc zero
power (suc n) = twice (power n)

abbrev spin : ℕ → ℕ
spin zero = zero
spin (suc n) = spin n

abbrev If : ℕ → Type 0
If zero = ℕ
If (suc n) = ℕ → ℕ

abbrev Arrows : ℕ → Type 0
Arrows zero = ℕ
Arrows (suc n) = ℕ → Arrows n

record In (n : ℕ) : Type 0 where
  r : nat.Of n

record W (n : ℕ) : Type 0 where
  long : If (spin (power 20))
  many : Arrows (power 6)
  inner : In {wide}
  shut : Shut n
  open-one : nat.Of n

need : (n : ℕ) → W n → ℕ
need n c = ?
"
    );
    assert_eq!(
        beside_the_context(&text, "need"),
        [
            "c.open-one : ℕ",
            "c.shut : Shut n",
            "c.inner",
            "c.inner.r : ℕ",
            "c.many : Arrows (power 6)",
            "c.long : If (spin (power 20))",
        ]
    );
    // (a host can tell which are computed)
    let c = check_src(format!("{RECORDS}{text}"), true);
    let fields = &decl(&c, "need").goals[0].records[0].fields;
    let stated: Vec<_> = fields.iter().map(|f| f.ty.stated.as_deref()).collect();
    let computed = ["nat.Of n", "Shut n"].map(Some);
    assert_eq!(stated[..3], [computed[0], computed[1], None]);
    assert!(stated[3].is_some());
    assert_eq!(stated[4..], [None, None]);
}

/// Each of the two fields takes more than half of the steps that one reading has.
#[test]
fn a_field_that_the_first_reading_does_not_reach_is_computed_by_the_second() {
    let dear = |x: &str| {
        format!(
            "abbrev twice{x} : ℕ → ℕ
twice{x} zero = zero
twice{x} (suc n) = suc (suc (twice{x} n))

abbrev power{x} : ℕ → ℕ
power{x} zero = suc zero
power{x} (suc n) = twice{x} (power{x} n)

abbrev Spin{x} : ℕ → Type 0
Spin{x} zero = ℕ
Spin{x} (suc n) = Spin{x} n

"
        )
    };
    let lines = |fields: String| {
        let (a, b) = (dear("A"), dear("B"));
        let text = format!("{a}{b}record W : Type 0 where\n{fields}\nneed : W → ℕ\nneed c = ?\n");
        beside_the_context(&text, "need")
    };
    let field = |x: &str, k: u32| format!("  f{x} : Spin{x} (power{x} {k})\n");
    let most = (8..20).take_while(|k| lines(field("A", *k)) == ["c.fA : ℕ"]);
    let most = most.last().expect("a small power is reached");
    assert_eq!(
        lines(field("A", most) + &field("B", most)),
        ["c.fB : ℕ", "c.fA : ℕ"]
    );
}

/// A lemma's level is solved by the time the hole is met, so the type that the lemma gave is computed like any other.
#[test]
fn a_line_whose_type_holds_a_solved_level_is_computed() {
    let text = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Same {ℓ} {A : Type ℓ} (a : A) : A → Type ℓ where
  same : Same a a

flip {ℓ} : {A : Type ℓ} {a b : A} → Same a b → Same b a
flip same = same

abbrev before : ℕ → ℕ
before zero = zero
before (suc n) = n

need : (n : ℕ) → Same n (before (suc n)) → ℕ
need n e = let h = flip e in ?
";
    let c = check_src(text.to_string(), true);
    let goal = crate::report::goal_text(&decl(&c, "need").goals[0]);
    let line = "h ≔ flip e : Same (before (suc n)) n  (computed: Same n n)";
    assert!(goal.contains(line), "{goal}");
}

/// A line has the steps that the goal has, and a field a tenth of them.
#[test]
fn a_line_has_the_steps_of_the_goal() {
    let text = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev twice : ℕ → ℕ
twice zero = zero
twice (suc n) = suc (suc (twice n))

abbrev power : ℕ → ℕ
power zero = suc zero
power (suc n) = twice (power n)

abbrev Spin : ℕ → Type 0
Spin zero = ℕ
Spin (suc n) = Spin n

record W : Type 0 where
  f : Spin (power 17)

need : W → Spin (power 17) → ℕ
need c h = ?

after : ((Spin (power 21) → ℕ) → ℕ → ℕ) → Spin (power 17) → ℕ
after both h = both (λ dear. ?) ?
";
    let c = check_src(text.to_string(), true);
    let goal = &decl(&c, "need").goals[0];
    assert_eq!(goal.records[0].fields[0].ty.glued, "Spin (power 17)");
    let text = crate::report::goal_text(goal);
    assert!(
        text.contains("h : Spin (power 17)  (computed: ℕ)"),
        "{text}"
    );
    // (but not after a goal whose lines have spent them)
    let text = crate::report::goal_text(&decl(&c, "after").goals[1]);
    assert!(text.contains("h : Spin (power 17)\n"), "{text}");
}

/// Rattle's generic functions: a call that has fired is not taken for stuck because another part of the same variable is among its arguments.
#[test]
fn a_call_that_fired_beside_another_field_of_the_variable_is_computed() {
    let text = "data ℕ : Type 0 where
  zero : ℕ

data P (n : ℕ) : Type 0 where
  p : P n

record Ref : Type 0 where
  now : ℕ

record Args : Type 0 where
  self : Ref
  n : ℕ

record Pair : Type 0 where
  0 : Ref
  1 : ℕ

record Start : Type 0 where
  κs : ℕ
  args : Args
  raw : Pair

record Kind : Type 0 where
  part : ℕ → ℕ → ℕ

abbrev numKind : ℕ → Kind
numKind k = record { part = λ κs x. x }

abbrev dens : ℕ → Args → Ref × (ℕ × ℕ)
dens = λ κs a. (a.self, (κs, a.n))

abbrev first : ℕ → Pair → Ref × ℕ
first = λ κs a. (a.0, κs)

abbrev now : Ref → ℕ
now r = r.now

a : (c : Start) → P ((numKind zero).part c.κs (dens c.κs c.args).1.1)
a c = ?

b : (c : Start) → P (now (dens c.κs c.args).0)
b c = ?

d : (c : Start) → P (now (first c.κs c.raw).0)
d c = ?

abbrev down : Start → Start
down c = record { κs = c.κs ; args = c.args ; raw = c.raw }

abbrev one : Args → ℕ × ℕ
one = λ a. (a.n, zero)

f : (c : Start) → P (one (down c).args).0
f c = ?

All : (ℕ → Type 0) → Type 0
All F = (n : ℕ) → F n

g : (c : Start) → All (λ s. P (one (down c).args).0 × P (one record { self = c.args.self ; n = s }).0)
g c = ?

abbrev by-cases : Ref → ℕ × ℕ
by-cases r = (elim r.now [ zero ↦ r.now ], zero)

abbrev unbound : {r : Ref} → P r.now → ℕ × ℕ
unbound {r} w = (r.now, zero)

h : {r : Ref} → (w : P r.now) → All (λ s. P (unbound w).0 × P (by-cases record { now = zero }).0)
h w = ?

abbrev ofFn : ℕ → (ℕ → ℕ) → ℕ
ofFn k f = elim (f k) [ zero ↦ k ]

e : (c : Start) → P (ofFn c.κs (λ x. c.args.n))
e c = ?
";
    let c = check_src(text.to_string(), true);
    let computed = |name: &str| decl(&c, name).goals[0].computed.clone();
    assert_eq!(
        ["a", "b", "d", "f", "g", "h", "e"]
            .map(computed)
            .map(Option::unwrap_or_default),
        [
            "P c.args.n",
            "P (now c.args.self)",
            "P (now c.raw.0)",
            "P c.args.n",
            "All (λ s. P c.args.n × P s)",
            // (a variable out of scope does not show, and under the λ no eliminator runs)
            "",
            // (an eliminator waits, so the call stays)
            ""
        ]
    );
}

#[test]
fn a_call_that_comes_to_a_private_field_is_not_opened() {
    let low = "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub data P (n : ℕ) : Type 0 where\n  p : P n\n\npub record S : Type 0 where\n  pub x : ℕ\n\npub record R : Type 0 where\n  hid : S\n  pub a : S\n\nabbrev pub hold : R → R\nhold r = record { hid = r.hid ; a = r.a }\n\nabbrev pub both : R → ℕ × ℕ\nboth = λ r. ((hold r).hid.x, (hold r).a.x)\n";
    let text = "from Low use P, R, both\n\nf : (c : R) → P (both c).0\nf c = ?\n\ng : (c : R) → P (both c).1\ng c = ?\n\nAll : (R → Type 0) → Type 0\nAll F = (c : R) → F c\n\nh : All (λ c. P (both c).0 × P (both c).1)\nh = ?\n";
    let c = super::modules::run_as(&[("Low", low)], "Top", text);
    let computed = |name: &str| decl(&c, name).goals[0].computed.clone();
    assert_eq!(computed("f"), None);
    assert_eq!(computed("g").as_deref(), Some("P c.a.x"));
    let under = "All (λ c. P (both c).0 × P c.a.x)";
    assert_eq!(computed("h").as_deref(), Some(under));
}

#[test]
fn a_type_that_computes_to_a_private_field_stands_as_stated() {
    let low = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data P (n : ℕ) : Type 0 where\n  p : P n\n\npub record R : Type 0 where\n  hid : ℕ\n  pub a : ℕ\n\n\
        abbrev pub Peek : ℕ → ℕ → R → Type 0\nPeek zero n r = P r.hid\nPeek (suc zero) n r = Id R r record { hid = n ; a = r.a }\nPeek (suc (suc k)) n r = P r.a\n";
    let wide = "(suc ".repeat(40) + "r.a" + &")".repeat(40);
    let text = format!(
        "from Low use ℕ, zero, suc, P, R, Peek

record W (r : R) : Type 0 where
  projected : Peek zero zero r
  built : Peek (suc zero) zero r
  shown : Peek (suc (suc zero)) zero r

f : (r : R) → W r → Peek zero {wide} r → Peek (suc (suc zero)) {wide} r → ℕ
f r c projected shown = ?

g : (r : R) → Peek zero zero r
g r = ?
"
    );
    let c = super::modules::run_as(&[("Low", low)], "Top", &text);
    let goal = &decl(&c, "f").goals[0];
    assert_eq!(
        crate::report::lines_beside_the_context(goal)[..3],
        [
            "c.shown : P r.a",
            "c.built : Peek 1 0 r",
            "c.projected : Peek 0 0 r"
        ]
    );
    let lines: Vec<String> = goal.context.iter().map(crate::report::entry_text).collect();
    assert!(lines[2].starts_with("projected : Peek 0"), "{lines:?}");
    assert_eq!(lines[3], "shown : P r.a");
    assert_eq!(
        crate::report::goal_type_text(&decl(&c, "g").goals[0]),
        format!(
            "Peek 0 0 r  (unfolded: P r.‹private Low.R.hid›)\n    ({})",
            crate::report::AN_ITEM_IN_A_MARK
        )
    );
}

/// In goals, lines, refusals and normal forms, but not in the record's own module; and a pasted mark is told what it is.
#[test]
fn a_private_field_is_printed_in_a_mark() {
    let low = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data P (n : ℕ) : Type 0 where\n  p : P n\n\n\
        pub record R : Type 0 where\n  pub a : ℕ\n  b : ℕ\n  pub c : ℕ\n  pub d : ℕ\n\npub record T : Type 0 where\n  pub 0 : ℕ\n  1 : ℕ\n\n\
        pub data DT (t : T) : Type 0 where\n  dt : DT t\n\npub data DR (r : R) : Type 0 where\n  dr : DR r\n\n\
        abbrev pub get : R → ℕ\nget r = r.b\n\nabbrev pub set : R → R\nset r = record r { a = zero }\n\nabbrev pub two : ℕ → T\ntwo n = (n, n)\n\n\
        pub tell : (r : R) → P r.b\ntell r = p\n\npub need : (r : R) → P r.b → ℕ\nneed r x = zero\n";
    let long = ["DR (record r { b = zero })"; 12].join(" × ");
    let low = &format!("{low}\npub wide : (r : R) → {long} → ℕ\nwide r x = zero\n");
    let text = "from Low use ℕ, suc, P, R, DT, DR, get, set, two, tell, need, wide

stated : R → ℕ
stated r = need r ?

line : R → ℕ
line r = let x = tell r in ?

shape : R → ℕ
shape r = wide r ?

side : (r : R) → P r.a
side r = tell r

computed : (r : R) → P r.a → P (get r)
computed r x = x

update : (r : R) → DR (set r) → DR r
update r x = x

tuple : (m : ℕ) → DT (two m) → DT (two (suc m))
tuple m x = x

whole : (r : R) → (i : 𝕀) → R [ i = 0 ↦ set r ]
whole r = λ i. r

pasted : R → ℕ
pasted r = need r (let h : P r.‹private Low.R.b› = ? in h)

normal : R → ℕ
normal r = get r
";
    let c = super::modules::run_as(&[("Low", low)], "Top", text);
    let goal = |name: &str| &decl(&c, name).goals[0];
    let noted = |form: &str| format!("{form}\n    ({})", crate::report::AN_ITEM_IN_A_MARK);
    assert_eq!(goal("stated").goal_text(), noted("P r.‹private Low.R.b›"));
    assert_eq!(goal("line").goal_text(), noted("ℕ"));
    assert_eq!(
        goal("line").context_text(),
        "r : R\nx ≔ tell r : P r.‹private Low.R.b›"
    );
    let laid = goal("shape").by_shape.as_ref().expect("a long product");
    assert_eq!(laid.in_marks, ["‹private Low.R.b›"]);
    for (name, shows) in [
        ("side", "has type `P r.‹private Low.R.b›`"),
        ("computed", "`P r.‹private Low.R.b›` (expected)"),
        (
            "update",
            "`DR (record r {a = 0; ‹private Low.R.b› = r.‹private Low.R.b›})` (found)",
        ),
        (
            "tuple",
            "`DT record {0 = m; ‹private Low.T.1› = m}` (found)",
        ),
        (
            "whole",
            "`record r {a = 0; ‹private Low.R.b› = r.‹private Low.R.b›}` (required)",
        ),
        ("pasted", "`‹private a.b.f›` is how antt prints an item"),
    ] {
        let said = decl(&c, name).errors[0].message.finding();
        assert!(said.contains(shows), "{said}");
    }
    let files = [("Low".to_string(), low.to_string())];
    let normal = antt_terms::with_large_stack(move |stack| {
        use crate::session::{MemoryModules, check_with};
        let modules = &mut MemoryModules(files.into_iter().collect());
        let c = check_with(text, "Top", modules, CheckOptions::on(stack));
        c.normal_form("normal").ok()
    });
    assert_eq!(normal.as_deref(), Some("λ r. r.‹private Low.R.b›"));
    let own = format!("{low}\nown : (r : R) → P r.b\nown r = ?\n");
    let at_home = super::modules::run_as(&[], "Low", &own);
    assert_eq!(decl(&at_home, "own").goals[0].goal_text(), "P r.b");
}

#[test]
fn the_components_of_a_fields_type_keep_their_names() {
    let text = "abbrev Endo : Type 0 → Type 0
Endo A = A → A

abbrev Both : ℕ → Type 0
Both zero = Endo ℕ × Endo ℕ
Both (suc n) = record { one : Endo ℕ }

record W : Type 0 where
  pair : Both zero
  labeled : Both (suc zero)
  result : ℕ → Endo ℕ

need : W → ℕ
need c = ?
";
    assert_eq!(
        beside_the_context(text, "need"),
        [
            "c.result : ℕ → ℕ → ℕ",
            "c.labeled : record {one : Endo ℕ}",
            "c.pair : Endo ℕ × Endo ℕ"
        ]
    );
}

#[test]
fn a_goal_has_the_names_of_its_records_fields_three_deep() {
    let many: String = (0..120).map(|k| format!("  f{k} : ℕ\n")).collect();
    let text = format!(
        "abbrev Last : ℕ → Type 0
Last zero = record {{ self : Q zero ; dst : ℕ }}
Last (suc n) = ℕ

record Step : Type 0 where
  last : Last zero
  pair : ℕ × ℕ

record W : Type 0 where
  push : Step
{many}
need : W → ℕ
need c = ?
"
    );
    let c = check_src(format!("{RECORDS}{text}"), true);
    let r = &decl(&c, "need").goals[0].records[0];
    let paths: Vec<String> = r.paths.iter().map(|p| p.join(".")).collect();
    assert!(r.paths_are_whole && paths.len() == 125 && paths[0] == "f119");
    let last = ["push", "push.last", "push.last.self", "push.last.dst"];
    assert_eq!(paths[120..], [&last[..], &["push.pair"]].concat());
}

#[test]
fn a_type_in_the_context_is_computed() {
    let [wide, full] = [40, 26].map(|k| "(suc ".repeat(k) + "n" + &")".repeat(k));
    let text = format!(
        "record Kind : Type 1 where
  Of : ℕ → Type 0

abbrev nat : ℕ → Kind
nat k = record {{ Of = λ m. Q m }}

Shut : ℕ → Type 0
Shut n = ℕ

need : (n : ℕ) → (nat n).Of n → (nat {wide}).Of n → Shut {wide} → (nat {wide}).Of zero → (nat {full}).Of n → ℕ
need n short long shut last full = let h : (nat {wide}).Of n = long in ?
"
    );
    let c = check_src(format!("{RECORDS}{text}"), true);
    let lines = decl(&c, "need").goals[0].context.iter();
    let lines: Vec<String> = lines.map(crate::report::entry_text).collect();
    assert_eq!(
        lines[1..3],
        ["short : (nat n).Of n  (computed: Q n)", "long : Q n"]
    );
    assert!(lines[3].starts_with("shut : Shut"), "{lines:?}");
    let under = format!("full : (nat {full}).Of n\n  (computed: Q n)");
    assert_eq!(lines[4..], ["last : Q 0", &under, "h ≔ long : Q n"]);
}

/// A line has its stated type alone if its variable's fields are listed, if it is a block's parameter, if the type is only another name for a type, or if the hole could not
/// write the computed form: that names an implicit argument which the clause has not bound, or a variable that is matched.
#[test]
fn a_short_type_in_the_context_stays_where_its_computed_form_is_worse() {
    let text = "abbrev Fires : {m : ℕ} → Q m → ℕ → Type 0
Fires {m} a zero = Q m
Fires a (suc n) = ℕ

abbrev AtOnce : ℕ → ℕ → ℕ → ℕ → Type 0
AtOnce n a b c = Q n

bound : {m : ℕ} → (q : Q m) → Fires q zero → ℕ
bound {m} q h = ?

unbound : {m : ℕ} → (q : Q m) → Fires q zero → ℕ
unbound q h = ?

matched : (n : ℕ) → (q : Q n) → Fires q zero → ℕ
matched n q h = elim n [ zero ↦ zero | suc k ↦ ? ]

listed : AtOnce zero zero zero zero → ℕ
listed h = ?

abbrev Dual : Type 0 → Type 0
Dual A = A

abbrev Endomorphism : Type 0 → Type 0
Endomorphism A = A → A

dual : Dual ℕ → ℕ
dual h = ?

endo : Endomorphism ℕ → ℕ
endo h = ?

mod _ (m : ℕ) (q : Q m) (h : Id ℕ m m → Fires q zero) where
  inside : ℕ
  inside = ?
";
    let c = check_src(format!("{RECORDS}{text}"), true);
    let h = |name| {
        let mut lines = decl(&c, name).goals[0].context.iter();
        crate::report::entry_text(lines.find(|e| e.name == "h").expect("its line"))
    };
    assert_eq!(
        [
            "bound", "unbound", "matched", "listed", "dual", "endo", "inside"
        ]
        .map(h),
        [
            "h : Fires q 0  (computed: Q m)",
            "h : Fires q 0",
            "h : Fires q 0",
            "h : AtOnce 0 0 0 0",
            "h : Dual ℕ",
            "h : Endomorphism ℕ",
            "h : Id ℕ m m → Fires q 0"
        ]
    );
}

/// A callee's clauses in Rattle: the stated type is a long projection, and what it computes to is a longer record type with labels. A type stays as stated if it has 184 bytes or fewer,
/// if its variable's fields are listed, if it is written as a record type, if the record names an implicit argument that the clause has not bound, or if other lines have used up the room.
#[test]
fn a_wide_type_gives_way_to_a_longer_record_type() {
    let [wide, short] = [40, 20].map(|k| "(suc ".repeat(k) + "n" + &")".repeat(k));
    let many = format!("handed.ensures {wide} → ").repeat(9);
    let text = format!(
        "record Clauses : Type 1 where
  ensures : ℕ → Type 0

abbrev handed : Clauses
handed = record {{ ensures = λ m. record {{ one : Id ℕ m m; two : Id ℕ m m }} }}

abbrev Both : ℕ → Type 0
Both m = record {{ one : Id ℕ m m; two : Id ℕ m m }}

record W (n : ℕ) : Type 0 where
  short : handed.ensures {short}
  long : handed.ensures {wide}

need : (n : ℕ) → W n → handed.ensures {wide} → Both {wide} → record {{ all : handed.ensures {wide} }} → ℕ
need n c wide listed written = ?

full : (n : ℕ) → {many}ℕ
full n a b c d e f g h i = ?

abbrev hiding : {{k : ℕ}} → Q k → Clauses
hiding {{k}} q = record {{ ensures = λ m. record {{ one : Id ℕ m m; two : Id ℕ m k }} }}

unbound : {{k : ℕ}} (q : Q k) (n : ℕ) → (hiding q).ensures {wide} → ℕ
unbound q n h = ?
"
    );
    let c = check_src(format!("{RECORDS}{text}"), true);
    let goal = &decl(&c, "need").goals[0];
    let lines: Vec<String> = goal.context.iter().map(crate::report::entry_text).collect();
    let begin = [
        "wide : record {one : Id",
        "listed : Both",
        "written : record {all : handed.ensures",
    ];
    for (line, begins) in lines[2..].iter().zip(begin) {
        assert!(line.starts_with(begins), "{line}");
    }
    let fields = goal.records.iter().find(|it| it.variable == "c");
    let fields = &fields.expect("its fields").fields;
    assert!(fields[0].ty.glued.starts_with("record {one : Id"));
    assert!(fields[1].ty.glued.starts_with("handed.ensures"));
    let full = decl(&c, "full").goals[0].context.iter();
    let opened = full.map(|e| crate::report::entry_text(e).contains(" : record {"));
    let opened: Vec<bool> = opened.collect();
    assert_eq!(
        (&opened[..2], opened[2..].contains(&false)),
        (&[false; 2][..], false)
    );
    let h = decl(&c, "unbound").goals[0].context.last();
    let h = crate::report::entry_text(h.expect("its line"));
    assert!(h.starts_with("h : (hiding q).ensures"), "{h}");
}

#[test]
fn a_fields_line_is_cut_by_its_bytes() {
    let long = "ℕ → ".repeat(40);
    let text = format!("record W : Type 0 where\n  f : {long}ℕ\n\nneed : W → ℕ\nneed c = ?\n");
    let line = &beside_the_context(&text, "need")[0];
    let width = crate::report::BY_SHAPE.width;
    assert!(
        line.ends_with(" …") && (width - 3..=width).contains(&line.len()),
        "{line}"
    );
}

#[test]
fn a_fields_line_leaves_out_a_leading_implicit_unit_that_nothing_names() {
    let text = "\
record C : Type 1 where
  P : Unit {0} → Type 0
  idle : {u v : Unit {0}} → ℕ → ℕ
  named : {u : Unit {0}} → P u
  behind : (u : Unit {0}) → {u : Unit {0}} → ℕ

need : C → ℕ
need c = ?
";
    let lines = beside_the_context(text, "need");
    let kept = |line: &String| line.ends_with("(implicit: {u})");
    assert!(lines[..2].iter().all(kept), "{lines:?}");
    assert!(lines[0].starts_with("c.behind : Unit {0} → Unit {0} → ℕ"));
    assert_eq!(lines[2], "c.idle : ℕ → ℕ");
}

#[test]
fn a_fields_line_names_its_implicit_arguments() {
    let long = "ℕ → ".repeat(40);
    let text = format!(
        "record C : Type 1 where
  id : {{X : Type 0}} → X → X
  wide : (n : ℕ) → {{X Y : Type 0}} → X → Y → {long}ℕ

mod _ (d : C) where
  open d use id
  need : C → ℕ
  need c = ?
"
    );
    let lines = beside_the_context(&text, "need");
    let id = "(X : Type 0) → X → X  (implicit: {X})";
    assert_eq!(lines[0], format!("id ≔ d.id : {id}"));
    assert!(lines[1].ends_with(" …  (implicit: {X} {Y})"), "{lines:?}");
    assert!(lines[1].len() <= crate::report::BY_SHAPE.width);
    assert_eq!(lines[2], format!("c.id : {id}"));
}

/// Under `--allow-holes` what a refusal reads goes by the holes that its module reaches, and not by one that merely lies in the session.
#[test]
fn a_hole_that_is_not_reached_moves_nothing_of_a_refusal() {
    use crate::session::{Cache, CheckOptions, MemoryModules, check_modules};
    antt_terms::with_large_stack(|stack| {
        let refused = "data N : Type 0 where\n  z : N\n\ndata Is : N → Type 0 where\n  is : (n : N) → Is n\n\nabbrev a : N\na = z\n\nbad : (n : N) (k : N → N) → Is (k a)\nbad n k = is n\n";
        let told = |roots: &[&str]| {
            let dir = format!("antt-unreached-hole-{}-{}", std::process::id(), roots.len());
            let dir = std::env::temp_dir().join(dir);
            let texts = [("H", "abbrev pub h : Type 1\nh = ?\n"), ("R", refused)];
            let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
            let roots: Vec<String> = roots.iter().map(|root| root.to_string()).collect();
            let opts = CheckOptions {
                allow_holes: true,
                cache: Some(Cache {
                    dir: dir.clone(),
                    threads: 0,
                }),
                ..CheckOptions::on(stack)
            };
            let mut texts = MemoryModules(texts.into_iter().collect());
            let checked = check_modules(&roots, &mut texts, opts).expect("it opens");
            let _ = std::fs::remove_dir_all(dir);
            let r = checked.module("R").expect("reported");
            let bad = r.decls.last().expect("reported");
            assert_eq!(bad.status, Status::Rejected);
            let reads = &r.group_records.last().expect("recorded").reads;
            format!("{:?}", (bad.steps, bad.memory, reads))
        };
        assert_eq!(told(&["H", "R"]), told(&["R"]));
    });
}

/// The prelude's operators are printed in operator form, but where the file takes the name or shares a part of it, or the declaration binds it.
#[test]
fn the_preludes_operators_are_printed_in_operator_form() {
    let goal = |above: &str, binds: &str, below: &str| {
        let text = format!(
            "{above}f : (A : Type 0) (a : A) {binds}→ Prim.¬◌ (Prim.¬◌ A) × Id (Prim.∥◌∥₁ A) (Prim.∣◌∣₁ a) (Prim.∣◌∣₁ a)\nf = λ A a {}. ?\n{below}",
            binds.split(' ').next().unwrap_or("").replace('(', "")
        );
        let c = antt_terms::with_large_stack(move |stack| {
            check_file_with(&text, CheckOptions::on(stack))
        });
        let f = c.decls.iter().find(|d| d.name == "f").expect("declared");
        crate::report::goal_type_text(&f.goals[0])
    };
    assert!(goal("", "", "").starts_with("¬ (¬ A) × Id (∥ A ∥₁) (∣ a ∣₁) (∣ a ∣₁) "));
    let own = "\ninfix 3 ¬◌\n¬◌ : Type 0 → Type 0\n¬ A = A\n";
    for said in [
        goal(own, "", ""),
        goal("", "", own),
        goal("", "(¬◌ : A → A) ", ""),
    ] {
        assert!(
            said.starts_with("Prim.¬◌ (Prim.¬◌ A) × Id (∥ A ∥₁) "),
            "{said}"
        );
    }
    assert!(goal("from Prim use ¬◌ as ~◌\n\n", "", "").starts_with("~ (~ A) × "));
    let shares = "∥◌∥ : Type 0 → Type 0\n∥ A ∥ = A\n\n";
    assert!(goal(shares, "", "").contains("Id (∥◌∥₁ A) (∣ a ∣₁)"));
}

/// A chain of fields on a variable is printed as one word where that reads back, and behind brackets elsewhere.
#[test]
fn a_chain_on_a_variable_is_one_word_and_reads_back() {
    let pre = "record R : Type 1 where\n  f : Type 0\n  a_b : Type 0\n  «in» : Type 0\n  ◌⊕◌ : Type 0 × Type 0\n  «--c» : Type 0\n  unfold : Type 0 × Type 0\n  0 : record { «unfold» : Type 0 × Type 0 }\n\n\
               data P (A : Type 0) : Type 0 where\n\nd : R\nd = ?\n\ng : R → R\ng x = x\n\n"
        .replace("  unfold", "  «unfold»");
    for (x, written, shown) in [
        ("r", "r.f", "P r.f"),
        ("r", "r.a_b", "P r.a_b"),
        ("r", "r.in", "P r.in"),
        ("r", "r.«--c»", "P r.«--c»"),
        ("r", "r.unfold.1", "P r.unfold.1"),
        ("r", "r.0.unfold.1", "P r.0.unfold.1"),
        ("r", "r.◌⊕◌.0", "P r.◌⊕◌.0"),
        ("x_y", "x_y.f", "P x_y.f"),
        ("«in»", "«in».f", "P «in».f"),
        ("«package»", "«package».f", "P «package».f"),
        ("P", "P.f", "Q P.f"),
        ("r", "d.f", "P d.f"),
        ("r", "(g r).f", "P (g r).f"),
        ("◌x◌", "(◌x◌).f", "P ◌x◌.f"),
    ] {
        let (head, pre) = (
            &shown[..1],
            pre.replace("data P", &format!("data {}", &shown[..1])),
        );
        let text = |goal: &str| format!("{pre}t : ({x} : R) → {goal} → {goal}\nt {x} h = ?\n");
        let goal_of = |text: String| {
            let c = antt_terms::with_large_stack(move |stack| {
                let opts = CheckOptions {
                    allow_holes: true,
                    ..CheckOptions::on(stack)
                };
                crate::session::check_file_with(&text, opts)
            });
            let t = c.decls.iter().find(|d| d.name == "t").expect("declared");
            let goal = t.goals.first().unwrap_or_else(|| panic!("{:?}", t.errors));
            crate::report::goal_text(goal)
        };
        let first = goal_of(text(&format!("{head} ({written})")));
        assert!(first.contains(&format!("⊢ {shown}")), "{first}");
        assert!(!first.contains("the constant that"), "{first}");
        assert_eq!(goal_of(text(shown)), first);
    }
}

/// A definition heads a chain too, unless it is written as a path or a module has its name. Each print reads back.
#[test]
fn a_definition_heads_a_chain_where_no_path_begins_with_it() {
    let rec = "pub record R : Type 1 where\n  pub f : Type 0\n\npub data P (A : Type 0) : Type 0 where\n\npub data U : Type 0 where\n\n\
               pub far : R\nfar = record { f = U }\n\npub near : R\nnear = far\n";
    for (line, shown) in [
        ("", "P own.f"),
        ("", "P near.f"),
        ("use app.Rec as near\n", "P (near).f"),
        ("use app.Rec\n", "P (Rec.far).f"),
    ] {
        let text = format!(
            "from app.Rec use R, P, near\n{line}\nown : R\nown = near\n\nt : {shown}\nt = ?h\n"
        );
        let files = [("app.Rec", rec)];
        let c = super::modules::run_as(&files, "app.Main", &text);
        let t = c.decls.iter().find(|d| d.name == "t").expect("declared");
        let goal = t.goals.first().unwrap_or_else(|| panic!("{:?}", t.errors));
        assert_eq!(goal.goal.as_ref().expect("a type").glued, shown);
    }
}

/// Where two long types are told apart, a chain's head counts as the variable that it is.
#[test]
fn the_first_difference_sees_a_variable_at_the_head_of_a_chain() {
    let long = "T x.m → ".repeat(40);
    let one = format!("(x : M) → {long}T x.n.a → ℕ");
    let other = format!("(x : M) → {long}T x.n.b → ℕ").replace('x', "y");
    let said = crate::report::where_they_differ("types", ("expected", &one), ("found", &other));
    assert!(
        said.contains("`x.n.a`") && said.contains("beneath the binder"),
        "{said}"
    );
}

/// A name of the prelude is printed bare, but in a declaration that binds its word: also in the lines for what antt made beside the declaration.
#[test]
fn a_name_of_the_prelude_is_whole_where_the_declaration_binds_its_word() {
    let text = "abbrev f : Prim.Dec (Prim.Unit {0})\nf = k\n  where\n    Dec : Type 0\n    Dec = Unit {0}\n    k : Prim.Dec (Unit {0})\n    k = yes tt\n";
    let c = antt_terms::with_large_stack(|stack| crate::session::check_file(text, stack));
    let k = (c.decls[0].auxiliary.iter()).find(|it| it.name.ends_with(".k"));
    assert_eq!(k.expect("listed").ty, "Prim.Dec (Unit {0})");
}

/// A probe's refusal that stands outside the probe says so: a name in it may mean another variable at the hole.
#[test]
fn a_probes_refusal_outside_it_says_whose_names_it_has() {
    for (term, outside) in [("A", false), ("x", true)] {
        let text = format!(
            "t : (A : Type 0) (x y : A) → Path A x y\nt A x y = λ i. let x : A = y in {{! {term} !}}\n"
        );
        let c = check_src(text, true);
        let shown = crate::report::goal_text(&c.decls[0].goals[0]);
        assert!(shown.contains("does not fit"), "{shown}");
        assert_eq!(shown.contains("outside the hole"), outside, "{shown}");
    }
}

/// In a record's declaration the line of an earlier field says which of its arguments are implicit.
#[test]
fn an_earlier_fields_line_names_its_implicit_arguments() {
    let text = "record C : Type 1 where\n  H : Type 0 → Type 0\n  one : {X : Type 0} → (x : X) → H X\n  two : H ?\n";
    let c = check_src(text.to_string(), true);
    let lines = c.decls[0].goals[0].context_text();
    assert!(lines.ends_with("→ H X  (implicit: {X})"), "{lines}");
}

/// A hole under a disjunction has one goal only if all that it shows reads alike in the branches, the computed type of a record's field too.
#[test]
fn branches_that_compute_otherwise_keep_their_goals() {
    let text = |index: &str| {
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pred : ℕ → ℕ\npred zero = zero\npred (suc n) = n\n\n\
             record R (P : ℕ → Type 0) (n : ℕ) : Type 0 where\n  f : P (pred n)\n\n\
             t : (a b : ℕ) (p : Path ℕ (suc a) (suc b)) (P : ℕ → Type 0) (i : 𝕀) → ℕ\n\
             t a b p P i = hcom 0 1 a [ i = 0 ∨ i = 1 ↦ j. let z : ℕ = {index} in let h : R P z → ℕ = λ r. ? in a ]\n"
        )
    };
    for (index, faces) in [
        ("p i", &["i = 0", "i = 1"][..]),
        ("suc a", &["i = 0 ∨ i = 1"]),
    ] {
        let c = check_src(text(index), true);
        let goals = &c.decls.last().expect("t").goals;
        let shown: Vec<_> = goals.iter().flat_map(|g| &g.cofibration).collect();
        assert_eq!(shown, faces);
    }
}

/// `g` keeps its place while `n` is taken apart, and its declared type spells `n` without depending on it. The case for `loop` waits for its faces, which hold holes.
#[test]
fn a_case_that_waits_for_its_faces_names_nothing_that_has_left() {
    let text = "data N : Type 0 where\n  z : N\n  s : N → N\n\ndata Fin : N → Type 0 where\n  fz : {n : N} → Fin (s n)\n\n\
        data S : Type 0 where\n  base : S\n  loop : (i : 𝕀) → S [ i = 0 ↦ base | i = 1 ↦ base ]\n\nabbrev first : N → N → N\nfirst a b = a\n\n\
        f : (n : N) (g : (i : 𝕀) → Fin (first (s z) n)) → S → N\nf z g x = z\nf (s z) g x = z\n\
        f (s (s k)) g base = first ? (f k g base)\nf (s (s k)) g (loop j) = first ? (f k g base)\n";
    let c = check_src(text.to_string(), true);
    let f = c.decls.last().expect("f");
    assert_eq!(
        (f.status, f.goals.len()),
        (Status::HasHoles, 2),
        "{:?}",
        f.errors
    );
}

/// The same `g` in a goal and in a refusal: the argument that its type spells is shown as the clause has it, and the type is read back in the hole's place.
#[test]
fn an_argument_that_was_taken_apart_is_shown_at_its_value() {
    const PRE: &str = "data N : Type 0 where\n  z : N\n  s : N → N\n\ndata Fin : N → Type 0 where\n  fz : {n : N} → Fin (s n)\n\nabbrev first : N → N → N\nfirst a b = a\n\n";
    let f = |text: String| {
        let c = check_src(format!("{PRE}{text}"), true);
        c.decls.into_iter().last().expect("f")
    };
    for (signature, left, lines) in [
        (
            "(n : N) (g : 𝕀 → Fin (first 1 n))",
            "z g = z\nf (s z) g = z\nf (s (s k)) g",
            "k : N; g : 𝕀 → Fin (first 1 (s (s k)))",
        ),
        (
            "(n m : N) (g : 𝕀 → Fin (first 1 (first n m)))",
            "z m g = z\nf (s k) z g = z\nf (s k) (s j) g",
            "k : N; j : N; g : 𝕀 → Fin (first 1 (first (s k) (s j)))",
        ),
        (
            "(p : N × N) (g : 𝕀 → Fin (first 1 p.0))",
            "(z , b) g = z\nf (s k , b) g",
            "k : N; g : 𝕀 → Fin (first 1 (s k)); b : N",
        ),
        (
            "(n m : N) (e : Id N n m) (g : 𝕀 → Fin (first 1 m))",
            "n m refl g",
            "n : N; g : 𝕀 → Fin (first 1 n); m : N",
        ),
        (
            "(n : N) (g : 𝕀 → Fin (first 1 n))",
            "z g = z\nf n g",
            "x : N; n : N; g : 𝕀 → Fin (first 1 n)",
        ),
    ] {
        let text = |body: &str| format!("f : {signature} → N\nf {left} = {body}\n");
        let holed = f(text("?"));
        let line = |e: &crate::report::Entry| {
            let ty = e.ty.as_ref().expect("a type");
            format!("{} : {}", e.name, ty.stated.as_ref().unwrap_or(&ty.glued))
        };
        let shown: Vec<String> = holed.goals[0].context.iter().map(line).collect();
        assert_eq!(shown.join("; "), lines);
        let (_, at_0) = (shown.iter())
            .find_map(|it| it.split_once(" → "))
            .expect("g's line");
        let pasted = f(text(&format!("let x : {at_0} = g 0 in z")));
        assert_eq!(pasted.status, Status::Admitted, "{:?}", pasted.errors);
    }
    // (with a hole or without, a refusal shows the value too, and the found type computed)
    for body in ["?", "z"] {
        let clauses = format!("f z g = {body}\nf (s k) g = let x : Fin 2 = g 0 in z\n");
        let refused = f(format!(
            "f : (n : N) (g : 𝕀 → Fin (first 1 n)) → N\n{clauses}"
        ));
        let said = refused.errors[0].words();
        assert!(said.contains("has type `Fin (first 1 (s k))`"), "{said}");
        assert!(said.contains("`Fin 1` (found)"), "{said}");
    }
}
