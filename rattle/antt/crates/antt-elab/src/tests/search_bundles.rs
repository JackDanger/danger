// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A lemma about a bundle, `… → Q R 𝓡 (𝓡.op a b)`, at a goal whose bundle is a constant, end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Status, check_file};

const PRE: &str = r#"record Ops (R : Type 0) : Type 0 where
  op : R → R → R

data Q (R : Type 0) (𝓡 : Ops R) (a : R) : Type 0 where
  mk : Q R 𝓡 a

qa : {R : Type 0} {𝓡 : Ops R} {a b : R} → Q R 𝓡 a → Q R 𝓡 b → Q R 𝓡 (𝓡.op a b)
qa p q = mk

data D : Type 0 where
  d e : D

data F (C : Type 0) : Type 0 where
  d1 e1 : F C

dop : D → D → D
dop d y = d
dop e y = y

fop : {C : Type 0} → F C → F C → F C
fop d1 y = d1
fop e1 y = y

D·ops : Ops D
D·ops = record { op = dop }

F·ops : {C : Type 0} → Ops (F C)
F·ops = record { op = fop }

abbrev D·lit : Ops D
D·lit = record { op = dop }

abbrev F·lit : {C : Type 0} → Ops (F C)
F·lit = record { op = fop }

abbrev plus : D → D → D
plus x y = D·ops.op x y

record Big (R : Type 0) : Type 0 where
  op : R → R → R
  e : R

abbrev small : {R : Type 0} → Big R → Ops R
small b = record { op = b.op }

Big·D : Big D
Big·D = record { op = dop; e = d }

abbrev plus2 : {C : Type 0} → F C → F C → F C
plus2 x y = F·ops.op x y
"#;

/// The status of `it`, which `text` declares, and the kind of its first error.
fn verdict(text: &str) -> (Status, Option<EK>) {
    let src = format!("{PRE}\n{text}\n");
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        (d.status, d.errors.first().map(|e| e.kind.clone()))
    })
}

/// `D·ops.op x y` is stuck on a constant that does not unfold here, as `b.op x y` is on a variable: the lemma's `𝓡.op a b` fits both.
#[test]
fn a_bundle_that_is_a_sealed_constant() {
    for text in [
        // (a variable, as it always was)
        "it : (R : Type 0) (b : Ops R) (x y : R) → Q R b x → Q R b y → Q R b (b.op x y)\nit R b x y p q = search qa",
        "it : (x y : D) → Q D D·ops x → Q D D·ops y → Q D D·ops (D·ops.op x y)\nit x y p q = search qa",
        // (a constant that takes an argument; and each behind an abbreviation)
        "it : {C : Type 0} (x y : F C) → Q (F C) F·ops x → Q (F C) F·ops y → Q (F C) F·ops (F·ops.op x y)\nit x y p q = search qa",
        "it : (x y : D) → Q D D·ops x → Q D D·ops y → Q D D·ops (plus x y)\nit x y p q = search qa",
        "it : {C : Type 0} (x y : F C) → Q (F C) F·ops x → Q (F C) F·ops y → Q (F C) F·ops (plus2 x y)\nit x y p q = search qa",
        // (a parent bundle made from a sealed one: the goal shows it for `𝓡`, and the conversion confirms that its `.op` is the sealed one's)
        "it : (x y : D) → Q D (small Big·D) x → Q D (small Big·D) y → Q D (small Big·D) (Big·D.op x y)\nit x y p q = search qa",
    ] {
        assert_eq!(verdict(text), (Status::Admitted, None), "{text}");
    }
}

/// A bundle that unfolds to a record value: `D·lit.op x y` has computed to `dop x y`, and the projection is gone. The goal shows the bundle as another argument: it is held to its
/// type and put into the lemma's conclusion, which is read once more.
#[test]
fn a_bundle_that_unfolds_and_that_the_goal_shows() {
    for text in [
        "it : (x y : D) → Q D D·lit x → Q D D·lit y → Q D D·lit (dop x y)\nit x y p q = search qa",
        "it : {C : Type 0} (x y : F C) → Q (F C) F·lit x → Q (F C) F·lit y → Q (F C) F·lit (fop x y)\nit x y p q = search qa",
    ] {
        assert_eq!(verdict(text), (Status::Admitted, None), "{text}");
    }
}

/// A lemma with a level parameter of its own: the level that the failed reading has noted is settled with the rest.
#[test]
fn a_bundle_that_unfolds_and_a_lemma_at_any_level() {
    let more = "record Ol {ℓ} (R : Type ℓ) : Type ℓ where\n  op : R → R → R\n\n\
                data Tl {ℓ} (R : Type ℓ) (𝓡 : Ol R) (a : R) : Type ℓ where\n  tk : Tl R 𝓡 a\n\n\
                tl {ℓ} : {R : Type ℓ} {𝓡 : Ol R} {a b : R} → Tl R 𝓡 a → Tl R 𝓡 b → Tl R 𝓡 (𝓡.op a b)\ntl p q = tk\n\n\
                abbrev Ol·lit : Ol D\nOl·lit = record { op = dop }\n";
    assert_eq!(
        verdict(&format!(
            "{more}\nit : (x y : D) → Tl D Ol·lit x → Tl D Ol·lit y → Tl D Ol·lit (dop x y)\nit x y p q = search tl"
        )),
        (Status::Admitted, None)
    );
    // (a field that computes to a type former, whose parts only the second reading finds)
    for former in ["×", "→"] {
        let text = format!(
            "{more}\nabbrev Ty : Ol (Type 0)\nTy = record {{ op = λ A B. A {former} B }}\n
it : (A B : Type 0) → Tl (Type 0) Ty A → Tl (Type 0) Ty B → Tl (Type 0) Ty (A {former} B)\nit A B p q = search tl"
        );
        assert_eq!(verdict(&text), (Status::Admitted, None), "{former}");
    }
}

/// What is noted is a candidate only: it may be of another type than the variable's, and the evaluator is given nothing ill typed. (Structural record types fit
/// unread. Guards against a panic where a record with no such field, or with a field that is no function, was projected and applied.)
#[test]
fn a_note_of_another_type_is_not_computed_with() {
    let more = "data T {A : Type 0} (u : A) (y : D) : Type 0 where\n  tk : T u y\n\nabbrev So : Type 0\nSo = record { op : D → D → D }\n\n\
                ta : (𝓡 : So) (a b : D) → T 𝓡 (𝓡.op a b)\nta 𝓡 a b = tk\n\nabbrev So·lit : So\nSo·lit = record { op = dop }\n\n\
                abbrev N·lit : record { n : D }\nN·lit = record { n = d }\n\nabbrev O·lit : record { op : D }\nO·lit = record { op = d }\n";
    // (the right type)
    assert_eq!(
        verdict(&format!(
            "{more}\nit : (x y : D) → T So·lit (dop x y)\nit x y = search ta"
        )),
        (Status::Admitted, None)
    );
    // (no field of that name; a field of that name that is no function)
    for bundle in ["N·lit", "O·lit"] {
        assert_eq!(
            verdict(&format!(
                "{more}\nit : (x y : D) → T {bundle} (dop x y)\nit x y = search ta"
            )),
            (Status::Rejected, Some(EK::NoProofFound)),
            "{bundle}"
        );
    }
}

/// So it is wherever the lemma shows the bundle, and for other tactics that have the matcher.
#[test]
fn a_bundle_that_unfolds_in_four_tactics() {
    let more = "record Row : Type 1 where\n  El : Type 0\n  op : El → El → El\n\nabbrev row : Row\nrow = record { El = D; op = dop }\n\n\
                axiom pick : {A : Type 0} → A → A → A\naxiom app : (R : Row) → R.El → R.El → R.El\naxiom Late : (A : Type 0) → A → Row → Type 0\n\
                abbrev At : (R : Row) → R.El → Type 0\nAt R x = F R.El\n\n\
                axiom app_op : (R : Row) (a b : R.El) → Path R.El (app R a (R.op a b)) b\n\
                axiom app_pick : (R : Row) (a b : R.El) → Path R.El (app R a (pick a b)) a\n\
                axiom late : (R : Row) (a b : R.El) → Late R.El (R.op a b) R\n\
                axiom at : (R : Row) (a b : R.El) → At R (pick a b)\n\n\
                abbrev Later : (R : Row) → R.El → Type 0\nLater R x = Late R.El x R\n\n\
                axiom later : (R : Row) (a b : R.El) → Later R (R.op a b)\n\
                axiom g : D → D\naxiom With {ℓ} : (D → D) → D → Ops D → D → Type ℓ\n\
                axiom with {ℓ} : (R : Ops D) (f : D → D) (a b : D) → With {ℓ} f (R.op a b) R (f a)\n";
    for (goal, proofs) in [
        (
            "Path D (app row x (dop x y)) y",
            &[
                "rw app_op",
                "simp app_op",
                "search app_op",
                "cc (app_op _ _ _)",
            ][..],
        ),
        (
            "Path D (app row x (pick x y)) x",
            &["rw app_pick", "simp app_pick", "search app_pick"],
        ),
        ("Late D (dop x y) row", &["search late", "search later"]),
        ("With {0} g (dop x y) D·lit (g x)", &["search with"]),
        ("At row (pick x y)", &["search at"]),
    ] {
        for proof in proofs {
            let text = format!("{more}\nit : (x y : D) → {goal}\nit x y = {proof}");
            assert_eq!(verdict(&text), (Status::Admitted, None), "{goal}: {proof}");
        }
    }
}

/// A lemma on a record that is made of a bundle's fields is not read again at each other such record: be the record named, written out, or made by a function.
#[test]
fn records_made_of_a_bundles_fields_are_told_apart_at_once() {
    let written = "record { El = R.El; own = λ x. T (R.own x); more = keep R }";
    let made = "mk_row R.El (λ x. T (R.own x)) (keep R)";
    for (row_is, other_is) in [(written, "V R"), (written, written), (made, "V R")] {
        let mut src = format!(
            "{PRE}\nrecord Row : Type 1 where\n  El : Type 0\n  own : El → D\n  more : El → El → D\n
abbrev mk_row : (A : Type 0) → (A → D) → (A → A → D) → Row\nmk_row A f g = record {{ El = A; own = f; more = g }}\n
axiom keep : (R : Row) → R.El → R.El → D\naxiom P : Row → Type 0\n
abbrev base : Row\nbase = record {{ El = D; own = λ x. x; more = λ x y. y }}\n\naxiom p0 : P base\n"
        );
        let (mut row, mut list) = ("base".to_string(), "p0".to_string());
        for k in 1..=8 {
            let at = |text: &str, t| (text.replace('T', t)).replace('V', &format!("v{k}"));
            let (t, u) = (format!("t{k}"), format!("u{k}"));
            src += &format!(
                "axiom {t} : D → D\naxiom {u} : D → D\n\nabbrev w{k} : Row → Row\nw{k} R = {}\n\nabbrev v{k} : Row → Row\nv{k} R = {}\n
axiom l{k} : (R : Row) → P R → P (w{k} R)\naxiom m{k} : (R : Row) → P R → P ({})\n",
                at(row_is, &t),
                at(row_is, &u),
                at(other_is, &u)
            );
            (row, list) = (format!("(w{k} {row})"), format!("m{k}, l{k}, {list}"));
        }
        src += &format!("\nit : P {row}\nit = search ({list}) depth 60\n");
        let (status, steps) = antt_terms::with_large_stack(move |_| {
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
            (d.status, d.steps.elaboration)
        });
        assert!(
            status == Status::Admitted && steps < 20_000,
            "{other_is}: {status:?} {steps}"
        );
    }
}

/// Still refused: another operation than the bundle's; and a bundle that nothing shows.
#[test]
fn what_a_bundle_that_unfolds_does_not_give() {
    for text in [
        "dop2 : D → D → D\ndop2 x y = y\n\nit : (x y : D) → Q D D·lit x → Q D D·lit y → Q D D·lit (dop2 x y)\nit x y p q = search qa",
        "axiom P : D → Type 0\naxiom pa : (𝓡 : Ops D) (a b : D) → P a → P b → P (𝓡.op a b)\n\nit : (x y : D) → P x → P y → P (dop x y)\nit x y p q = search pa",
    ] {
        assert_eq!(
            verdict(text),
            (Status::Rejected, Some(EK::NoProofFound)),
            "{text}"
        );
    }
}
