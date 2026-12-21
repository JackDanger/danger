// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `vin` and `vproj` are printed through a typed `let` where the text does not fix their V type, and so is an `hcom`
//! where antt synthesizes a type.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, check_file};

const PRE: &str = "\
abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
Fib A B f b = (a : A) × Prim.Path B (f a) b

abbrev Contr : (C : Type 0) → Type 0
Contr C = (c : C) × ((x : C) → Prim.Path C x c)

abbrev Eqv : (A B : Type 0) → Type 0
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))

data Box (A : Type 0) : A → Type 0 where
  box : (a : A) → Box A a

same : {T : Type 0} → T → T
same x = x

";

fn with<R: Send + 'static>(text: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = format!("{PRE}{text}");
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

/// What a definition's normal form reads. No type is expected of the whole there, so nothing gives `vin` its V type, and the type of the λ's
/// variable `g` is not fixed.
#[test]
fn each_is_printed_through_a_typed_let() {
    let shown = with(
        "abbrev un : (A B : Type 0) (e : Eqv A B) (i : 𝕀) → V i A B e → B
un A B e i g = vproj i g e

abbrev gl : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → V i A B e
gl A B e i a = vin i a (e.0 a)

-- a level parameter and a variable are spelled like the name that the `let` would have
abbrev gx {x} : (T : Type x) (A B : Type 0) (e : Eqv A B) (i : 𝕀) (x' : A) → V i A B e
gx T A B e i x' = vin i x' (e.0 x')
",
        |c| ["un", "gl", "gx"].map(|name| c.normal_form(name).unwrap_or_else(|_| panic!("{name}"))),
    );
    assert_eq!(
        shown,
        [
            "λ A B e. λ (i : 𝕀). λ g. vproj i (let x : V i A B e = g in x) e",
            "λ A B e. λ (i : 𝕀). λ a. let x : V i A B e = vin i a (e.0 a) in x",
            "λ T A B e. λ (i : 𝕀). λ x'. let x'' : V i A B e = vin i x' (e.0 x') in x''",
        ]
    );
}

/// As an argument the `let` stands in parentheses. What the goal prints is then put in the goal's place, and is that type.
#[test]
fn a_vin_that_is_an_argument_stands_in_parentheses() {
    let goal = "Box (V i A B e) (let x : V i A B e = vin i a (e.0 a) in x)";
    let (shown, refused) = with(
        &format!(
            "g : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → Box (V i A B e) (vin i a (e.0 a))
g A B e i a = ?

back : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → Box (V i A B e) (vin i a (e.0 a)) → {goal}
back A B e i a b = b
"
        ),
        |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let of = |name: &str| c.decls.iter().find(|d| d.name == name).expect("declared");
            let shown = of("g").goals[0].goal.as_ref().expect("a goal's type");
            (shown.glued.clone(), of("back").errors.len())
        },
    );
    assert_eq!((shown.as_str(), refused), (goal, 0));
}

/// Each is read, also where no type is expected of it, and converts with the short form that one writes.
#[test]
fn each_is_read_back() {
    let refused = with(
        "v1 : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → V i A B e
v1 A B e i a = same (let x : V i A B e = vin i a (e.0 a) in x)

v2 : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → Box (V i A B e) (vin i a (e.0 a))
  → Box (V i A B e) (let x : V i A B e = vin i a (e.0 a) in x)
v2 A B e i a b = b

w1 : (A B : Type 0) (e : Eqv A B) (i : 𝕀) → Box (V i A B e → B) (λ g. vproj i g e)
  → Box (V i A B e → B) (λ g. vproj i (let x : V i A B e = g in x) e)
w1 A B e i b = b
",
        |c| -> Vec<(String, Vec<EK>)> {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            for name in ["v1", "v2", "w1"] {
                assert!(c.decls.iter().any(|d| d.name == name), "{name}");
            }
            (c.decls.iter())
                .filter(|d| !d.errors.is_empty())
                .map(|d| {
                    (
                        d.name.clone(),
                        d.errors.iter().map(|e| e.kind.clone()).collect(),
                    )
                })
                .collect()
        },
    );
    assert_eq!(refused, []);
}

// ---- `fcoe` and `tcoe` ----

const MOVES: &str = "\
data U : Type 0 where
  u : U

";

/// The first error of each of `names`, as its kind and its words; `None` for one that is admitted.
fn refusals(text: &str, names: &'static [&'static str]) -> Vec<Option<(EK, String)>> {
    with(&format!("{MOVES}{text}"), move |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        (names.iter())
            .map(|name| {
                let d = c.decls.iter().find(|d| d.name == *name).expect(name);
                (d.errors.first()).map(|e| (e.kind.clone(), e.message.to_string()))
            })
            .collect()
    })
}

/// Each is read where it is written. `coe` at a data type with indices computes to the two. What `antt nf` prints of each of the three holds no
/// index in angle brackets, is admitted in the definition's place, and computes to the same.
#[test]
fn a_formal_and_a_total_coercion_are_read_and_their_prints_are_read_back() {
    const SIGNATURES: [&str; 3] = [
        "(A : Type 0) (a b : A) (p : Prim.Path A a b) → Box A a → Box A b",
        "(A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) → Box A a → Box B (coe 0 1 (i. P i) a)",
        "(A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) → Box A a → Box B (coe 0 1 (i. P i) a)",
    ];
    let normal_forms = |bodies: [String; 3]| {
        let text: String = (SIGNATURES.iter().zip(&bodies).enumerate())
            .map(|(k, (signature, body))| format!("d{k} : {signature}\nd{k} = {body}\n\n"))
            .collect();
        with(&text, |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            ["d0", "d1", "d2"].map(|name| {
                let d = c.decls.iter().find(|d| d.name == name).expect(name);
                assert!(d.errors.is_empty(), "{name}: {:?}", d.errors);
                c.normal_form(name).unwrap_or_else(|_| panic!("{name}"))
            })
        })
    };
    let written = normal_forms([
        "λ A a b p x. fcoe 0 1 (i. Box A (p i)) x".to_string(),
        "λ A B P a x. tcoe 0 1 (i. Box (P i)) x".to_string(),
        "λ A B P a x. coe 0 1 (i. Box (P i) (coe 0 i (j. P j) a)) x".to_string(),
    ]);
    assert_eq!(
        written[..2],
        [
            "λ A a b p x. fcoe 0 1 (i. Box A (p i)) x",
            // (nothing fixes the type of the λ's variable `x`)
            "λ A B P a x. tcoe 0 1 (i. Box (P i)) (let x' : Box (P 0) a = x in x')",
        ]
    );
    assert!(
        written[2].contains("fcoe 0 1 (") && written[2].contains("(tcoe 0 1 ("),
        "{}",
        written[2]
    );
    assert!(!written.iter().any(|nf| nf.contains('⟨')), "{written:?}");
    assert_eq!(normal_forms(written.clone()), written);
}

/// Where the text of what a `tcoe` moves fixes its type, no `let` is written: a goal prints the form as one writes it.
#[test]
fn a_total_coercion_of_a_variable_of_the_context_is_printed_as_one_writes_it() {
    let goal = "Box (Box B (coe 0 1 (i. P i) a)) (tcoe 0 1 (i. Box (P i)) x)";
    let shown = with(
        &format!(
            "g : (A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) (x : Box A a) → {goal}
g A B P a x = ?
"
        ),
        |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let g = c.decls.iter().find(|d| d.name == "g").expect("declared");
            g.goals[0]
                .goal
                .as_ref()
                .expect("a goal's type")
                .glued
                .clone()
        },
    );
    assert_eq!(shown, goal);
}

/// A data type with two indices, the second's type over the first: the second lands where it is coerced along its type at the first one's
/// filler, as the kernel has it. A subtype's element is moved as its base's.
#[test]
fn a_total_coercion_moves_each_index_along_its_type() {
    let refused = refusals(
        "data Two (A : Type 0) (F : A → Type 0) : (a : A) → F a → Type 0 where
  two : (a : A) (b : F a) → Two A F a b

m : (P : Prim.Path (Type 0) U U) (F : (i : 𝕀) → P i → Type 0) (a : P 0) (b : F 0 a) → Two (P 0) (F 0) a b
  → Two (P 1) (F 1) (coe 0 1 (i. P i) a) (coe 0 1 (i. F i (coe 0 i (j. P j) a)) b)
m P F a b x = tcoe 0 1 (i. Two (P i) (F i)) x

s : (A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) (y : Box A a) (x : Box A a [ 0 = 0 ↦ y ])
  → Box B (coe 0 1 (i. P i) a)
s A B P a y x = tcoe 0 1 (i. Box (P i)) x
",
        &["m", "s"],
    );
    assert_eq!(refused, [None, None]);
}

/// What the kernel would refuse, or its evaluator take on trust, is refused where it is written, in the author's terms.
#[test]
fn a_formal_or_total_coercion_that_does_not_fit_is_refused() {
    let refused = refusals(
        "f1 : U → U
f1 x = fcoe 0 1 (i. U) x

f2 : (A B : Type 0) (P : Prim.Path (Type 0) A B) (a : A) → Box A a → Box B (coe 0 1 (i. P i) a)
f2 A B P a x = fcoe 0 1 (i. Box (P i) (coe 0 i (j. P j) a)) x

f3 : (A : Type 0) → A → A
f3 A a = fcoe 0 1 (i. A) a

f4 : (A : Type 0) (a b : A) (p : Prim.Path A a b) → Box A b → Box A b
f4 A a b p x = fcoe 0 1 (i. Box A (p i)) x

f5 : (A : Type 0) (a : A) → Box A a → Box A a
f5 A a x = fcoe 0 1 (i. _) x

t1 : (A : Type 0) (a : A) → A
t1 A a = tcoe 0 1 (i. Box A) a

t2 : U → U
t2 x = tcoe 0 1 (i. U) x

t3 : (A : Type 0) (a : A) → Box A a → Box A a
t3 A a x = tcoe 0 1 (i. Box A a) x

t4 : (A B : Type 0) (a : A) → Box A a → U
t4 A B a x = tcoe 0 1 (i. Box B) x

t5 : (A : Type 0) (a : A) → Box A a
t5 A a = tcoe 0 1 (i. Box A) (same _)

t6 : (A : Type 0) (a : A) → Box A a → Box A a
t6 A a x = tcoe 0 1 (i. Box _) x

abbrev pick : {T : Type 1} → T → T
pick x = x

t7 : (A : Type 0) (a : A) → Box A a → Box A a
t7 A a x = tcoe 0 1 (i. pick _) x

data Q : U → Type 0 where
  q : (x : U) → Q x
  l : (x : U) (i : 𝕀) → Q x [ i = 0 ↦ coe 0 1 (z. Q x) (q x) | i = 1 ↦ q x ]

data R : U → Type 0 where
  r : (x : U) → R x
  m : (x : U) (i : 𝕀) → R x [ i = 0 ↦ tcoe 0 1 (z. R) (r x) | i = 1 ↦ r x ]
",
        &[
            "f1", "f2", "f3", "f4", "f5", "t1", "t2", "t3", "t4", "t5", "t6", "t7", "Q", "R",
        ],
    );
    let wanted = [
        (
            EK::ExpectedDataType,
            "an `fcoe` moves between the indices of a data type, and `U` has none",
        ),
        (
            EK::TypeMismatch,
            "an `fcoe` keeps the parameters of `Box` fixed, but this line is `Box (P i) (coe 0 i (j. P j) a)`, and with its parameters at `i = 0` it would be `",
        ),
        (
            EK::ExpectedDataType,
            "the line of an `fcoe` is a data type applied to its parameters and indices, but this is `A`",
        ),
        // (the mismatch of any term that is checked)
        (EK::TypeMismatch, ""),
        (
            EK::ExpectedDataType,
            "the line of an `fcoe` is a data type applied to its parameters and indices, but this line is not yet determined here",
        ),
        (
            EK::ExpectedDataType,
            "a `tcoe` moves an element of a data type that has indices, but this has type `A`",
        ),
        (EK::ExpectedDataType, "and `U`, the type of this, has none"),
        (
            EK::ExpectedDataType,
            "give its parameters alone; this line comes to `Box A a`",
        ),
        (
            EK::TypeMismatch,
            "what this `tcoe` moves has type `Box A a`, but the line begins at `Box B a`",
        ),
        (EK::ExpectedDataType, "has a type not yet determined here"),
        (
            EK::CannotInfer,
            "it is not yet determined here whether that is where the line begins",
        ),
        (
            EK::ExpectedDataType,
            "the line of this `tcoe` is `Box` applied to its parameters, but this line is not yet determined here",
        ),
        (EK::NotASignature, "`coe` is not among the forms of a face"),
        (EK::NotASignature, "`tcoe` is not among the forms of a face"),
    ];
    assert_eq!(refused.len(), wanted.len());
    let wrong: Vec<_> = (refused.iter().zip(wanted).enumerate())
        .filter(|(_, (found, (kind, words)))| {
            !(found.as_ref()).is_some_and(|(k, said)| k == kind && said.contains(words))
        })
        .map(|(k, (found, _))| (k, found))
        .collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// While it is open whether a parameter varies, a metavariable stands for the `fcoe`, and nothing computes with it. Nothing decides the blank
/// here: at `0` and at `1` it is no pattern. So the declaration is withheld for the blank, and nothing else is said of it.
#[test]
fn a_formal_coercion_waits_while_a_blank_stands_among_its_parameters() {
    let found = with(
        "data Ph (A : Type 0) (B : Type 0) : A → Type 0 where
  ph : (a : A) → Ph A B a

w : (A B : Type 0) (a b : A) (p : Prim.Path A a b) → Ph A B a → Ph A B b
w A B a b p x = fcoe 0 1 (i. Ph A _ (p i)) x
",
        |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let d = c.decls.iter().find(|d| d.name == "w").expect("w");
            let said: Vec<String> = d.errors.iter().map(|e| e.message.to_string()).collect();
            (d.status, said)
        },
    );
    assert_eq!(found, (crate::session::Status::Unsolved, Vec::new()));
}

/// The V type that is written is held to the term's own: so the form still tells two terms apart.
#[test]
fn another_v_type_than_the_terms_is_refused() {
    let kinds = with(
        "w2 : (A B : Type 0) (e e' : Eqv A B) (i : 𝕀) (g : V i A B e) → Box B (vproj i (let x : V i A B e' = g in x) e')
w2 A B e e' i g = ?
",
        |c| {
            let d = c.decls.iter().find(|d| d.name == "w2").expect("w2");
            d.errors.iter().map(|e| e.kind.clone()).collect::<Vec<_>>()
        },
    );
    assert_eq!(kinds, [EK::TypeMismatch]);
}

const STUCK: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

abbrev t : (p : Prim.Path ℕ zero zero) (i : 𝕀) → ℕ
t p i = pred (hcom 0 1 zero [ i = 0 ↦ j. p j | i = 1 ↦ j. zero ])
";

/// antt synthesizes the type of an `elim`'s scrutinee, and only checks a composition. So a composition that is stuck there is printed with
/// its type, and the print is read back as the same term.
#[test]
fn a_composition_that_is_a_scrutinee_is_printed_through_a_typed_let() {
    let shown = with(STUCK, |c| c.normal_form("t").expect("t"));
    assert_eq!(
        shown,
        "λ p. λ (i : 𝕀). elim (let x : ℕ = hcom 0 1 zero [ i = 0 ↦ j. p j | i = 1 ↦ j. zero ] in x) as (λ x. ℕ) [ zero ↦ zero | suc n ↦ n ]"
    );
    let pasted =
        format!("{STUCK}\nabbrev back : (p : Prim.Path ℕ zero zero) (i : 𝕀) → ℕ\nback = {shown}\n");
    let (errors, again) = with(&pasted, |c| {
        let back = c.decls.iter().find(|d| d.name == "back").expect("back");
        (back.errors.len(), c.normal_form("back").expect("back"))
    });
    assert_eq!((errors, again), (0, shown));
}

/// `AT` stands where the second argument of `pj` does. While that is read, `pj`'s implicit `A` and `x` are still open, and the coercion in
/// the type that is expected of it has computed to a composition at `A`.
const OPEN_TYPE: &str = "pj : {A : Type 0} {x : A} (P : (y : A) → Prim.Path A x y → Type 0) → P x (λ i. x)
  → (y : A) (e : Prim.Path A x y) → P y e → P y e
pj P d y e r = r

t : (T : Type 0) (a b : T) (e : Prim.Path T a b)
  (r : Prim.Path (Prim.Path T b b) (coe 0 1 (j. Prim.Path T (e j) (e j)) (λ i. a)) (λ i. b))
  → Prim.Path (Prim.Path T b b) (coe 0 1 (j. Prim.Path T (e j) (e j)) (λ i. a)) (λ i. b)
t T a b e r = pj (λ b e. Prim.Path (Prim.Path _ b b) (coe 0 1 (j. Prim.Path _ (e j) (e j)) (λ i. e 0)) (λ i. b)) AT b e r
";

/// A metavariable in a composition's type is shown, since a message's legend may speak of it. The type then stands in a `let`, and not
/// where the kernel's syntax has it, which antt does not read. What the refusal expected is put in the refused term's place as a
/// hole's type, and is read.
#[test]
fn a_composition_whose_type_holds_a_metavariable_is_printed_through_a_typed_let() {
    let said = with(&OPEN_TYPE.replace("AT", "(Type 0)"), |c| {
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.errors.len(), 1, "{:?}", t.errors);
        assert_eq!(t.errors[0].kind, EK::TypeMismatch);
        t.errors[0].message.to_string()
    });
    let expected = (said.split('`').nth(1)).unwrap_or_else(|| panic!("a quoted type: {said}"));
    let composition = "let x : ?0 T a b e r = hcom 0 1 (coe 0 1 (j. ?0 T a b e r) (?1 T a b e r)) [ i = 0 ↦ j. coe j 1 (j'. ?0 T a b e r) (?1 T a b e r) | i = 1 ↦ j. coe j 1 (j'. ?0 T a b e r) (?1 T a b e r) ] in x";
    assert!(expected.contains(composition), "{expected}");
    let pasted = OPEN_TYPE.replace("AT", &format!("(let hh : {expected} = ? in hh)"));
    with(&pasted, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        assert!(t.errors.is_empty(), "{:?}", t.errors);
        assert_eq!(t.goals.len(), 1);
    });
}

const COMPOSITE: &str = "abbrev C : (A : Type 0) (i : 𝕀) → Type 0
C A i = hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ]

abbrev mk : (A : Type 0) (i : 𝕀) (u : A) → C A i
mk A i u = ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u)

abbrev un : (A : Type 0) (i : 𝕀) → C A i → A
un A i c = cap c

abbrev both : (A : Type 0) (i : 𝕀) (u : A) → A
both A i u = un A i (mk A i u)
";

/// The normal forms of `names` in `text`; then each is pasted as the body of a copy of its definition, whose signature is `signatures`' entry: the
/// copies' errors, and their normal forms.
fn pasted<const N: usize>(
    text: &'static str,
    names: [&'static str; N],
    signatures: [&'static str; N],
) -> ([String; N], Vec<String>, [String; N]) {
    let shown = with(text, move |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert!(d.errors.is_empty(), "{}: {:?}", d.name, d.errors);
        }
        names.map(|name| c.normal_form(name).unwrap_or_else(|_| panic!("{name}")))
    });
    let mut again = text.to_string();
    for k in 0..N {
        again += &format!(
            "\nabbrev back{k} : {}\nback{k} = {}\n",
            signatures[k], shown[k]
        );
    }
    let (errors, back) = with(&again, move |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let errors = c.decls.iter().flat_map(|d| &d.errors);
        let back = std::array::from_fn(|k| {
            let name = format!("back{k}");
            c.normal_form(&name).unwrap_or_else(|_| panic!("{name}"))
        });
        (errors.map(|e| format!("{e:?}")).collect(), back)
    });
    (shown, errors, back)
}

/// An element of a composite type is written as a pair, and its cap is taken by `cap`. Each is read, printed so, and
/// read back as the same term. No type is expected of a normal form as a whole, so the composite type is written in a `let`.
#[test]
fn a_box_is_a_pair_and_a_cap_is_taken_by_cap() {
    let (shown, errors, back) = pasted(
        COMPOSITE,
        ["mk", "un", "both"],
        [
            "(A : Type 0) (i : 𝕀) (u : A) → C A i",
            "(A : Type 0) (i : 𝕀) → C A i → A",
            "(A : Type 0) (i : 𝕀) (u : A) → A",
        ],
    );
    assert_eq!(
        shown,
        [
            "λ A. λ (i : 𝕀). λ u. let x : hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ] = ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u) in x",
            "λ A. λ (i : 𝕀). λ c. cap (let x : hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ] = c in x)",
            "λ A. λ (i : 𝕀). λ u. coe 1 0 (z. A) u",
        ]
    );
    assert_eq!((errors, back), (Vec::new(), shown));
}

/// Where a text has a `cap` of its own, an item or a binder, the prelude's is written `Prim.cap`, and read so.
#[test]
fn a_cap_that_is_hidden_is_written_behind_prim() {
    const TEXT: &str = "abbrev C : (A : Type 0) (i : 𝕀) → Type 0
C A i = hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ]

abbrev cap : Type 1
cap = Type 0

abbrev un : (A : Type 0) (i : 𝕀) → C A i → A
un A i c = Prim.cap c
";
    const BOUND: &str = "abbrev C : (A : Type 0) (i : 𝕀) → Type 0
C A i = hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ]

abbrev un : (A : Type 0) (i : 𝕀) (cap : C A i) → A
un A i cap = Prim.cap cap
";
    let texts = [
        (TEXT, "(A : Type 0) (i : 𝕀) → C A i → A"),
        (BOUND, "(A : Type 0) (i : 𝕀) (cap : C A i) → A"),
    ];
    for (text, signature) in texts {
        let (shown, errors, back) = pasted(text, ["un"], [signature]);
        assert!(shown[0].contains("Prim.cap (let "), "{}", shown[0]);
        assert_eq!((errors, back), (Vec::new(), shown));
    }
}

/// What is refused, and as what.
#[test]
fn what_is_no_box_and_no_cap_is_refused() {
    let said = with(
        "abbrev C : (A : Type 0) (i : 𝕀) → Type 0
C A i = hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ]

three : (A : Type 0) (i : 𝕀) (u : A) → C A i
three A i u = (u, u, u)

apart : (A : Type 0) (i : 𝕀) (u v : A) → C A i
apart A i u v = ([ i = 0 ↦ u | i = 1 ↦ u ], v)

plain : (A : Type 0) (u : A) → A
plain A u = cap u
",
        |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            ["three", "apart", "plain"].map(|name| {
                let d = c.decls.iter().find(|d| d.name == name).expect("declared");
                (d.errors.iter().map(|e| e.kind.clone())).collect::<Vec<_>>()
            })
        },
    );
    assert_eq!(
        said,
        [
            vec![EK::TypeMismatch],
            vec![EK::BoundaryMismatch],
            vec![EK::TypeMismatch],
        ]
    );
}

/// Where the text fixes the composite type, nothing of it is written: a pair as an argument at a type that is written before it, and the cap of
/// a variable of the context. What the goals print is put in their place, and is that type.
#[test]
fn where_the_text_fixes_the_composite_type_no_let_is_written() {
    let goals = [
        "Box (hcom 0 1 A [ i = 0 ↦ z. A | i = 1 ↦ z. A ]) ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u)",
        "Box A (cap c)",
    ];
    let text = format!(
        "{COMPOSITE}
g0 : (A : Type 0) (i : 𝕀) (u : A) → Box (C A i) (mk A i u)
g0 A i u = ?

g1 : (A : Type 0) (i : 𝕀) (c : C A i) → Box A (un A i c)
g1 A i c = ?

back0 : (A : Type 0) (i : 𝕀) (u : A) → Box (C A i) (mk A i u) → {}
back0 A i u b = b

back1 : (A : Type 0) (i : 𝕀) (c : C A i) → Box A (un A i c) → {}
back1 A i c b = b
",
        goals[0], goals[1]
    );
    let (shown, refused) = with(&text, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let of = |name: &str| c.decls.iter().find(|d| d.name == name).expect("declared");
        let computed = |name: &str| {
            let goal = of(name).goals[0].goal.as_ref().expect("a goal's type");
            goal.normal.clone().unwrap_or_else(|| goal.glued.clone())
        };
        (
            ["g0", "g1"].map(computed),
            of("back0").errors.len() + of("back1").errors.len(),
        )
    });
    assert_eq!((shown, refused), (goals.map(str::to_string), 0));
}

/// A side is checked against its tube at the FAR end, and coerced back along it to meet the cap: here the tube is no constant line.
#[test]
fn a_side_lives_at_the_far_end_of_its_tube() {
    const TEXT: &str =
        "abbrev D : (A : Type 0) (P : (z : 𝕀) → Type 0 [ z = 0 ↦ A ]) (i : 𝕀) → Type 0
D A P i = hcom 0 1 A [ i = 0 ↦ z. P z ]

abbrev mk : (A : Type 0) (P : (z : 𝕀) → Type 0 [ z = 0 ↦ A ]) (i : 𝕀) (u : P 1) → D A P i
mk A P i u = ([ i = 0 ↦ u ], coe 1 0 (z. P z) u)
";
    let signature = "(A : Type 0) (P : (z : 𝕀) → Type 0 [ z = 0 ↦ A ]) (i : 𝕀) (u : P 1) → D A P i";
    let (shown, errors, back) = pasted(TEXT, ["mk"], [signature]);
    assert!(
        shown[0].ends_with("= ([ i = 0 ↦ u ], coe 1 0 (z. P z) u) in x"),
        "{}",
        shown[0]
    );
    assert_eq!((errors, back), (Vec::new(), shown));
}

/// A composite type with no face: the first component stands in a dead position. `[ ]` is what one writes there, and other text gets a note.
#[test]
fn with_no_face_the_first_component_is_passed_over() {
    const TEXT: &str = "abbrev E : (A : Type 0) → Type 0
E A = hcom 0 1 A [ ]

abbrev mk : (A : Type 0) (a : A) → E A
mk A a = ([ ], a)
";
    let (shown, errors, back) = pasted(TEXT, ["mk"], ["(A : Type 0) (a : A) → E A"]);
    assert_eq!(shown, ["λ A a. let x : hcom 0 1 A [ ] = ([ ], a) in x"]);
    assert_eq!((errors, back), (Vec::new(), shown));
    let notes = with(
        &format!("{TEXT}\nother : (A : Type 0) (a : A) → E A\nother A a = (a, a)\n"),
        |c| {
            let of = |name: &str| c.decls.iter().find(|d| d.name == name).expect("declared");
            assert!(of("other").errors.is_empty(), "{:?}", of("other").errors);
            [of("mk").notes.len(), of("other").notes.len()]
        },
    );
    assert_eq!(notes, [0, 1]);
}

/// `cap` takes an element of a subtype out of the subtype. And where the type of its argument is not yet determined, its refusal is one that
/// may wait: the λ below is checked again once the rest of the call has told its binder's type.
#[test]
fn cap_sees_through_a_subtype_and_waits_for_a_type() {
    let errors = with(
        &format!(
            "{COMPOSITE}
sub : (A : Type 0) (i : 𝕀) (c : C A i) (d : C A i [ i = 0 ↦ c ]) → A
sub A i c d = cap d

later : {{X Y : Type 0}} → (X → Y) → X → Y
later f x = f x

waits : (A : Type 0) (i : 𝕀) (c : C A i) → A
waits A i c = later (λ d. cap d) c
"
        ),
        |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let errors = c.decls.iter().flat_map(|d| &d.errors);
            errors.map(|e| format!("{e:?}")).collect::<Vec<_>>()
        },
    );
    assert_eq!(errors, Vec::<String>::new());
}

/// A pair too waits for its type: where that is not yet determined, the tuple's refusal is one that may wait, and once the rest of the call has told the
/// type, and it is a composite one, the pair is read as a box. If nothing tells it, the refusal stands. And a pair is read at a subtype of a composite type.
#[test]
fn a_pair_waits_for_a_composite_type_and_is_read_at_a_subtype_of_one() {
    let (errors, normal) = with(
        &format!(
            "{COMPOSITE}
after : {{X Y : Type 0}} → X → (X → Y) → Y
after x f = f x

abbrev waits : (A : Type 0) (i : 𝕀) (u : A) → A
waits A i u = after ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u) (λ (c : C A i). cap c)

never : (A : Type 0) (i : 𝕀) (u : A) → A
never A i u = after ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u) (λ c. cap c)

sub : (A : Type 0) (i : 𝕀) (u : A) → C A i [ i = 0 ↦ mk A i u ]
sub A i u = ([ i = 0 ↦ u | i = 1 ↦ u ], coe 1 0 (z. A) u)
"
        ),
        |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let errors = (c.decls.iter())
                .flat_map(|d| {
                    d.errors
                        .iter()
                        .map(|e| (d.name.clone(), e.words().into_owned()))
                })
                .collect::<Vec<_>>();
            (errors, c.normal_form("waits").expect("waits"))
        },
    );
    let [(name, words)] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(name, "never");
    assert!(
        words.contains("a tuple is checked against a type not yet determined here"),
        "{words}"
    );
    assert_eq!(normal, "λ A. λ (i : 𝕀). λ u. coe 1 0 (z. A) u");
}

/// Each side of a pair is read under its own face alone. Here the side on `j = 0` is a pair itself, at a composite type that is gone where `i = 0`
/// holds too: read there, it would be refused.
#[test]
fn a_side_is_read_under_its_own_face_alone() {
    const TEXT: &str = "abbrev C : (A : Type 0) (i : 𝕀) → Type 0
C A i = hcom 0 1 A [ i = 0 ↦ z. A ]

abbrev O : (A : Type 0) (i j : 𝕀) → Type 0
O A i j = hcom 0 1 (C A i) [ j = 0 ↦ z. C A i | i = 0 ↦ z. A ]

abbrev inner : (A : Type 0) (i : 𝕀) (u : A) → C A i
inner A i u = ([ i = 0 ↦ u ], coe 1 0 (z. A) u)

abbrev outer : (A : Type 0) (i j : 𝕀) (u : A) → O A i j
outer A i j u =
  ([ j = 0 ↦ ([ i = 0 ↦ u ], coe 1 0 (z. A) u) | i = 0 ↦ u ], coe 1 0 (z. C A i) (inner A i u))
";
    let signature = "(A : Type 0) (i j : 𝕀) (u : A) → O A i j";
    let (shown, errors, back) = pasted(TEXT, ["outer"], [signature]);
    assert_eq!((errors, back), (Vec::new(), shown));
}

/// The sides of a pair are compared where two faces hold. Here every side coerces back to the cap, since the tube's equivalence is constant, so that
/// comparison tells nothing; and a pair of types whose sides disagree would be a cast from `ℕ` to `ℕ → ℕ`, with which antt would compute before the
/// kernel has seen it (as `fixtures/surface/reject/cubical/SystemOfTypesBoundByLetIsNoCast.antt` does with a system).
#[test]
fn sides_that_disagree_are_refused() {
    let kinds = with(
        "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Eq (A : Type 0) (a : A) : A → Type 0 where
  rfl : Eq A a a

abbrev Path₁ : (A : Type 1) → A → A → Type 1
Path₁ A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Fib₁ : (A C : Type 1) (f : A → C) (c : C) → Type 1
Fib₁ A C f c = (a : A) × Path₁ C (f a) c

abbrev Contr₁ : (C : Type 1) → Type 1
Contr₁ C = (c : C) × ((x : C) → Path₁ C x c)

abbrev K : (U : Type 1) (t : U) (c : (b : U) → Contr₁ (Fib₁ (Type 0) U (λ x. t) b)) (i j : 𝕀) → Type 1
K U t c i j = hcom 1 0 U [ i = 0 ↦ z. V z (Type 0) U (λ x. t , c) | j = 0 ↦ z. V z (Type 0) U (λ x. t , c) ]

abbrev boom : (U : Type 1) (t : U) (c : (b : U) → Contr₁ (Fib₁ (Type 0) U (λ x. t) b)) → ℕ
boom U t c =
  let b : (i j : 𝕀) → K U t c i j = (λ i j. ([ i = 0 ↦ (ℕ → ℕ) | j = 0 ↦ ℕ ], coe 0 1 (z. U) t)) in
  let k : (i : 𝕀) → b i 0 = (λ i. zero) in
  let q : Eq ℕ (k 0 zero) zero = rfl in
  zero
",
        |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            for d in c.decls.iter().filter(|d| d.name != "boom") {
                assert!(d.errors.is_empty(), "{}: {:?}", d.name, d.errors);
            }
            let d = c.decls.iter().find(|d| d.name == "boom").expect("boom");
            d.errors.iter().map(|e| e.kind.clone()).collect::<Vec<_>>()
        },
    );
    assert_eq!(kinds, [EK::BoundaryMismatch]);
}

/// A pair that is read in two branches, in one of which its type has no face left: the first component is elaborated in the other, so nothing
/// is said of it.
#[test]
fn a_first_component_that_one_branch_passes_over_gets_no_note() {
    let notes = with(
        "abbrev C : (A : Type 0) (i : 𝕀) → Type 0
C A i = hcom 0 1 A [ i = 0 ↦ z. A ]

abbrev f : (A : Type 0) (i k : 𝕀) (u : A) → [ i = 1 ∨ k = 0 ] → C A i
f A i k u = ([ i = 0 ↦ u ], coe 1 0 (z. A) u)
",
        |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let d = c.decls.iter().find(|d| d.name == "f").expect("f");
            assert!(d.errors.is_empty(), "{:?}", d.errors);
            d.notes.clone()
        },
    );
    assert_eq!(notes, []);
}
