// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! All text that antt reads reaches the kernel: in an item, or, if it is dropped, in a question of its own.
//!
//! **How a test here sees it.** Under a [`TheDoorLies`], [`KERNEL_ONLY_FACE`] is text that only the kernel refuses.

use super::{
    HONEST_AND_LIAR, KERNEL_ONLY_FACE, KERNEL_ONLY_PRE, KERNELS_KIND, KERNELS_WORDS, TheDoorLies,
};
use crate::session::check_file;
use crate::session::hooks::ASKED;

/// The faces of the honest twin: the `vin` in the second face is a right one.
const HONEST_FACE: &str = "i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (e.0 a)) true";

fn prelude() -> String {
    format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true false : Bool\n\n{KERNEL_ONLY_PRE}\
         abbrev ign : {{X : Type 0}} → ((i : 𝕀) → [ i = 0 ] → Bool) → X → X\nign p x = x\n\
         abbrev ignY : {{A X : Type 0}} → A → ((i : 𝕀) → [ i = 0 ] → Bool) → X → X\nignY y p x = x\n\
         abbrev later : {{A R : Type 0}} → (A → R) → A → R\nlater k a = k a\n\
         record One : Type 0 where\n\
         abbrev ignU : {{X : Type 0}} → One → ((i : 𝕀) → [ i = 0 ] → Bool) → X → X\nignU u p x = x\n\
         data F : ℕ → Type 0 where\n  mkF : (n : ℕ) → F n\n\
         abbrev apF : (F zero → ℕ) → ℕ\napF g = g (mkF zero)\n\
         infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\
         infix 4 ◌≡◌\nabbrev ◌≡◌ {{ℓ}} : {{A : Type ℓ}} → A → A → Type ℓ\n\
         ◌≡◌ {{A = A}} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\
         abbrev refl {{ℓ}} : {{A : Type ℓ}} {{x : A}} → x ≡ x\nrefl {{x = x}} = λ _. x\n\
         abbrev ap {{ℓ ℓ'}} : {{A : Type ℓ}} {{B : Type ℓ'}} (f : A → B) {{x y : A}} → x ≡ y → f x ≡ f y\nap f p = λ i. f (p i)\n\
         abbrev +-zero : (n : ℕ) → n + zero ≡ n\n+-zero zero = refl\n+-zero (suc n) = ap suc (+-zero n)\n\
         data P : ℕ → Type 0 where\n  mkP : (n : ℕ) → P n\n"
    )
}

/// A first error's kind and words.
type Said = Option<(crate::elab::error::ElabErrorKind, String)>;
/// The kernel's answers about dropped text from that byte on, since the last call.
fn answers_from(at: usize) -> Vec<&'static str> {
    let these = |it: &crate::session::hooks::Asked| {
        it.about == antt_tree::made::About::Dropped && it.at as usize >= at
    };
    ASKED
        .take()
        .into_iter()
        .filter(these)
        .map(|it| it.answer)
        .collect()
}

/// The first error of the prelude with `text` after it, while the door lies, and what the kernel answered about the dropped text of `text`.
fn under_the_lie(text: String) -> (Said, Vec<&'static str>) {
    antt_terms::with_large_stack(move |_| {
        let _lies = TheDoorLies::here();
        let pre = prelude();
        let alone = check_file(&pre, antt_terms::StackBudget::UNLIMITED);
        assert!(alone.accepted() && !alone.decls.is_empty(), "the prelude");
        ASKED.take();
        let c = check_file(&format!("{pre}{text}"), antt_terms::StackBudget::UNLIMITED);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(
            c.decls.len() > alone.decls.len(),
            "the text's declarations are missing"
        );
        let said = (c.decls.iter())
            .find_map(|d| d.errors.first())
            .map(|e| (e.kind.clone(), e.message.finding()));
        (said, answers_from(pre.len()))
    })
}

/// At each kind of place the honest text is admitted, and the kernel refuses the bad text: in the item that holds it, or in a question.
#[test]
fn the_kernel_refuses_text_that_the_elaboration_takes() {
    // (the place, whether the text is in no item, the declaration around the faces)
    type Place = (&'static str, bool, fn(&str) -> String);
    let places: [Place; 16] = [
        // (`b`'s type names `j` and `p`: read back against the wrong level, it would not type)
        (
            "an annotation that names an entry whose type names others",
            false,
            |faces| {
                format!(
                    "abbrev G : 𝕀 → ℕ → Type 0\nG i n = F n\nabbrev useG : (i : 𝕀) (n : ℕ) → G i n → ℕ\nuseG i n g = zero\n\
                 abbrev da : (j : 𝕀) (unused : Bool) (p : (i : 𝕀) → ℕ) (b : G j (p j)) → F zero → ℕ\n\
                 da = λ j unused p b. λ (x : F (ign (λ i. [ {faces} ]) (useG j (p j) b))). zero\n"
                )
            },
        ),
        // (the annotation names `n` alone, `m` is needed through `n`'s definition, and `G2 n` is a type only because `n` is `zero`)
        (
            "an annotation that fits only through the values of lets",
            false,
            |faces| {
                format!(
                    "abbrev G2 : (k : ℕ) → F k → Type 0\nG2 k g = F zero\n\
                 abbrev dl : F zero → ℕ\n\
                 dl = let m : ℕ = zero in let n : ℕ = m in λ (x : G2 n (ign (λ i. [ {faces} ]) (mkF zero))). zero\n"
                )
            },
        ),
        // (`y`'s type is open until `later`'s last argument has been elaborated)
        (
            "an annotation that names an entry whose type is solved later",
            false,
            |faces| {
                format!(
                    "abbrev late : ℕ\nlate = later (λ y. apF (λ (x : F (ignY y (λ i. [ {faces} ]) zero)). zero)) zero\n"
                )
            },
        ),
        ("an annotation beneath a dimension", false, |faces| {
            format!(
                "abbrev q : (j : 𝕀) → F zero → ℕ\nq = λ j. λ (x : F (ign (λ i. [ {faces} ]) zero)). zero\n"
            )
        }),
        ("an annotation under an assumed face", false, |faces| {
            format!(
                "abbrev p : (i : 𝕀) → [ i = 0 ] → ℕ\np = λ i. [ i = 0 ↦ apF (λ (x : F (ign (λ i. [ {faces} ]) zero)). zero) ]\n"
            )
        }),
        ("a typed λ binder's annotation", false, |faces| {
            format!("abbrev f : F zero → ℕ\nf = λ (x : F (ign (λ i. [ {faces} ]) zero)). zero\n")
        }),
        // (a blank at a type with one element is given that element only at the declaration's end)
        ("an annotation in which something is open", false, |faces| {
            format!("abbrev f : F zero → ℕ\nf = λ (x : F (ignU _ (λ i. [ {faces} ]) zero)). zero\n")
        }),
        ("an annotation in a data type's field", true, |faces| {
            format!(
                "data D : Type 0 where\n  d : P (apF (λ (x : F (ign (λ i. [ {faces} ]) zero)). zero)) → D\n"
            )
        }),
        ("an annotation in a record's field", true, |faces| {
            format!(
                "record R : Type 0 where\n  r : P (apF (λ (x : F (ign (λ i. [ {faces} ]) zero)). zero))\n"
            )
        }),
        ("a where helper's signature", false, |faces| {
            format!(
                "abbrev f : ℕ → ℕ\nf n = go (mkF zero) where\n  go : F (ign (λ i. [ {faces} ]) zero) → ℕ\n  go x = zero\n"
            )
        }),
        ("a later member's parameter type", true, |faces| {
            format!(
                "mutual\n  data T1 (x : F zero) : Type 0 where\n    c1 : T2 x → T1 x\n  \
                 data T2 (x : F (ign (λ i. [ {faces} ]) zero)) : Type 0 where\n    c2 : T2 x\n"
            )
        }),
        ("an entry of rw's list that is not applied", true, |faces| {
            format!(
                "abbrev s : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k\n\
                 s f k = rw (+-zero, ign (λ i. [ {faces} ]) zero) refl\n"
            )
        }),
        (
            "an entry of simp's list that is not applied",
            true,
            |faces| {
                format!(
                    "abbrev s : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k\n\
                 s f k = simp (+-zero, ign (λ i. [ {faces} ]) zero) refl\n"
                )
            },
        ),
        (
            "an annotation that calls the function being declared",
            false,
            |faces| {
                format!(
                    "z : ℕ → ℕ\nz zero = zero\n\
                     z (suc n) = later (λ (x : F (ign (λ i. [ {faces} ]) (z n))). zero) (mkF (z n))\n"
                )
            },
        ),
        (
            "an annotation in a member of a mutual function block",
            false,
            |faces| {
                format!(
                    "mutual\n  data T : Type 0 where\n    tl : T\n    tn : U → T\n  data U : Type 0 where\n    ul : U\n    un : T → U\n\
                     mutual\n  f : T → ℕ\n  f tl = apF (λ (x : F (ign (λ i. [ {faces} ]) zero)). zero)\n  f (tn u) = g u\n  \
                     g : U → ℕ\n  g ul = zero\n  g (un w) = f w\n"
                )
            },
        ),
        // (spec §4.14: `mkF zero` is an `F (dbl zero)` only where `dbl` unfolds)
        (
            "an annotation that is a type only under the symbol of an unfolding line",
            false,
            |faces| {
                format!(
                    "dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\
                     abbrev G3 : (k : ℕ) → F k → Type 0\nG3 k g = F zero\n\
                     mod _ (n : ℕ) where\n  abbrev du : (b : Bool) → F zero → F zero → ℕ\n  unfolding dbl\n  \
                     du = let y : F (dbl zero) = mkF zero in \
                     λ b. λ (x : G3 (dbl zero) (ign (λ i. [ {faces} ]) y)). λ (z : G3 (dbl zero) y). zero\n"
                )
            },
        ),
    ];
    // (every place is tried, and all that fail are told together)
    let mut wrong = Vec::new();
    for (place, dropped, text) in places {
        let (said, answers) = under_the_lie(text(HONEST_FACE));
        if said.is_some() || dropped && answers.is_empty() || answers.iter().any(|a| *a != "holds")
        {
            wrong.push(format!("{place}, honest: {said:?}; {answers:?}"));
        }
        let (said, answers) = under_the_lie(text(KERNEL_ONLY_FACE));
        // (the kernel's call names the part of its own statement first, which is left out)
        let as_it_should = (said.as_ref()).is_some_and(|(kind, said)| {
            *kind == KERNELS_KIND && said.contains(KERNELS_WORDS) && !said.contains("judge:")
        });
        if !as_it_should || answers.contains(&"refused") != dropped {
            wrong.push(format!("{place}, bad: {said:?}; {answers:?}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// The text with `honest ℕ Bool` for the `Bool` of its annotation; of a group, for the first binder's domain too.
fn lying(text: &str) -> String {
    if text.contains("(b x : Bool)") {
        return text.replace("Bool", "honest ℕ Bool");
    }
    let at = text.rfind(": Bool").expect("an annotation") + 2;
    format!("{}honest ℕ Bool{}", &text[..at], &text[at + 4..])
}

/// In a body the kernel itself holds a typed λ binder's annotation to the function's domain. The annotation stays in the
/// term, `λ x. let _ : A = x in b`, so the kernel refuses the item if it is handed another: the `let`'s variable has the domain for its type. So too for a
/// pattern with its type, `λ p. let _ : A = p in …`.
#[test]
fn the_kernel_holds_an_annotation_in_a_body_to_the_domain() {
    const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true false : Bool\n\n\
                       abbrev app : (ℕ → ℕ) → ℕ → ℕ\napp f a = f a\n\n";
    // (a place; its text; and, for a pattern with its type, the annotation and the domain as they are printed)
    type Row = (&'static str, &'static str, Option<[&'static str; 2]>);
    let patterns: [Row; 5] = [
        (
            "a tuple pattern in a definition's body",
            "b4 : ℕ × ℕ → ℕ\nb4 = λ ((x , y) : Bool × ℕ). y\n",
            Some(["Bool × ℕ", "ℕ × ℕ"]),
        ),
        (
            "a record's pattern in a definition's body",
            "b4 : record { a : ℕ } → ℕ\nb4 = λ (record { a = x } : record { a : Bool }). zero\n",
            Some(["record {a : Bool}", "record {a : ℕ}"]),
        ),
        (
            "a tuple pattern in an argument",
            "abbrev app2 : (ℕ × ℕ → ℕ) → ℕ\napp2 f = f (zero , zero)\n\nb4 : ℕ\nb4 = app2 (λ ((x , y) : Bool × ℕ). y)\n",
            Some(["Bool × ℕ", "ℕ × ℕ"]),
        ),
        (
            "a tuple pattern as the second binder",
            "b4 : ℕ → ℕ × ℕ → ℕ\nb4 = λ n ((x , y) : Bool × ℕ). y\n",
            Some(["Bool × ℕ", "ℕ × ℕ"]),
        ),
        (
            "a tuple pattern in a clause's right-hand side",
            "b4 : ℕ → ℕ × ℕ → ℕ\nb4 zero = λ ((x , y) : Bool × ℕ). y\nb4 (suc n) = λ x. n\n",
            Some(["Bool × ℕ", "ℕ × ℕ"]),
        ),
    ];
    let places = [
        ("a definition's body", "b4 : ℕ → ℕ\nb4 = λ (x : Bool). x\n"),
        ("an argument", "b4 : ℕ\nb4 = app (λ (x : Bool). x) zero\n"),
        (
            "a clause's right-hand side",
            "b4 : ℕ → ℕ → ℕ\nb4 zero = λ (x : Bool). x\nb4 (suc n) = λ x. x\n",
        ),
        (
            "the second binder of a group",
            "b4 : Bool → ℕ → ℕ\nb4 = λ (b x : Bool). x\n",
        ),
        (
            "a case of an elim",
            "b4 : ℕ → ℕ → ℕ\nb4 n = elim n as (λ _. ℕ → ℕ) [ zero ↦ λ (x : Bool). x | suc k ↦ λ x. x ]\n",
        ),
        (
            "a where-bound function's body",
            "b4 : ℕ → ℕ\nb4 n = go n\n  where\n    go : ℕ → ℕ\n    go = λ (x : Bool). x\n",
        ),
    ];
    let mut wrong = Vec::new();
    let named = places.map(|(place, text)| (place, text, None));
    for (place, text, printed) in named.into_iter().chain(patterns) {
        let [ann, dom] = printed.unwrap_or(["Bool", "ℕ"]);
        let (src, lie) = (
            format!("{PRE}{text}"),
            format!("{HONEST_AND_LIAR}{PRE}{}", lying(text)),
        );
        let (plain, planted, answers) = antt_terms::with_large_stack(move |_| {
            let first = |src: &str| {
                let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
                let d = c.decls.iter().find(|d| d.name == "b4").expect("declared");
                (d.errors.first()).map(|e| (e.kind.clone(), e.message.to_string()))
            };
            let plain = first(&src);
            assert_eq!(first(&lie), None, "{lie}");
            let _lies = TheDoorLies::here();
            ASKED.take();
            (plain, first(&lie), answers_from(0))
        });
        // (as it is, the elaborator refuses the text, at the annotation)
        let by_the_elaborator = plain.as_ref().is_some_and(|(kind, said)| {
            *kind == crate::elab::error::ElabErrorKind::TypeMismatch
                && said.starts_with(&format!("this binder is annotated `{ann}` but the function's domain at this binder is `{dom}`"))
        });
        let by_the_kernel = planted.as_ref().is_some_and(|(kind, said)| {
            let mismatch = antt_terms::ErrorKind::TypeMismatch;
            *kind == crate::elab::error::ElabErrorKind::KernelRejected(mismatch)
                && said.contains(&format!("has type `{dom}` but is expected to have type `"))
                && said.contains("liar")
        });
        // (so it is no question that refuses)
        let every_question_holds = answers.iter().all(|a| *a == "holds");
        if !by_the_elaborator || !by_the_kernel || !every_question_holds {
            wrong.push(format!("{place}: {plain:?}; {planted:?}; {answers:?}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// In a declared type the annotation is dropped, and the kernel's separate question holds it to the function's domain (s4 §4.16).
/// The question is whether `(x : domain) → let _ : annotation = x in annotation` is a type, which the kernel refuses if it is handed another annotation.
#[test]
fn the_kernels_question_holds_an_annotation_in_a_declared_type_to_the_domain() {
    const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true false : Bool\n\n\
                       abbrev ap : (ℕ → Type 0) → ℕ → Type 0\nap F a = F a\n\n";
    let places = [
        (
            "a signature",
            "t : ap (λ (x : Bool). ℕ) zero → ℕ\nt = λ x. x\n",
        ),
        (
            "the second binder of a group in a signature",
            "t : (ap2 : (Bool → ℕ → Type 0) → Type 0) → ap2 (λ (b x : Bool). ℕ) → ℕ\nt = λ f x. zero\n",
        ),
        (
            "a tuple pattern's type in a signature",
            "abbrev ap3 : (ℕ × ℕ → Type 0) → Type 0\nap3 F = F (zero , zero)\n\nt : ap3 (λ ((x , y) : Bool × ℕ). ℕ) → ℕ\nt = λ x. x\n",
        ),
        (
            "a where-bound function's signature",
            "t : ℕ → ℕ\nt n = go n\n  where\n    go : ap (λ (x : Bool). ℕ) zero → ℕ\n    go x = x\n",
        ),
        (
            "a constructor's field",
            "data t : Type 0 where\n  c : ap (λ (x : Bool). ℕ) zero → t\n",
        ),
        (
            "a record's field",
            "record t : Type 0 where\n  f : ap (λ (x : Bool). ℕ) zero\n",
        ),
        (
            "a shared parameter",
            "mod _ (p : ap (λ (x : Bool). ℕ) zero) where\n  t : ℕ\n  t = p\n",
        ),
    ];
    let mut wrong = Vec::new();
    for (place, text) in places {
        let (src, lie) = (
            format!("{PRE}{text}"),
            format!("{HONEST_AND_LIAR}{PRE}{}", lying(text)),
        );
        let (plain, planted, answers) = antt_terms::with_large_stack(move |_| {
            let first = |src: &str| {
                let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
                let d = c.decls.iter().find(|d| d.name == "t").expect("declared");
                (d.errors.first()).map(|e| (e.kind.clone(), e.message.to_string()))
            };
            let plain = first(&src);
            assert_eq!(first(&lie), None, "{lie}");
            let _lies = TheDoorLies::here();
            ASKED.take();
            (plain, first(&lie), answers_from(0))
        });
        // (as it is, the elaborator refuses the text, at the annotation)
        let by_the_elaborator = plain.as_ref().is_some_and(|(kind, said)| {
            *kind == crate::elab::error::ElabErrorKind::TypeMismatch
                && said.starts_with("this binder is annotated `")
        });
        let by_the_kernel = planted.as_ref().is_some_and(|(kind, _)| {
            let mismatch = antt_terms::ErrorKind::TypeMismatch;
            *kind == crate::elab::error::ElabErrorKind::KernelRejected(mismatch)
        });
        // (and it is the question about the annotation that refuses)
        let the_question_refuses = answers.contains(&"refused");
        if !by_the_elaborator || !by_the_kernel || !the_question_refuses {
            wrong.push(format!("{place}: {plain:?}; {planted:?}; {answers:?}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// What an annotation in a body is kept as, and where none is kept (spec §4.4). The kernel's items are told apart by what they mention: `K Mark` computes to `ℕ`,
/// so `Mark` stands in an item only if the annotation's own text does.
#[test]
fn an_annotation_is_kept_in_a_body_and_in_no_declared_type() {
    const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Mark : Type 0 where\n  mark : Mark\n\n\
                       abbrev K : Type 0 → Type 0\nK _ = ℕ\n\nabbrev ap : (ℕ → Type 0) → ℕ → Type 0\nap F a = F a\n\n\
                       abbrev app : (ℕ → ℕ) → ℕ → ℕ\napp f a = f a\n\n";
    let texts = [
        ("a body", true, "t : ℕ → ℕ\nt = λ (x : K Mark). x\n"),
        (
            "a tuple pattern's type in a body",
            true,
            "t : ℕ × ℕ → ℕ\nt = λ ((x , y) : K Mark × ℕ). x\n",
        ),
        (
            "a record's pattern's type in a body",
            true,
            "t : record { a : ℕ } → ℕ\nt = λ (record { a = x } : record { a : K Mark }). x\n",
        ),
        (
            "a tuple pattern's type in a declared type",
            false,
            "abbrev ap2 : (ℕ × ℕ → Type 0) → ℕ × ℕ → Type 0\nap2 F a = F a\n\nt : ap2 (λ ((x , y) : K Mark × ℕ). ℕ) (zero , zero)\nt = zero\n",
        ),
        (
            "an argument in a clause",
            true,
            "t : ℕ → ℕ\nt n = app (λ (x : K Mark). x) n\n",
        ),
        (
            "a let's written type in a body",
            true,
            "t : ℕ\nt = let T : Type 0 = ap (λ (x : K Mark). ℕ) zero in zero\n",
        ),
        (
            "a signature",
            false,
            "t : ap (λ (x : K Mark). ℕ) zero → ℕ\nt = λ x. x\n",
        ),
        (
            "a where-bound function's signature",
            false,
            "t : ℕ → ℕ\nt n = go n\n  where\n    go : ap (λ (x : K Mark). ℕ) zero → ℕ\n    go x = x\n",
        ),
        (
            "a constructor's field",
            false,
            "data t : Type 0 where\n  c : ap (λ (x : K Mark). ℕ) zero → t\n",
        ),
        (
            "a record's field",
            false,
            "record t : Type 0 where\n  f : ap (λ (x : K Mark). ℕ) zero\n",
        ),
        (
            "a shared parameter",
            false,
            "mod _ (p : ap (λ (x : K Mark). ℕ) zero) where\n  t : ℕ\n  t = p\n",
        ),
    ];
    let mut wrong = Vec::new();
    for (place, kept, text) in texts {
        let src = format!("{PRE}{text}");
        let (errors, mentions) = antt_terms::with_large_stack(move |_| {
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let at = c
                .decls
                .iter()
                .position(|d| d.name == "t")
                .expect("declared");
            let errors: Vec<String> = (c.decls[at].errors.iter())
                .map(|e| e.message.to_string())
                .collect();
            let view = crate::report::kernel_views(&c).swap_remove(at);
            let names = view.map_or_else(Vec::new, |v| v.depends_on);
            (errors, names.iter().any(|n| n.ends_with("Mark")))
        });
        if !errors.is_empty() || mentions != kept {
            wrong.push(format!(
                "{place}: mentions the mark: {mentions}; {errors:?}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// A goal does not show the `let` that keeps an annotation. Under `λ (x : A).` its context lists `x` and no entry for the `let`. A term that holds such
/// a λ, here the value of a written `let`, is printed as it was written. Put in the hole's place, that print is admitted.
#[test]
fn a_kept_annotation_is_shown_on_its_binder_and_nowhere_else() {
    const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let check = |text: &str| {
        let src = format!("{PRE}{text}");
        antt_terms::with_large_stack(move |stack| {
            let options = crate::session::CheckOptions {
                allow_holes: true,
                ..crate::session::CheckOptions::on(stack)
            };
            crate::session::check_file_with(&src, options)
        })
    };
    let c = check(
        "t : ℕ → ℕ → ℕ → ℕ\nt n = let g : ℕ → ℕ → ℕ = λ (y : ℕ) x. suc x in λ (a b : ℕ). ?\n",
    );
    let t = c.decls.iter().find(|d| d.name == "t").expect("declared");
    assert!(t.errors.is_empty(), "{:?}", t.errors);
    let context: Vec<(String, Option<String>)> = (t.goals[0].context.iter())
        .map(|e| (e.name.clone(), e.value.as_ref().map(|v| v.glued.clone())))
        .collect();
    let written = "λ (y : ℕ) x. suc x";
    let entry = |name: &str, value: Option<&str>| (name.to_string(), value.map(str::to_string));
    assert_eq!(
        context,
        [
            entry("n", None),
            entry("g", Some(written)),
            entry("a", None),
            entry("b", None)
        ]
    );
    let c = check(&format!("t : ℕ → ℕ → ℕ\nt = {written}\n"));
    let t = c.decls.iter().find(|d| d.name == "t").expect("declared");
    assert_eq!(t.status, crate::session::Status::Admitted, "{:?}", t.errors);
}

/// A record's kernel steps are the sum over its kernel tasks: its admission, and the
/// task that is asked about dropped text. With one task the sum is the largest task; with two it is more.
#[test]
fn a_records_kernel_steps_hold_each_of_its_kernel_tasks() {
    let steps_of = |field: &str| {
        let text = format!("{}record R : Type 0 where\n  r : {field}\n", prelude());
        antt_terms::with_large_stack(move |_| {
            let c = check_file(&text, antt_terms::StackBudget::UNLIMITED);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let r = c.decls.iter().find(|d| d.name == "R").expect("R");
            assert!(r.errors.is_empty(), "{:?}", r.errors);
            (r.steps.kernel, r.steps.largest_task.kernel)
        })
    };
    let plain = steps_of("(n : ℕ) → P n");
    assert!(plain.0 > 0 && plain.0 == plain.1, "{plain:?}");
    let with_an_annotation = steps_of("P (apF (λ (x : F zero). zero))");
    assert!(
        with_an_annotation.0 > with_an_annotation.1,
        "{with_an_annotation:?}"
    );
}

/// Nothing is owed where no kernel task follows: a function with a hole in its text is never admitted with its body.
#[test]
fn with_a_hole_in_the_text_nothing_is_owed() {
    let text = format!(
        "abbrev f : ℕ → ℕ\nf n = go (mkF zero) ? where\n  go : F (ign (λ i. [ {HONEST_FACE} ]) zero) → ℕ → ℕ\n  go x k = k\n"
    );
    let (_, answers) = under_the_lie(text);
    assert_eq!(answers, [""; 0]);
}

/// A probe's contents are judged in a run of their own, where they are ordinary text (spec §4.7). What they drop is owed and asked about
/// in that run like any other: the guard has nothing to refuse, in the declaration's own run or in the probe's.
#[test]
fn a_probe_that_drops_text_is_no_internal_error() {
    for text in [
        format!(
            "record R : Type 0 where\n  r : P (apF {{! λ (x : F (ign (λ i. [ {HONEST_FACE} ]) zero)). zero !}})\n"
        ),
        format!(
            "abbrev f : ℕ\nf = apF {{! λ (x : F (ign (λ i. [ {HONEST_FACE} ]) zero)). zero !}}\n"
        ),
    ] {
        let (said, _) = under_the_lie(text.clone());
        let internal = said
            .as_ref()
            .is_some_and(|s| s.0 == crate::elab::error::ElabErrorKind::Internal);
        assert!(!internal, "{text}: {said:?}");
    }
}

/// Annotations that name entries whose types name a dimension or bind one, beneath several dimensions, in a body and in a declared type.
#[test]
fn annotations_beneath_dimensions_name_the_entries_above() {
    let pre = "abbrev G : 𝕀 → ℕ → Type 0\nG i n = F n\nabbrev useG : (i : 𝕀) (n : ℕ) → G i n → ℕ\nuseG i n g = zero\n";
    let binders = "(j : 𝕀) (a : G j zero) (k : 𝕀) (p : (i : 𝕀) → ℕ [ i = 0 ↦ zero | i = 1 ↦ zero ]) (b : G k (p j)) (φ : 𝔽) (c : G j (p k))";
    let nest = |faces: &str| {
        let three = |last: &str| {
            format!(
                "apF (λ (x : F (useG j zero a)). apF (λ (y : F (useG k (p j) b)). apF (λ (z : F (ign (λ i. [ {faces} ]) (useG j (p k) c))). {last})))"
            )
        };
        three(&three("zero"))
    };
    for text in [
        |binders: &str, nest: &str| {
            format!("abbrev d : {binders} → ℕ\nd = λ j a k p b φ c. {nest}\n")
        },
        |binders: &str, nest: &str| {
            format!("abbrev d : {binders} → P ({nest})\nd = λ j a k p b φ c. mkP zero\n")
        },
    ] {
        assert_eq!(
            under_the_lie(format!("{pre}{}", text(binders, &nest(HONEST_FACE)))).0,
            None
        );
        let (said, _) = under_the_lie(format!("{pre}{}", text(binders, &nest(KERNEL_ONLY_FACE))));
        assert_eq!(said.map(|it| it.0), Some(KERNELS_KIND));
    }
}

/// A chain of solutions (Kovács's pairTest; spec §5.9) that stands in dropped text is not written out where the text is dropped: that
/// would cost as much as unfolding it, twice the size at each link. Both texts are honest, and were admitted before text was owed.
#[test]
fn a_chain_of_solutions_in_dropped_text_is_not_unfolded() {
    const LINKS: usize = 30;
    let pre = "data Unit : Type 0 where\n  tt : Unit\n\n\
               abbrev Pair {ℓ} : Type ℓ → Type ℓ → Type (ℓ + 1)\nPair A B = (P : Type ℓ) → (A → B → P) → P\n\n\
               abbrev dup {ℓ} : {A : Type ℓ} → A → Pair A A\ndup a = λ P p. p a a\n\n\
               abbrev app2 {ℓ} : {A : Type ℓ} → A → (A → Unit) → Unit\napp2 a f = f a\n\n\
               abbrev app {ℓ} : {A : Type ℓ} → (A → Unit) → A → Unit\napp f a = f a\n\n\
               abbrev Sing {ℓ} : (A : Type ℓ) → A → Type ℓ\nSing A a = A\n\n";
    let lets: String = (1..=LINKS)
        .map(|k| format!("let x{k} = dup x{} in ", k - 1))
        .collect();
    let dups = format!("{}tt{}", "dup (".repeat(LINKS), ")".repeat(LINKS));
    for (what, text) in [
        (
            "lets",
            format!(
                "abbrev t : Unit\nt = let x0 = tt in {lets}app2 x{LINKS} (λ (y : Pair _ _). tt)\n"
            ),
        ),
        (
            "one term",
            format!("abbrev t : Unit\nt = app (λ (y : Sing _ ({dups})). tt) ({dups})\n"),
        ),
    ] {
        let src = format!("{pre}{text}");
        let refused = antt_terms::with_large_stack(move |_| {
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            (c.decls.iter())
                .flat_map(|d| d.errors.iter().map(|e| e.message.finding()))
                .collect::<Vec<String>>()
        });
        assert!(refused.is_empty(), "{what}: {refused:?}");
    }
}

/// A file that declares ℕ, `◌+◌`, `P`, `R` and `f k`, whose body is `body` under `n` `let`s, each the sum of the one before with itself; `W` in
/// `body` stands for the last.
fn under_a_chain_of_lets(n: usize, body: &str) -> String {
    let chain: String = (2..=n)
        .map(|i| format!("let w{i} : ℕ = w{} + w{} in ", i - 1, i - 1))
        .collect();
    format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\n\
         data P : ℕ → Type 0 where\n  mkP : (n : ℕ) → P n\n\ndata R : (n : ℕ) → P n → Type 0 where\n  mkR : (n : ℕ) (p : P n) → R n p\n\n\
         f : ℕ → ℕ\nf k = let w1 : ℕ = k in {chain}{}\n",
        body.replace('W', &format!("w{n}"))
    )
}

/// The steps of `f` in `text`, which is admitted: elaboration and kernel together.
fn steps_of_f(text: String) -> u64 {
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&text, stack);
        let f = c.decls.iter().find(|d| d.name == "f").expect("reported");
        assert!(f.errors.is_empty(), "{:?}", f.errors);
        f.steps.elaboration + f.steps.kernel
    })
}

/// An entry that a typed λ binder bound is laid out from the annotation as it was elaborated, which names the `let`s above it. Read back
/// from its value, the type can copy them in, and double at each `let` of such a chain (21 `let`s met the step limit).
/// Here the second annotation names `q`, so `q`'s entry is needed.
#[test]
fn a_typed_binders_entry_is_laid_out_from_its_annotation() {
    let at = |n| {
        steps_of_f(under_a_chain_of_lets(
            n,
            "let g : (q : P W) → R W q → ℕ = λ (q : P W) (r : R W q). zero in zero",
        ))
    };
    let (ten, twenty) = (at(10), at(20));
    assert!(twenty < 3 * ten, "{ten} steps at 10, {twenty} at 20");
}

/// The same for the later binder of a group `(p q : A)`, whose annotation is read before the group's first binder and stands under it.
#[test]
fn a_group_of_typed_binders_is_laid_out_from_its_annotation() {
    let at = |n| {
        steps_of_f(under_a_chain_of_lets(
            n,
            "let g : (p q : P W) → R W q → ℕ = λ (p q : P W) (r : R W q). zero in zero",
        ))
    };
    let (ten, twenty) = (at(10), at(20));
    assert!(twenty < 3 * ten, "{ten} steps at 10, {twenty} at 20");
}

/// An entry with no annotation at hand, as in a call's task, is read back with the `let`s above it named. `search` drops `q`.
#[test]
fn an_entry_with_no_annotation_names_the_lets_above_it() {
    let at = |n| {
        steps_of_f(under_a_chain_of_lets(
            n,
            "let g : P W → P zero → P zero = λ q r. search (q, r) in zero",
        ))
    };
    let (fewer, more) = (at(14), at(24));
    assert!(more < 3 * fewer, "{fewer} steps at 14, {more} at 24");
}

/// In the call's task `x` and the pair in the type of `h` are one value at two types, so that type does not name `x`.
#[test]
fn an_entry_names_no_let_at_another_type() {
    let body = "let t : (S : ℕ → Type 0) (s : S k) (Q : ℕ → ℕ × S k → Type 0) → ((x : (n : ℕ) × S n) → S x.0) → ((n : ℕ) → Q n (k, s) → S zero) → Q W (k, s) → P zero → P zero = \
        λ S s Q g c. let x : (n : ℕ) × S n = (k, s) in λ h r. search (g x, c W h, r) in zero";
    steps_of_f(under_a_chain_of_lets(14, body));
}

/// Dropped text may name a `where` function, itself or through an entry of its context: here `h`'s signature names `go`.
#[test]
fn dropped_text_names_a_where_function() {
    for annotation in [
        "F (ign (λ i. [ FACES ]) (go zero))",
        "let y : ℕ = go zero in F (ign (λ i. [ FACES ]) y)",
    ] {
        let text = format!(
            "abbrev f : ℕ → ℕ\nf n = h (λ x. go n) where\n  go : ℕ → ℕ\n  go k = zero\n  h : P (apF (λ (x : {annotation}). zero)) → (ℕ → ℕ) → ℕ\n  h p g = g zero\n"
        );
        let text = text
            .replace("h (λ x.", "h (mkP zero) (λ x.")
            .replace(
                "(x : let y : ℕ = go zero in F",
                "(x : (let y : ℕ = go zero in F",
            )
            .replace(" y)). zero", " y))). zero");
        let (said, answers) = under_the_lie(text.replace("FACES", HONEST_FACE));
        assert!(
            said.is_none() && !answers.is_empty() && answers.iter().all(|a| *a == "holds"),
            "{said:?} {answers:?}"
        );
        let (said, _) = under_the_lie(text.replace("FACES", KERNEL_ONLY_FACE));
        assert_eq!(said.map(|it| it.0), Some(KERNELS_KIND));
    }
}

/// A text that needs a long chain of entries is closed over all of them, and the kernel is asked: here 1,000 `let`s, each of which names the
/// one before, and an annotation in the signature, beneath them, that names the last.
#[test]
fn a_text_that_needs_a_long_chain_of_entries_is_asked_about() {
    const N: usize = 1_000;
    let chain: String = (2..=N)
        .map(|i| format!("let w{i} : ℕ = suc w{} in ", i - 1))
        .collect();
    let text = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata F : ℕ → Type 0 where\n  mkF : (n : ℕ) → F n\n\n\
         abbrev at : (n : ℕ) → (F n → ℕ) → ℕ\nat n g = g (mkF n)\n\n\
         f : (k : ℕ) → F (let w1 : ℕ = k in {chain}at w{N} (λ (x : F w{N}). zero))\nf k = mkF zero\n"
    );
    let (errors, answers) = antt_terms::with_large_stack(move |stack| {
        ASKED.take();
        let c = check_file(&text, stack);
        let f = c.decls.iter().find(|d| d.name == "f").expect("reported");
        let said: Vec<String> = f.errors.iter().map(|e| e.message.finding()).collect();
        (
            said,
            answers_from(text.find("(λ (x").expect("the annotation")),
        )
    });
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(answers, ["holds"]);
}

/// A `where` function of a `mutual` block that nothing calls reaches the kernel too, signature and body.
#[test]
fn a_where_function_of_a_block_that_nothing_calls_reaches_the_kernel() {
    let block = |[ty, body]: [&str; 2]| {
        format!(
            "mutual\n  data T : Type 0 where\n    tl : T\n    tn : U → T\n  data U : Type 0 where\n    ul : U\n    un : T → U\n\
             mutual\n  f : T → ℕ\n  f tl = zero\n  f (tn u) = g u\n  g : U → ℕ\n  g ul = zero where\n    \
             h : F (ign (λ i. [ {ty} ]) zero) → ℕ\n    h k = ign (λ i. [ {body} ]) zero\n  g (un w) = f w\n"
        )
    };
    assert_eq!(under_the_lie(block([HONEST_FACE; 2])).0, None);
    for bad in [
        [KERNEL_ONLY_FACE, HONEST_FACE],
        [HONEST_FACE, KERNEL_ONLY_FACE],
    ] {
        assert_eq!(
            under_the_lie(block(bad)).0.map(|it| it.0),
            Some(KERNELS_KIND)
        );
    }
}

/// An `unfold … in` that is read at the empty context assumes its symbols there, as an `unfolding` line does. So the questions of one
/// declaration can stand under several sets of symbols (a second set must not stop the task with a panic). Each is
/// asked under the set that its text was read under, no less and no more.
/// - No less: `mkF zero` is an `F (twice zero)` only where `twice` unfolds, so an annotation that says so is a type only under a set that
///   has `twice`.
/// - No more: in the shape "each needs its own name" the bad twin needs the OTHER form's name, in a place that only a kernel looks at. It
///   would be well typed under the two sets together.
///
/// An annotation in a body stands in the term. What an `unfold … in` form holds is a definition of its own, `p.@unfold-k.@unfolding`, under the
/// form's own set: the kernel refuses the bad annotation there.
#[test]
fn text_under_several_sets_of_symbols_is_checked_under_its_own() {
    const PRE: &str = "twice : ℕ → ℕ\ntwice n = n + n\nthrice : ℕ → ℕ\nthrice n = n + n + n\n\
                       fourfold : ℕ → ℕ\nfourfold n = n + n + n + n\n\
                       abbrev G3 : (k : ℕ) → F k → Type 0\nG3 k g = F zero\n\
                       abbrev koN : {X : Type 0} → ((e : KoEqv ℕ ℕ) (j : 𝕀) → V j ℕ ℕ e) → X → X\nkoN p x = x\n";
    // faces whose second, as the kernel is handed it, holds a `vin` that is right only where `f` unfolds: its last premise is `e.0 zero ≡ e.0 (f zero)`
    let only_where = |f: &str| {
        format!(
            "i = 0 ↦ true | i = 0 ↦ koN (λ e j. vin j (honest zero ({f} zero)) (e.0 zero)) true"
        )
    };
    // (`@k` stands for the faces of the `k`-th annotation)
    let needs = |f: &str, k: usize| {
        format!("(λ (x : G3 ({f} zero) (ign (λ i. [ @{k} ]) (mkF zero))). zero)")
    };
    let same = |k: usize| format!("(λ (x : F (ign (λ i. [ @{k} ]) zero)). zero)");
    let (two, three, four) = (needs("twice", 1), needs("thrice", 2), needs("fourfold", 3));
    // (for each annotation: its honest faces, and its bad ones)
    let plain = |n: usize| vec![(HONEST_FACE.to_string(), KERNEL_ONLY_FACE.to_string()); n];
    let shapes = [
        (
            "two forms of two names",
            plain(2),
            format!("p : ℕ\np = apF (unfold twice in {two}) + apF (unfold thrice in {three})\n"),
        ),
        (
            "a line, and a form of another name",
            plain(2),
            format!("p : ℕ\nunfolding twice\np = apF {two} + apF (unfold thrice in {three})\n"),
        ),
        (
            "a set, and a part of it",
            plain(2),
            format!(
                "p : ℕ\np = apF (unfold twice thrice in {two}) + apF (unfold thrice in {three})\n"
            ),
        ),
        (
            "three sets",
            plain(3),
            format!(
                "p : ℕ\np = apF (unfold twice in {two}) + apF (unfold thrice in {three}) + apF (unfold fourfold in {four})\n"
            ),
        ),
        (
            "one text under two sets",
            plain(2),
            format!(
                "p : ℕ\np = apF (unfold twice in {}) + apF (unfold thrice in {})\n",
                same(1),
                same(2)
            ),
        ),
        (
            "each needs its own name",
            vec![
                (only_where("twice"), only_where("thrice")),
                (only_where("thrice"), only_where("twice")),
            ],
            format!(
                "p : ℕ\np = apF (unfold twice in {}) + apF (unfold thrice in {})\n",
                same(1),
                same(2)
            ),
        ),
        // (`y`, which the second annotation needs, is laid out beneath the second set, and is well typed only there)
        (
            "an entry beneath the second set",
            plain(2),
            format!(
                "p : ℕ\np = apF (unfold twice in {two}) + apF (unfold thrice in let y : F (thrice zero) = mkF zero in \
                 λ (x : G3 (thrice zero) (ign (λ i. [ @2 ]) y)). zero)\n"
            ),
        ),
    ];
    // (every shape is tried, and all that fail are told together)
    let mut wrong = Vec::new();
    for (shape, faces, text) in &shapes {
        let with = |bad: Option<usize>| {
            (faces.iter().zip(1..)).fold(format!("{PRE}{text}"), |text, ((honest, wrong), k)| {
                let faces = if bad == Some(k) { wrong } else { honest };
                text.replace(&format!("@{k}"), faces)
            })
        };
        let (said, _) = under_the_lie(with(None));
        if said.is_some() {
            wrong.push(format!("{shape}, honest: {said:?}"));
        }
        for bad in 1..=faces.len() {
            let (said, _) = under_the_lie(with(Some(bad)));
            // which of the `unfold … in` forms the bad annotation stands in, counted from 1; none: it stands under the declaration's own line
            let form = match (*shape, bad) {
                ("a line, and a form of another name", 1) => None,
                ("a line, and a form of another name", _) => Some(bad - 1),
                _ => Some(bad),
            };
            let as_it_should = said.as_ref().is_some_and(|(kind, said)| {
                *kind == KERNELS_KIND
                    && match form {
                        None => said.contains(KERNELS_WORDS),
                        Some(k) => {
                            let held = format!(".p.@unfold-{k}.@unfolding`: {KERNELS_WORDS}");
                            said.starts_with("in the body of `") && said.contains(&held)
                        }
                    }
            });
            if !as_it_should {
                wrong.push(format!("{shape}, bad at {bad}: {said:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Text that is dropped under a context of 5,000 entries, of which it needs none, is asked about on a 64 MiB stack.
#[test]
fn a_long_context_is_walked() {
    const N: usize = 5_000;
    const STACK: usize = 64 << 20;
    let names: String = (0..N).map(|i| format!(" x{i}")).collect();
    let text = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev ap : (ℕ → Type 0) → Type 0\nap F = F zero\n\nf : {}ap (λ (y : ℕ). ℕ)\nf{names} = zero\n",
        "ℕ → ".repeat(N)
    );
    let (errors, answers) = crate::tests::clauses_depth::on_a_stack_of(STACK, move || {
        ASKED.take();
        let c = check_file(&text, antt_terms::StackBudget::at_thread_entry(STACK));
        let f = c.decls.iter().find(|d| d.name == "f").expect("reported");
        let kinds: Vec<String> = f.errors.iter().map(|e| e.kind.name()).collect();
        (
            kinds,
            answers_from(text.find("(λ (y").expect("the annotation")),
        )
    });
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(answers, ["holds"]);
}
