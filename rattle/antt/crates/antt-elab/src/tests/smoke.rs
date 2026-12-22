// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::sexp;
use crate::parse_file;

const NAT: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)            -- clauses are sugar for elim

abbrev pred : ℕ → ℕ
pred = elim [ zero ↦ zero | suc n ↦ n ]

abbrev +-idr : (m : ℕ) → m + zero ≡ m
+-idr = elim [ zero ↦ refl | suc (m → h) ↦ ap suc h ]

abbrev +-comm : (m n : ℕ) → m + n ≡ n + m
+-comm m n = elim m
  [ zero        ↦ sym (+-idr n)
  | suc (k → h) ↦ ap suc h ∙ sym (+-suc n k) ]

data Bool : Type 0 where
  true false : Bool

record Monoid {ℓ} (A : Type ℓ) : Type ℓ where
  ε     : A
  ◌·◌   : A → A → A
  assoc : (x y z : A) → (x · y) · z ≡ x · (y · z)

abbrev Fiber {ℓ} : {A B : Type ℓ} → (A → B) → B → Type ℓ
Fiber {A = A} f b = (a : A) × f a ≡ b

abbrev sym {ℓ} : {A : Type ℓ} {a b : A} → a ≡ b → b ≡ a
sym {a = a} p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ j. a ]

abbrev PathP {ℓ} : (A : 𝕀 → Type ℓ) → A 0 → A 1 → Type ℓ
PathP A a b = (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev vlast {ℓ} : {A : Type ℓ} {n : ℕ} → Vec A (suc n) → A
vlast (x ∷ xs) = go x xs  where
  go : {k : ℕ} → A → Vec A k → A
  go x []       = x
  go x (y ∷ ys) = go y ys
";

#[test]
fn parses_the_surface_page() {
    let (toks, cst) = match parse_file(NAT, antt_terms::StackBudget::UNLIMITED) {
        Ok(x) => x,
        Err(e) => panic!("{}", e.render(NAT)),
    };
    let s = sexp::file(NAT, &toks, &cst);
    assert!(s.starts_with("(file (data ℕ"), "{s}");
    eprintln!("{s}");
}

#[test]
fn formats_the_surface_page() {
    let out = crate::fmt::format(NAT, antt_terms::StackBudget::UNLIMITED)
        .unwrap_or_else(|e| panic!("{}", e.render(NAT)));
    eprintln!("-----\n{out}-----");
    let again = crate::fmt::format(&out, antt_terms::StackBudget::UNLIMITED)
        .unwrap_or_else(|e| panic!("reparse: {}\n{out}", e.render(&out)));
    assert_eq!(out, again, "not idempotent");
    let (t1, c1) = parse_file(NAT, antt_terms::StackBudget::UNLIMITED).unwrap();
    let (t2, c2) = parse_file(&out, antt_terms::StackBudget::UNLIMITED).unwrap();
    assert_eq!(
        sexp::file(NAT, &t1, &c1),
        sexp::file(&out, &t2, &c2),
        "parse changed"
    );
}

/// A syntax tree read on a large stack is handled on a small one: the formatter formats it or
/// refuses it for its depth, its imports are listed, and it is freed.
#[test]
fn a_deep_syntax_tree_is_handled_on_a_small_stack() {
    const STACK: usize = 2 * antt_terms::StackBudget::MARGIN;
    let nest = |open: &str, inner: &str, close: &str| {
        format!("{}{inner}{}", open.repeat(60_000), close.repeat(60_000))
    };
    // a text, and whether the formatter gets through it on this stack
    let texts = [
        (
            format!("abbrev f : N\nf = {}\n", nest("(", "x", ")")),
            false,
        ),
        (
            format!("{}abbrev f : N\n", "mod _ where ".repeat(60_000)),
            false,
        ),
        (
            format!("abbrev f : N [ {} ↦ x ]\n", nest("(", "i = 0", ")")),
            true,
        ),
        (format!("abbrev f : Type {}\n", nest("(", "0", ")")), true),
        (
            format!("abbrev f : N [ {}i = 0 ↦ x ]\n", "i = 0 ∨ ".repeat(60_000)),
            true,
        ),
        (
            format!("abbrev f : Type ({}0)\n", "0 ⊔ ".repeat(60_000)),
            true,
        ),
        (
            format!("abbrev f : Type (0{})\n", " + 1".repeat(60_000)),
            true,
        ),
    ];
    antt_terms::with_large_stack(move |_| {
        for (text, followed) in texts {
            let (toks, cst) =
                crate::parse_file(&text, antt_terms::StackBudget::UNLIMITED).expect("parses");
            std::thread::scope(|s| {
                let on_a_small_stack = std::thread::Builder::new().stack_size(STACK);
                let handled = on_a_small_stack.spawn_scoped(s, || {
                    let stack = antt_terms::StackBudget::at_thread_entry(STACK);
                    let formatted = crate::fmt::format_cst(&text, &toks, &cst, stack);
                    match formatted {
                        Ok(_) => assert!(followed, "{text:.40}"),
                        Err(e) => assert!(
                            !followed && e.message.finding().contains("deep nesting"),
                            "{text:.40}: {e:?}"
                        ),
                    }
                    assert!(cst.uses().is_empty());
                    drop(cst);
                });
                handled.expect("a thread").join().expect("no panic");
            });
        }
    });
}

/// The leaves of a `use` line read on a large stack are listed on a small one, however deep its groups nest. (A
/// recursion down the groups overflows this thread, which aborts the test run.)
#[test]
fn the_leaves_of_deeply_nested_groups_are_listed_on_a_small_stack() {
    let deep = 200_000;
    let text = format!(
        "use A\nuse {}x, y{}\n",
        "B.{".repeat(deep),
        "}".repeat(deep)
    );
    antt_terms::with_large_stack(move |_| {
        let (toks, cst) =
            crate::parse_file(&text, antt_terms::StackBudget::UNLIMITED).expect("parses");
        std::thread::scope(|s| {
            let on_a_small_stack = std::thread::Builder::new().stack_size(256 << 10);
            let listed = on_a_small_stack.spawn_scoped(s, || {
                (cst.uses().iter())
                    .map(|l| (l.groups.len(), toks.text(&text, l.path).to_string()))
                    .collect::<Vec<_>>()
            });
            let listed = listed.expect("a thread").join().expect("no panic");
            let want = [(0, "A"), (deep, "x"), (deep, "y")].map(|(n, s)| (n, s.to_string()));
            assert_eq!(
                listed, want,
                "those at the bottom too, in the order written"
            );
        });
        // (the tree is dropped on the large stack)
        drop(cst);
    });
}
