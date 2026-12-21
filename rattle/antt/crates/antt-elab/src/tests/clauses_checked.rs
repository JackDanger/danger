// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The check of the written clauses: which clauses it states, and what that costs.

use crate::session::check_file;
use crate::session::hooks::{ASKED, ONE_BY_ONE};
use antt_tree::made::About;

const TYPES: &str =
    "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata B : Type 0 where\n  t f : B\n";

/// The places of the clauses of the group that begins with `name` about which the kernel is asked, each copy of a catch-all counted. The text must be admitted.
pub(super) fn stated(text: String, name: &'static str) -> Vec<u32> {
    antt_terms::with_large_stack(move |stack| {
        assert!(check_file(&text, stack).accepted(), "{text}");
        ASKED.take();
        ONE_BY_ONE.set(true);
        let c = check_file(&text, stack);
        ONE_BY_ONE.set(false);
        assert!(c.accepted(), "{text}\n{:?}", c.decls);
        let clauses =
            |it: &crate::session::hooks::Asked| it.by == name && it.about == About::Clause;
        ASKED
            .take()
            .into_iter()
            .filter(clauses)
            .map(|it| it.at)
            .collect()
    })
}

/// How many clauses of `g`'s group the check states.
fn checked(text: &str) -> usize {
    let first = if text.contains("mutual") { "o" } else { "g" };
    stated(format!("{TYPES}{text}"), first).len()
}

/// The kind of `name`'s first error.
fn refused(text: &str, name: &'static str) -> String {
    let text = format!("{TYPES}{text}");
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&text, stack);
        let d = c.decls.iter().find(|d| d.name == name).expect("declared");
        d.errors.first().expect("refused").kind.name()
    })
}

/// A single clause of variables is checked when a nested match stands in a later statement of a `do` block, as it is under a λ.
#[test]
fn a_match_in_a_later_statement_of_a_do_block_is_checked() {
    let bind = "infixl 1 ◌>>=◌\nabbrev ◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\nx >>= k = k x\ng : ℕ → ℕ\n";
    let form = "elim a [ zero ↦ zero | suc zero ↦ zero | suc (suc k) ↦ k ]";
    let by_a_lambda = checked(&format!("{bind}g x = x >>= λ a. {form}\n"));
    assert!(by_a_lambda > 0);
    let in_a_block = checked(&format!("{bind}g x = do a ← x; {form}\n"));
    assert_eq!(in_a_block, by_a_lambda);
}

/// Each first clause has a constructor only in its last argument, so the compiler splits that one first, which makes `y` a constructor. The check reads from the left, and meets an index
/// that computes only once `y` is known.
#[test]
fn an_index_equation_waits_for_a_later_pattern() {
    let types = "data E : B → Type 0 where\n  e : E t\n  e2 : E f\n\
        abbrev k : B → ℕ → ℕ\nk t u = suc u\nk f u = zero\n\
        abbrev not : B → B\nnot t = f\nnot f = t\n\
        abbrev El : B → Type 0\nEl t = ℕ → ℕ\nEl f = ℕ\n";
    for (clauses, text) in [
        (
            3,
            "data D : ℕ → Type 0 where\n  c : (m : ℕ) → D m\n\
             g : (y : B) (u : ℕ) → D (k y u) → E y → ℕ\n\
             g y u d e2 = zero\ng y u (c (suc zero)) e = zero\ng y u (c (suc (suc v))) e = v\n",
        ),
        (
            4,
            "data W (y : B) (u : ℕ) : ℕ → Type 0 where\n  w : W y u (k y u)\n\
             g : (y : B) (u n : ℕ) → W y u n → B → E y → ℕ\n\
             g y u n x b e2 = zero\ng y u (suc m) w t e = m\ng _ _ n _ _ _ = n\n",
        ),
        (
            5,
            "data W (y : B) (u : ℕ) : ℕ → Type 0 where\n  w : W y u (suc (k y u))\n\
             g : (y : B) (u n : ℕ) → W y u n → B → E y → ℕ\n\
             g y u n x b e2 = zero\ng y u (suc (suc m)) w t e = m\ng _ _ n _ _ _ = n\n",
        ),
        // (the second index is met while the type that it stands at is stuck)
        (
            4,
            "data D : (b : B) → El b → Type 0 where\n  c : D t (λ n. n)\n  c2 : B → D t (λ n. n)\n  c3 : (n : ℕ) → D f n\n\
             g : (y : B) (x : El (not y)) → D (not y) x → E y → ℕ\n\
             g y x d e = zero\ng y x (c2 t) e2 = x zero\ng _ _ _ _ = suc zero\n",
        ),
    ] {
        assert_eq!(checked(&format!("{types}{text}")), clauses, "{text}");
    }
}

const LONG: &str = "data L (a b c d e h i j : Type 0) : Type 0 where\n  l m : L a b c d e h i j\n\
    data E : ℕ → ℕ → Type 0 where\n  same : (k : ℕ) → E k k\n  any : (a b : ℕ) → E a b\nshut : ℕ\nshut = zero\nat : (n : ℕ) → Id ℕ n n\nat n = refl\n";

/// `text` with six or more binders at `W` long enough to be typed once for several clauses.
fn long(text: &str) -> String {
    format!("{LONG}{}", text.replace('W', "L ℕ ℕ ℕ ℕ ℕ ℕ ℕ ℕ"))
}

#[test]
fn clauses_that_share_their_leading_variables_are_each_stated() {
    for (clauses, text) in [
        // names swapped and left out
        (
            3,
            "g : (p q r s u v : W) (a b : ℕ) → ℕ → Id ℕ a a\ng p q r s u v a b zero = at a\n\
             g v u s r q p b a (suc zero) = at b\ng _ _ _ _ _ _ x _ (suc (suc k)) = at x\n",
        ),
        // a leading variable that one clause's index solves
        (
            3,
            "g : (p q r s u v : W) (a b c : ℕ) → E b c → B → ℕ\ng p q r s u v a b c (same k) t = k\n\
             g p q r s u v x y z (any _ _) t = z\ng p q r s u v x y z e f = x\n",
        ),
        // two lengths of shared binders
        (
            5,
            "g : (a b c d e h i j k : W) → ℕ → ℕ\ng a b c d e h i j l zero = zero\ng a b c d e h i j m zero = suc zero\n\
             g a b c d e h l j k (suc n) = zero\ng a b c d e h m l k (suc n) = g a b c d e h m l k n\n\
             g a b c d e h m m k (suc n) = g a b c d e h m m k n\n",
        ),
        // dropped text that names the function, between two clauses
        (
            3,
            "g : (p q r s u v : W) → ℕ → B → ℕ\ng p q r s u v zero x = zero\n\
             g p q r s u v (suc k) t = (λ (y : Id ℕ (g p q r s u v k t) (g p q r s u v k t)). k) refl\ng p q r s u v (suc k) f = k\n",
        ),
        // a member at a pretype beside it
        (
            4,
            "mutual\n  o : (p q r s u v : W) → ℕ → (i : 𝕀) → ℕ [ ]\n  o p q r s u v zero = λ i. zero\n  o p q r s u v (suc k) = λ i. g p q r s u v k\n\
             \x20 g : (p q r s u v : W) → ℕ → ℕ\n  g p q r s u v zero = zero\n  g p q r s u v (suc k) = o p q r s u v k 0\n",
        ),
        // a level, a hypothesis in front, and a module's parameter that the function's type names
        (
            2,
            "mod _ {ℓ} (A : Type ℓ) where\n  g : (p q r s u v : W) (a : A) → ℕ → A × Id ℕ shut zero\n  unfolding shut\n\
             \x20 g p q r s u v a zero = (a , refl)\n  g p q r s u v a (suc k) = g p q r s u v a k\n",
        ),
    ] {
        assert_eq!(checked(&long(text)), clauses, "{text}");
    }
}

/// The kernel is handed another right side for one clause, the first or a later one.
#[test]
fn a_clause_under_shared_binders_is_refused_if_it_does_not_hold() {
    for [first, second] in [["honest t f", "f"], ["t", "honest f t"]] {
        let text = long(&format!(
            "abbrev g : (p q r s u v : W) → B → B\ng p q r s u v t = {first}\ng p q r s u v f = {second}\n"
        ));
        let text = format!("{TYPES}{}{text}", super::HONEST_AND_LIAR);
        let at = text[..text.rfind("honest").expect("the lie")]
            .rfind("g p q")
            .expect("its clause") as u32;
        let told = antt_terms::with_large_stack(move |stack| {
            let _lies = super::TheDoorLies::in_the_clause_check();
            let c = check_file(&text, stack);
            let g = c.decls.iter().find(|d| d.name == "g").expect("declared");
            (g.errors.first()).map(|e| (e.kind.name(), e.span.start))
        });
        assert_eq!(told, Some(("ClauseNotConfirmed".to_string(), at)));
    }
}

/// `leaf` inside `deep` nested `(open …)`.
fn nest(deep: usize, open: &str, leaf: &str) -> String {
    format!(
        "{}{leaf}{}",
        format!("({open} ").repeat(deep),
        ")".repeat(deep)
    )
}

/// Asserts that the steps of `g`, the kernel's among them, on `text(40)` are at most five times those on `text(20)`: the cube is eight.
fn costs_the_square(text: &dyn Fn(usize) -> String) {
    let [small, large] = [20, 40].map(|deep| {
        let text = format!("{TYPES}{}", text(deep));
        antt_terms::with_large_stack(move |stack| {
            let c = check_file(&text, stack);
            assert!(c.accepted(), "{text}\n{:?}", c.decls);
            let g = c.decls.iter().find(|d| d.name == "g").expect("declared");
            g.steps.elaboration + g.steps.kernel
        })
    });
    assert!(
        large <= 5 * small,
        "{small} steps at depth 20 and {large} at 40 for this text, shown at depth 2: {}",
        text(2)
    );
}

/// At a field whose type shows its form only once the constructor's index is solved, and at a path constructor.
#[test]
fn each_case_of_a_catch_all_is_stated() {
    for (clauses, text) in [
        (
            2,
            "abbrev El : B → Type 0\nEl t = ℕ → ℕ\nEl f = ℕ\ndata O : B → Type 0 where\n  o : (y : B) → El y → O y\n\
             g : O f → ℕ\ng (o y zero) = zero\ng _ = suc zero\n",
        ),
        (
            6,
            "data H (A : Type 0) : Type 0 where\n  p : A → H A\n  s : (a : A) (i : 𝕀) → H A [ i = 0 ↦ p a | i = 1 ↦ p a ]\n\
             g : H ℕ → ℕ\ng (s (suc zero) i) = zero\ng (p (suc (suc n))) = zero\ng _ = zero\n",
        ),
    ] {
        assert_eq!(checked(text), clauses, "{text}");
    }
}

/// A catch-all behind a pattern D deep has D copies, each up to D deep.
#[test]
fn a_catch_all_costs_the_square_of_the_depth_above_it() {
    let list = "data L : Type 0 where\n  nil : L\n  cons : B → L → L\n";
    let texts: [&dyn Fn(usize) -> String; 5] = [
        &|d| format!("g : ℕ → ℕ\ng {} = n\ng x = x\n", nest(d, "suc", "n")),
        &|d| {
            let (n, m) = (nest(d, "suc", "n"), nest(d, "suc", "m"));
            format!("g : ℕ → ℕ → ℕ\ng {n} {m} = n\ng _ _ = zero\n")
        },
        &|d| {
            format!(
                "{list}g : L → B\ng {} = t\ng _ = f\n",
                nest(d, "cons t", "r")
            )
        },
        &|d| {
            let (ty, pattern) = (nest(d, "B ×", "B"), nest(d, "t ,", "t"));
            format!("g : {ty} → B\ng {pattern} = t\ng _ = f\n")
        },
        &|d| {
            let n = nest(d, "suc", "n");
            format!("g : ℕ → ℕ\ng x = elim x [ suc {n} ↦ n | _ ↦ zero ]\n")
        },
    ];
    texts.into_iter().for_each(costs_the_square);
}

/// One clause D deep over `V` costs the square of D (its indices are that large), and so do D copies over D arguments. With every solution read again at each new one, both cost the cube.
#[test]
fn many_solutions_cost_the_square_of_their_number() {
    let vec = "data V : ℕ → Type 0 where\n  nil : V zero\n  cons : {n : ℕ} → B → V n → V (suc n)\n";
    let texts: [&dyn Fn(usize) -> String; 2] = [
        &|d| {
            let (n, pattern) = (nest(d, "suc", "zero"), nest(d, "cons _", "nil"));
            format!("{vec}g : V {n} → B\ng {pattern} = t\n")
        },
        &|d| {
            let (ty, ts, blanks) = ("B → ".repeat(d), "t ".repeat(d), "_ ".repeat(d));
            format!("g : {ty}B\ng {ts}= t\ng {blanks}= f\n")
        },
    ];
    texts.into_iter().for_each(costs_the_square);
}

const E_AND_NOT: &str =
    "data E : B → Type 0 where\n  e : E t\n  e2 : E f\nabbrev not : B → B\nnot t = f\nnot f = t\n";

/// `cycle`: `x` against `k0 y x` is no cycle once `y` is `t`. `stuck`: `suc m` and `suc n` meet at `E2 (not y)`, which is stuck. `pair`: `(zero , HEAD zero)` against `k3 y p` solves `p` only once
/// `y` is known. `in_order`, `a_path`: only the case that the clause covers gives `y`. The same walk reads a `pattern abbrev` at the head of a pattern, so the clauses that write one are admitted.
#[test]
fn a_constructor_waits_for_its_indices() {
    let cycle = "abbrev k0 : B → ℕ → ℕ\nk0 t u = zero\nk0 f u = suc u\n\
        data I : ℕ → ℕ → Type 0 where\n  r1 r2 : (n : ℕ) → I n n\n\
        pattern abbrev first : (n : ℕ) → I n n\nfirst n = r1 n\n\
        data O : B → Type 0 where\n  o : (y : B) (x : ℕ) → I x (k0 y x) → O y\n\
        g : O t → ℕ\ng (o y x (HEAD n)) = zero\ng _ = suc zero\n";
    let stuck = "abbrev E2 : B → Type 0\nE2 t = ℕ\nE2 f = B\n\
        data D : (b : B) → E2 b → Type 0 where\n  c : (b : B) (x : E2 b) → D b x\n\
        g : (y : B) (x : E2 (not y)) → D (not y) x → D (not y) x → E y → ℕ\n\
        g y x a b e = zero\ng y x (c t (HEAD n)) (c t (suc m)) e2 = m\ng _ _ _ _ _ = zero\n";
    let pair = "abbrev k3 : B → ℕ × ℕ → ℕ × ℕ\nk3 t u = u\nk3 f u = (zero , zero)\n\
        data D : ℕ × ℕ → Type 0 where\n  c : (a b : ℕ) → D (a , b)\n\
        g : (y : B) (p : ℕ × ℕ) → D (k3 y p) → E y → ℕ\n\
        g y p d e2 = zero\ng y p (c zero (HEAD zero)) e = zero\ng _ _ _ _ = suc zero\n";
    let in_order = "abbrev k : B → ℕ\nk t = zero\nk f = suc zero\n\
        data Q : ℕ → B → Type 0 where\n  q : Q (suc zero) f\n  q2 : Q zero t\npattern abbrev qq : Q (suc zero) f\nqq = q\n\
        data W : Type 0 where\n  w : (y : B) → Q (k y) y → W\n\
        g : W → ℕ\ng (w t d) = zero\ng (w y HEAD) = suc zero\n";
    let a_path = "data D : B → Type 0 where\n  c : D t\n  c2 : D f\n  l : (i : 𝕀) → D f [ i = 0 ↦ c2 | i = 1 ↦ c2 ]\n\
        g : (y : B) → ℕ → D (not y) → E y → ℕ\n\
        g y n d e2 = zero\ng y (HEAD n) (l i) x = zero\ng _ _ _ _ = zero\n";
    let next = "pattern abbrev next : ℕ → ℕ\nnext n = suc n\n";
    for (clauses, text, heads) in [
        (2, cycle, ["r1", "first"]),
        (3, stuck, ["suc", "next"]),
        (5, pair, ["suc", "next"]),
        (2, in_order, ["q", "qq"]),
        (4, a_path, ["suc", "next"]),
    ] {
        for text in heads.map(|head| format!("{E_AND_NOT}{next}{}", text.replace("HEAD", head))) {
            assert_eq!(checked(&text), clauses, "{text}");
        }
    }
}

/// `ee` makes `y` be `t`, so the first `mk` does not fit. Its second index waits for its first: `x` has the type `T f`, which `c a` has not.
#[test]
fn a_clause_whose_equations_clash_late_is_refused_as_the_authors_fault() {
    for other in ["ℕ → ℕ", "ℕ × ℕ"] {
        let text = format!(
            "{E_AND_NOT}data L : Type 0 where\n  c : ℕ → L\nabbrev T : B → Type 0\nT t = L\nT f = {other}\n\
             data D : (b : B) → T b → Type 0 where\n  mk : (b : B) (x : T b) → D b x\n\
             pattern abbrev ee : E t\nee = e\n\
             g : (y : B) (x : T (not y)) → D (not y) x → E y → D (not y) x → ℕ\n\
             g y x (mk t (c a)) ee (mk f h) = zero\ng _ _ _ _ _ = zero\n"
        );
        assert_eq!(refused(&text, "g"), "TypeMismatch", "{text}");
    }
}
