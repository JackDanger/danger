// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the scan of a right-hand side's normal form finds is found without writing the normal form.
//!
//! The first text has the shape of a known fault. `f y l` is a match on `l` whose cases mention `y`.
//! On a variable `l` it is stuck. Its normal form has a case for each of the four constructors, and each case holds the normal form of
//! `y`: nested n deep, 4ⁿ copies of the innermost. Folded, it is n calls.
//!
//! `k` is a blank made outside the binder `z`. Under `z` it is compared with `h _ BIG`, whose blank is made under `z`. So that blank has to
//! be pruned of `z`, if the occurrence is still there in the normal form. It is: nothing above it is a call. `BIG` names nothing that
//! the question turns on, so it is left out of the reading.

use antt_elab::session::{CheckOptions, Status, check_file_with};
use antt_terms::store::Limits;
use antt_text::digest::Hashed as _;

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data L : Type 0 where
  a b c d : L

infix 4 ◌≡◌

abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

abbrev refl {ℓ} : {A : Type ℓ} {x : A} → x ≡ x
refl {x = x} = λ i. x

abbrev f : ℕ → L → ℕ
f y l = elim l [ a ↦ suc y | b ↦ suc (suc y) | c ↦ y | d ↦ suc (suc (suc y)) ]

";

/// The status of `goal` in `PRELUDE` and then `rest`, and its elaboration steps.
fn goal(rest: &str) -> (Status, u64) {
    let (status, steps, _) = goal_within(rest, None);
    (status, steps)
}

/// [`goal`], and the words of its first error, if it has one; with at most `steps` steps to a task, if that is given.
fn goal_within(rest: &str, steps: Option<u64>) -> (Status, u64, String) {
    let (status, [elaboration, _], said) = goal_in_full(rest, steps);
    (status, elaboration, said)
}

/// [`goal_within`], with the elaboration's steps and the kernel's.
fn goal_in_full(rest: &str, steps: Option<u64>) -> (Status, [u64; 2], String) {
    let text = format!("{PRELUDE}{rest}");
    antt_terms::with_large_stack(move |stack| {
        let limits = Limits::on(stack);
        let limits = steps.map_or(limits, |steps| limits.with_max_steps(steps));
        let checked = check_file_with(&text, CheckOptions::under(limits));
        let goal = (checked.decls.iter())
            .find(|d| d.name == "goal")
            .expect("the text declares it");
        let said = goal.errors.first().map(|e| e.message.to_string());
        (
            goal.status,
            [goal.steps.elaboration, goal.steps.kernel],
            said.unwrap_or_default(),
        )
    })
}

/// `call (… (call innermost) …)`, `depth` calls; `call` has `_` where its argument goes.
fn nest(call: &str, depth: usize, innermost: &str) -> String {
    (0..depth).fold(innermost.to_string(), |y, _| {
        format!("({})", call.replace('_', &y))
    })
}

/// `goal`, whose blank `k` is compared under `z` with `under_z`, and then `beside`.
fn compared(under_z: &str, beside: &str) -> String {
    format!(
        "\
goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (two h : ℕ → ℕ → ℕ) (l : L) → ℕ
goal need lam two h l =
  let k : ℕ = _ in
  two (lam (λ z. need k ({under_z}) refl)) ({beside})
"
    )
}

/// That each of `steps`, taken at double the size of the one before, is under 2.5 times that one. (The square of the size tends to 4
/// times.)
fn grows_with_the_size(steps: [u64; 3]) {
    let [s, m, l] = steps;
    assert!(
        2 * m < 5 * s && 2 * l < 5 * m,
        "steps at doubling sizes: {s}, {m}, {l}"
    );
}

/// The text above.
#[test]
fn a_pruning_beside_a_nest_of_stuck_matches_costs_the_text() {
    grows_with_the_size([8, 16, 32].map(|depth| {
        let big = nest("f _ l", depth, "zero");
        let beside = format!("need k (h zero {big}) refl");
        let (status, steps) = goal(&compared(&format!("h _ {big}"), &beside));
        assert_eq!(status, Status::Admitted);
        assert!(steps < 1_000 * depth as u64, "{steps} at depth {depth}");
        steps
    }));
}

/// The nest and the blank stand as arguments of `hh`, which is abstract, as a definition is unless it is marked. Its call does not unfold,
/// and an argument that names nothing else is left out, like one of a variable. (No pruning is made beneath such a call: the pair waits,
/// and the comparison beside it settles `k`.)
#[test]
fn a_blank_beside_a_nest_under_an_abstract_definition_costs_the_text() {
    grows_with_the_size([8, 16, 32].map(|depth| {
        let big = nest("f _ l", depth, "zero");
        let beside = format!("need k (hh (h zero zero) {big}) refl");
        let goal_text = compared(&format!("hh (h _ zero) {big}"), &beside);
        let (status, steps) = goal(&format!("hh : ℕ → ℕ → ℕ\nhh x y = x\n\n{goal_text}"));
        assert_eq!(status, Status::Admitted);
        steps
    }));
}

/// A variable that `k` may not name stands beside the nest, under no call: refused, and for the same price.
#[test]
fn a_variable_out_of_scope_beside_a_nest_of_stuck_matches_costs_the_text() {
    grows_with_the_size([8, 16, 32].map(|depth| {
        let big = nest("f _ l", depth, "zero");
        let (status, steps, said) = goal_within(&compared(&format!("h z {big}"), "zero"), None);
        assert_eq!(status, Status::Rejected);
        assert!(said.contains("`z` is not among them"), "{said}");
        steps
    }));
}

/// Each call names the blank, so each is unfolded. What a value names is asked once for each of its nodes, and the outermost call holds
/// the others: the cost is not the square of the depth.
#[test]
fn a_chain_of_calls_that_all_name_the_blank_costs_its_length() {
    grows_with_the_size([100, 200, 400].map(|depth| {
        let (status, steps) = goal(&format!(
            "\
abbrev wrap : ℕ → ℕ
wrap x = suc x

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (two : ℕ → ℕ → ℕ) → ℕ
goal need lam two =
  let k : ℕ = _ in
  two (lam (λ z. need k {} refl)) (need k {} refl)
",
            nest("wrap _", depth, "_"),
            nest("wrap _", depth, "zero"),
        ));
        assert_eq!(status, Status::Admitted);
        steps
    }));
}

/// As above, through functions, with `z` in place of the blank. When `ap` is unfolded, its argument is applied, and the next call of `ap` is a new value, with a new function
/// for its argument. What that function's term mentions is remembered from the first time. Were the function read each time, each call
/// would cost what is left of the chain.
#[test]
fn a_chain_of_calls_through_functions_costs_its_length() {
    grows_with_the_size([100, 200, 400].map(|depth| {
        let (status, steps) = goal(&format!(
            "\
abbrev ap : (ℕ → ℕ) → ℕ
ap k = suc (k zero)

abbrev cz : ℕ → ℕ → ℕ
cz x y = x

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) → ℕ
goal need lam =
  let k : ℕ = _ in
  lam (λ z. need k {} refl)
",
            nest("ap (λ u. _)", depth, "(cz zero z)"),
        ));
        assert_eq!(status, Status::Admitted);
        steps
    }));
}

/// Here the blank is the innermost argument, so every case of every match holds it, and nothing can be left out. The reading is a graph of
/// about 4 × depth parts, with 4 ^ depth paths to the blank. Whether conversion reads a place hangs on the path to it. But the four
/// paths from a match to the match inside it come to one node of the value, so the scan goes into what lies below once or twice, and
/// not once for each path.
#[test]
fn a_blank_that_every_case_of_a_nest_holds_costs_about_the_size_of_the_text() {
    grows_with_the_size([8, 16, 32].map(|depth| {
        let (status, steps) = goal(&compared(
            &format!("h zero {}", nest("f _ l", depth, "_")),
            &format!("need k (h zero {}) refl", nest("f _ l", depth, "zero")),
        ));
        assert_eq!(status, Status::Admitted);
        steps
    }));
}

/// The same with a variable that `k` may not name in the blank's place: refused, and for the same price.
#[test]
fn a_variable_out_of_scope_that_every_case_of_a_nest_holds_costs_about_the_size_of_the_text() {
    grows_with_the_size([8, 16, 32].map(|depth| {
        let under_z = format!("h zero {}", nest("f _ l", depth, "z"));
        let (status, steps, said) = goal_within(&compared(&under_z, "zero"), None);
        assert_eq!(status, Status::Rejected);
        assert!(said.contains("`z` is not among them"), "{said}");
        steps
    }));
}

/// `fx g k l` is a match on `l`, each of whose cases hands the function `k` to `g`, as its second argument.
const FX: &str = "\
abbrev fx : (ℕ → (ℕ → ℕ) → ℕ) → (ℕ → ℕ) → L → ℕ
fx g k l = elim l [ a ↦ g zero k | b ↦ suc (g zero k) | c ↦ g (suc zero) k | d ↦ suc (suc (g zero k)) ]

";

/// The whole nest stands in a case of a match that is stuck on the blank `G p`. Whatever is found there is flexible, wherever it stands,
/// so the scan asks nothing about its paths, and goes into a part once or twice whatever the values are. (The
/// functions' bodies are values made anew on each walk.)
#[test]
fn beneath_a_match_that_is_stuck_on_a_blank_a_nest_costs_about_the_size_of_the_text() {
    grows_with_the_size([8, 16, 32].map(|depth| {
        let (status, steps) = goal(&format!(
            "\
{FX}abbrev cs2 : ℕ → ℕ → ℕ
cs2 n w = elim n [ zero ↦ zero | suc _ ↦ w ]

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (two h : ℕ → ℕ → ℕ) (gg : ℕ → (ℕ → ℕ) → ℕ) (l : L) → ℕ → ℕ
goal need lam two h gg l =
  let G : ℕ → ℕ = λ y. _ in
  λ p.
    let k : ℕ = _ in
    two (lam (λ z. need k (cs2 (G p) (h zero {})) refl)) (lam (λ y. need (G y) zero refl))
",
            nest("fx gg (λ t. _) l", depth, "z"),
        ));
        assert_eq!(status, Status::Admitted);
        steps
    }));
}

/// Not cured: the same nest under nothing that is stuck on a blank. A function that is a later argument of a call of a variable is
/// expected at a type that the walk on the value makes anew each time, and so are the values of its body. So no place comes again,
/// and the scan takes each of the 4 ^ depth paths. Each coming again counts a step, so the step limit ends the walk, whatever the
/// verdict then is; and it asks for the place of a part a few times only, so that the walk is not slower than its steps.
#[test]
fn the_step_limit_ends_a_walk_on_which_no_place_comes_again() {
    let text = |depth| {
        let under_z = format!("h zero {}", nest("fx gg (λ t. _) l", depth, "_"));
        let beside = format!(
            "need k (h zero {}) refl",
            nest("fx gg (λ t. _) l", depth, "zero")
        );
        let goal = compared(&under_z, &beside)
            .replace("(l : L) → ℕ", "(gg : ℕ → (ℕ → ℕ) → ℕ) (l : L) → ℕ");
        format!("{FX}{}", goal.replace("two h l =", "two h gg l ="))
    };
    assert_eq!(goal(&text(3)).0, Status::Admitted);
    goal_within(&text(16), Some(200_000));
}

/// `y` is `(g (u z)).f zero`, a call whose head is a projection. `u z : One` is not read, since `One` has one element. The scan comes to
/// `y` three times. Twice under `K`: there the walk on the value follows it down to `u z`, and answers "not read". Once under `w`, a
/// variable of a case, of which the walk knows no type: there it is lost, and conversion is asked whether the term depends on `z`. It does not, so
/// the one element is written there and the blank is solved, with the second text's equation or without.
#[test]
fn a_variable_that_is_not_read_is_no_failure_where_the_walk_is_lost() {
    let solves = "need k (usey K2 K m ((g Tt).f zero)) refl";
    for beside in ["zero", solves] {
        let (status, _, said) = goal_within(
            &format!(
                "\
record One : Type 0 where

abbrev Tt : One
Tt = record {{}}

record R : Type 0 where
  f : ℕ → ℕ

data M : Type 0 where
  c1 : (ℕ → ℕ) → M
  c2 : M

abbrev usey : ((ℕ → ℕ) → ℕ → ℕ) → (ℕ → ℕ → ℕ) → M → ℕ → ℕ
usey K2 K m y = K2 (λ q. K y y) (elim m [ c1 w ↦ w y | c2 ↦ zero ])

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (two : ℕ → ℕ → ℕ) (u : ℕ → One) (g : One → R) (K2 : (ℕ → ℕ) → ℕ → ℕ) (K : ℕ → ℕ → ℕ) (m : M) → ℕ
goal need lam two u g K2 K m =
  let k : ℕ = _ in
  two (lam (λ z. need k (usey K2 K m ((g (u z)).f zero)) refl)) ({beside})
"
            ),
            None,
        );
        assert_eq!(status, Status::Admitted, "{beside}: {said}");
    }
}

/// Each pair prunes a blank of `y`, which wakes the next pair, and then asks conversion whether its own term depends on `y`. The type of `y` is too
/// large to write as a tree. The last pair names `y` where it is read, and is refused for that.
#[test]
fn a_test_of_scope_does_not_write_out_the_type_of_its_variable() {
    let links = 5;
    let each = |f: &dyn Fn(usize) -> String| (1..=links).map(f).collect::<String>();
    let doubled = |f: &dyn Fn(usize) -> String| (1..=26).map(f).collect::<String>();
    let link = |k: usize| match links + 1 - k {
        1 => "→ Under (λ y. P m1 → P (G zero (n1 y).0 (F (s y).0)))".to_string(),
        k => format!(
            "→ Under (λ y. P m{k} → P (G (n{} (e m{k})).0 (n{k} y).0 (F (s y).0))) ",
            k - 1
        ),
    };
    let given = "(P : ℕ → Type 0) (G : ℕ → ℕ → ℕ → ℕ) (J : T26 → ℕ → ℕ) (e : ℕ → T26)";
    let text = format!(
        "\
F : ℕ → ℕ
F n = n

abbrev T0 : Type 0
T0 = ℕ

{}abbrev Under : (T26 → Type 0) → Type 0
Under B = (y : let U0 : Type 0 = ℕ in {}U26) → B y

by : {given} (s s' {}: T26 → ℕ × ℕ) ({}: ℕ) {}→ ((y : T26) → P (s y).0 → P (s' y).0) → Under (λ y. P (s y).0 → P (J y (n{links} (e (s y).0)).0)) {} → ℕ
by P G J e s s' {}= λ {}_ _. zero

goal : {given} → ℕ
goal P G J e = by P G J e _ _ {}{}
",
        doubled(&|k| format!("abbrev T{k} : Type 0\nT{k} = T{0} × T{0}\n\n", k - 1)),
        doubled(&|k| format!("let U{k} : Type 0 = U{0} × U{0} in ", k - 1)),
        each(&|k| format!("n{k} r{k} ")),
        each(&|k| format!("m{k} ")),
        each(&|k| format!("→ ((y : T26) → P (n{k} y).0 → P (r{k} y).0) ")),
        each(&link),
        "_ _ _ ".repeat(links),
        "_ _ ".repeat(links),
        "_ _ _ ".repeat(links),
        "(λ y p. p) ".repeat(2 * links + 2),
    );
    let (status, _, said) = goal_within(&text, Some(400_000));
    assert_eq!(status, Status::Rejected, "{said}");
    assert!(said.contains("`y` is not among them"), "{said}");
}

/// Each `g` is split by fields, its second field is pruned of `x`, and then it meets a long term that names the field before twice.
#[test]
fn a_pruned_field_leaves_the_solutions_before_it_folded() {
    let links = 20;
    let each = |f: &dyn Fn(usize) -> String| (1..=links).map(f).collect::<String>();
    let link = |k: usize| {
        let before = match k {
            1 => "n".to_string(),
            _ => format!("(g{} n).1", k - 1),
        };
        format!(
            "→ ((x y : ℕ) → Eq (g{k} x).1 (g{k} y).1) → ((x : ℕ) → Eq (g{k} x) (M {before} {before} 30)) "
        )
    };
    let text = format!(
        "\
data Eq {{A : Type 0}} (x : A) : A → Type 0 where
  rf : Eq x x

by : (M : ℕ → ℕ → ℕ → ℕ × ℕ) (n : ℕ) ({}: ℕ → ℕ × ℕ) {}→ ℕ
by M n {}= zero

goal : (ℕ → ℕ → ℕ → ℕ × ℕ) → ℕ → ℕ
goal M n = by M n {}{}
",
        each(&|k| format!("g{k} ")),
        each(&link),
        "_ _ _ ".repeat(links),
        "_ ".repeat(links),
        "(λ x y. rf) (λ x. rf) ".repeat(links),
    );
    let (status, _, said) = goal_within(&text, Some(200_000));
    assert_eq!(status, Status::Admitted, "{said}");
}

/// Each `g` is split under `x` and meets a long term without `x`. Then `p`, which may not use `x`, meets `g x`.
#[test]
fn fields_that_are_read_together_name_no_idle_variable() {
    let links = 20;
    let each = |f: &dyn Fn(usize) -> String| (1..=links).map(f).collect::<String>();
    let link = |k: usize| {
        let before = match k {
            1 => "n".to_string(),
            _ => format!("p{}.1", k - 1),
        };
        format!(
            "→ ((x : ℕ) → Eq (g{k} x).1 (r{k} x).1) → ((x : ℕ) → Eq (g{k} x) (M {before} {before} 30)) \
             → ((x : ℕ) → Eq (r{k} x) (g{k} x)) → ((x : ℕ) → Eq p{k} (g{k} x)) "
        )
    };
    let text = format!(
        "\
data Eq {{A : Type 0}} (x : A) : A → Type 0 where
  rf : Eq x x

by : (M : ℕ → ℕ → ℕ → ℕ × ℕ) (n : ℕ) {}{}→ ℕ
by M n {}= zero

goal : (ℕ → ℕ → ℕ → ℕ × ℕ) → ℕ → ℕ
goal M n = by M n {}{}
",
        each(&|k| format!("(g{k} r{k} : ℕ → ℕ × ℕ) (p{k} : ℕ × ℕ) ")),
        each(&link),
        "_ ".repeat(7 * links),
        "_ ".repeat(3 * links),
        "(λ x. rf) ".repeat(4 * links),
    );
    let (status, _, said) = goal_within(&text, Some(200_000));
    assert_eq!(status, Status::Admitted, "{said}");
}

/// The blank of `F` stands on `idf p` and `z`. It can be pruned of `z` only if its arguments are variables, and `idf p` is one once it
/// is computed. `idf p` names nothing that it may not, but an argument of an open blank is read at its head all the same.
#[test]
fn an_argument_of_a_blank_is_read_at_its_head() {
    let (status, _) = goal(
        "\
abbrev idf : ℕ → ℕ
idf x = x

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (two : ℕ → ℕ → ℕ) → ℕ → ℕ
goal need lam two =
  let F : ℕ → ℕ → ℕ = λ y v. _ in
  λ p.
    let k : ℕ = _ in
    two (lam (λ z. need k (suc (F (idf p) z)) refl)) (lam (λ y. need (F y zero) y refl))
",
    );
    assert_eq!(status, Status::Admitted);
}

/// The blank of `F` stands under a match that is stuck on the variable `x`. The match's motive and cases name nothing, and are left out one
/// by one. Left out together with the eliminator, as one part, they would change the chain of applications, and with it the path by which
/// conversion is asked whether it reads the blank's place: the pruning would be lost.
#[test]
fn an_eliminator_keeps_its_place_above_what_is_left_out() {
    let (status, _) = goal(
        "\
abbrev cs : ℕ → ℕ
cs n = elim n [ zero ↦ zero | suc _ ↦ zero ]

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (two : ℕ → ℕ → ℕ) (x : ℕ → ℕ) → ℕ → ℕ
goal need lam two x =
  let F : ℕ → ℕ → ℕ = λ y v. _ in
  λ p.
    let k : ℕ = _ in
    two (lam (λ z. need k (cs (x (F p z))) refl)) (lam (λ y. need (F y zero) y refl))
",
    );
    assert_eq!(status, Status::Admitted);
}

/// `g p z` names `z` and is unfolded, to `suc (keep a40 p)`, whose normal form is `suc p`. Read back, `a40` has 2⁴⁰ leaves, and no memory
/// of nodes helps, since each application makes new ones. But what a function names is asked of its term and its environment, and
/// it is never applied: forty functions, each asked once. The call of `keep` names nothing that it may not, and is left out.
#[test]
fn a_function_is_asked_what_it_names_and_not_applied() {
    let lets: String = (2..=40)
        .map(|k| {
            let a = format!("a{}", k - 1);
            format!("  let a{k} : ℕ → T = λ u. nd ({a} u) ({a} u) in\n")
        })
        .collect();
    let (status, steps) = goal(&format!(
        "\
data T : Type 0 where
  lf : T
  nd : T → T → T

abbrev keep : (ℕ → T) → ℕ → ℕ
keep t x = x

abbrev g : ℕ → ℕ → ℕ
g x y =
  let a1 : ℕ → T = λ u. nd lf lf in
{lets}  suc (keep a40 x)

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (p : ℕ) → ℕ
goal need lam p =
  let k : ℕ = _ in
  lam (λ z. need k (g p z) refl)
"
    ));
    assert_eq!(status, Status::Admitted);
    assert!(steps < 10_000, "{steps}");
}

/// Here `t` is postponed, and the normal form drops it. To compute it takes 2⁴⁰ steps. What it names is asked of its term and its
/// environment, and it stays postponed.
#[test]
fn a_postponed_part_is_asked_what_it_names_and_not_computed() {
    let lets: String = (2..=40)
        .map(|k| {
            let a = format!("a{}", k - 1);
            format!("  let a{k} : ℕ → T = λ u. nd ({a} u) ({a} (suc u)) in\n")
        })
        .collect();
    let (status, steps) = goal(&format!(
        "\
data T : Type 0 where
  lf : T
  nd : T → T → T

abbrev keep : T → ℕ → ℕ
keep t x = x

abbrev g : ℕ → ℕ → ℕ
g x y =
  let a1 : ℕ → T = λ u. nd lf lf in
{lets}  let t : T = a40 x in
  suc (keep t x)

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (p : ℕ) → ℕ
goal need lam p =
  let k : ℕ = _ in
  lam (λ z. need k (g p z) refl)
"
    ));
    assert_eq!(status, Status::Admitted);
    assert!(steps < 10_000, "{steps}");
}

/// The same with `a40` a tree: forty nodes as a value, each asked once, and 2⁴⁰ leaves if it were written.
#[test]
fn a_value_costs_its_nodes_however_large_it_would_be_written() {
    let lets: String = (2..=40)
        .map(|k| format!("  let a{k} : T = nd a{} a{} in\n", k - 1, k - 1))
        .collect();
    let (status, steps) = goal(&format!(
        "\
data T : Type 0 where
  lf : T
  nd : T → T → T

abbrev keep : T → ℕ → ℕ
keep t x = x

abbrev g : ℕ → ℕ → ℕ
g x y =
  let a1 : T = nd lf lf in
{lets}  suc (keep a40 x)

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (p : ℕ) → ℕ
goal need lam p =
  let k : ℕ = _ in
  lam (λ z. need k (g p z) refl)
"
    ));
    assert_eq!(status, Status::Admitted);
    assert!(steps < 10_000, "{steps}");
}

/// `W …` names `z` and is unfolded. Its argument `idn zero` then stands twice: as a field of `mk`, where it is left out, and as the cap of
/// a composition. Whether the match on that composition waits for the blank `p` hangs on the cap's being a constructor. So there
/// it is read, though the same value was left out a moment before; `z` then stands under a match that waits, and the pair waits too.
#[test]
fn a_part_of_a_composition_is_read_though_the_same_value_was_left_out_beside_it() {
    let (status, _) = goal(
        "\
data P : Type 0 where
  mk : ℕ → ℕ → P

abbrev idn : ℕ → ℕ
idn x = x

abbrev cs : ℕ → ℕ → ℕ
cs x z = elim x [ zero ↦ zero | suc _ ↦ z ]

abbrev W : (q s : 𝕀) (w : ℕ) → w ≡ zero → ℕ → P
W q s w p z = mk w (cs (hcom 0 s w [ q = 0 ↦ k. p k ]) z)

goal : (need : (x y : P) → x ≡ y → ℕ) (need2 : (u v : idn zero ≡ zero) → u ≡ v → ℕ) (lam : (ℕ → ℕ) → ℕ) (two : ℕ → ℕ → ℕ) (q s : 𝕀) → ℕ
goal need need2 lam two q s =
  let y : P = _ in
  let p : idn zero ≡ zero = _ in
  two (lam (λ z. need y (W q s (idn zero) p z) refl)) (need2 p (λ i. zero) refl)
",
    );
    assert_eq!(status, Status::Admitted);
}

/// `H w l` names the blank `w`, and its normal form does not. So `K` is solved at once, before `q zero` is elaborated at `q : K`, which
/// needs `K` to be known.
#[test]
fn what_a_call_computes_away_is_not_found() {
    let (status, _) = goal(
        "\
abbrev H : ℕ → L → Type 0
H y l = ℕ → ℕ

goal : (need : (X Y : Type 0) → X ≡ Y → ℕ) (same : (x y : ℕ) → x ≡ y → ℕ) (l : L) → ℕ → ℕ
goal need same l =
  let K : Type 0 = _ in
  λ z.
    let w : ℕ = _ in
    let p : ℕ = need K (H w l) refl in
    let u : K → ℕ = λ q. q zero in
    same w zero refl
",
    );
    assert_eq!(status, Status::Admitted);
}

/// `One` has one element, so `p : u z ≡ u z` is accepted where `Tt ≡ Tt` is wanted. `g p` names `p`
/// alone, which the blank of `F` may use. But its normal form is `u z`: `p 0` computes from the type that `p` was bound at, and
/// `z` is out of scope. Were `g p` the whole right-hand side, its folded reading would show nothing amiss, and would be the solution. Here the
/// blank of `G` beside it has to be pruned of `z`, so the normal form is asked. `g p` is left out of that reading, and so is taken as it
/// would be alone: the pruning is made, and both blanks are solved.
#[test]
fn what_only_the_type_of_a_variable_names_is_not_found() {
    let (status, _) = goal(
        "\
record One : Type 0 where

data D : Type 0 where
  d1 : One → ℕ → D

abbrev Tt : One
Tt = record {}

abbrev g : ◌≡◌ {A = One} Tt Tt → One
g q = q 0

goal : (u : ℕ → One) (need : (x y : D) → x ≡ y → ℕ) (need1 : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (lam2 : ((z : ℕ) → ◌≡◌ {A = One} (u z) (u z) → ℕ) → ℕ) (two : ℕ → ℕ → ℕ) (h : ℕ → ℕ) → ℕ → ℕ
goal u need need1 lam lam2 two h =
  let F : ℕ → ◌≡◌ {A = One} Tt Tt → D = λ x y. _ in
  let G : ℕ → ℕ → ℕ = λ y v. _ in
  λ r.
    two (lam2 (λ z p. need (F r p) (d1 (g p) (h (G r z))) refl)) (lam (λ y. need1 (G y zero) y refl))
",
    );
    assert_eq!(status, Status::Admitted);
}

/// `text`, whose last declaration is a clause of `goal`, with `fw`, which is `f`, bound by `where`.
fn with_a_where_block(text: String) -> String {
    format!(
        "\
{text}  where
    fw : ℕ → L → ℕ
    fw y m = elim m [ a ↦ suc y | b ↦ suc (suc y) | c ↦ y | d ↦ suc (suc (suc y)) ]
"
    )
}

/// A function bound by `where` is a solved metavariable while its declaration is elaborated, so the reading through the solved
/// metavariables writes a nest of it out. With a blank innermost that reading shows the blank's `z`, and was thrown away: 2,407,279
/// elaboration steps at depth 8 and 38,452,773 at 10 (a known fault's second
/// shape). It is now asked about before it is written.
#[test]
fn a_blank_innermost_in_a_nest_of_a_function_bound_by_where_costs_about_the_size_of_the_text() {
    grows_with_the_size([8, 16, 32].map(|depth| {
        let (status, steps) = goal(&with_a_where_block(compared(
            &format!("h zero {}", nest("fw _ l", depth, "_")),
            &format!("need k (h zero {}) refl", nest("fw _ l", depth, "zero")),
        )));
        assert_eq!(status, Status::Admitted);
        steps
    }));
}

/// A variable out of scope there: 942,825 steps at depth 8 and 13,067,755 at 10. The refusal's
/// words are made from two readings that are each cut at 65,536 steps, and those stay.
#[test]
fn a_variable_out_of_scope_innermost_in_such_a_nest_costs_its_refusals_words_and_the_text() {
    for depth in [8, 16, 32] {
        let (status, steps, said) = goal_within(
            &with_a_where_block(compared(
                &format!("h zero {}", nest("fw _ l", depth, "z")),
                "zero",
            )),
            None,
        );
        assert_eq!(status, Status::Rejected);
        assert!(said.contains("`z` is not among them"), "{said}");
        assert!(steps < 200_000, "depth {depth}: {steps}");
    }
}

/// A pruning beside such a nest. Once the blank is pruned of `z`, its folded call still shows `z`, and the right-hand side was read
/// again through the solved metavariables. That reading wrote the nest out, found nothing, and was the solution: 5,495,846
/// elaboration steps and 6,068,775 of the kernel's at depth 8, and the step limit by 10. A first re-reading now
/// opens the pruned blank alone, and the function stays folded.
#[test]
fn a_pruning_beside_a_nest_of_a_function_bound_by_where_costs_about_the_size_of_the_text() {
    let steps = [8, 16, 32].map(|depth| {
        let big = nest("fw _ l", depth, "zero");
        let (status, steps, _) = goal_in_full(
            &with_a_where_block(compared(
                &format!("h _ {big}"),
                &format!("need k (h zero {big}) refl"),
            )),
            None,
        );
        assert_eq!(status, Status::Admitted);
        steps
    });
    grows_with_the_size(steps.map(|[elaboration, _]| elaboration));
    grows_with_the_size(steps.map(|[_, kernel]| kernel));
}

/// `goal`, in which `F` is a blank solved to a function by cases on `l`, `B` a blank solved to ignore its argument, and `cz` and `fw3`
/// functions bound by `where`: `cz` ignores both of its arguments, and `fw3` its first. `k` is compared under `z` with `under_z`.
fn with_what_a_call_drops(under_z: &str) -> String {
    format!(
        "\
goal : (need : (x y : ℕ) → x ≡ y → ℕ) (needf : (x y : ℕ → ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (two h : ℕ → ℕ → ℕ) (l : L) → ℕ
goal need needf lam two h l =
  let F : ℕ → ℕ = _ in
  let B : ℕ → ℕ = _ in
  let k : ℕ = _ in
  two (needf F (λ y. elim l [ a ↦ suc y | b ↦ suc (suc y) | c ↦ y | d ↦ suc (suc (suc y)) ]) refl) (two (needf B (λ y. zero) refl) (lam (λ z. need k ({under_z}) refl)))
  where
    cz : ℕ → ℕ → ℕ
    cz x y = zero
    fw3 : ℕ → ℕ → L → ℕ
    fw3 w y m = elim m [ a ↦ suc y | b ↦ suc (suc y) | c ↦ y | d ↦ suc (suc (suc y)) ]
"
    )
}

/// A call that is kept folded keeps its arguments, which opening it may drop. So a reading that keeps `where` functions folded and opens
/// more than pruned blanks can be far larger than the one through every solved metavariable. In the first text `cz` drops a nest of the solved blank `F`, which the finished term would write out. In the
/// second it drops a nest each of whose calls has `z` among its own arguments.
#[test]
fn what_the_reading_through_the_solved_metavariables_drops_is_not_written() {
    for dropped in ["F _", "fw3 z _ l"] {
        let steps = [8, 16, 32].map(|depth| {
            let nest = nest(dropped, depth, "zero");
            let text = with_what_a_call_drops(&format!("h (B z) (cz {nest} zero)"));
            let (status, steps, said) = goal_in_full(&text, None);
            assert_eq!(status, Status::Admitted, "{said}");
            steps
        });
        grows_with_the_size(steps.map(|[elaboration, _]| elaboration));
        grows_with_the_size(steps.map(|[_, kernel]| kernel));
    }
}

/// `p : u z ≡ u z` stands for a `Tt ≡ Tt`, since `One` has one element, and `g p` is `p 0`, which computes from the type of `p` and so
/// names `z`. `w` is a blank that is pruned of `z`. With `g` global, and with `g` bound by `where`: one verdict, since neither call is
/// opened. (A reading through every solved metavariable opens the one that is bound by `where`, and finds `z`.)
#[test]
fn a_call_that_computes_from_a_variables_type_stays_folded_whether_global_or_bound_by_where() {
    let before = "\
record One : Type 0 where

data D : Type 0 where
  d1 : One → ℕ → D

abbrev Tt : One
Tt = record {}

";
    let signature = "g : ◌≡◌ {A = One} Tt Tt → One";
    let goal = "\
goal : (u : ℕ → One) (need : (x y : D) → x ≡ y → ℕ) (lam1 : (ℕ → ℕ) → ℕ) (lam2 : (z : ℕ) → (◌≡◌ {A = One} (u z) (u z) → ℕ) → ℕ) (two : ℕ → ℕ → ℕ) → ℕ
goal u need lam1 lam2 two =
  let F : ◌≡◌ {A = One} Tt Tt → D = λ y. _ in
  two (lam1 (λ z. let w : ℕ = _ in lam2 z (λ p. need (F p) (d1 (g p) w) refl))) (need (F refl) (d1 Tt zero) refl)
";
    for text in [
        format!("{before}abbrev {signature}\ng q = q 0\n\n{goal}"),
        format!("{before}{goal}  where\n    {signature}\n    g q = q 0\n"),
    ] {
        let (status, _, said) = goal_within(&text, None);
        assert_eq!(status, Status::Admitted, "{said}");
    }
}

/// `drops z big` names `z`, which `k` may not, and computes to `big`. Only that call is opened: the nest stays folded (cut from a proof where a type had to be found from under the binder of its lifetimes).
#[test]
fn a_nest_beside_a_variable_that_is_computed_away_stays_folded() {
    for depth in [8, 16, 32, 64] {
        let big = nest("f _ l", depth, "zero");
        let text = compared(&format!("h (drops z {big}) zero"), "k");
        let drops = "abbrev drops : ℕ → ℕ → ℕ\ndrops x y = y\n\n";
        let (status, steps, said) = goal_in_full(&format!("{drops}{text}"), None);
        assert_eq!(status, Status::Admitted, "{said}");
        let most = 1_000 * depth as u64;
        assert!(steps.iter().all(|&s| s < most), "{steps:?} at {depth}");
    }
}

/// The same, with a variable in reach whose type is a record type written in place. That type names nothing that `k` may not, so the nest stays folded.
#[test]
fn a_nest_stays_folded_beside_a_variable_of_a_record_type() {
    for depth in [8, 16, 32, 64] {
        let big = nest("f _ l", depth, "zero");
        let text = compared(&format!("h (drops z {big}) zero"), "k")
            .replace("(l : L) →", "(l : L) (r : ℕ × L) →")
            .replace("two h l =", "two h l r =");
        let drops = "abbrev drops : ℕ → ℕ → ℕ\ndrops x y = y\n\n";
        let (status, steps, said) = goal_in_full(&format!("{drops}{text}"), None);
        assert_eq!(status, Status::Admitted, "{said}");
        let most = 1_000 * depth as u64;
        assert!(steps.iter().all(|&s| s < most), "{steps:?} at {depth}");
    }
}

/// Opening `opens` leaves a call of `cz`, which does not name `z`. Its first argument is few nodes, large written out, and `cz` drops it. So the normal form is the
/// smaller reading, whether `pad` is short or long, and it is the solution.
#[test]
fn the_normal_form_is_the_solution_where_it_is_the_smaller() {
    for pad in [0, 2_000] {
        let steps = [8, 16, 32].map(|depth| {
            let lets: String = (1..=depth)
                .map(|i| format!("let x{i} : ℕ = h x{0} x{0} in ", i - 1))
                .collect();
            let pad = nest("suc _", pad, "zero");
            let text = format!(
                "\
abbrev cz : ℕ → ℕ → ℕ
cz x y = y

abbrev opens : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ
opens h z x0 = {lets}cz x{depth} {pad}

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (h : ℕ → ℕ → ℕ) (x0 : ℕ) → ℕ
goal need lam h x0 =
  let k : ℕ = _ in
  lam (λ z. need k (opens h z x0) refl)
"
            );
            let (status, steps, said) = goal_in_full(&text, None);
            assert_eq!(status, Status::Admitted, "{said}");
            steps
        });
        grows_with_the_size(steps.map(|[elaboration, _]| elaboration));
        grows_with_the_size(steps.map(|[_, kernel]| kernel));
    }
}

/// As in `what_only_the_type_of_a_variable_names_is_not_found`, the normal form of `g p` names `z`, and `g p` does not. Here `drops z` sends the pair to the last reading.
/// The type of `p` names `z` where a type has one element, and the blank is solved whether that call is small or large.
#[test]
fn the_size_of_the_normal_form_moves_no_verdict() {
    for pad in [0, 2_000] {
        let pad = nest("suc _", pad, "zero");
        let (status, _) = goal(&format!(
            "\
record One : Type 0 where

data D : Type 0 where
  d1 : One → ℕ → D

data D2 : Type 0 where
  dd : D → ℕ → D2

abbrev Tt : One
Tt = record {{}}

abbrev g : ◌≡◌ {{A = One}} Tt Tt → D
g q = d1 (q 0) {pad}

abbrev drops : ℕ → ℕ → ℕ
drops x y = y

goal : (u : ℕ → One) (need : (x y : D2) → x ≡ y → ℕ) (lam2 : ((z : ℕ) → ◌≡◌ {{A = One}} (u z) (u z) → ℕ) → ℕ) → ℕ
goal u need lam2 =
  let F : ◌≡◌ {{A = One}} Tt Tt → D2 = λ y. _ in
  lam2 (λ z p. need (F p) (dd (g p) (drops z zero)) refl)
"
        ));
        assert_eq!(status, Status::Admitted);
    }
}

/// `big wv` carries the level of `wv`, which is still open where `unfold` wants `k` whole. Its normal form does not, and is the solution at any size.
#[test]
fn a_call_with_an_open_level_does_not_stay_folded() {
    for pad in [0, 2_000] {
        let pad = nest("suc _", pad, "n");
        let (status, _, said) = goal_within(
            &format!(
                "\
data D5 : Type 0 where
  d5 : ℕ → ℕ → D5

s : ℕ → ℕ
s y = y

data W {{ℓ}} : Type ℓ where
  w0 : W

abbrev big {{ℓ}} : W {{ℓ}} → ℕ → ℕ
big x n = {pad}

abbrev drops : ℕ → ℕ → ℕ
drops x y = y

goal : (need : (x y : D5) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (three : ℕ → ℕ → ℕ → ℕ) (cD : D5 → ℕ) (useW : W {{0}} → ℕ) → ℕ
goal need lam three cD useW =
  let k : D5 = _ in
  let wv : W {{_}} = w0 in
  three (lam (λ z. need k (d5 (big wv zero) (drops z zero)) refl)) (unfold s in cD k) (useW wv)
"
            ),
            None,
        );
        assert_eq!(status, Status::Admitted, "{said}");
    }
}

/// `even` of a long numeral names nothing that `k` may not, and computes to one constructor. No rule computes it any more, and the kernel's comparison costs its length.
#[test]
fn a_call_with_a_small_normal_form_costs_its_length() {
    let big = nest("f _ l", 12, "zero");
    for n in [400, 800, 1_600] {
        let numeral = nest("suc _", n, "zero");
        let text = compared(&format!("h {big} (drops z (even {numeral}))"), "k");
        let before = "\
abbrev drops : ℕ → ℕ → ℕ
drops x y = y

abbrev flip : ℕ → ℕ
flip zero = suc zero
flip (suc n) = zero

abbrev even : ℕ → ℕ
even zero = suc zero
even (suc n) = flip (even n)

";
        let (status, steps, said) = goal_in_full(&format!("{before}{text}"), None);
        assert_eq!(status, Status::Admitted, "{said}");
        assert!(steps.iter().all(|&s| s < 40 * n as u64), "{steps:?} at {n}");
    }
}

/// Opening `op` leaves a call of `g2` that may stay folded. Its second argument is a chain of the function `w`, bound by `where`, which costs the square of its
/// length to read call by call. Those steps take room, so the normal form, which drops the chain, ends first.
#[test]
fn a_chain_beneath_a_folded_call_takes_room() {
    for n in [1_000, 2_000, 4_000] {
        let (pad, chain) = (nest("suc _", 1_100, "y"), nest("w _", n, "zero"));
        let (status, steps, said) = goal_within(
            &format!(
                "\
abbrev padded : ℕ → ℕ
padded y = {pad}

abbrev g2 : ℕ → ℕ → ℕ
g2 x y = x

abbrev op : (ℕ → ℕ) → ℕ → ℕ
op w z = g2 (padded zero) {chain}

goal : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (h : ℕ → ℕ → ℕ) → ℕ
goal need lam h =
  let k : ℕ = _ in
  lam (λ z. need k (h (op w z) zero) refl)
  where
    w : ℕ → ℕ
    w n = elim n [ zero ↦ suc zero | suc m ↦ m ]
"
            ),
            None,
        );
        assert_eq!(status, Status::Admitted, "{said}");
        assert!(steps < 40 * n as u64, "{steps} at {n}");
    }
}

/// The types of `h` and `y` hold the implicit argument of `app`, which is still open where `unfold` wants `k` whole. `big (h y) zero` names both, and its normal form neither.
#[test]
fn a_call_on_variables_of_an_open_type_does_not_stay_folded() {
    for pad in [0, 2_000] {
        let pad = nest("suc _", pad, "n");
        let (status, _, said) = goal_within(
            &format!(
                "\
data D5 : Type 0 where
  d5 : ℕ → ℕ → D5

s : ℕ → ℕ
s y = y

abbrev big : ℕ → ℕ → ℕ
big w n = {pad}

abbrev drops : ℕ → ℕ → ℕ
drops x y = y

app : {{A : Type 0}} → ((A → ℕ) → A → ℕ) → A → ℕ
app k w = k (λ x. zero) w

goal : (need : (x y : D5) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (three : ℕ → ℕ → ℕ → ℕ) (cD : D5 → ℕ) → ℕ
goal need lam three cD =
  app (λ h y.
    let k : D5 = _ in
    three (lam (λ z. need k (d5 (big (h y) zero) (drops z zero)) refl)) (unfold s in cD k) zero) zero
"
            ),
            None,
        );
        assert_eq!(status, Status::Admitted, "{said}");
    }
}

/// `B` is found under the binder of `r`, a record whose second field's type depends on its first. Each time it is solved with the very term that stands written in `wanted`:
/// a call is opened only where its arguments cannot be written without `r`.
#[test]
#[expect(clippy::disallowed_methods, reason = "a test reads what it likes")]
fn a_call_is_opened_only_where_its_arguments_cannot_do_without_the_variable() {
    let before = "\
abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

abbrev twice : (ℕ → ℕ) → ℕ → ℕ
twice g zero = zero
twice g (suc n) = g (g n)

abbrev First : ℕ → Type 0
First n = pred n ≡ zero

abbrev safe : (n : ℕ) → First n → ℕ
safe n p = pred n

abbrev Both : Type 0 → Type 0 → Type 0
Both X Y = X × Y

";
    for (second, solution) in [
        ("n ≡ f (pred n) l", "m ≡ f (pred m) l"),
        ("n ≡ f (safe n p) l", "m ≡ f (pred m) l"),
        (
            "(i : ℕ) → f i l ≡ f (safe n p) l",
            "(i : ℕ) → f i l ≡ f (pred m) l",
        ),
        (
            "n ≡ twice (λ i. f (safe n p) l) n",
            "m ≡ twice (λ i. f (pred m) l) m",
        ),
        (
            "Both ℕ ((i : ℕ) → i ≡ safe n p)",
            "Both ℕ ((i : ℕ) → i ≡ pred m)",
        ),
        ("Both ℕ (ℕ × n ≡ safe n p)", "Both ℕ (ℕ × m ≡ pred m)"),
        (
            "n ≡ (elim (pred n) as (λ x. ℕ) [ zero ↦ n | suc i ↦ safe n p ])",
            "m ≡ (elim (pred m) as (λ x. ℕ) [ zero ↦ m | suc i ↦ pred m ])",
        ),
    ] {
        // (`x`, whose type is a record type written in place, is among the variables that `B` may name)
        let with = |b: &str| {
            format!(
                "(m : ℕ) (l : L) (x : ℕ × L) → let B : Type 0 = {b} in let part : ((p : First m) × Second m l p) → B = λ r. r.1 in B"
            )
        };
        let text = format!(
            "{PRELUDE}{before}abbrev Second : (n : ℕ) → L → First n → Type 0\nSecond n l p = {second}\n\nabbrev goal : Type 0\ngoal = {}\n\nabbrev wanted : Type 0\nwanted = {}\n",
            with("_"),
            with(solution)
        );
        let [goal, wanted] = antt_terms::with_large_stack(move |stack| {
            let checked = check_file_with(&text, CheckOptions::under(Limits::on(stack)));
            ["goal", "wanted"].map(|name| {
                let name = format!("{}.{name}", antt_elab::session::TEXT_MODULE);
                let d = checked.globals.lookup(&name).expect("admitted");
                checked.globals.body_hash(d).expect("a definition")
            })
        });
        assert!(goal == wanted, "{second}");
    }
}

/// A chain of wrappers hands its second argument down to `w0`, which drops it. To learn whether `tw n z` can be written without `z` takes 2ⁿ steps in one computation.
/// That reading is broken off, and another ends: the normal form or, beside a nest, the one that opens the wrappers without asking about their arguments.
#[test]
fn an_argument_that_is_dropped_is_not_computed_to_its_end() {
    let wrappers: String = (1..=32)
        .map(|i| format!("abbrev w{i} : ℕ → ℕ → ℕ\nw{i} x y = w{} x y\n\n", i - 1))
        .collect();
    let before = format!(
        "\
abbrev tw : ℕ → ℕ → ℕ
tw zero x = elim x [ zero ↦ suc zero | suc m ↦ zero ]
tw (suc n) x = tw n (tw n x)

abbrev w0 : ℕ → ℕ → ℕ
w0 x y = x

{wrappers}"
    );
    let n = nest("suc _", 40, "zero");
    for kept in ["zero".to_string(), nest("f _ l", 32, "zero")] {
        let text = compared(&format!("w32 {kept} (tw {n} z)"), "k");
        let (status, steps, said) = goal_in_full(&format!("{before}{text}"), None);
        assert_eq!(status, Status::Admitted, "{said}");
        assert!(steps.iter().all(|&s| s < 10_000), "{steps:?}");
    }
}

/// The second argument of `first` can be written without `z`, but it is few nodes and large written out. So `first` is opened.
#[test]
fn a_call_is_opened_where_an_argument_that_it_drops_is_large_written_out() {
    for (kept, most) in [(nest("f _ l", 32, "zero"), 10_000), ("zero".into(), 2_000)] {
        for depth in [16, 32, 64] {
            let lets: String = (1..=depth)
                .map(|i| format!("let y{i} : ℕ = h y{0} y{0} in ", i - 1))
                .collect();
            let before = format!(
                "\
abbrev first : ℕ → ℕ → ℕ
first x y = x

abbrev opens : (ℕ → ℕ → ℕ) → L → ℕ → ℕ
opens h l z = let y0 : ℕ = first zero z in {lets}first {kept} y{depth}

"
            );
            let text = compared("opens h l z", "k");
            let (status, steps, said) = goal_in_full(&format!("{before}{text}"), None);
            assert_eq!(status, Status::Admitted, "{said}");
            assert!(steps.iter().all(|&s| s < most), "{steps:?} at {depth}");
        }
    }
}

/// The call of `par` holds `drops z` on a long argument. Which reading ends first turns on the length, and each costs a few dozen steps a unit.
#[test]
fn a_call_round_one_that_drops_the_variable_costs_its_length() {
    let before = "\
abbrev drops : ℕ → ℕ → ℕ
drops x y = y

abbrev flip : ℕ → ℕ
flip zero = suc zero
flip (suc n) = zero

abbrev par : ℕ → ℕ
par zero = zero
par (suc n) = flip (par n)

";
    for length in [300, 750, 1_500, 3_000, 6_000] {
        let long = nest("suc _", length, "(h zero zero)");
        let text = compared(&format!("par (suc (drops z {long}))"), "k");
        let (status, steps, said) = goal_in_full(&format!("{before}{text}"), None);
        assert_eq!(status, Status::Admitted, "{said}");
        let most = 60 * length as u64;
        assert!(steps.iter().all(|&s| s < most), "{steps:?} at {length}");
    }
}
