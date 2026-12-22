// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A solved metavariable's solution is recorded over its support (spec §5.9).
//!
//! A metavariable is applied to the whole context that it was made in. Where its solution drops an argument, and the call comes to stand
//! in another solution that is applied, the dead argument is a term, which can hold such calls itself. In a nest of calls each with
//! an inferred argument they doubled with each level.

use crate::session::{Checked, DeclReport, Status, check_file};

fn checked(src: String) -> Checked {
    super::with_large_stack(move |_| check_file(&src, antt_terms::StackBudget::UNLIMITED))
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no declaration {name}"))
}

/// The elaboration steps of `name`, which is admitted.
fn elaboration(c: &Checked, name: &str) -> u64 {
    let d = decl(c, name);
    assert_eq!(d.status, Status::Admitted, "{name}: {:?}", d.errors);
    d.steps.elaboration
}

/// The shape of a contract's reading in a program logic: each `ask` leaves `f` and
/// `Post` to be inferred, and states its type by `Post (f a) a`. `t` is a nest of `links` of them.
fn asks(links: usize) -> String {
    let each = |f: &dyn Fn(usize) -> String| (0..links).map(f).collect::<Vec<_>>().join(" ");
    let mut body = format!("done (Q {})", each(&|i| format!("x{i}")));
    for i in (0..links).rev() {
        body = format!("ask h{i} (λ x{i}. {body})");
    }
    format!(
        "\
data N : Type 0 where
  z : N

mod _ (I Res A : Type 0) (Ans : (I → A) → Type 0) {fs} (Q : {args} → Res → Type 0) where
  data Says (Post : I → Res → Type 0) : Type 1 where
    mk : Says Post

  ask : {{f : I → A}} {{Post : A → I → Res → Type 0}} → Ans f → ((x : A) → Says (Post x)) → Says (λ a. Post (f a) a)
  ask h k = mk

  done : (P : Res → Type 0) → Says (λ a r. P r)
  done P = mk

  test : {{Post : I → Res → Type 0}} → Says Post → N
  test w = z

  t : N
  t = test ({body})
",
        fs = each(&|i| format!("(f{i} : I → A) (h{i} : Ans f{i})")),
        args = vec!["A"; links].join(" → "),
    )
}

/// The nest does not double with each link: it grows about with the square of the links, as the text does (each link adds two parameters to the module).
#[test]
fn a_nest_of_calls_with_inferred_arguments_does_not_double() {
    let [eight, twelve, sixteen, twenty] =
        [8, 12, 16, 20].map(|links| elaboration(&checked(asks(links)), "t"));
    assert!(sixteen < 5 * eight, "{eight} {sixteen}");
    assert!(twenty < 4 * twelve, "{twelve} {twenty}");
}

/// A nest against a goal that computes, under a binder that the term itself opens and nothing uses: a `let`, a `λ`, a `where` function beside
/// it. Bare it took 11,710 steps at depth 20. Under any of the three it took 120,000 at 12 and 1.8 M at 16: twice as much for each level.
#[test]
fn a_binder_that_nothing_uses_does_not_make_a_nest_dear() {
    let depth = 20;
    let mut nest = "zero".to_string();
    for i in (0..depth).rev() {
        nest = format!("ask (λ x{i}. twice ({nest}))");
    }
    let goal = format!("G ({}zero{})", "suc (".repeat(depth), ")".repeat(depth));
    let pre = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data And (A B : Type 0) : Type 0 where
  both : A → B → And A B

data Ask (P : ℕ → Type 0) : Type 0 where
  mk : ((x : ℕ) → P x) → Ask P

ask : {P : ℕ → Type 0} → ((x : ℕ) → P x) → Ask P
ask f = mk f

twice : {T : Type 0} → T → And T T
twice a = both a a

abbrev G : ℕ → Type 0
G zero = ℕ
G (suc k) = Ask (λ x. And (G k) (G k))

";
    let bare = elaboration(&checked(format!("{pre}t : {goal}\nt = {nest}\n")), "t");
    for (what, text) in [
        (
            "let",
            format!("t : {goal}\nt = let q : ℕ = zero in {nest}\n"),
        ),
        ("λ", format!("t : ℕ → {goal}\nt = λ q. {nest}\n")),
        (
            "where",
            format!("t : {goal}\nt = {nest}\n  where\n    q : ℕ\n    q = zero\n"),
        ),
    ] {
        let under = elaboration(&checked(format!("{pre}{text}")), "t");
        assert!(under < 2 * bare, "{what}: {under} against {bare}");
    }
}
