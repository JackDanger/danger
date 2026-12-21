// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which parameters of its `mod _` blocks a definition uses, as `antt report` tells it.

use crate::elab::modules::BlockUse;
use crate::session::{CheckOptions, Checked, Status, check_file_with};

const SRC: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Way : ℕ → ℕ → Type 0 where
  base : Way zero zero
  more : (n m : ℕ) → Way n m → Way (suc n) (suc n)

outside : ℕ
outside = zero

mod _ {n m : ℕ} (w : Way n m) (k : ℕ) where
  abbrev up : ℕ
  up = suc n

  by-the-body : ℕ
  by-the-body = suc k

  by-a-type : Way n m
  by-a-type = w

  by-a-sibling : ℕ → ℕ
  by-a-sibling x = by-the-body

  step : Way up up
  step = more n m w

  sealed : ℕ
  sealed = suc n

  by-a-sealed-one : Way sealed sealed → ℕ
  by-a-sealed-one _ = zero

  wrong : ℕ
  wrong = w

after : Way (up base zero) (up base zero)
after = step base zero

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

mod _ (a : ℕ) where
  outer : ℕ
  outer = zero

  mod _ (b : ℕ) where
    inner : ℕ
    inner = a

    idle : ℕ
    idle = outer

    mod _ (c : ℕ) where
      deep : ℕ
      deep = inner

  after-the-inner-block : ℕ
  after-the-inner-block = idle zero

mod _ (a b : ℕ) where
  fn : ℕ → ℕ
  fn x = x

  a-longer-spine : fn zero ≡ fn zero
  a-longer-spine = λ _. fn zero

mod _ (a : ℕ) where
  mutual
    ev : ℕ → ℕ
    ev zero = zero
    ev (suc x) = od x

    od : ℕ → ℕ
    od zero = a
    od (suc x) = ev x

  after-the-mutual-block : ℕ
  after-the-mutual-block = ev zero

mod _ (i : 𝕀) (φ : 𝔽) (p : zero ≡ zero) where
  at-a-dimension : ℕ
  at-a-dimension = p i
";

fn with<R: Send + 'static>(
    for_a_report: bool,
    f: impl FnOnce(&Checked) -> R + Send + 'static,
) -> R {
    antt_terms::with_large_stack(move |stack| {
        f(&check_file_with(
            SRC,
            CheckOptions {
                for_a_report,
                ..CheckOptions::on(stack)
            },
        ))
    })
}

fn of<'c>(c: &'c Checked, n: &str) -> Option<&'c BlockUse> {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    d.block_use.as_deref()
}

/// The names of the parameters at which `mask` holds.
fn names<'u>(u: &'u BlockUse, mask: &[bool]) -> Vec<&'u str> {
    (u.parameters.iter().zip(mask))
        .filter(|(_, on)| **on)
        .map(|(name, _)| name.as_str())
        .collect()
}

/// A parameter is used if the elaborated signature or body mentions it, or if the type of a used parameter does. A sibling's mention counts by what
/// the sibling uses, though in the term it is applied to all the block's parameters.
#[test]
fn what_a_definition_uses_of_its_blocks_parameters() {
    with(true, |c| {
        for (n, by_signature, used) in [
            ("up", vec![], vec!["n"]),
            ("by-the-body", vec![], vec!["k"]),
            ("by-a-type", vec!["n", "m"], vec!["n", "m", "w"]),
            ("by-a-sibling", vec![], vec!["k"]),
            ("step", vec!["n"], vec!["n", "m", "w"]),
        ] {
            let u = of(c, n).unwrap_or_else(|| panic!("{n} stands under a block"));
            assert_eq!(u.parameters, ["n", "m", "w", "k"], "{n}");
            assert_eq!(
                names(u, &u.by_signature),
                by_signature,
                "{n}: by its signature"
            );
            assert_eq!(names(u, &u.used), used, "{n}: by signature and body");
        }
    });
}

/// Nested blocks are one telescope, and a sibling of an outer block counts by its shorter set. A parameter over `𝕀` or `𝔽` counts like any other. Where
/// the analysis cannot tell, it says "used": of a definition of an inner block that is named after that block, and of a member of a `mutual` block.
#[test]
fn nested_blocks_and_where_it_errs() {
    with(true, |c| {
        for (n, parameters, used) in [
            ("idle", vec!["a", "b"], vec![]),
            ("deep", vec!["a", "b", "c"], vec!["a"]),
            ("at-a-dimension", vec!["i", "φ", "p"], vec!["i", "p"]),
            // (`idle` uses nothing, but here it is applied to `a` and `zero`, not to its blocks' own variables)
            ("after-the-inner-block", vec!["a"], vec!["a"]),
            // (`ev` uses `a` through `od`; the analysis knows nothing of either)
            ("after-the-mutual-block", vec!["a"], vec!["a"]),
        ] {
            let u = of(c, n).unwrap_or_else(|| panic!("{n} stands under a block"));
            assert_eq!(u.parameters, parameters, "{n}");
            assert_eq!(names(u, &u.used), used, "{n}");
        }
        assert!(of(c, "ev").is_none() && of(c, "od").is_none());
    });
}

/// A signature that names a definition which takes more than it uses carries the rest, at each mention, from inside the block and from outside, unless it is cited by its twin. The
/// definition goes by its kernel name, as in `depends_on`.
#[test]
fn what_a_signature_carries() {
    with(true, |c| {
        let rows = |n: &str| -> Vec<(String, u32, u32)> {
            (of(c, n)
                .map(|u| u.carried.clone())
                .unwrap_or_default()
                .into_iter())
            .map(|r| {
                let name = crate::report::definition_name(c, r.definition);
                (name.expect("it is admitted"), r.mentions, r.unused)
            })
            .collect()
        };
        assert_eq!(
            rows("by-a-sealed-one"),
            [("scratch.T.sealed".to_string(), 2, 3)]
        );
        // (an `abbrev`'s mention from inside its block is its twin, which takes just what it uses)
        assert_eq!(rows("step"), []);
        assert_eq!(rows("by-a-type"), []);
        // (applied to more than its blocks' parameters: one mention for each spine)
        assert_eq!(rows("a-longer-spine"), [("scratch.T.fn".to_string(), 2, 2)]);
        // (under no block itself)
        assert_eq!(rows("after"), [("scratch.T.up".to_string(), 2, 3)]);
        assert!(of(c, "after").is_some_and(|u| u.parameters.is_empty()));
    });
}

/// Nothing is told of a definition under no parameter whose signature carries nothing, of one that is refused, or where it was not asked for. The verdicts and the steps are the same
/// with it and without.
#[test]
fn where_nothing_is_told() {
    let told = with(true, |c| {
        assert!(of(c, "outside").is_none());
        let wrong = (c.decls.iter().find(|d| d.name == "wrong")).expect("a report");
        assert_eq!(wrong.status, Status::Rejected);
        assert!(wrong.block_use.is_none());
        (c.decls.iter().map(|d| {
            (
                d.name.clone(),
                d.status,
                d.steps.elaboration,
                d.steps.kernel,
            )
        }))
        .collect::<Vec<_>>()
    });
    let untold = with(false, |c| {
        assert!(c.decls.iter().all(|d| d.block_use.is_none()));
        (c.decls.iter().map(|d| {
            (
                d.name.clone(),
                d.status,
                d.steps.elaboration,
                d.steps.kernel,
            )
        }))
        .collect::<Vec<_>>()
    });
    assert_eq!(told, untold);
}

/// What has no body in sight may use all that it takes.
#[test]
fn a_mention_of_what_has_no_body_uses_all() {
    const TEXT: &str = "data ℕ : Type 0 where
  zero : ℕ

mod _ (a b : ℕ) where
  wrong : ℕ
  wrong = ℕ

  axiom assumed : ℕ

  over-the-refused : ℕ
  over-the-refused = wrong

  over-the-axiom : ℕ
  over-the-axiom = assumed
";
    antt_terms::with_large_stack(|stack| {
        let opts = CheckOptions {
            for_a_report: true,
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        let c = check_file_with(TEXT, opts);
        for n in ["over-the-refused", "over-the-axiom"] {
            let its = of(&c, n).expect("told");
            assert_eq!(names(its, &its.used), ["a", "b"], "{n}");
        }
    });
}
