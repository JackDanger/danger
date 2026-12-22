// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a nest of records in which a field calls the field below twice, compared at parameters that the fields drop. Unfolded, the two functions of a level are compared at
//! each argument, which doubles with each level. Conversion must compare them once, as functions.

use antt_elab::session::{CheckOptions, Status, check_file_with};

const HEAD: &str = "data N : Type 0 where
  z : N
  s : N → N

data G : Type 0 where
  leaf : N → G
  node : G → G → G

record Ty : Type 1 where
  D : Type 0
  code : D → G
  same : (x : D) → Path G (code x) (code x)
  Fam : D → Type 0
  tag : N

abbrev w : Ty → Ty
w T = record {
  D = T.D × T.D;
  code = λ p. node (T.code p.0) (T.code p.1);
  same = λ p i. node (T.same p.0 i) (T.same p.1 i);
  Fam = λ p. T.Fam p.0 × T.Fam p.1;
  tag = T.tag }

abbrev r0 : N → Ty
r0 a = record { D = N; code = λ x. leaf x; same = λ x _. leaf x; Fam = λ _. N; tag = a }

record Wide : Type 0 where
  v : N × N × N × N × N × N × N × N × N × N × N × N
  tag : N

abbrev wide0 : N → Wide
wide0 a = record { v = (z, z, z, z, z, z, z, z, z, z, z, z); tag = a }

abbrev pass0 : {A : Type 0} → Wide → A → A
pass0 b x = x
";

/// The steps of the claim that `left` and `right` of type `ty` are equal, over the nest to depth `n`, for which `#` stands, and `more` declarations.
fn steps(n: usize, more: &str, [ty, left, right]: [&str; 3], on: antt_terms::StackBudget) -> u64 {
    let mut text = HEAD.to_string();
    for (k, j) in (1..=n).zip(0..) {
        text += &format!("\nabbrev r{k} : N → Ty\nr{k} a = w (r{j} a)\n");
    }
    // (two chains so long that the refusal of `a` against `b` shows late)
    for (k, j) in (1..=60).zip(0..) {
        text += &format!(
            "\nabbrev wide{k} : N → Wide\nwide{k} a = record {{ v = (wide{j} a).v; tag = (wide{j} a).tag }}\n\n\
             abbrev pass{k} : {{A : Type 0}} → Wide → A → A\npass{k} b x = pass{j} b x\n"
        );
    }
    let claim = format!(
        "{more}\nclaim : (a b : N) (x : (r# b).D) → Path ({ty}) ({left}) ({right})\nclaim a b x = λ _. {right}\n"
    );
    text += &claim.replace('#', &n.to_string());
    let checked = check_file_with(&text, CheckOptions::on(on));
    let claim = (checked.decls.iter().find(|d| d.name == "claim")).expect("declared");
    assert_eq!(claim.status, Status::Admitted, "{left} at {n}");
    claim.steps.elaboration + claim.steps.kernel
}

#[test]
fn a_nest_of_40_levels_costs_at_most_ten_times_one_of_20() {
    let path = "(x : (r# b).D) → Path G ((r# b).code x) ((r# b).code x)";
    let passed = "(r# b).code (pass60 (wide40 b) x)";
    let claims = [
        ["(r# b).D → G", "(r# a).code", "(r# b).code"],
        [path, "(r# a).same", "(r# b).same"],
        ["Type 0", "(r# a).Fam x", "(r# b).Fam x"],
        ["G", "(r# b).code (pass60 (wide40 a) x)", passed],
        ["G", "(r# a).code (pass60 (wide40 a) x)", passed],
    ];
    antt_terms::with_large_stack(move |stack| {
        for claim in claims {
            let [short, long] = [20, 40].map(|n| steps(n, "", claim, stack));
            assert!(long < 10 * short, "{claim:?}: {long} at 40, {short} at 20");
        }
    });
}

#[test]
fn a_case_that_no_argument_picks_is_not_computed() {
    let nest = |n| format!("{}z{}", "(s ".repeat(n), ")".repeat(n));
    let more = format!(
        "\nabbrev dbl : N → N\ndbl z = z\ndbl (s m) = s (s (dbl m))\n\nabbrev exp : N → N\nexp z = s z\nexp (s m) = dbl (exp m)\n\n\
         abbrev add : N → N → N\nadd z n = n\nadd (s m) n = s (add m n)\n\nabbrev last : N → N → N\nlast z a = a\nlast (s m) a = last m a\n\n\
         abbrev n13 : N\nn13 = {0}\n\nabbrev row : N → N → N\nrow a z = z\nrow a (s z) = z\nrow a (s (s _)) = last (exp {1}) a\n\n\
         abbrev none : N\nnone = z\n\nabbrev one : N\none = s z\n\nabbrev table : N → record {{ read : N → N }}\ntable a = record {{ read = row a }}\n\n\
         abbrev after : N → record {{ read : N → N }}\nafter z = table z\nafter (s n) = after n\n\nabbrev tagged : N → record {{ read : N → N }}\ntagged a = after (exp {1})\n",
        nest(13),
        nest(30)
    );
    // (at data the reads may lie far apart; at names they follow each other)
    let far = |long: &str, a| {
        let read = |n, key| {
            format!(
                "(node (leaf ({})) (leaf ((table {a}).read {key})))",
                long.replace('n', n)
            )
        };
        format!("node {} {}", read("n13", "z"), read("(s n13)", "(s z)"))
    };
    let near = |long: &str, a| {
        let reads = format!("node (leaf ((table {a}).read none)) (leaf ((table {a}).read one))");
        format!("node (leaf ({})) ({reads})", long.replace('n', "n13"))
    };
    antt_terms::with_large_stack(move |stack| {
        let (long, other) = ("exp (s n)", "add (exp n) (exp n)");
        steps(0, &more, ["G", &far(long, "a"), &far(other, "b")], stack);
        steps(0, &more, ["G", &near(long, "a"), &near(other, "b")], stack);
        // (both tables unfold to one call, which is dear to run)
        let shared = |side: String| {
            side.replace("table", "tagged")
                .replace("read z", "read a")
                .replace("read (s z)", "read b")
        };
        steps(
            0,
            &more,
            ["G", &shared(far(long, "a")), &shared(far(other, "b"))],
            stack,
        );
    });
}
