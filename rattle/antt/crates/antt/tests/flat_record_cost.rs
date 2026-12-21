// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A record whose every field's type names the fields before it. To type a projection, antt makes the type of that field alone.

use antt_elab::session::{Status, check_file};

/// A record of `n` fields, the type of each an application to all the earlier ones, and `rest`. The steps of `t`: of its elaboration, and of the kernel's check.
fn steps(n: usize, rest: impl Fn(&[String]) -> String) -> (u64, u64) {
    let names: Vec<String> = (0..n).map(|k| format!("f{k}")).collect();
    let mut text = String::from(
        "data ℕ : Type 0 where\n  zero : ℕ\n\ndata L : Type 0 where\n  nil : L\n  cons : ℕ → L → L\n\nabbrev Own : L → Type 0\nOwn l = ℕ\n\nrecord R : Type 0 where\n",
    );
    for k in 0..n {
        let earlier = (names[..k].iter()).fold("nil".to_string(), |l, f| format!("(cons {f} {l})"));
        text += &format!("  f{k} : Own {earlier}\n");
    }
    text += &format!("\n{}", rest(&names));
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&text, stack);
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
        (t.steps.elaboration, t.steps.kernel)
    })
}

#[track_caller]
fn grows_with_the_fields(cost: impl Fn(usize) -> (u64, u64)) {
    let (small, large) = (cost(40), cost(160));
    // (four times the fields: sixteen times the steps if each field's type is made)
    assert!(
        large.0 < 6 * small.0 && large.1 < 6 * small.1,
        "{small:?} {large:?}"
    );
}

#[test]
fn a_projection_makes_the_type_of_its_own_field_alone() {
    grows_with_the_fields(|n| {
        steps(n, |names| {
            format!("t : R → ℕ\nt r = r.{}\n", names[names.len() - 1])
        })
    });
}

/// A field that is defined by its boundary, each over the one before: to type a use of the last took twice the steps for each field more.
#[test]
fn a_chain_of_defined_fields_is_not_walked_once_for_each_path() {
    let mut text = String::from(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata At (n : ℕ) : Type 0 where\n  at : At n\n\nrecord X : Type 0 where\n  m0 : (i : 𝕀) → ℕ [ 0 = 0 ↦ zero ]\n",
    );
    for k in 0..40 {
        text += &format!(
            "  f{k} : At (m{k} 0)\n  m{} : (i : 𝕀) → ℕ [ 0 = 0 ↦ suc (m{k} 0) ]\n",
            k + 1
        );
    }
    text += "\nt : (c : X) → At (c.m40 0)\nt c = at\n";
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&text, stack);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert!(d.steps.elaboration + d.steps.kernel < 100_000, "{}", d.name);
        }
    })
}

/// A telescope each entry of which applies a record type to all the entries before it: its elaboration grows with the square of its length, as its text does.
#[test]
fn a_telescope_of_dependent_entries_costs_what_its_text_does() {
    let cost = |n: usize| {
        let entry = |j: usize| {
            let earlier: String = (0..j).map(|i| format!(" f{i}")).collect();
            format!(" (f{j} : O{j}{earlier})")
        };
        let telescope = |k: usize| (0..k).map(entry).collect::<String>();
        let mut text = String::from("data ℕ : Type 0 where\n  zero : ℕ\n\n");
        for k in 0..n {
            text += &format!("record O{k}{} : Type 0 where\n  v : ℕ\n\n", telescope(k));
        }
        let all: String = (0..n).map(|i| format!(" f{i}")).collect();
        text += &format!("t :{} → ℕ\nt{all} = zero\n", telescope(n));
        antt_terms::with_large_stack(move |stack| {
            let c = check_file(&text, stack);
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
            t.steps.elaboration
        })
    };
    let (small, large) = (cost(30), cost(60));
    // (twice the length: four times the steps; with the cube it was over six)
    assert!(large < 5 * small, "{small} {large}");
}

/// The same where each entry applies a definition: past 64 arguments two such calls are still one value at sight.
#[test]
fn a_telescope_of_folded_calls_has_no_cliff_at_64_entries() {
    let cost = |n: usize| {
        let names = |k: usize| (0..k).map(|i| format!(" f{i}")).collect::<String>();
        let telescope = |k: usize| {
            (0..k)
                .map(|j| format!(" (f{j} : O{j}{})", names(j)))
                .collect::<String>()
        };
        let mut text =
            String::from("data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev O0 : Type 0\nO0 = ℕ\n\n");
        for k in 1..n {
            text += &format!(
                "abbrev O{k} :{} → Type 0\nO{k}{} = ℕ\n\n",
                telescope(k),
                names(k)
            );
        }
        text += &format!("t :{} → ℕ\nt{} = zero\n", telescope(n), names(n));
        antt_terms::with_large_stack(move |stack| {
            let c = check_file(&text, stack);
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
            t.steps.elaboration
        })
    };
    let (small, large) = (cost(50), cost(100));
    // (a call is made anew wherever it is the type of an argument, at a step for some sixteen of its own)
    assert!(large < 7 * small, "{small} {large}");
}

/// A long call that is equal at sight spends the decisions in place that its arguments would have taken. Else the call beside it, which differs, is refused at once and unfolded
/// where it stands, and the judgment round the two is too cheap to be remembered: 2¹⁴ meetings, 2,500,000 steps.
#[test]
fn a_long_call_that_is_equal_at_sight_leaves_its_neighbors_as_they_were() {
    let (arrows, names) = (
        |k| "B → ".repeat(k),
        |k| (0..k).map(|i| format!(" x{i}")).collect::<String>(),
    );
    let (list, at) = (
        format!("{}nil{}", "(cons n ".repeat(15), ")".repeat(15)),
        |k| " n".repeat(k),
    );
    let mut text = format!(
        "data B : Type 0 where\n  e : B\n  l r : B → B\n\ndata Ls : Type 0 where\n  nil : Ls\n  cons : B → Ls → Ls\n\ndata T : Type 0 where\n  leaf : T\n  node : T → T → T\n\n\
         abbrev C : {}T\nC{} = leaf\n\nabbrev M : {}T → T\nM{} t = leaf\n\nabbrev k : Ls → T → T → Ls\nk xs c t = xs\n\n\
         abbrev a1 : B → Ls\na1 n = k {list} (C{}) (M{} leaf)\n\nabbrev a2 : B → Ls\na2 n = k {list} (C{}) (M{} (node leaf leaf))\n\n\
         data P : (B → Ls) → B → Type 0 where\n  mk : (f : B → Ls) (n : B) → P f n\n\nabbrev F0 : (B → Ls) → B → Type 0\nF0 f n = P f n\n\n",
        arrows(64),
        names(64),
        arrows(60),
        names(60),
        at(64),
        at(60),
        at(64),
        at(60)
    );
    for i in 1..=14 {
        let j = i - 1;
        text += &format!(
            "abbrev F{i} : (B → Ls) → B → Type 0\nF{i} f n = F{j} f (l n) × F{j} f (r n)\n\n"
        );
    }
    text += "t : F14 a1 e → F14 a2 e\nt x = x\n";
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&text, stack);
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
        assert!(t.steps.kernel < 100_000, "{}", t.steps.kernel);
    })
}

/// A record each field of which has a type over all the fields before it, and a call that is given every field of a variable: its elaboration grows as its text does.
#[test]
fn the_fields_of_a_variable_are_the_same_handles_wherever_they_are_written() {
    let cost = |n: usize| {
        let names = |k: usize, of: &str| (0..k).map(|i| format!(" {of}f{i}")).collect::<String>();
        let entry = |j: usize| format!("f{j} : O{j}{}", names(j, ""));
        let telescope = |k: usize| {
            (0..k)
                .map(|j| format!(" ({})", entry(j)))
                .collect::<String>()
        };
        let mut text =
            String::from("data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev O0 : Type 0\nO0 = ℕ\n\n");
        for k in 1..=n {
            text += &format!(
                "abbrev O{k} :{} → Type 0\nO{k}{} = ℕ\n\n",
                telescope(k),
                names(k, "")
            );
        }
        let fields: String = (0..n).map(|j| format!("  {}\n", entry(j))).collect();
        let given: String = (0..n).map(|j| format!(" (c.f{j})")).collect();
        text +=
            &format!("record R : Type 0 where\n{fields}\nt : (c : R) → O{n}{given}\nt c = zero\n");
        antt_terms::with_large_stack(move |stack| {
            let c = check_file(&text, stack);
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
            t.steps.elaboration
        })
    };
    let (small, large) = (cost(30), cost(60));
    // (twice the fields: the elaborator makes each type, at a step for some sixteen of its arguments)
    assert!(2 * large < 7 * small, "{small} {large}");
}

/// A goal too long to write out is shown with the `let`s named. A field of a variable is not taken for the `let` that happens to be bound to it.
#[test]
fn a_field_of_a_variable_is_shown_as_it_was_written() {
    let lets: String = (1..=20)
        .map(|k| format!("      let T{k} : Type 0 = And T{j} T{j} in\n", j = k - 1))
        .collect();
    let text = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n\ndata Box (n : ℕ) : Type 0 where\n  box : Box n\n\ndata And (A B : Type 0) : Type 0 where\n  mk : And A B\n\n\
         record R : Type 0 where\n  a : ℕ\n  b : ℕ\n\nabbrev at : (A : Type 0) → A → ℕ\nat A _ = zero\n\n\
         t : (c : R) → ℕ\nt c = let y = c.a in\n      let T0 : Type 0 = Box c.b in\n{lets}      at (And T20 (Box c.a)) zero\n"
    );
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&text, stack);
        let said = c.decls.iter().find(|d| d.name == "t").expect("t").errors[0].words();
        assert!(said.contains("And T20 (Box c.a)"), "{said}");
    })
}

/// A first field that decides spends the decisions in place that all the fields would have taken. Else the difference behind it shows at once, and the dear call is unfolded.
#[test]
fn a_first_field_that_decides_leaves_its_neighbors_as_they_were() {
    let fields: String = (0..14).map(|k| format!("  f{k} : ℕ\n")).collect();
    let text = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nrecord R : Type 0 where\n{fields}\n\
         abbrev both : ℕ → ℕ → ℕ\nboth zero y = y\nboth (suc x) y = y\n\n\
         abbrev dear : ℕ → ℕ → ℕ\ndear zero x = x\ndear (suc n) x = both (dear n x) (dear n (both x x))\n\n\
         abbrev g : R → R → R → ℕ → ℕ\ng p q r zero = zero\ng p q r (suc n) = dear 16 zero\n\nabbrev out : ℕ → ℕ\nout x = zero\n\n\
         t : (P : ℕ → Type 0) (h : ℕ → R) (k : ℕ → ℕ) (y : ℕ) → P (out (g (h (k y)) (h (k y)) (h (k y)) zero)) → P (out (g (h (k y)) (h (k y)) (h (k y)) (suc zero)))\nt P h k y p = p\n"
    );
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&text, stack);
        let t = c.decls.iter().find(|d| d.name == "t").expect("t");
        assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
        assert!(t.steps.kernel < 20_000, "{}", t.steps.kernel);
    })
}

/// A record of `n` steps nested by `before`, and the flat record whose field `k` has its step's type at the nested record rebuilt from the fields before it: every third level by a call of `after{k}`, the others by a literal. Returns each declaration's steps.
fn flat_over_nested(n: usize, rest: impl Fn(&str) -> String) -> Vec<(String, u64)> {
    let mut text =
        String::from("data ℕ : Type 0 where\n  zero : ℕ\n\nrecord N0 : Type 0 where\n  x : ℕ\n\n");
    let (mut flat, mut built, mut viewed) = (
        String::from("record In : Type 0 where\n  f0 : N0\n"),
        "f0".to_string(),
        "c.f0".to_string(),
    );
    for k in 1..=n {
        let j = k - 1;
        text += &format!(
            "record S{k} (p : N{j}) : Type 0 where\n  v : ℕ\n\nrecord N{k} : Type 0 where\n  before : N{j}\n  now : S{k} before\n\n"
        );
        text += &format!(
            "abbrev after{k} : (p : N{j}) → S{k} p → N{k}\nafter{k} p s = record {{ before = p ; now = s }}\n\n"
        );
        flat += &format!("  f{k} : S{k} {built}\n");
        let level = |before: &str, now: String| match k % 3 {
            0 => format!("(after{k} {before} {now})"),
            _ => format!("(record {{ before = {before} ; now = {now} }})"),
        };
        (built, viewed) = (
            level(&built, format!("f{k}")),
            level(&viewed, format!("(c.f{k})")),
        );
    }
    text += &format!("{flat}\n{}", rest(&viewed));
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&text, stack);
        assert!(
            c.decls.iter().all(|d| d.status == Status::Admitted),
            "{:?}",
            c.decls.last()
        );
        c.decls
            .iter()
            .map(|d| (d.name.clone(), d.steps.elaboration + d.steps.kernel))
            .collect()
    })
}

/// A path of fields is one node, and so is a record of the same parts: copies are not compared level by level.
#[test]
fn a_path_of_fields_is_found_equal_at_sight() {
    let n = 48;
    let up: String = (1..=n)
        .map(|k| format!(" ; f{k} = (p{}).now", ".before".repeat(n - k)))
        .collect();
    let rows = flat_over_nested(n, |viewed| {
        format!(
            "down : In → N{n}\ndown c = {viewed}\n\nup : N{n} → In\nup p = record {{ f0 = p{}{up} }}\n",
            ".before".repeat(n)
        )
    });
    let of = |name: &str| rows.iter().find(|row| row.0 == name).expect("a row").1;
    assert!(
        of("In") < 100_000 && of("down") < 12_000 && of("up") < 50_000,
        "{} {} {}",
        of("In"),
        of("down"),
        of("up")
    );
}

/// Two applications of one path at the end of a long chain of fields are compared with no type made along the chain. The bound fails if each field's type is made.
#[test]
fn the_end_of_two_spines_is_compared_without_types() {
    let (n, uses) = (80, 40);
    let chain: String = (1..=n)
        .map(|k| format!("record N{k} : Type 0 where\n  before : N{}\n\n", k - 1))
        .collect();
    let text = |at: &str| {
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n\nrecord N0 : Type 0 where\n  a : ℕ\n  p : Path ℕ a a\n  q : Path ℕ a a\n\n{chain}\
             t : (w : N{n}) (i j : 𝕀) (P : ℕ → Type 0) → let x : N0 = w{} in {}\nt w i j P = ({})\n",
            ".before".repeat(n),
            vec![format!("(P (x.p i) → P (x{at}))"); uses].join(" × "),
            vec!["(λ h. h)"; uses].join(", ")
        )
    };
    let holds = text(".p i");
    let kernel = antt_terms::with_large_stack(move |stack| {
        let c = check_file(&holds, stack);
        let t = c.decls.last().expect("t");
        assert_eq!(t.status, Status::Admitted);
        t.steps.kernel
    });
    assert!(kernel < 45_000, "{kernel}");
    for other in [".p j", ".q i"] {
        assert_eq!(status_of_t(text(other)), Status::Rejected, "{other}");
    }
}

/// To type a path applied at the end of a chain of fields on a folded call, whose types name no earlier field, no prefix of the chain is made:
/// the work grows as the chain does.
#[test]
fn a_chain_of_fields_that_name_no_other_is_typed_without_its_prefixes() {
    let steps = |n: usize| {
        let chain: String = (1..=n)
            .map(|k| {
                format!(
                    "record N{k} : Type 0 where\n  n : ℕ\n  before : N{}\n\n",
                    k - 1
                )
            })
            .collect();
        let text = format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n\nrecord N0 : Type 0 where\n  p : Path ℕ zero zero\n\n{chain}\
             abbrev d : N{n} → N{n}\nd w = w\n\nt : (w : N{n}) (i : 𝕀) (P : ℕ → Type 0) → P ((d w){path}.p i) → P ((d w){path}.p i)\nt w i P h = h\n",
            path = ".before".repeat(n)
        );
        antt_terms::with_large_stack(move |stack| {
            let c = check_file(&text, stack);
            let t = c.decls.last().expect("t");
            assert_eq!(t.status, Status::Admitted);
            t.steps.elaboration + t.steps.kernel
        })
    };
    let (short, long) = (steps(100), steps(200));
    assert!(long < 3 * short, "{short} {long}");
}

/// Paths, records and calls that differ in one part: a false text for each, beside the true one.
#[test]
fn what_differs_in_one_part_is_another_value() {
    let head = "data ℕ : Type 0 where\n  zero : ℕ\n\nrecord Two : Type 0 where\n  a : ℕ\n  b : ℕ\n\nrecord Owt : Type 0 where\n  b : ℕ\n  a : ℕ\n\n\
                record Mid : Type 0 where\n  i : Two\n  j : Two\n\nrecord Out : Type 0 where\n  m : Mid\n\n\
                f : ℕ → ℕ\nf n = n\n\ng : ℕ → ℕ\ng n = n\n\nk {ℓ} : ℕ → ℕ\nk n = n\n\nh : ℕ → ℕ → ℕ\nh m n = m\n\n";
    let two = |a: &str, b: &str| format!("Q (record {{ a = {a} ; b = {b} }})");
    let swapped = "let u : Two = record { a = x ; b = y } in let w : Owt = record { b = x ; a = y } in P u.a → P";
    let by_steps = "let u : ℕ → ℕ = h x in let w : ℕ → ℕ = h y in P (u x) → P";
    let opened = format!("(unfold f in {}) → ", two("f x", "x"));
    for (from, holds, fails) in [
        (
            "P c.m.i.a → ".into(),
            "P c.m.i.a".into(),
            "P c.m.i.b".into(),
        ),
        (
            "P c.m.i.a → ".into(),
            "P c.m.i.a".into(),
            "P c.m.j.a".to_string(),
        ),
        (two("x", "y") + " → ", two("x", "y"), two("y", "x")),
        (swapped.into(), " w.b".into(), " w.a".into()),
        (by_steps.into(), " (u x)".into(), " (w x)".into()),
        (two("f x", "y") + " → ", two("f x", "y"), two("f y", "y")),
        (two("f x", "y") + " → ", two("f x", "y"), two("g x", "y")),
        (
            two("k {0} x", "y") + " → ",
            two("k {0} x", "y"),
            two("k {1} x", "y"),
        ),
    ] {
        for (to, status) in [(holds, Status::Admitted), (fails, Status::Rejected)] {
            let text = format!(
                "{head}t : (P : ℕ → Type 0) (Q : Two → Type 0) (c : Out) (x y : ℕ) → {from}{to}\nt P Q c x y p = p\n"
            );
            assert_eq!(status_of_t(text.clone()), status, "{text}");
        }
    }
    // a call that was made where `f` unfolds is not the call that is made where it does not
    for (to, status) in [
        (two("x", "x"), Status::Admitted),
        (two("f x", "x"), Status::Rejected),
    ] {
        let text = format!(
            "{head}t : (Q : Two → Type 0) (x : ℕ) → {opened}{} → {to}\nt Q x o p = p\n",
            two("x", "x")
        );
        assert_eq!(status_of_t(text.clone()), status, "{text}");
    }
}

fn status_of_t(text: String) -> Status {
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&text, stack);
        c.decls.iter().find(|d| d.name == "t").expect("t").status
    })
}

/// Every field of a wide record is projected, and each type names a parameter and the first field: memory grows with the fields, not with their square.
#[test]
fn a_projection_binds_only_the_fields_that_its_type_names() {
    let bytes = |n: usize| {
        let fields: String = (0..n).map(|k| format!("  f{k} : P a\n")).collect();
        let parts: String = (0..n).map(|k| format!("(r.f{k}, ")).collect();
        let (pairs, close) = ("P r.a × (".repeat(n), ")".repeat(n));
        let text = format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n\nrecord R (P : ℕ → Type 0) : Type 0 where\n  a : ℕ\n{fields}\nt : (P : ℕ → Type 0) (r : R P) → {pairs}ℕ{close}\nt P r = {parts}zero{close}\n"
        );
        antt_terms::with_large_stack(move |stack| {
            let c = check_file(&text, stack);
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            assert_eq!(t.status, Status::Admitted, "{:?}", t.errors);
            (t.memory.elaboration_peak_bytes, t.memory.kernel_peak_bytes)
        })
    };
    // (tables are weighed from time to time, so a short text shows none)
    let (small, large) = (bytes(2_000), bytes(8_000));
    assert!(
        large.0 < 6 * small.0 && large.1 < 6 * small.1,
        "{small:?} {large:?}"
    );
}

/// `search` tells the code of an `elim` by its node, so a projection's type and the type that an update expects are made from one term.
#[test]
fn a_projections_type_is_made_from_the_fields_own_term() {
    let text = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Of (a : ℕ) : Type 0 where\n  of : Of a\n\nrecord R : Type 0 where\n  a : ℕ\n  law : (n : ℕ) → Of (elim n [ zero ↦ a | suc m ↦ m ])\n\nt : R → R\nt r = record r { law = λ n. search r.law }\n";
    assert_eq!(status_of_t(text.to_string()), Status::Admitted);
}
