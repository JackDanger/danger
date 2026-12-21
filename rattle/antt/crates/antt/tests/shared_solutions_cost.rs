// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guards: inferred solutions that name one another cost as their graph, in the elaboration and in the kernel (docs/elaborator/s5 §5.9).

use antt_elab::session::{Status, check_file};

/// Of `name`, admitted, in `src`: its steps, elaboration and kernel together.
fn steps(src: &str, name: &str) -> u64 {
    let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
    let d = c.decls.iter().find(|d| d.name == name).expect("declared");
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    d.steps.elaboration + d.steps.kernel
}

/// A vector literal of `n` elements, `v`, under `params` parameters of a `mod _`. Its lengths are a chain of inferred solutions,
/// `?nᵢ := suc ?nᵢ₊₁`, each referenced twice.
fn literal(n: usize, params: usize) -> String {
    let len = format!("{}zero{}", "suc (".repeat(n), ")".repeat(n));
    let v = format!("{}nil{}", "cons zero (".repeat(n), ")".repeat(n));
    let (head, indent) = match params {
        0 => (String::new(), ""),
        _ => {
            let names: Vec<String> = (1..=params).map(|k| format!("p{k}")).collect();
            (format!("mod _ ({} : ℕ) where\n", names.join(" ")), "  ")
        }
    };
    format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
         data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)\n\
         abbrev len : ℕ\nlen = {len}\n{head}{indent}abbrev v : Vec ℕ len\n{indent}v = {v}\n"
    )
}

/// At every depth of the context a literal's steps grow about in line with its length, because its lengths are shared and not written
/// out one inside the other.
#[test]
fn a_literal_twice_as_long_costs_about_twice_as_much_at_every_depth() {
    antt_terms::with_large_stack(|_| {
        for params in [0, 2, 8] {
            let short = steps(&literal(128, params), "v");
            let long = steps(&literal(256, params), "v");
            assert!(
                long <= 3 * short,
                "under {params} parameters: {short} steps for 128 elements, {long} for 256"
            );
        }
    })
}

/// This chain names nothing of the context, so it costs about the same at every depth.
#[test]
fn a_chain_that_names_nothing_of_the_context_costs_the_same_at_every_depth() {
    antt_terms::with_large_stack(|_| {
        let by_depth = [0, 2, 8, 32].map(|params| steps(&literal(255, params), "v"));
        assert!(
            by_depth
                .iter()
                .all(|it| *it <= by_depth[1] + by_depth[1] / 10)
                && by_depth[1] < by_depth[0] * 7 / 4,
            "{by_depth:?}"
        );
    })
}

/// Each length is `suc`s over the parameter `k`, beside eight entries that no length names. In a body that others read each length is written out.
#[test]
fn a_chain_over_one_entry_of_the_context_costs_about_its_length_in_a_shut_body() {
    antt_terms::with_large_stack(|_| {
        for (word, most) in [("", 3), ("abbrev ", 4)] {
            let [short, long] = [64, 128].map(|n| {
                let len = format!("{}k{}", "suc (".repeat(n), ")".repeat(n));
                let v = format!("{}w{}", "cons zero (".repeat(n), ")".repeat(n));
                let src = format!(
                    "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
                     data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)\n\
                     mod _ (p1 p2 p3 k p4 p5 p6 p7 : ℕ) (w : Vec ℕ k) where\n  {word}v : Vec ℕ ({len})\n  v = {v}\n"
                );
                steps(&src, "v")
            });
            assert!(
                long <= most * short,
                "{word}v: {short} steps for 64 elements, {long} for 128"
            );
        }
    })
}

/// The fixture's text with six `dup`s, a chain of solutions in a context whose entries name the compiled cases before them.
#[test]
fn a_shared_solutions_type_does_not_write_out_the_compiled_cases() {
    antt_terms::with_large_stack(|_| {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(
            "../../fixtures/surface/accept/clauses/AShortChainIsWrittenOutInACompiledCase.antt",
        );
        let one = std::fs::read_to_string(path).expect("the fixture");
        let six = one.replace(
            "(dup (let q : IS j = il k in q))",
            "(dup (dup (dup (dup (dup (dup (let q : IS j = il k in q)))))))",
        );
        assert_ne!(one, six);
        let c = check_file(&six, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.iter().find(|d| d.name == "qr3").expect("qr3");
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert!(d.steps.elaboration < 2_000_000, "{}", d.steps.elaboration);
        assert!(d.steps.kernel < 2_000_000, "{}", d.steps.kernel);
    })
}

/// Each tube of this `hcom` holds a literal, whose lengths name `k` and nothing else of the context.
#[test]
fn a_solution_made_under_a_face_costs_no_more_in_a_deeper_context() {
    antt_terms::with_large_stack(|_| {
        let n = 64;
        let len = format!("{}k{}", "suc (".repeat(n), ")".repeat(n));
        let v = format!("{}w{}", "cons zero (".repeat(n), ")".repeat(n));
        let kernel: Vec<u64> = ["", "mod _ (p1 p2 p3 p4 p5 p6 p7 p8 : ℕ) where\n"]
            .iter()
            .map(|head| {
                let indent = if head.is_empty() { "" } else { "  " };
                let src = format!(
                    "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
                     data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)\n\
                     {head}{indent}abbrev q : (k : ℕ) (w : Vec ℕ k) → (i : 𝕀) → Vec ℕ ({len})\n\
                     {indent}q k w i = hcom 0 1 ({v}) [ i = 0 ↦ _. {v} | i = 1 ↦ _. {v} ]\n"
                );
                let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
                let d = c.decls.iter().find(|d| d.name == "q").expect("q");
                assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
                d.steps.kernel
            })
            .collect();
        assert!(kernel[1] <= kernel[0] + kernel[0] / 10, "{kernel:?}");
    })
}

/// A `where`-bound function is closed over what it needs: `A` and `a`, of eight parameters, `A`, `a` and `n`.
#[test]
fn a_where_bound_function_that_names_a_shared_solution_is_cut_too() {
    antt_terms::with_large_stack(|_| {
        let chain = format!("{}a{}", "dup (".repeat(10), ")".repeat(10));
        let src = format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
             abbrev Pair {{ℓ}} : Type ℓ → Type ℓ → Type (ℓ + 1)\nPair A B = (P : Type ℓ) → (A → B → P) → P\n\
             abbrev dup {{ℓ}} : {{A : Type ℓ}} → A → Pair A A\ndup a = λ P p. p a a\n\
             abbrev k2 {{ℓ}} : {{A : Type ℓ}} → ℕ → A → ℕ\nk2 n a = n\n\
             mod _ (p1 p2 p3 p4 p5 p6 p7 p8 : ℕ) where\n  abbrev f : (A : Type 0) (a : A) → ℕ → ℕ\n  f A a n = go n\n    where\n    \
             go : ℕ → ℕ\n    go zero = k2 zero ({chain})\n    go (suc m) = go m\n"
        );
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        let go = (d.auxiliary.iter()).find(|a| a.name.ends_with(".@where.go"));
        assert_eq!(go.expect("go").ty, "(A : Type 0) → A → ℕ → ℕ");
    })
}

/// A nest of `depth` calls of `step`, a lemma of a block that takes `{n : ℕ} {t : Tag n … n}`, with `indices` indices, and a proof `w`. So the written type
/// of the implicit `t` names the implicit `n`, `indices` times. The lemma's type names the block's helpers `up` and `upt`, which take all the block's parameters, `w`
/// among them: so the solution of each level's `n` holds the call of the level below, and grows with the nest. (They are abstract: `abbrev`s would be
/// cited by their twins, which leave `w` out.) `under_a_variable`: on the right of
/// `a x =`, so that each blank is made over `x`, which no solution names.
fn nest(depth: usize, indices: usize, under_a_variable: bool) -> String {
    let times = |what: &str, between: &str| vec![what; indices].join(between);
    let (n, k, up) = (times("n", " "), times("k", " "), times("up", " "));
    let (ty, left) = match under_a_variable {
        true => ("ℕ → One", "a x"),
        false => ("One", "a"),
    };
    format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
         data Tag : {arrows} → Type 0 where\n  tag : (n : ℕ) → Tag {n}\n\
         data One : Type 0 where\n  one : One\n\
         data Way : (n : ℕ) → Tag {n} → Type 0 where\n  base : Way zero (tag zero)\n  \
         more : (n : ℕ) (t : Tag {n}) → Way n t → (k : ℕ) (u : Tag {k}) → Way k u\n\
         done : {{n : ℕ}} {{t : Tag {n}}} → Way n t → One\ndone _ = one\n\
         mod _ {{n : ℕ}} {{t : Tag {n}}} (w : Way n t) where\n  up : ℕ\n  up = suc n\n  \
         upt : Tag {up}\n  upt = tag up\n  step : Way up upt\n  step = more n t w up upt\n\
         a : {ty}\n{left} = done {calls}base{closed}\n",
        arrows = times("ℕ", " → "),
        calls = "(step ".repeat(depth),
        closed = ")".repeat(depth),
    )
}

/// Written out, each type holds the chain below it as a tree, and four levels more cost some eighty times as much.
#[test]
fn a_nest_whose_implicits_types_name_earlier_implicits_costs_a_polynomial_in_its_depth() {
    antt_terms::with_large_stack(|_| {
        for (indices, under_a_variable) in
            [(1, false), (8, false), (40, false), (1, true), (40, true)]
        {
            let [short, long] = [24, 48].map(|depth| {
                let text = nest(depth, indices, under_a_variable);
                let c = check_file(&text, antt_terms::StackBudget::UNLIMITED);
                let d = c.decls.iter().find(|d| d.name == "a").expect("a");
                assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
                d.steps
            });
            let told = format!(
                "with {indices} indices, under a variable {under_a_variable}: {short:?} at depth 24, {long:?} at 48"
            );
            assert!(
                short.elaboration < 50_000 && short.kernel < 1_000_000,
                "{told}"
            );
            // (twice the depth, at most eight times the steps: a cube)
            assert!(long.elaboration <= 8 * short.elaboration, "{told}");
            assert!(long.kernel <= 8 * short.kernel, "{told}");
        }
    })
}

/// The nest of [`nest`], with one index, standing where `place` puts it: `place` is given the nest and writes the declaration of `a`.
fn nest_standing(depth: usize, place: impl Fn(&str) -> String) -> String {
    let whole = nest(depth, 1, false);
    let (before, call) = (whole.split_once("a : One\na = ")).expect("the text ends in `a`");
    format!("{before}{}", place(call.trim_end()))
}

/// The steps of `a`, admitted, in `text`.
fn steps_of_a(text: &str) -> antt_elab::session::DeclSteps {
    let c = check_file(text, antt_terms::StackBudget::UNLIMITED);
    let d = c.decls.iter().find(|d| d.name == "a").expect("a");
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    d.steps
}

/// The nest costs a polynomial in its depth in a clause, under a `where`-bound function and in a binder's annotation too. Written out it is a tree of 3 ^ depth nodes.
#[test]
fn a_nest_costs_a_polynomial_where_it_is_handed_on_before_the_last_zonk() {
    type Place = fn(&str) -> String;
    let places: [(&str, Place); 4] = [
        ("a clause", |nest| {
            format!("a : ℕ → One\na zero = {nest}\na (suc k) = one\n")
        }),
        ("a `where` function", |nest| {
            format!("a : ℕ → One\na w = g w\n  where\n    g : ℕ → One\n    g v = {nest}\n")
        }),
        ("a `where` function's clause", |nest| {
            format!(
                "a : ℕ → One\na w = g w\n  where\n    g : ℕ → One\n    g zero = {nest}\n    g (suc v) = one\n"
            )
        }),
        ("a binder's annotation", |nest| {
            format!(
                "data Q : One → Type 0 where\n  q : (o : One) → Q o\n\
                 abbrev ap : (A : Type 0) → (A → One) → A → One\nap A f x = f x\n\
                 a : ℕ → One\na w = ap _ (λ (x : Q ({nest})). one) (q _)\n"
            )
        }),
    ];
    antt_terms::with_large_stack(move |_| {
        for (what, place) in places {
            let [short, long] = [24, 48].map(|depth| steps_of_a(&nest_standing(depth, place)));
            let told = format!("in {what}: {short:?} at depth 24, {long:?} at 48");
            assert!(
                short.elaboration < 150_000 && short.kernel < 1_000_000,
                "{told}"
            );
            // (twice the depth, at most eight times the steps: a cube)
            assert!(long.elaboration <= 8 * short.elaboration, "{told}");
            assert!(long.kernel <= 8 * short.kernel, "{told}");
        }
    })
}

/// What the texts with tactics stand on, after [`nest`]'s declarations.
const BEFORE: &str = "infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n\
     ◌≡◌ {A = A} u v = (i : 𝕀) → A [ i = 0 ↦ u | i = 1 ↦ v ]\n\
     abbrev refl {ℓ} : {A : Type ℓ} {u : A} → u ≡ u\nrefl {u = u} = λ _. u\n\
     g : One → One\ng o = one\n\
     lem : (o : One) → g one ≡ one\nunfolding g\nlem o = refl\n\
     every : (o : One) → g o ≡ one\nunfolding g\nevery o = refl\n\
     data Q : One → Type 0 where\n  q : (o : One) → Q o\n\
     data P : One → One → Type 0 where\n  p : (u v : One) → P u v\n";

/// So it does at the goal of `rw` and of `search`, and in an entry of a list. Written out, such a call breaks off at its 10,000,000 steps at depth 10.
#[test]
fn a_nest_costs_a_polynomial_at_a_tactics_goal_and_in_its_list() {
    type Place = fn(&str) -> String;
    let places: [(&str, Place); 6] = [
        ("the goal of `rw`", |nest| {
            format!("a : ℕ → One\na w = let h : P (g one) ({nest}) = rw (lem one) (p _ _) in one\n")
        }),
        (
            "the goal of `rw`, which finds its equation's argument there",
            |nest| {
                format!(
                    "a : ℕ → One\na w = let h : P (g ({nest})) one = rw (every _) (p _ _) in one\n"
                )
            },
        ),
        ("the goal of `search`", |nest| {
            format!("a : ℕ → One\na w = let h : Q ({nest}) = search q in one\n")
        }),
        ("an entry of `simp`", |nest| {
            format!("a : g one ≡ one\na = simp (lem ({nest}))\n")
        }),
        ("an entry of `search`", |nest| {
            format!("a : g one ≡ one\na = search (lem ({nest}))\n")
        }),
        ("an entry of `cc`", |nest| {
            format!("a : g one ≡ one\na = cc (lem ({nest}))\n")
        }),
    ];
    antt_terms::with_large_stack(move |_| {
        for (what, place) in places {
            let [short, long] = [24, 48].map(|depth| {
                steps_of_a(&nest_standing(depth, |nest| {
                    format!("{BEFORE}{}", place(nest))
                }))
            });
            let told = format!("in {what}: {short:?} at depth 24, {long:?} at 48");
            assert!(
                short.elaboration < 150_000 && short.kernel < 1_000_000,
                "{told}"
            );
            // (twice the depth, at most eight times the steps: a cube)
            assert!(long.elaboration <= 8 * short.elaboration, "{told}");
            assert!(long.kernel <= 8 * short.kernel, "{told}");
        }
    })
}

/// The solution of `f`'s blank names the binder `v` only through `b`, which is open when it is decided and is then solved by `zero`. So `u`'s type does not name `c`, which is still
/// open where `rw` stands: it is determined. In the other texts that type stands in a given's type or in the equation's side. Only if it sees that these are determined does `rw` find
/// the hypothesis `t` for the argument that `side` leaves off, pass over `bad` for `good`, and pass over the first place that looks like the side for the second, which is it.
#[test]
fn a_reference_at_an_open_argument_that_its_solution_ignores_counts_as_determined() {
    const MORE: &str = "basew : ℕ → Way zero (tag zero)\nbasew _ = base\n\
         data Z : ℕ → Type 0 where\n  z : Z zero\n\
         okz : (k : ℕ) → Z k → One\nokz _ _ = one\n\
         at-q : {o : One} → Q o → g o ≡ one\nunfolding g\nat-q _ = refl\n\
         side : {y : One} (v : Q y) → Q (g y) → g one ≡ one\nside _ _ = lem one\n\
         data F : (One → One) → Type 0 where\n  fk : (f : One → One) → F f\n\
         fits : {y : One} (s : Q y) (v : F (λ _. y)) → g one ≡ one\nfits _ _ = lem one\n\
         data Box (c : One) (T : Type 0) : Type 0 where\n  box : T → Box c T\n\
         mk : {c : One} {A : One → Type 0} → ((v : One) → A v) → Box c (A c)\nmk {c = c} f = box (f c)\n\
         ubox : {c : One} {T : Type 0} → Box c T → T\nubox (box t) = t\n\
         gf : (One → One) → One → One\ngf f b = one\n\
         at-f : {y : One} (s : Q y) (b : One) → gf (λ _. y) b ≡ one\nunfolding gf\nat-f _ b = refl\n\
         basev : One → Way zero (tag zero)\nbasev _ = base\n\
         abbrev yof : {o : One} → Q o → One\nyof {o = o} _ = o\n";
    // how `u` comes by its type, and what decides the open argument afterward
    const BY_A_LET: [&str; 2] = [
        "  let c : One = _ in\n  let u : Q _ = (f c).0 in\n",
        "  let e : Q c = q one in\n",
    ];
    const BY_A_BOX: [&str; 2] = [
        "  let bx : Box _ _ = mk f in\n  let u : Q _ = (ubox bx).0 in\n",
        "  let e : Box one _ = bx in\n",
    ];
    type Rest = fn(&str, &str) -> String;
    let texts: [([&str; 2], Rest); 5] = [
        (BY_A_LET, |_, closed| {
            format!("  let h : P (g ({closed})) one = rw (at-q u) (p _ _) in\n")
        }),
        // (the reference that drops `c` stands in an argument that an outer reference is sure to name)
        (BY_A_LET, |nest, closed| {
            let (over_v, over_that) = (
                nest.replace("base", "(basev v)"),
                nest.replace("base", &format!("(basev ({closed}))")),
            );
            format!(
                "  let f1 : (v : One) → Q _ × One = λ v. (q ({over_v}), one) in\n  \
                 let u1 : Q _ = (f1 (yof u)).0 in\n  \
                 let h : P (g ({over_that})) one = rw (at-q u1) (p _ _) in\n"
            )
        }),
        (BY_A_BOX, |_, closed| {
            format!(
                "  let t : Q (g ({closed})) = q _ in\n  let h : P (g one) one = rw (side, u) (p _ _) in\n"
            )
        }),
        (BY_A_BOX, |_, closed| {
            format!(
                "  let bad : F (λ _. one) = fk _ in\n  let good : F (λ _. {closed}) = fk _ in\n  \
                 let h : P (g one) one = rw (fits, u, bad, good) (p _ _) in\n"
            )
        }),
        (["", ""], |_, closed| {
            format!(
                "  let h : P (gf (λ _. one) a1) (gf (λ _. {closed}) a2) = \
                 rw (at-f (ubox (mk f)).0, one) (p _ _) in\n"
            )
        }),
    ];
    antt_terms::with_large_stack(move |_| {
        for ([before, after], rest) in texts {
            for depth in [3, 6] {
                steps_of_a(&nest_standing(depth, |nest| {
                    let (open, closed) = (
                        nest.replace("base", "(basew b)"),
                        nest.replace("base", "(basew zero)"),
                    );
                    format!(
                        "{BEFORE}{MORE}a : ℕ → One → One → One\na w a1 a2 =\n  \
                         let f : (v : One) → Q _ × One = λ v. let b : ℕ = _ in (q ({open}), okz b z) in\n\
                         {before}{}{after}  one\n",
                        rest(nest, &closed)
                    )
                }));
            }
        }
    })
}

/// Here the solution does name the open argument: `rw` stands in an argument of `fuse`, a later argument decides `c`, and the call waits for it.
#[test]
fn a_tactic_that_waits_for_an_argument_that_a_nest_names_costs_a_polynomial() {
    const MORE: &str = "basev : One → Way zero (tag zero)\nbasev _ = base\n\
         abbrev yof : {o : One} → Q o → One\nyof {o = o} _ = o\n\
         at-q : {o : One} → Q o → g o ≡ one\nunfolding g\nat-q _ = refl\n\
         fuse : {c : One} {A : One → Type 0} → ((v : One) → A v) → (A c → One) → Q c → One\n\
         fuse {c = c} f k _ = k (f c)\n";
    antt_terms::with_large_stack(|_| {
        let [short, long] = [12, 24].map(|depth| {
            steps_of_a(&nest_standing(depth, |nest| {
                format!(
                    "{BEFORE}{MORE}a : ℕ → One\na w =\n  \
                     let f : (v : One) → Q _ × One = λ v. (q ({}), one) in\n  \
                     fuse f (λ u. let h : g (yof u.0) ≡ one = rw (at-q u.0) refl in one) (q one)\n",
                    nest.replace("base", "(basev v)")
                )
            }))
        });
        let told = format!("{short:?} at depth 12, {long:?} at 24");
        assert!(
            short.elaboration < 300_000 && short.kernel < 300_000,
            "{told}"
        );
        // (twice the depth, at most eight times the steps: a cube)
        assert!(long.elaboration <= 8 * short.elaboration, "{told}");
        assert!(long.kernel <= 8 * short.kernel, "{told}");
    })
}

/// A nest that a written `_` stands for costs a polynomial in its depth.
#[test]
fn a_nest_that_a_written_blank_stands_for_costs_a_polynomial() {
    const MORE: &str = "sel : (o : One) → Q o → One\nsel _ _ = one\n";
    type Place = fn(&str) -> String;
    let places: [(&str, Place); 3] = [
        ("in a clause", |nest| {
            format!("a : ℕ → One\na zero = sel _ (q ({nest}))\na (suc k) = one\n")
        }),
        ("in a clause of a `where` function", |nest| {
            format!(
                "a : ℕ → One\na w = f w\n  where\n    f : ℕ → One\n    f zero = sel _ (q ({nest}))\n    \
                 f (suc v) = one\n"
            )
        }),
        ("beside an annotation that holds the nest", |nest| {
            format!("a : ℕ → One\na zero = let v : Q ({nest}) = q _ in one\na (suc k) = one\n")
        }),
    ];
    antt_terms::with_large_stack(move |_| {
        for (where_, place) in places {
            let [short, long] = [24, 48].map(|depth| {
                steps_of_a(&nest_standing(depth, |nest| {
                    format!("{BEFORE}{MORE}{}", place(nest))
                }))
            });
            let told = format!("{where_}: {short:?} at depth 24, {long:?} at 48");
            assert!(
                short.elaboration < 300_000 && short.kernel < 1_000_000,
                "{told}"
            );
            // (twice the depth, at most eight times the steps: a cube)
            assert!(long.elaboration <= 8 * short.elaboration, "{told}");
            assert!(long.kernel <= 8 * short.kernel, "{told}");
        }
    })
}

/// Such a value costs a sketch, or the words of a refusal, no limit.
#[test]
fn a_long_value_of_a_blank_is_written_out_for_another_task() {
    // (a sketch's clauses are read for their blanks only if one holds a recursive call)
    const MORE: &str =
        "sel : (o : One) → Q o → One\nsel _ _ = one\ntwo : One → One → One\ntwo _ _ = one\n";
    antt_terms::with_large_stack(|stack| {
        for (depth, second_clause, status) in [
            (6, "a (suc k) = two (a k) ?", Status::HasHoles),
            (6, "a (suc k) = zero", Status::Rejected),
            // (writing it out meets the step limit: it is not handed on, and the wrong clause keeps its refusal)
            (12, "a (suc k) = zero", Status::Rejected),
        ] {
            let text = nest_standing(depth, |nest| {
                format!("{BEFORE}{MORE}a : ℕ → One\na zero = sel _ (q ({nest}))\n{second_clause}\n")
            });
            let mut options = antt_elab::session::CheckOptions {
                allow_holes: true,
                ..antt_elab::session::CheckOptions::on(stack)
            };
            // (written out, a nest of twelve has up to 6,908,704 nodes, by antt's own note on it)
            options.limits.max_steps = 3_000_000;
            let c = antt_elab::session::check_file_with(&text, options);
            let d = c.decls.iter().find(|d| d.name == "a").expect("a");
            assert_eq!(d.status, status, "{second_clause}: {:?}", d.errors);
            let told = format!("{:?}", d.errors);
            assert!(!told.contains("internal error"), "{second_clause}: {told}");
            assert!(!told.contains("ResourceLimit"), "{second_clause}: {told}");
        }
    })
}

/// A chain of solutions, each a constructor on the next, as the lengths of a vector literal are, costs about its length.
#[test]
fn a_blank_that_stands_for_a_long_chain_of_constructors_costs_about_its_length() {
    antt_terms::with_large_stack(|_| {
        let [short, long] = [64, 256].map(|n| {
            steps_of_a(&format!(
                "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata One : Type 0 where\n  one : One\n\
                 data Vec : ℕ → Type 0 where\n  nil : Vec zero\n  cons : {{n : ℕ}} → One → Vec n → Vec (suc n)\n\
                 selv : (n : ℕ) → Vec n → One\nselv _ _ = one\n\
                 a : ℕ → One\na zero = selv _ ({}nil{})\na (suc k) = one\n",
                "cons one (".repeat(n),
                ")".repeat(n)
            ))
        });
        let told = format!("{short:?} at 64 elements, {long:?} at 256");
        // (four times the length: at most eight times the steps)
        assert!(long.elaboration <= 8 * short.elaboration, "{told}");
        assert!(long.elaboration < 200_000, "{told}");
    })
}

/// In a `mutual` block whose members match on one type the kernel's steps are a polynomial in the nest's depth.
#[test]
fn in_a_mutual_block_the_kernels_share_of_a_nest_is_a_polynomial_in_its_depth() {
    antt_terms::with_large_stack(|_| {
        let [short, long] = [6, 8].map(|depth| {
            steps_of_a(&nest_standing(depth, |nest| {
                format!(
                    "mutual\n  a : ℕ → One\n  a zero = {nest}\n  a (suc k) = b k\n\n  b : ℕ → One\n  b zero = one\n  b (suc k) = a k\n"
                )
            }))
        });
        let told = format!("{short:?} at depth 6, {long:?} at 8");
        assert!(short.kernel < 50_000, "{told}");
        // ((8 / 6) ^ 3 is 2.4)
        assert!(long.kernel <= 3 * short.kernel, "{told}");
    })
}

/// The nest of [`nest`] over `{ℓ} {A : Type ℓ}`: two types are compared at each level, and the type of the implicit `a : A` names the implicit `A`.
fn nest_over_a_level(depth: usize) -> String {
    format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
         data Tag {{ℓ}} (A : Type ℓ) : A → Type ℓ where\n  tag : (a : A) → Tag A a\n\
         data One : Type 0 where\n  one : One\n\
         data Way {{ℓ}} (A : Type ℓ) (f : A → A) : (a : A) → Tag A a → Type ℓ where\n  base : (z : A) → Way A f z (tag z)\n  \
         more : (a : A) (t : Tag A a) → Way A f a t → (k : A) (u : Tag A k) → Way A f k u\n\
         done {{ℓ}} : {{A : Type ℓ}} {{f : A → A}} {{a : A}} {{t : Tag A a}} → Way A f a t → One\ndone _ = one\n\
         mod _ {{ℓ}} {{A : Type ℓ}} {{f : A → A}} {{a : A}} {{t : Tag A a}} (w : Way A f a t) where\n  up : A\n  up = f a\n  \
         upt : Tag A up\n  upt = tag up\n  step : Way A f up upt\n  step = more a t w up upt\n\
         b0 : Way ℕ suc zero (tag zero)\nb0 = base zero\n\
         a : One\na = done {calls}b0{closed}\n",
        calls = "(step ".repeat(depth),
        closed = ")".repeat(depth),
    )
}

/// As [`nest`].
#[test]
fn a_nest_over_a_level_costs_a_polynomial_in_its_depth() {
    antt_terms::with_large_stack(|_| {
        let [short, long] = [24, 48].map(|depth| steps_of_a(&nest_over_a_level(depth)));
        let told = format!("{short:?} at depth 24, {long:?} at 48");
        assert!(
            short.elaboration < 1_000_000 && short.kernel < 1_000_000,
            "{told}"
        );
        // (twice the depth, at most eight times the steps: a cube)
        assert!(long.elaboration <= 8 * short.elaboration, "{told}");
        assert!(long.kernel <= 8 * short.kernel, "{told}");
    })
}

/// A type's universe is read before a blank at an open level is solved by that type.
#[test]
fn a_nest_in_a_type_that_solves_a_blank_at_an_open_level_costs_a_polynomial_in_its_depth() {
    antt_terms::with_large_stack(|_| {
        let [short, long] = [24, 48].map(|depth| {
            steps_of_a(&nest_standing(depth, |nest| {
                format!(
                    "data Q : One → Type 0 where\n  q : (o : One) → Q o\n\
                     idl {{ℓ}} : {{A : Type ℓ}} → A → One\nidl _ = one\n\
                     a : One\na = let v = q ({nest}) in idl v\n"
                )
            }))
        });
        let told = format!("{short:?} at depth 24, {long:?} at 48");
        assert!(
            short.elaboration < 50_000 && short.kernel < 1_000_000,
            "{told}"
        );
        // (twice the depth, at most eight times the steps: a cube)
        assert!(long.elaboration <= 8 * short.elaboration, "{told}");
        assert!(long.kernel <= 8 * short.kernel, "{told}");
    })
}

/// The first clause leaves a blank that nothing decides, so the declaration is refused; the refusal must not cost 3 ^ depth.
#[test]
fn a_nest_costs_a_polynomial_beside_a_blank_that_is_still_open() {
    antt_terms::with_large_stack(|_| {
        let [short, long] = [24, 48].map(|depth| {
            let text = nest_standing(depth, |nest| {
                format!(
                    "ign : One → One\nign _ = one\n\
                     a : ℕ → One\na zero = ign _\na (suc k) = g k\n  where\n    g : ℕ → One\n    g v = {nest}\n"
                )
            });
            let c = check_file(&text, antt_terms::StackBudget::UNLIMITED);
            let d = c.decls.iter().find(|d| d.name == "a").expect("a");
            assert_ne!(d.status, Status::Admitted);
            d.steps.elaboration
        });
        assert!(short < 150_000, "{short} at depth 24");
        // (twice the depth, at most eight times the steps: a cube)
        assert!(long <= 8 * short, "{short} at depth 24, {long} at 48");
    })
}

/// In a block of `where` functions that each call the one before, each function's check looks at one function, not at the whole chain behind it.
#[test]
fn a_chain_of_where_functions_twice_as_long_costs_about_twice_as_much() {
    antt_terms::with_large_stack(|_| {
        let [short, long] = [100, 200].map(|n| {
            steps_of_a(&nest_standing(3, |nest| {
                let functions: String = (0..n)
                    .map(|i| {
                        let before = match i {
                            0 => "one".to_string(),
                            _ => format!("g{} v", i - 1),
                        };
                        format!("    g{i} : ℕ → One\n    g{i} v = two ({before}) ({nest})\n")
                    })
                    .collect();
                format!(
                    "abbrev two : One → One → One\ntwo _ _ = one\n\
                     a : ℕ → One\na w = g{} w\n  where\n{functions}",
                    n - 1
                )
            }))
            .elaboration
        });
        assert!(
            long <= 21 * short / 10,
            "{short} with 100 functions, {long} with 200"
        );
    })
}

/// What stands for a term whose check waits, `v.x` here, does not keep the `let`s around it: each `let`'s value would hold those before it.
#[test]
fn a_chain_of_lets_whose_arguments_wait_costs_a_polynomial() {
    antt_terms::with_large_stack(|_| {
        let [short, long] = [6, 12].map(|n| {
            let lets = "let e = keep (ap (λ v. add v.x v.y) p) in ".repeat(n);
            let text = format!(
                "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
                 record Pt : Type 0 where\n  x : ℕ\n  y : ℕ\n\
                 add : ℕ → ℕ → ℕ\nadd a _ = a\n\
                 abbrev Is : {{A : Type 0}} → A → A → Type 0\nIs {{A}} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\
                 ap : {{A B : Type 0}} {{a b : A}} (f : A → B) → Is a b → Is (f a) (f b)\nap f p i = f (p i)\n\
                 keep : {{A : Type 0}} {{a b : A}} → Is a b → Is a b\nkeep p = p\n\
                 t : (a b : Pt) → Is a b → Is a b\nt a b p = {lets}p\n"
            );
            steps(&text, "t")
        });
        assert!(long <= 4 * short, "{short} with 6, {long} with 12");
    })
}

/// Each `refl` repeats the nest beneath it, with every `B` in it.
#[test]
fn a_large_solution_that_names_no_other_is_shared_too() {
    antt_terms::with_large_stack(|_| {
        let part = format!("F ({}zero{}) c", "suc (".repeat(100), ")".repeat(100));
        let text = format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
             data F (n c : ℕ) : Type 0 where\n  f : F n c\n\
             abbrev Same : Type 0 → Type 0 → Type 1\nSame A B = (i : 𝕀) → Type 0 [ i = 0 ↦ A | i = 1 ↦ B ]\n\
             abbrev refl : {{A : Type 0}} → Same A A\nrefl {{A}} = λ i. A\n\
             abbrev After : {{A B : ℕ → Type 0}} (N : Type 0) → Same N ((c : ℕ) → A c × B c) → Type 0\n\
             After {{A}} {{B}} N _ = (c : ℕ) → B c\n\
             abbrev Need : Type 0\nNeed = (c : ℕ) → {}{part}{}\n\
             abbrev t : Type 0\nt = {}Need{}\n",
            format!("{part} × (").repeat(16),
            ")".repeat(16),
            "After (".repeat(16),
            ") refl".repeat(16)
        );
        let steps = steps(&text, "t");
        assert!(steps < 1_000_000, "{steps} steps");
    })
}

/// The inferred arguments of these signatures double with each level.
#[test]
fn a_long_signature_shares_its_solutions() {
    antt_terms::with_large_stack(|_| {
        let text = |n: usize| {
            let nest = |z: &str| format!("W ({}{z}{})", "dup (".repeat(n), ")".repeat(n));
            format!(
                "data ℕ : Type 0 where\n  zero : ℕ\n\
                 abbrev dup : {{A : Type 0}} → A → A × A\ndup a = (a, a)\n\
                 record W {{A : Type 0}} (a : A) : Type 0 where\n  w : ℕ\n\
                 f : (B : Type 0) (b : B) → {0} → ℕ\nf B b x = x.w\n\
                 g : {1} → ℕ\ng x = f ℕ zero x\n\
                 h : {1} → {1} → ℕ\nh x y = zero\n",
                nest("b"),
                nest("zero")
            )
        };
        for name in ["f", "g", "h"] {
            assert!(steps(&text(24), name) < 20_000, "{name}");
        }
    })
}

/// So do those of a type that a record, a data type, a `mutual` block or a `mod _` header states.
#[test]
fn a_long_type_of_a_field_or_a_parameter_shares_its_solutions() {
    antt_terms::with_large_stack(|_| {
        let long = format!("W ({}zero{})", "dup (".repeat(30), ")".repeat(30));
        for (declaration, most) in [
            ("record t : Type 0 where\n  c : L\n", 20_000),
            ("record t (x : L) : Type 0 where\n  c : ℕ\n", 20_000),
            ("data t : Type 0 where\n  c : L → t\n", 20_000),
            ("data t : Type 0 where\n  c : (L → t) → t\n", 20_000),
            ("data t (x : L) : L → Type 0 where\n  c : t x x\n", 20_000),
            ("mod _ (x : L) where\n  t : ℕ\n  t = zero\n", 20_000),
            (
                "mutual\n  t : ℕ → L → ℕ\n  t zero x = zero\n  t (suc n) x = u n\n  u : ℕ → ℕ\n  u zero = zero\n  u (suc n) = u n\n",
                1_000_000,
            ),
        ] {
            let text = format!(
                "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\
                 abbrev dup : {{A : Type 0}} → A → A × A\ndup a = (a, a)\n\
                 record W {{A : Type 0}} (a : A) : Type 0 where\n  w : ℕ\n{}",
                declaration.replace('L', &long)
            );
            assert!(steps(&text, "t") < most, "{declaration}");
        }
    })
}
