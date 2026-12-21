// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two FOLDED applications with different heads — a definition and an alias of it, the shape a
//! library's private abbreviation makes against its caller's spelling of the same thing — compared
//! at a function type into a RECORD of functions must cost one unfolding of the alias and one walk
//! of the spines per node of the formula, not a field-by-field comparison whose every leaf
//! reconciles the two heads again, each leaf's argument comparison fanning out in turn
//! (the seplogic port: one lemma application over assertions — functions into
//! `HProp` records — cost 27 M kernel steps fieldwise, 16 k with the unfolding regime first). The
//! shape below is library-free: values of `P3 A = A → R3 A`, `R3` a record of three functions nested as a pair whose second
//! component is a pair (so one field is itself record-valued), a
//! binary "connective" `C` on them and an alias `C' = C`, and a `refl` between a formula nested
//! six deep written with `C'` and the same formula written with `C`; against the same over a
//! ONE-leaf codomain (`P1 A = A → (A → A)`, connective `K`/`K'`), where nothing fans out. On
//! this change's parent the three-leaf formula cost 939,325 elaboration + 940,144 kernel steps
//! against the one-leaf formula's 7,916 + 8,808 (at depth four: 27,613 + 27,664 against 2,108 +
//! 2,184 — a factor of about 34 for every two levels); with it, 7,789 + 8,619 against 7,916 + 8,808.

fn source(depth: usize) -> String {
    // `c (… (c p q) …)` nested `depth` deep, the two arguments swapped at each level
    let formula = |c: &str| {
        let (mut s, mut t) = ("p".to_string(), "q".to_string());
        for _ in 0..depth {
            let s2 = format!("{c} {{ℓ}} A ({s}) ({t})");
            t = format!("{c} {{ℓ}} A ({t}) ({s})");
            s = s2;
        }
        s
    };
    [
        "from std.Path use ◌≡◌, refl".to_string(),
        "abbrev R3 {ℓ} : (A : Type ℓ) → Type ℓ".to_string(),
        "R3 A = (f : A → A) × ((g : A → A) × (A → A))".to_string(),
        "abbrev P3 {ℓ} : (A : Type ℓ) → Type ℓ".to_string(),
        "P3 A = A → R3 {ℓ} A".to_string(),
        "abbrev C {ℓ} : (A : Type ℓ) → P3 {ℓ} A → P3 {ℓ} A → P3 {ℓ} A".to_string(),
        "C A p q = λ y. (λ x. (p y).0 ((q y).0 x) , (λ x. (p y).1.0 ((q y).1.0 x) , λ x. (p y).1.1 ((q y).1.1 x)))".to_string(),
        "abbrev C' {ℓ} : (A : Type ℓ) → P3 {ℓ} A → P3 {ℓ} A → P3 {ℓ} A".to_string(),
        "C' A p q = C {ℓ} A p q".to_string(),
        "abbrev P1 {ℓ} : (A : Type ℓ) → Type ℓ".to_string(),
        "P1 A = A → (A → A)".to_string(),
        "abbrev K {ℓ} : (A : Type ℓ) → P1 {ℓ} A → P1 {ℓ} A → P1 {ℓ} A".to_string(),
        "K A p q = λ y. λ x. p y (q y x)".to_string(),
        "abbrev K' {ℓ} : (A : Type ℓ) → P1 {ℓ} A → P1 {ℓ} A → P1 {ℓ} A".to_string(),
        "K' A p q = K {ℓ} A p q".to_string(),
        format!(
            "abbrev t3 {{ℓ}} : (A : Type ℓ) → (p q : P3 {{ℓ}} A) → {} ≡ {}",
            formula("C'"),
            formula("C")
        ),
        "t3 A p q = refl".to_string(),
        format!(
            "abbrev t1 {{ℓ}} : (A : Type ℓ) → (p q : P1 {{ℓ}} A) → {} ≡ {}",
            formula("K'"),
            formula("K")
        ),
        "t1 A p q = refl".to_string(),
    ]
    .join("\n")
        + "\n"
}

#[test]
fn an_alias_against_its_definition_into_a_record_of_functions_costs_one_unfolding_not_a_walk_per_field()
 {
    let src = source(6);
    let (t1, t3) = antt_terms::with_large_stack(move |stack| {
        // a module of lib/ that exists only in memory: its import resolves against lib's project
        let project =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/antt-project.json");
        let project = antt_elab::project::Project::read(&project)
            .unwrap_or_else(|e| panic!("lib's project file: {e}"));
        let checked = antt_elab::session::check_with(
            &src,
            "std.AliasIntoRecord",
            &mut antt_elab::session::ProjectModules::new(project, 0),
            antt_elab::session::CheckOptions::on(stack),
        );
        let steps = |n: &str| {
            let d = checked
                .decls
                .iter()
                .find(|d| d.name == n)
                .unwrap_or_else(|| {
                    panic!(
                        "{n} is not in the report (stopped: {:?}; declarations: {:?})",
                        checked.stopped,
                        checked.decls.iter().map(|d| &d.name).collect::<Vec<_>>()
                    )
                });
            assert_eq!(
                d.status,
                antt_elab::session::Status::Admitted,
                "{n}: {:?}",
                d.errors
            );
            (d.steps.elaboration, d.steps.kernel)
        };
        (steps("t1"), steps("t3"))
    });
    eprintln!("t1 {t1:?} (elaboration, kernel), t3 {t3:?}");
    assert!(
        t3.0 <= 2 * t1.0 && t3.1 <= 2 * t1.1 && t3.0 + t3.1 < 40_000,
        "an alias against its definition into a record of three functions costs far more than into a function: t3 {t3:?}, t1 {t1:?} (elaboration, kernel) steps"
    );
}
