// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a record literal whose fields take apart a variable at a type that computes from the call's implicit costs about what it costs with the
//! implicit written.

use antt_elab::session::{CheckOptions, Status, check_file_with};

const TEXT: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data ⊤ : Type 0 where
  tt : ⊤

abbrev Tup : ℕ → Type 0
Tup zero = ⊤
Tup (suc n) = ℕ × Tup n

data Is (a : ℕ) : ℕ → Type 0 where
  is : Is a a

data Kind (n : ℕ) : Type 0 where
  kind : Kind n

abbrev id : ℕ → ℕ
id zero = zero
id (suc n) = suc (id n)

record Valued (n : ℕ) : Type 0 where
  at : Tup n → ℕ
LAWS
abbrev lawful : {n : ℕ} → (Y : Valued n) → ((κs : Tup n) → Is (Y.at κs) (Y.at κs)) → Kind n
lawful Y _ = kind

abbrev keep : (a : ℕ) → Is (id a) (id a) → ℕ → ℕ
keep a _ b = b

omitted : Kind SIZE
omitted = lawful LITERAL (λ κs. is)

given : Kind SIZE
given = lawful {n = SIZE} LITERAL (λ κs. is)
";

#[test]
fn the_implicit_left_out_costs_little() {
    let law = |i| format!("  law{i} : (κs : Tup n) → Is (id (at κs)) (id (at κs)) → ℕ\n");
    let field = |i| {
        let down = ".1".repeat(i);
        format!(" ; law{i} = λ κs e. keep κs.1.0 e κs{down}.0")
    };
    let fields: String = (0..12).map(field).collect();
    let text = TEXT
        .replace("LAWS", &(0..12).map(law).collect::<String>())
        .replace(
            "LITERAL",
            &format!("(record {{ at = λ κs. κs.1.0{fields} }})"),
        )
        .replace(
            "SIZE",
            &format!("{}zero{}", "(suc ".repeat(13), ")".repeat(13)),
        );
    let [omitted, given] = antt_terms::with_large_stack(move |stack| {
        let checked = check_file_with(&text, CheckOptions::on(stack));
        ["omitted", "given"].map(|name| {
            let it = (checked.decls.iter().find(|d| d.name == name)).expect("declared");
            assert_eq!(it.status, Status::Admitted, "{it:?}");
            it.steps.elaboration
        })
    });
    assert!(
        2 * omitted < 3 * given,
        "{omitted} steps, and {given} with the implicit written"
    );
}
