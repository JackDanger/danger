// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `let x : K = t in u` and `the K t` take a form for `K`, and 𝕀, 𝔽 and `[φ]` are none
//! (`docs/kernel/theory.md`, row Δ2). Each text here writes one of the three there, and must be refused.
//!
//! The kernel's walk refuses the annotation, as `IllSorted`, whatever is bound there
//! (`docs/kernel/raw-terms.md`, section 3: the three stand as a Π's domain alone). One text for each
//! sort is a fixture, which the reference checker reads too (`fixtures/reject/cubical/`:
//! `DimensionLetBound`, `CofibrationLetBound`, `ProofVariableLetBound` and those beside them).

/// What the kernel says of the definition `bad` with this body: "admitted", or the kind of the
/// refusal and the definition in which it arose. In scope: `A : Type 0`, `a : A`, `i : 𝕀`, `α : 𝔽`,
/// and a proof of `⊤`, which as a variable is written `"*"`.
fn said_of(body: &str) -> String {
    let src = format!(
        "bad : (A : Type 0) (a : A) (i : 𝕀) (α : 𝔽) → [⊤] → A\n\
         bad = λ A a (i : 𝕀) (α : 𝔽). λ [⊤]. {body}\n"
    );
    match antt_elab::session::kernel::core_session(antt_terms::StackBudget::UNLIMITED).load(&src) {
        Ok(_) => String::from("admitted"),
        Err(e) => format!(
            "{} in `{}`",
            e.kind.name(),
            e.definition.as_deref().unwrap_or("no definition")
        ),
    }
}

/// `written` as it stands, and inside each form through which something can be bound at `sort`: a
/// split, a `the` and a `let`.
fn ways_in(sort: &str, written: &str) -> [String; 4] {
    [
        written.into(),
        format!("[⊤ ↦ {written}]"),
        format!("the {sort} ({written})"),
        format!("let y : A = a in {written}"),
    ]
}

/// Every form that core text has for a dimension, a cofibration or a proof: each at each of the three
/// sorts, by each of the four ways in, under a `let` and under a `the`. All 264 combinations are
/// tried, since no document says that one stands for the others.
#[test]
fn no_dimension_cofibration_or_proof_is_bound_or_ascribed() {
    let all_written = [
        "i",
        "0",
        "1",
        "α",
        "⊤",
        "⊥",
        "i = 0",
        "α ∧ α",
        "α ∨ α",
        "*",
        "\"*\"",
    ];
    let mut wrong = Vec::new();
    let mut hold = |sort: &str, written: &str, expected: &str| {
        for bound in ways_in(sort, written) {
            for body in [
                format!("let x : {sort} = {bound} in a"),
                format!("let x : A = the {sort} ({bound}) in a"),
            ] {
                let said = said_of(&body);
                if said != expected {
                    wrong.push(format!("`{body}`: expected {expected}, got {said}"));
                }
            }
        }
    };
    for written in all_written {
        for sort in ["𝕀", "𝔽", "[⊤]"] {
            hold(sort, written, "IllSorted in `bad`");
        }
    }
    hold("A", "a", "admitted");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
