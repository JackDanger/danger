// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: a match at a family whose constructors are indexed by literals. The layers that two literals share go in one step, so the elaborator's
//! cost does not grow with the literals, and the kernel's grows as a line. One step for each layer costs over a thousand steps a layer, and its square where the goal names the value.
//! `beneath` goes by injectivity at `W`, through the literal by one recursion (matches §7.3).

use antt_elab::session::{CheckOptions, Status, check_file_with};

const TEXT: &str = "from Prim.Native.Nat use ℕ, suc

data W : ℕ → Type 0 where
  half : W HALF
  whole : W WHOLE

data P : W WHOLE → Type 0 where
  p : (x : W WHOLE) → P x

f : (x : W WHOLE) → P x
f whole = p whole

local : W WHOLE → ℕ
local x = suc (elim x [ whole ↦ 1 ])

data V : (n : ℕ) → W n → Type 0 where
  v : ℕ → V WHOLE whole

beneath : V WHOLE whole → ℕ
beneath (v k) = k
";

/// The steps of the elaborator and of the kernel on `name`.
fn steps(name: &str, whole: u32, stack: antt_terms::StackBudget) -> (u64, u64) {
    let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
        .select("nat")
        .expect("nat is offered");
    let text =
        (TEXT.replace("HALF", &(whole / 2).to_string())).replace("WHOLE", &whole.to_string());
    let options = CheckOptions {
        natives,
        ..CheckOptions::on(stack)
    };
    let checked = check_file_with(&text, options);
    let f = (checked.decls.iter().find(|d| d.name == name)).expect("declared");
    assert_eq!(f.status, Status::Admitted, "{f:?}");
    (f.steps.elaboration, f.steps.kernel)
}

#[test]
fn a_layer_costs_under_200_steps() {
    antt_terms::with_large_stack(|stack| {
        for name in ["f", "local", "beneath"] {
            let (small, large) = (steps(name, 64, stack), steps(name, 1064, stack));
            let more = (large.0 - small.0) + (large.1 - small.1);
            assert!(
                more < 200 * 1000,
                "{name}: {large:?} steps at 1064, {small:?} at 64: the layers are probably taken one by one"
            );
        }
    });
}
