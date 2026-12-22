// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure and `main`, each with a spec.

#[total]
fn at_two<F: Fn(u8) -> u8>(f: &F) -> u8
    requires { F-Fn.pre f.now 2 }
    ensures { F-Fn.post f.now 2 result }
{
    f(2)
}

fn main() -> u8
    spec { λ run. total (λ _. panics_only_if ⊥) (λ _. ⊤) run (λ _ result. result ≡ 5) }
{
    let whole: u8 = 10;
    let share = move |parts: u8| -> u8
        spec { λ run. total (λ _ _. panics_only_if ⊥) (λ _ parts. 0 < parts) run (λ _ parts result. result ≡ whole / parts) }
    {
        whole / parts
    };

    // Its own spec says whether it ends, whatever `main`'s does.
    let _spin = || -> u8
        spec { λ run. partial (λ _. panics_only_if ⊥) (λ _. ⊤) run (λ _ _. ⊥) }
    {
        loop {}
    };

    at_two(&share)
}
