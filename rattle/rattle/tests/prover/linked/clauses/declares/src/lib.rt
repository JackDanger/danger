// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

unsafe extern "Rattle" {
    pub safe fn quiet() -> u8
        always io { ⊥ }
        ensures io { result ≡ 8 };

    pub safe fn halve(value: u8) -> u8
        spec {
            λ run. total (λ _ _. no_effects) (λ _ _. ⊤) run (λ _ value result. result ≡ value / 2)
        };
}
