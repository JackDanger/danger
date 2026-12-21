// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// On a `dyn`, `Unconditional` is only for the `Fn` traits.

trait Locked {
    ghost is_open: { Self → Type 0 } = { λ _. ⊥ };

    fn enter(&self)
        requires { is_open self.now };
}

trait Plain {}

fn alone(it: &(dyn Plain + Unconditional)) {}

fn with_ghosts(it: &(dyn Fn() + Locked + Unconditional)) {}

fn accepted(it: &(dyn Fn() + Plain + Unconditional)) {}
