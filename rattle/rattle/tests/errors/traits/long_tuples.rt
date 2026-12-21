// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

trait Marker {}

#[long_tuples]
impl<A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q> Marker for (A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q) {}

struct Mine;

#[derived]
impl Clone for (Mine,) {}
