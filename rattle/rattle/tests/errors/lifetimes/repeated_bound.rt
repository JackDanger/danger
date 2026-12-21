// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A future's type names a witness of each bound, though these two differ only in a lifetime.

trait Lends<'a> {}

async fn accepted<'a, 'b, T: Lends<'a> + Lends<'b>>(lender: &T, byte: &'a u8) -> &'a u8 {
    byte
}

async fn refused<'a, 'b, T: Lends<'a> + Lends<'b>>(lender: &T, byte: &'b u8) -> &'a u8 {
    byte
}
