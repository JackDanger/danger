// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A callee with clauses about IO gets `'static` for a lifetime, or one lifetime twice.

#[partial]
fn send(_first: &[u8], _second: &[u8])
    always io { length io.old ≡ 0 }
    ensures io { io.new ≡ io.old }
{
}

#[partial]
pub fn send_all(bytes: &[u8])
    always io { length io.old ≡ 0 }
    ensures io { io.new ≡ io.old }
{
    send(b"x", bytes);
    send(bytes, bytes)
}
