// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use low::token::Token;

fn send<T: Send>(_it: &T) {}

fn share<T: Sync>(_it: &T) {}

fn both(it: &Token) {
    send(it);
    share(it);
}
