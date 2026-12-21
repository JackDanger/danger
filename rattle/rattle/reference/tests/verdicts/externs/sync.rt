// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a bound doesn't hold

fn sync<T: Sync>(_it: &T) {}

fn token(it: &declared::Token) { sync(it) }
