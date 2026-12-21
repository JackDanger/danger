// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= invalid: a move out of a type with a destructor

struct Guard(Box<u8>);

impl Drop for Guard { fn drop(&mut self) {} }

impl Guard { fn open(self) -> Box<u8> { let Guard(inner) = self; inner } }
