// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A function is refused exactly if its name starts with `bad`.

struct Lasting<'a>(&'a u8);

impl Drop for Lasting<'static> {
    fn drop(&mut self) { let _it = *self.0; }
}

fn read(it: &Lasting<'_>) -> u8 { *it.0 }
fn call<F: FnOnce() -> u8>(f: F) -> u8 { f() }

fn dropped(it: Lasting<'static>) { drop(move || read(&it)) }
fn bad_dropped<'a>(it: Lasting<'a>) { drop(move || read(&it)) }
fn bad_called_inside<'a>(it: Lasting<'a>) -> u8 { let inner = move || read(&it); call(move || call(inner)) }
