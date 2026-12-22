// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An error here is found again after the walk.

trait Keep<'a> {
    type Out;
    fn keep(cell: &mut Option<&'static u8>, it: &'a u8);
}

struct Only;

impl Keep<'static> for Only {
    type Out = u8;
    fn keep(cell: &mut Option<&'static u8>, it: &'static u8) {
        *cell = Some(it);
    }
}

trait Run {
    fn run(&self, cell: &mut Option<&'static u8>);
}

trait Maker {
    type Of<T: for<'a> Keep<'a, Out = u8>>;
}
fn bad_handed<M: Maker>(it: M::Of<Only>) -> M::Of<Only> {
    let call = move || it;
    call()
}

