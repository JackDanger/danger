// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The names in `tests/errors/impl_index` and `tests/errors/markers` were searched for, so that two entries
//! of the index have one key. If the keys change, those tests need new names.

use crate::fixture::app;
use traits::Impls;

fn has_a_key_twice(text: &str) -> bool {
    let entries = Impls::entries_of(app(text).items().added());
    entries.iter().any(|one| entries.iter().any(|it| it.0 == one.0 && it.1 != one.1))
}

#[test]
fn the_searched_names_collide() {
    assert!(has_a_key_twice(
        "struct SomknaawpF17BGl; trait Tr {} impl Tr for SomknaawpF17BGl {}
        struct C; impl core::clone::Clone for C {}"
    ));
    assert!(has_a_key_twice(
        "struct Sghigfaikmpkppnhg; impl core::marker::Send for Sghigfaikmpkppnhg {}
        struct Sbbpdda3BTWQqse; trait Other {} impl Other for Sbbpdda3BTWQqse {}"
    ));
    assert!(has_a_key_twice(
        "struct ApbdbdatjlIs5iY; impl core::ops::Drop for ApbdbdatjlIs5iY {}
        trait Tkjgjoakdijkcgale {} impl<T: Copy> Tkjgjoakdijkcgale for Box<T> {}"
    ));
}

#[test]
fn other_names_do_not() {
    assert!(!has_a_key_twice(
        "struct A; trait Tr {} impl Tr for A {} struct C; impl core::clone::Clone for C {}"
    ));
}
