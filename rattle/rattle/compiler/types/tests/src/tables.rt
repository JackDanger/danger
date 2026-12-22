// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use expecting::ExpectInInterner;
use types::{Head, Interner, Table, Ty};

/// Interns enough nested tuples that the later ones are hashed.
fn nested(interner: &mut Interner) -> Ty {
    let mut ty = interner.intern(Head::Never, &[], &[]);
    for _ in 0..40 {
        ty = interner.intern(Head::Tuple, &[], &[ty, ty]);
    }
    ty
}

#[test]
fn equal_types_share_an_entry() {
    let mut interner = Interner::new(0);
    let first = nested(&mut interner);
    assert_eq!(nested(&mut interner), first);
    assert_eq!(interner.table().len(), 41);
}

#[test]
fn a_table_reads_back() {
    let mut interner = Interner::new(2);
    nested(&mut interner);
    let table = interner.finish();

    let copy: Table = encoding::from_bytes(&encoding::to_bytes(&table)).expect(
        "the table is valid",
    );
    assert!(copy == table);
}
