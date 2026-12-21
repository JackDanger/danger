// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lists that name their entries by `u32` ids (`store::table::next_id`) refuse at the ids' end, and hand no id out twice.
//! No test can fill 2³² entries, so each lowers the end on its own thread (`ID_END`). One reads the real end.

use super::*;
use crate::store::table::{ID_END, MAX_IDS, next_id};
use crate::store::{Resource, catch_resource_limit};

/// Run `f` with the ids ending at `end` on this thread, and put the real end back.
pub(super) fn ending_at<R>(end: u32, f: impl FnOnce() -> R) -> R {
    struct Back;
    impl Drop for Back {
        fn drop(&mut self) {
            ID_END.set(MAX_IDS);
        }
    }
    let _back = Back;
    ID_END.set(end);
    f()
}

/// `f` ends at the ids' end, `end`.
pub(super) fn refused_at(end: u32, f: impl FnOnce()) {
    let e = catch_resource_limit(f).expect_err("the list passed the end of its ids");
    assert_eq!((e.resource, e.limit), (Resource::Ids, u64::from(end)));
}

#[test]
fn the_real_end_is_below_the_u32_space() {
    assert_eq!(next_id(0), 0);
    assert_eq!(next_id(MAX_IDS as usize - 1), MAX_IDS - 1);
    for len in [
        MAX_IDS as usize,
        u32::MAX as usize,
        1 << 32,
        (1 << 32) + 7,
        usize::MAX,
    ] {
        refused_at(MAX_IDS, || {
            next_id(len);
        });
    }
}

#[test]
fn reserved_ids() {
    let b = B::new();
    let end = b.g.reserve(0) + 3;
    ending_at(end, || {
        assert_eq!(b.g.reserve(0), end - 2);
        refused_at(end, || {
            b.g.reserve(0);
        });
    });
}

/// The session's own ids.
#[test]
fn definitions() {
    let mut b = B::new();
    let (ty, body) = (b.ty(1), b.ty(0));
    let had = b.g.defs().len() as u32;
    let add = |b: &mut B, x| {
        let item = b.g.prepare_definition(x, &[], ty, body);
        b.on_trust(PreparedItem::Def(item));
    };
    ending_at(had + 3, || {
        add(&mut b, "a");
        add(&mut b, "b");
        refused_at(had + 3, || add(&mut b, "c"));
    });
    // nothing was written: the session goes on, and the name is free
    add(&mut b, "c");
    assert_eq!(b.g.lookup("c").map(|it| it.0), Some(had + 2));
}
