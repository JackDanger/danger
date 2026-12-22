// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stages between elaborating a function and the last: checking its borrows, and then lowering
//! all that needs no computing.

use super::{Checked, Opened, Outcome};
use crate::error::Failure;
use crate::passes::arguments::Progress;
use crate::passes::check_typed;
use crate::passes::demands::{Begun, begin_if_plain};
use crate::scope::Scope;
use crate::scratch::Scratch;
use base::ItemId;
use elaborate::Elaborated;
use known::{Admission, Listing, Marks};
use lower::Lowered;
use types::{ItemKind, Tested};

/// What the last stage would start with, if its output has nothing of an earlier item left.
#[derive(Drop)]
pub(crate) struct Early {
    pub(crate) lowered: Lowered,
    pub(crate) begun: Result<Option<Begun>, Failure>,
}

/// A function whose borrows have been checked.
#[derive(Drop)]
struct Borrowed<'a> {
    id: ItemId,
    bodies: &'a Elaborated,
    lowered: Lowered,
    admitted: Result<Admission<'a>, Failure>,
}

/// What an admission borrows.
type Lent = (Marks, Listing);

/// Gives one for each function that has bodies. Lowering a value notes what it reads, so that waits.
pub(super) fn begin_all(
    scope: &Scope,
    scratch: &mut Scratch,
    tested: &mut Tested<'_>,
    opened: &[(usize, Opened)],
    checked: &[Checked],
) -> Vec<Option<Box<Early>>> {
    let mut lent = Vec::with_capacity(checked.len());
    for _ in checked {
        lent.push((tested.marks(), Listing::new()));
    }
    let borrowed = check_all(scope, scratch, tested, opened, &*checked, &mut lent);
    lower_all(scope, scratch, tested, borrowed)
}

fn check_all<'a, 't: 'a>(
    scope: &Scope,
    scratch: &mut Scratch,
    tested: &mut Tested<'t>,
    opened: &[(usize, Opened)],
    checked: &'a [Checked],
    lent: &'a mut [Lent],
) -> Vec<Option<Borrowed<'a>>> {
    let mut all = Vec::with_capacity(checked.len());
    for ((it, own), (_, item)) in checked.iter().zip(lent.iter_mut()).zip(opened.iter()) {
        let id = item.member.id;
        all.push(check(scope, scratch, tested, id, &it.progress, own));
    }
    all
}

fn check<'a, 't: 'a>(
    scope: &Scope,
    scratch: &mut Scratch,
    tested: &mut Tested<'t>,
    id: ItemId,
    progress: &'a Outcome,
    lent: &'a mut Lent,
) -> Option<Borrowed<'a>> {
    let Ok(Progress::Checked(Some(boxed))) = progress else {
        return None;
    };
    let item = scope.definitions.items().find(id)?;
    if !matches!(item.kind(), ItemKind::Function(_)) {
        return None;
    }

    let (bodies, (marks, listing)): (&Elaborated, _) = (boxed, lent);
    let mut lowered = Lowered::new();
    let out = &mut lowered;
    let admitted = check_typed(scope, scratch, tested, marks, listing, item, bodies, out);
    Some(Borrowed {
        id,
        bodies,
        lowered,
        admitted,
    })
}

fn lower_all(
    scope: &Scope,
    scratch: &mut Scratch,
    tested: &mut Tested<'_>,
    mut borrowed: Vec<Option<Borrowed<'_>>>,
) -> Vec<Option<Box<Early>>> {
    // Each stage starts where the one before it ended, as that is in the caches still.
    let mut all = Vec::with_capacity(borrowed.len());
    while let Some(it) = borrowed.pop() {
        all.push(match it {
            Some(function) => Some(begin(scope, scratch, tested, function)),
            None => None,
        });
    }
    all.reverse();
    all
}

fn begin(
    scope: &Scope,
    scratch: &mut Scratch,
    tested: &mut Tested<'_>,
    function: Borrowed<'_>,
) -> Box<Early> {
    let Borrowed {
        id,
        bodies,
        mut lowered,
        admitted,
    } = function;
    let out = &mut lowered;
    let begun = match admitted {
        Ok(it) => Ok(begin_if_plain(scope, scratch, tested, id, bodies, &it, false, out)),
        Err(failure) => Err(failure),
    };
    Box::new(Early { lowered, begun })
}
