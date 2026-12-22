// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The test that types have the same shape.

ghost { from Rattle.body.specs.Internal.Comparing use IsPair };
ghost { use Rattle.body.specs.Shapes as spec };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLanguage.Options use all };
ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from RattleLemmas.Quantifiers use All };

use types::{Head, Table, Ty};

type Pair = (bool, Ty, Ty);

/// `given` are of `own` or else of `item`, whose first parameters stand for `arguments`.
pub(super) fn agree(
    own: &Table,
    item: &Table,
    arguments: &[Ty],
    is_own: bool,
    given: &[Ty],
    wanted: &[Ty],
) -> bool
    requires arguments { All (Has own.now) arguments.now }
    requires given { All (Has (cond is_own own.now item.now)) given.now }
    requires wanted { All (Has own.now) wanted.now }
    ensures {
        result ≡ all
          (spec.agrees own.now item.now arguments.now)
          (spec.pairs is_own given.now wanted.now)
    }
{
    let mut left = Vec::new();
    add_pairs(own, item, is_own, given, wanted, &mut left);
    while let Some(pair) = left.pop() {
        if !add_parts(own, item, arguments, pair, &mut left) {
            return false;
        }
    }
    true
}

fn add_pairs(
    _own: &Table,
    _item: &Table,
    is_own: bool,
    given: &[Ty],
    wanted: &[Ty],
    left: &mut Vec<Pair>,
)
    requires given { All (Has (cond is_own _own.now _item.now)) given.now }
    requires wanted { All (Has _own.now) wanted.now }
    requires left { All (IsPair _own.now _item.now) left.old }
    ensures value { left.new ≡ left.old ++ spec.pairs is_own given.now wanted.now }
    ensures has { All (IsPair _own.now _item.now) left.new }
{
    for index in 0..given.len().min(wanted.len()) {
        left.push((is_own, given[index], wanted[index]));
    }
}

/// It is false if the two differ.
fn add_parts(own: &Table, item: &Table, arguments: &[Ty], pair: Pair, left: &mut Vec<Pair>) -> bool
    requires arguments { All (Has own.now) arguments.now }
    requires pair { IsPair own.now item.now pair }
    requires left { All (IsPair own.now item.now) left.old }
    ensures value {
        MatchOption
          (spec.parts own.now item.now arguments.now pair)
          (result ≡ false)
          λ more. (result ≡ true) × (left.new ≡ left.old ++ more)
    }
    ensures has { All (IsPair own.now item.now) left.new }
{
    let Some((is_own, one, other)) = substituted(own, item, arguments, pair) else {
        return true;
    };
    if is_own && one.index() == other.index() {
        return true;
    }
    let table = if is_own { own } else { item };
    let (given, wanted) = (table.head_at(one), own.head_at(other));
    if !is_rigid(given) || !is_rigid(wanted) {
        return true;
    }
    let (parts, wanted_parts) = (table.children_at(one), own.children_at(other));
    if !is_same_head(given, wanted) || parts.len() != wanted_parts.len() {
        return false;
    }
    add_pairs(own, item, is_own, parts, wanted_parts, left);
    true
}

fn is_rigid(head: Head) -> bool
    ensures { result ≡ spec.is_rigid head }
{
    !matches!(head, Head::Part(_))
}

fn is_same_head(one: Head, other: Head) -> bool
    ensures { result ≡ spec.is_same_head one other }
{
    one.without_binder() == other.without_binder()
}

fn substituted(_own: &Table, item: &Table, arguments: &[Ty], pair: Pair) -> Option<Pair>
    requires arguments { All (Has _own.now) arguments.now }
    requires pair { IsPair _own.now item.now pair }
    ensures value { result ≡ spec.substituted _own.now item.now arguments.now pair }
    ensures has { IfSome result (IsPair _own.now item.now) }
{
    let (is_own, given, wanted) = pair;
    if !is_own
        && let Head::Parameter(index) = item.head_at(given)
    {
        return Some((true, *arguments.get(index as usize)?, wanted));
    }
    Some(pair)
}
