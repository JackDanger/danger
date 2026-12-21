// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each of these clauses follows only from what a sort or a search promises.

#![total]

use std::cmp::Reverse;

fn ordered(items: &mut [u32])
    ensures sorted { specs.cmp.IsSorted specs.cmp.nat_cmp items.new }
    ensures same { specs.cmp.Perm items.old items.new }
{
    items.sort();
}

fn by_tens(items: &mut [u32])
    ensures { specs.sort.Sorts (λ x y. specs.cmp.nat_cmp (x / 10) (y / 10)) items }
{
    items.sort_by_key(|item: &u32| -> u32 ensures { result ≡ item.now / 10 } { *item / 10 });
}

fn from_the_top(items: &mut Vec<u32>)
    ensures { specs.cmp.Perm items.old items.new }
{
    items.sort_by_cached_key(|item| Reverse(*item / 10));
}

fn generic<T: Ord>(items: &mut [T])
    ensures { specs.FindsTheSame items.old items.new }
{
    items.sort();
}

fn find(items: &[u32], wanted: u32) -> Result<usize, usize>
    requires { specs.cmp.IsSorted specs.cmp.nat_cmp items.now }
    ensures { specs.search.Finds (λ x. specs.cmp.nat_cmp x wanted) items.now result }
{
    items.binary_search(&wanted)
}

fn count_small(items: &[u32]) -> usize
    requires { specs.search.IsPartitioned (λ x. ltb x 20) items.now }
    ensures { specs.search.SplitsAt (λ x. ltb x 20) items.now result }
{
    items.partition_point(|item: &u32| -> bool ensures { result ≡ ltb item.now 20 } { *item < 20 })
}

fn main() -> u8 {
    let mut items = [31, 17, 12, 30, 5];
    by_tens(&mut items);
    if items[1] != 17 || items[3] != 31 {
        return 1;
    }

    let mut cached = vec![12, 31, 5, 17, 30];
    from_the_top(&mut cached);
    if cached != [31, 30, 12, 17, 5] {
        return 3;
    }

    ordered(&mut items);
    match find(&items, 30) {
        Ok(3) => 42,
        _ => 2,
    }
}
