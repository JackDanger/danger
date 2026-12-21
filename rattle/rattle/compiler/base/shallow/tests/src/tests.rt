// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::leaves;
use shallow::Descent;

#[test]
#[partial]
fn fills_the_stack()
    panics_only_if { ⊤ }
{
    assert_eq!(leaves(0), 1);
    assert_eq!(leaves(8), 256);
}

#[test]
#[partial]
fn goes_in_preorder()
    panics_only_if { ⊤ }
{
    let mut walk = Descent::<u32, 3>::new(1, 2);
    let mut seen = Vec::new();
    while let Some((node, depth)) = walk.next() {
        seen.push(node);
        if depth > 0 {
            walk.enter_both(node.wrapping_mul(2), node.wrapping_mul(2).wrapping_add(1));
        }
    }
    assert!(seen == [1, 2, 4, 5, 3, 6, 7]);
}
