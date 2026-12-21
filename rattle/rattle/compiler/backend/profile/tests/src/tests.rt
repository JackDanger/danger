// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use base::ItemId;
use profile::Profile;

fn id(bits: u64) -> ItemId {
    ItemId::from_bits(bits)
}

#[test]
fn reads_both_kinds_of_line() {
    let profile = Profile::parse("f b 1f 0a3 hot\nc b c\nf a 2 z cold\n");
    let (shape, counts) = profile.counts(id(0xb));
    assert!(shape == 0x1f && counts.to_vec() == vec![0, 10, 3]);
    assert!(profile.rank(id(0xa)) < profile.rank(id(0xb)));
    assert!(profile.is_hot_call(id(0xb), id(0xc)) && !profile.is_hot_call(id(0xc), id(0xb)));
}

#[test]
fn passes_over_other_lines() {
    let profile = Profile::parse("# note\n\nf a 1 -\nf x 1 1\nc a\nf b 1\n");
    assert!(profile.rank(id(0xa)).is_none() && profile.rank(id(0xb)).is_none());
    assert!(profile.counts(id(0xa)).1.is_empty());
}

#[test]
fn reads_marks_in_pairs() {
    let profile = Profile::parse("f a 1 12 marked 09z1\nf b 1 12 plain\n");
    assert!(profile.marks(id(0xa)).to_vec() == vec![9, 351]);
    assert!(profile.marks(id(0xb)).is_empty() && profile.rank(id(0xb)).is_some());
}
