// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each `Rev` names the impls for its content twice, so these witnesses repeat their parts very often.

use core::iter::Rev;
use core::slice::Iter;

type Deep<'a, T> = Rev<Rev<Rev<Rev<Rev<Rev<Rev<Rev<Rev<Rev<Rev<Rev<Rev<Rev<Iter<'a, T>>>>>>>>>>>>>>>;

trait Bytes<'a> {
    type All: DoubleEndedIterator<Item = &'a u8>;

    fn all(self) -> Self::All;
}

struct Good<'a>(Deep<'a, u8>);

impl<'a> Bytes<'a> for Good<'a> {
    type All = Deep<'a, u8>;

    fn all(self) -> Deep<'a, u8> {
        let Good(all) = self;
        all
    }
}

struct ShortLived<'a>(Deep<'a, u8>);

impl<'a> Bytes<'static> for ShortLived<'a> {
    type All = Deep<'a, u8>;

    fn all(self) -> Deep<'a, u8> {
        let ShortLived(all) = self;
        all
    }
}

fn through_a_bound<'a, B: Bytes<'a>>(bytes: B) -> B::All {
    bytes.all()
}

fn kept<'a>(good: Good<'a>) -> Deep<'a, u8> {
    through_a_bound(good)
}

fn kept_too_long<'a>(good: Good<'a>) -> Deep<'static, u8> {
    through_a_bound(good)
}
