// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A function is refused exactly if its name starts with `bad`.
// Both halves of each `zip` have one type but for lifetimes, so their witnesses are one entry.

type Four<I> = Rev<Rev<Rev<Rev<I>>>>;

type Deep<'a> = Four<Four<Four<Four<Four<Iter<'a, u8>>>>>>;

use std::iter::Rev;
use std::slice::Iter;

fn first<'a, 'b>(a: Deep<'a>, b: Deep<'b>) -> Option<&'a u8> {
    Some(a.zip(b).next()?.0)
}

fn second<'a, 'b>(a: Deep<'a>, b: Deep<'b>) -> Option<&'b u8> {
    Some(a.zip(b).next()?.1)
}

fn bad_first<'a, 'b>(a: Deep<'a>, b: Deep<'b>) -> Option<&'b u8> {
    Some(a.zip(b).next()?.0)
}

fn bad_second<'a, 'b>(a: Deep<'a>, b: Deep<'b>) -> Option<&'a u8> {
    Some(a.zip(b).next()?.1)
}

fn bad_item<'a>(a: Deep<'a>) -> Option<&'static u8> {
    a.rev().next()
}
