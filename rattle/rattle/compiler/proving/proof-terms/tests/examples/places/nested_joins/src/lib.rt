// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Joins that are nested deeply enough for their sums to get definitions.

/// The goal needs what the innermost way left.
pub fn steps(limit: u8) -> u8
    ensures { result ≤ limit }
{
    let mut count = 0;
    if 0 < limit {
        count = 1;
        if 1 < limit {
            count = 2;
            if 2 < limit {
                count = 3;
                if 3 < limit {
                    count = 4;
                    if 4 < limit {
                        count = 5;
                    }
                }
            }
        }
    }
    count
}

fn boxed<T: Copy>(value: T, is_wanted: bool) -> Option<Box<T>> {
    if is_wanted {
        Some(Box::new(value))
    } else {
        None
    }
}

/// Each exit drops the boxes so far, on a way that it shares with the later exits.
pub fn exits<T: Copy>(value: T, wanted: [bool; 6]) -> Option<u8>
    ensures { (result ≡ None) ⊎ (result ≡ Some 6) }
{
    let _first = boxed(value, wanted[0])?;
    let _second = boxed(value, wanted[1])?;
    let _third = boxed(value, wanted[2])?;
    let _fourth = boxed(value, wanted[3])?;
    let _fifth = boxed(value, wanted[4])?;
    let _sixth = boxed(value, wanted[5])?;
    Some(6)
}

pub fn in_a_loop(limits: &[u8; 4]) -> u8 {
    let mut last = 0;
    for limit in limits {
        if 0 < *limit {
            if 1 < *limit {
                if 2 < *limit {
                    if 3 < *limit {
                        if 4 < *limit {
                            last = *limit - 5;
                        }
                    }
                }
            }
        }
    }
    last
}

/// Its contract is read off its body, so it has the sums in full.
pub fn in_a_closure(limit: u8) -> u8 {
    let deep = |it: u8| {
        let mut count = 0;
        if 0 < it {
            if 1 < it {
                if 2 < it {
                    if 3 < it {
                        if 4 < it {
                            count = 1;
                        }
                    }
                }
            }
        }
        count
    };
    deep(limit) + 1
}

pub async fn in_a_future(value: u8, wanted: [bool; 5]) -> Option<u8> {
    let _first = boxed(value, wanted[0])?;
    let _second = boxed(value, wanted[1])?;
    std::future::ready(()).await;
    let _third = boxed(value, wanted[2])?;
    let _fourth = boxed(value, wanted[3])?;
    let _fifth = boxed(value, wanted[4])?;
    Some(value)
}

pub trait Measure {
    fn size(&self) -> u8;
}

pub fn of_a_dyn(it: &dyn Measure, wanted: [bool; 5]) -> Option<u8> {
    let _first = boxed(it.size(), wanted[0])?;
    let _second = boxed(it.size(), wanted[1])?;
    let _third = boxed(it.size(), wanted[2])?;
    let _fourth = boxed(it.size(), wanted[3])?;
    let _fifth = boxed(it.size(), wanted[4])?;
    Some(0)
}
