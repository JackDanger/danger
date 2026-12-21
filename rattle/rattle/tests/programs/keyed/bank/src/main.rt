// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A lock whose invariant names a number that is known only at run time. Each day picks its own.

use std::marker::{Brand, PhantomData};
use std::sync::Mutex;

trait Opening {
    ghost total: { ℕ };
}

impl Opening for Brand {
    ghost total = { 0 };
}

#[keyed_by(Opening)]
struct Bank<K: Opening> {
    left: u8,
    right: u8,
    of: PhantomData<K>,
    ghost adds_up: { left + right ≡ K-Opening.total },
    ghost fits: { left + right < 256 },
}

impl<K: Opening> Drop for Bank<K> {
    fn drop(&mut self) {}
}

fn open<K: Opening>(total: u8) -> Bank<K>
    requires { total ≡ K-Opening.total }
{
    Bank { left: total, right: 0, of: PhantomData }
}

fn count<K: Opening>(bank: Bank<K>) -> u8
    ensures { result ≡ K-Opening.total }
{
    bank.left + bank.right
}

fn pay<K: Opening>(bank: &mut Bank<K>) {
    if bank.left > 0 {
        bank.left -= 1;
        bank.right += 1;
    }
}

fn run<K: Opening>(total: u8) -> u8
    requires { total ≡ K-Opening.total }
    ensures { result ≡ total }
{
    let bank = Mutex::new(open::<K>(total));
    pay(&mut *bank.lock());
    count(bank.into_inner())
}

fn one_day(total: u8) -> u8
    ensures { result ≡ total }
{
    run::<Brand>(total)
}

fn main() -> u8
    ensures { result ≡ 8 }
{
    one_day(3) + one_day(5)
}
