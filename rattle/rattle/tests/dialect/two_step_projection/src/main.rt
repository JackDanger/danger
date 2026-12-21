// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A signature's associated type has its value, even if that goes through a second impl.

#![dialect(Rust)]

trait Lends {
    type Loan;
}

trait Picks {
    type Lender: Lends;
}

trait Forwards {
    type Loan;
}

impl<'a> Lends for &'a u8 {
    type Loan = &'a mut u8;
}

impl<'a> Picks for &'a bool {
    type Lender = &'a u8;
}

impl<T: Picks> Forwards for Option<T> {
    type Loan = <T::Lender as Lends>::Loan;
}

fn clear<'a>(byte: <Option<&'a bool> as Forwards>::Loan) {
    *byte = 0;
}

fn main() -> u8 {
    let mut status = 1;
    clear(&mut status);
    status
}
