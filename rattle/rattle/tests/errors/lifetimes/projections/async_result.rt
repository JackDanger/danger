// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `async fn`'s body gives the associated type that its callers are told of.

trait Lends<'a> {
    type Loan: Drop;
}

async fn lengthened<'a, 'b, T: Lends<'a> + Lends<'b>>(
    loan: <T as Lends<'a>>::Loan,
) -> <T as Lends<'b>>::Loan {
    loan
}

#[derive(Drop)]
struct Holds<'a, T: Lends<'a>>(T::Loan);

async fn unwrapper<'a, 'b, T: Lends<'a> + Lends<'b>>() -> fn(
    Holds<'b, T>,
) -> <T as Lends<'a>>::Loan {
    |it| it.0
}

async fn kept<'a, T: Lends<'a>>(loan: T::Loan) -> <T as Lends<'a>>::Loan {
    loan
}
