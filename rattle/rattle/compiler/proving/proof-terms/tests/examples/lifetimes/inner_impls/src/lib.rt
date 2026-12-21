// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Structs whose fields have an associated type, named at types whose impls decide what that borrows.

pub trait Mail {
    type Address;
}

pub trait Tracked: Mail {}

pub struct Letter<'sender, 'recipient> {
    from: &'sender u32,
    to: &'recipient u32,
}

impl<'recipient, 'sender> Mail for Letter<'sender, 'recipient> {
    type Address = &'recipient u32;
}

impl Tracked for Letter<'_, '_> {}

/// Its field's type comes from a supertrait of its bound.
pub struct Receipt<M: Tracked> {
    delivered_to: M::Address,
}

pub fn sign_for<'s, 'r>(letter: &Letter<'s, 'r>) -> Receipt<Letter<'s, 'r>> {
    Receipt {
        delivered_to: letter.to,
    }
}

/// Mail for someone who has moved, which has the old address and the new one.
pub struct Redirected<M>(M);

impl<A, M: Mail<Address = A>> Mail for Redirected<M> {
    type Address = (A, A);
}

impl Tracked for Redirected<Letter<'_, '_>> {}

pub struct Label<M: Mail> {
    address: M::Address,
}

pub fn relabel<'s, 'r>(
    letter: &Letter<'s, 'r>,
    moved_to: &'r u32,
) -> Label<Redirected<Letter<'s, 'r>>> {
    Label {
        address: (letter.to, moved_to),
    }
}

pub fn sign_after_moving<'s, 'r>(
    letter: &Letter<'s, 'r>,
    moved_to: &'r u32,
) -> Receipt<Redirected<Letter<'s, 'r>>> {
    Receipt {
        delivered_to: (letter.to, moved_to),
    }
}

pub trait Office {
    type Sends: Mail;
}

/// It writes to its members, always from the same address.
pub struct Club<'member> {
    newest: &'member u32,
}

impl<'member> Office for Club<'member> {
    type Sends = Letter<'static, 'member>;
}

/// Its field's type comes from the bound of an associated type.
pub struct Ledger<O: Office> {
    last: <O::Sends as Mail>::Address,
    count: u8,
}

pub fn welcome<'m>(club: &Club<'m>) -> Ledger<Club<'m>> {
    Ledger {
        last: club.newest,
        count: 1,
    }
}

/// It writes to members who have moved.
pub struct Alumni<'member> {
    homes: (&'member u32, &'member u32),
}

impl<'member> Office for Alumni<'member> {
    type Sends = Redirected<Letter<'static, 'member>>;
}

pub fn invite<'m>(alumni: &Alumni<'m>) -> Ledger<Alumni<'m>> {
    Ledger {
        last: alumni.homes,
        count: 1,
    }
}
