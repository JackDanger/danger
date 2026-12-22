// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total calls through `dyn`s whose hidden types own memory, have bounds, or borrow.

trait Weigh {
    fn weigh(&self) -> u8;
}

#[derive(Drop)]
#[total]
struct Bytes(Vec<u8>);

impl Weigh for Bytes {
    #[total]
    fn weigh(&self) -> u8 {
        1
    }
}

#[derive(Drop)]
#[total]
struct Wrapped<T>(T);

impl<T: Weigh> Weigh for Wrapped<T> {
    #[total]
    fn weigh(&self) -> u8 {
        self.0.weigh()
    }
}

#[derive(Drop)]
#[total]
struct Borrowed<'a>(&'a u8);

impl Weigh for Borrowed<'_> {
    #[total]
    fn weigh(&self) -> u8 {
        *self.0
    }
}

#[total]
fn pack(bytes: Vec<u8>) -> Box<dyn Weigh + Drop>
    ensures { DropEnds this-call result }
{
    Box::new(Wrapped(Wrapped(Bytes(bytes))))
}

#[total]
fn discard(_parcel: Box<dyn Weigh + Drop>)
    requires { DropEnds this-call _parcel }
{
}

#[total]
fn weigh_in_place(weight: &u8) -> u8 {
    let wrapped = Wrapped(Borrowed(weight));
    let parcel: &dyn Weigh = &wrapped;
    parcel.weigh()
}

/// This promises nothing, since the closure has its function's bound.
#[total]
fn beside_a_bound<T: Weigh>(_: &T) {
    let _weigh: &dyn Fn() -> u8 = &|| 1u8;
}

#[total]
fn main() -> u8
    ensures { result ≡ 3 }
{
    discard(pack(Vec::new()));
    weigh_in_place(&2);
    3
}
