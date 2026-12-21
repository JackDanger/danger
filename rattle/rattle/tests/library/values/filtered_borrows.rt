// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::cell::{Ref, RefCell};

struct Parcel {
    sender: String,
    courier: Option<String>,
}

fn courier_of(shelf: &RefCell<Parcel>) -> Result<Ref<'_, String>, Ref<'_, Parcel>> {
    Ref::filter_map(shelf.borrow(), |parcel| parcel.courier.as_ref())
}

fn report(shelf: &RefCell<Parcel>) {
    let found = courier_of(shelf);
    match &found {
        Ok(courier) => println!("goes with {}", **courier),
        Err(parcel) => println!("waits for {}", parcel.sender),
    }
    println!("held: {}", shelf.try_borrow_mut().is_err());
    drop(found);
    println!("held: {}", shelf.try_borrow_mut().is_err());
}

fn main() {
    let shelf = RefCell::new(Parcel {
        sender: String::from("the mill"),
        courier: None,
    });
    report(&shelf);
    shelf.borrow_mut().courier = Some(String::from("the ferry"));
    report(&shelf);
}
