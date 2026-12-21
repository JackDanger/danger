// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A method's bounds on its own `'static` types hold forever.

use std::any::{Any, TypeId};

pub trait Named {
    fn name(&self) -> &u8;
}

impl Named for u8 {
    fn name(&self) -> &u8 {
        self
    }
}

pub trait Shows {
    fn show<'a, T: Named + 'static>(&self, it: &'a T) -> &'a u8 {
        it.name()
    }

    fn again<T: Named + 'static>(&self, it: &T) -> u8 {
        *self.show(it)
    }

    fn elsewhere<T: Named + Send + Drop + 'static>(&self, it: T) -> u8 {
        std::thread::spawn(move || *it.name()).join()
    }

    fn leak<T: Drop + 'static>(&self, it: T) -> &'static T {
        Box::leak(Box::new(it))
    }
}

impl Shows for u8 {}

impl Shows for u16 {
    fn show<'a, T: Named>(&self, it: &'a T) -> &'a u8 {
        it.name()
    }
}

pub trait Has {
    type Item: Named + 'static;

    fn item(&self) -> &Self::Item;
}

fn show_item<S: Shows, H: Has>(shows: &S, holder: &H) -> u8 {
    *shows.show(holder.item())
}

fn show_byte<S: Shows>(shows: &S) -> u8 {
    shows.again(&1u8) | shows.elsewhere(2u8)
}

pub trait Hides {
    fn mask(&self) -> u8;

    final fn masked<T: Named + Drop + 'static>(&self, it: T) -> u8 {
        *Box::leak(Box::new(it)).name() & self.mask()
    }
}

// A bound's trait may say it.

pub trait Lasting: 'static {
    fn name(&self) -> &u8;
}

pub trait Below: Lasting {}

pub trait Keeps {
    fn keep<T: Below + Drop>(&self, it: T) -> &'static u8 {
        Box::leak(Box::new(it)).name()
    }

    fn is_byte<T: Any>(&self) -> bool {
        TypeId::of::<T>() == TypeId::of::<u8>()
    }
}

pub trait Store {
    fn put<T: Any + Drop>(&mut self, it: T);

    fn get<T: Any>(&self) -> Option<&T>;
}

#[derive(Drop)]
pub struct One(Option<Box<dyn Any + Drop>>);

impl Store for One {
    fn put<T: Any + Drop>(&mut self, it: T) {
        self.0 = Some(Box::new(it));
    }

    fn get<T: Any>(&self) -> Option<&T> {
        match &self.0 {
            Some(it) => it.downcast_ref::<T>(),
            None => None,
        }
    }
}

fn round_trip<S: Store>(store: &mut S) -> Option<&u8> {
    store.put(7u8);
    store.get::<u8>()
}

// One with another lifetime holds only for the call.

pub trait Passes<U>: 'static {
    fn pass(&self, it: U) -> U;
}

impl<'a> Passes<&'a u8> for u8 {
    fn pass(&self, it: &'a u8) -> &'a u8 {
        it
    }
}

pub trait Through {
    fn through<'a, T: Passes<&'a u8>>(&self, by: &T, it: &'a u8) -> &'a u8 {
        by.pass(it)
    }
}

impl Through for u8 {}

fn through_local() -> u8 {
    let local = 7u8;
    *1u8.through(&2u8, &local)
}

// One that names its trait's argument is stated as in the trait, whatever that argument is.

pub trait View<X> {
    fn view(&self) -> &X;
}

pub trait Reads<X> {
    fn read<V: View<X> + 'static>(view: &V);
}

impl Reads<u8> for u8 {
    fn read<V: View<u8> + 'static>(_: &V) {}
}

fn read_bytes<R: Reads<u8>>() {}

fn read_by_an_impl() {
    read_bytes::<u8>()
}

/// `Iterator` has generic methods with bounds on its `Self`.
pub trait Counts {
    fn count<I: Iterator + 'static>(_: &I) {}
}
