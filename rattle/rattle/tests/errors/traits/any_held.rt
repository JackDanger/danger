// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type isn't `Any` if code may differ in how it writes an impl that the type holds.

use std::any::{Any, TypeId};

trait Source {
    type Item;
}

#[derive(Drop)]
struct Once<T>(T);

impl<T: Drop> Source for Once<T> {
    type Item = T;
}

struct Repeat<T>(T);

impl<T: Clone> Source for Repeat<T> {
    type Item = T;
}

#[derive(Drop)]
struct Started<S: Source>(S);

fn of_a_scalar() -> TypeId {
    TypeId::of::<Started<Once<u8>>>()
}

fn of_a_tuple() -> TypeId {
    TypeId::of::<Started<Once<(u8, u8)>>>()
}

fn of_an_array() -> TypeId {
    TypeId::of::<Started<Repeat<[u8; 2]>>>()
}

fn deeper() -> TypeId {
    TypeId::of::<Vec<Started<Once<Option<(u8, u8)>>>>>()
}

fn by_drop<T: Any + Drop>(value: T) -> Box<dyn Any + Drop> {
    Box::new(Started(Once(value)))
}

fn by_copy<T: Any + Copy>() -> TypeId {
    TypeId::of::<Started<Once<T>>>()
}

fn by_its_own_bound<S: Any + Source>() -> TypeId {
    TypeId::of::<Started<S>>()
}

fn id_of<T: Any>(_value: &T) -> TypeId {
    TypeId::of::<T>()
}

fn source() -> impl Source + Drop + 'static {
    Once((1u8, 2u8))
}

fn around_a_returned_type() -> TypeId {
    id_of(&Started(source()))
}

fn started() -> impl Drop + 'static {
    Started(Once((1u8, 2u8)))
}

fn of_a_returned_type() -> TypeId {
    id_of(&started())
}

fn repeat_a_copy<T: Copy>(value: T) -> Started<Once<T>> {
    Started(Once(value))
}

fn made_by_copy(id: &mut TypeId) -> ! {
    let made = repeat_a_copy(Some(1u8));
    *id = id_of(&made);
    loop {}
}
