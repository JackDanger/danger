// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Traits that lead back to themselves.

pub trait Part<K: Kit> {
    fn weight(&self) -> u8;

    fn fits(&self, kit: K) -> bool;

    fn spare(&self) -> u8 {
        self.weight()
    }
}

pub trait Kit: Copy {
    type Wheel: Part<Self> + Copy;

    fn wheel(self) -> Self::Wheel;
}

#[derive(Clone, Copy)]
pub struct Car;

impl Part<Car> for u8 {
    fn weight(&self) -> u8 {
        *self
    }

    fn fits(&self, _: Car) -> bool {
        true
    }
}

impl Kit for Car {
    type Wheel = u8;

    fn wheel(self) -> u8 {
        4
    }
}

pub fn weigh<K: Kit>(kit: K) -> u8 {
    let wheel = kit.wheel();
    if wheel.fits(kit) { wheel.spare() } else { 0 }
}

pub fn compare<K: Kit, P: Part<K>>(kit: K, part: &P) -> bool {
    part.weight() < weigh(kit)
}

pub trait Scale {
    fn weigh<K: Kit>(&self, kit: K) -> u8;
}

impl Scale for bool {
    fn weigh<K: Kit>(&self, kit: K) -> u8 {
        kit.wheel().weight()
    }
}

pub fn weigh_car<S: Scale>(scale: &S) -> u8 {
    scale.weigh(Car)
}

pub fn compare_car() -> bool {
    compare(Car, &3u8)
}
