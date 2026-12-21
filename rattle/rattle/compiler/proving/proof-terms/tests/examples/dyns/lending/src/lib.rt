// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! `dyn`s whose methods borrow `self` for a lifetime of the trait.

pub trait Wardrobe<'day> {
    type Outfit: 'day;

    fn pick(&'day mut self, is_cold: bool) -> Self::Outfit;
}

pub struct Garment {
    pub is_clean: bool,
}

pub type Luggage<'trip> = Box<dyn for<'day> Wardrobe<'day, Outfit = &'day Garment> + 'trip>;

pub fn dress<'day>(luggage: &'day mut Luggage<'_>, is_cold: bool) -> &'day Garment {
    luggage.pick(is_cold)
}

pub fn pack<'trip, W>(wardrobe: W) -> Luggage<'trip>
where
    W: for<'day> Wardrobe<'day, Outfit = &'day Garment> + 'trip,
{
    Box::new(wardrobe)
}

/// The coat is a friend's.
pub struct Suitcase<'trip> {
    coat: &'trip mut Garment,
    shirt: Garment,
}

impl<'day> Wardrobe<'day> for Suitcase<'_> {
    type Outfit = &'day Garment;

    fn pick(&'day mut self, is_cold: bool) -> &'day Garment {
        let worn = if is_cold {
            &mut *self.coat
        } else {
            &mut self.shirt
        };
        worn.is_clean = false;
        worn
    }
}

pub struct Strapped<W> {
    inside: W,
    is_tight: bool,
}

impl<'day, O: 'day, W: Wardrobe<'day, Outfit = O>> Wardrobe<'day> for Strapped<W> {
    type Outfit = O;

    fn pick(&'day mut self, is_cold: bool) -> O {
        self.is_tight = false;
        self.inside.pick(is_cold)
    }
}

fn strap<W>(inside: W) -> Strapped<W> {
    Strapped {
        inside,
        is_tight: true,
    }
}

pub fn carried(suitcase: Suitcase<'_>) -> Luggage<'_> {
    Box::new(suitcase)
}

pub fn packed(suitcase: Suitcase<'_>) -> Luggage<'_> {
    pack(suitcase)
}

pub fn checked_in(suitcase: Suitcase<'_>) -> Luggage<'_> {
    Box::new(strap(suitcase))
}

pub fn shipped(suitcase: Suitcase<'_>) -> Luggage<'_> {
    Box::new(strap(strap(suitcase)))
}

pub fn insured(suitcase: Suitcase<'_>) -> Luggage<'_> {
    pack(strap(suitcase))
}

pub fn pack_tightly<'trip, W>(wardrobe: W) -> Luggage<'trip>
where
    W: for<'day> Wardrobe<'day, Outfit = &'day Garment> + 'trip,
{
    Box::new(strap(wardrobe))
}

pub trait Scale<'a> {
    fn balance<'w>(&'a self, weight: &'w i8) -> (&'a i8, &'w i8);

    fn tare(&'static self) -> &'static i8;
}

pub fn left_pan<'a, S: Scale<'a>>(scale: &'a S, weight: &i8) -> &'a i8 {
    let hidden: &'a dyn Scale<'a> = scale;
    hidden.balance(weight).0
}

pub fn left_pan_of_any<'a, S: for<'any> Scale<'any>>(scale: &'a S, weight: &i8) -> &'a i8 {
    let hidden: &'a dyn for<'any> Scale<'any> = scale;
    let (left, _) = hidden.balance(weight);
    left
}

pub fn empty_weight(scale: &'static dyn Scale<'static>) -> &'static i8 {
    scale.tare()
}
