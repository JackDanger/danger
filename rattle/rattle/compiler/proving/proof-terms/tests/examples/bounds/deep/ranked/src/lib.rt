// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each call reaches antt's step limit if the proof of nested `for<'a>` bounds grows exponentially.

pub trait Wash<Load> {
    type Clean;

    fn wash(load: Load) -> Self::Clean;
}

pub trait Iron<Load> {
    type Smooth;

    fn iron(load: Load) -> Self::Smooth;
}

pub trait Fold<Load> {
    type Neat;

    fn fold(load: Load) -> Self::Neat;
}

pub trait Garment: Copy
    + for<'a> Wash<&'a Self, Clean = Self>
    + for<'a> Iron<&'a Self, Smooth = Self>
    + for<'a> Fold<&'a Self, Neat = Self> {
    fn sew() -> Self;
}

#[derive(Clone, Copy)]
pub struct Shirt;

impl<'a> Wash<&'a Shirt> for Shirt {
    type Clean = Shirt;

    fn wash(load: &'a Shirt) -> Shirt {
        *load
    }
}

impl<'a> Iron<&'a Shirt> for Shirt {
    type Smooth = Shirt;

    fn iron(load: &'a Shirt) -> Shirt {
        *load
    }
}

impl<'a> Fold<&'a Shirt> for Shirt {
    type Neat = Shirt;

    fn fold(load: &'a Shirt) -> Shirt {
        *load
    }
}

impl Garment for Shirt {
    fn sew() -> Shirt {
        Shirt
    }
}

#[derive(Clone, Copy)]
pub struct Lined<G>(G);

impl<'a, G: Garment> Wash<&'a Lined<G>> for Lined<G> {
    type Clean = Lined<G>;

    fn wash(load: &'a Lined<G>) -> Lined<G> {
        Lined(G::wash(&load.0))
    }
}

impl<'a, G: Garment> Iron<&'a Lined<G>> for Lined<G> {
    type Smooth = Lined<G>;

    fn iron(load: &'a Lined<G>) -> Lined<G> {
        Lined(G::iron(&load.0))
    }
}

impl<'a, G: Garment> Fold<&'a Lined<G>> for Lined<G> {
    type Neat = Lined<G>;

    fn fold(load: &'a Lined<G>) -> Lined<G> {
        Lined(G::fold(&load.0))
    }
}

impl<G: Garment> Garment for Lined<G> {
    fn sew() -> Lined<G> {
        Lined(G::sew())
    }
}

type Winter<G> = Lined<Lined<Lined<Lined<Lined<Lined<G>>>>>>;

fn launder<G: Garment>(worn: G) -> G {
    G::fold(&G::iron(&G::wash(&worn)))
}

fn mail_order<G: Garment + Send + 'static>() -> G {
    G::fold(&G::sew())
}

pub fn laundry_day(worn: Winter<Shirt>) -> Winter<Shirt> {
    launder(worn)
}

pub fn any_laundry_day<G: Garment>(worn: Winter<G>) -> Winter<G> {
    launder(worn)
}

pub fn new_winter_shirt() -> Winter<Shirt> {
    mail_order()
}
