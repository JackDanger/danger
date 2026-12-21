// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Eight vectors in space, with a register for each axis.

use crate::{Flags, Floats};
use core::ops::{Add, Div, Mul, Sub};

ghost { from Rattle.lanes.specs.Lanes use axes, dot, fold, fused, map_axes, select, zip, zip_axes };
ghost { from Rattle.lanes.specs.Lanes use greater, lesser, minus, nought, over, plus, times };
ghost { from RattleIeee.Float use canonicalize };

#[derive(Clone, Copy)]
pub struct Vectors {
    pub x: Floats,
    pub y: Floats,
    pub z: Floats,
}

impl Vectors {
    #[inline(always)]
    pub fn all(k: f32) -> Vectors
        ensures { result ≡ axes (λ _. canonicalize k) (λ _. canonicalize k) (λ _. canonicalize k) }
    {
        Vectors {
            x: Floats::all(k),
            y: Floats::all(k),
            z: Floats::all(k),
        }
    }

    #[inline(always)]
    pub fn spread(&self, lane: usize) -> Vectors
        requires { lane < 8 }
        ensures { result ≡ map_axes (λ a _. a lane) self.now }
    {
        Vectors {
            x: self.x.spread(lane),
            y: self.y.spread(lane),
            z: self.z.spread(lane),
        }
    }

    #[inline(always)]
    pub fn select(flags: Flags, on_true: Vectors, on_false: Vectors) -> Vectors
        ensures { result ≡ zip_axes (select flags) on_true on_false }
    {
        Vectors {
            x: Floats::select(flags, on_true.x, on_false.x),
            y: Floats::select(flags, on_true.y, on_false.y),
            z: Floats::select(flags, on_true.z, on_false.z),
        }
    }

    #[inline(always)]
    pub fn only(self, flags: Flags) -> Vectors
        ensures { result ≡ map_axes (λ a. select flags a λ _. nought) self }
    {
        Vectors {
            x: self.x.only(flags),
            y: self.y.only(flags),
            z: self.z.only(flags),
        }
    }

    #[inline(always)]
    pub fn min(self, other: Vectors) -> Vectors
        ensures { result ≡ zip_axes (zip lesser) self other }
    {
        Vectors {
            x: self.x.min(other.x),
            y: self.y.min(other.y),
            z: self.z.min(other.z),
        }
    }

    #[inline(always)]
    pub fn max(self, other: Vectors) -> Vectors
        ensures { result ≡ zip_axes (zip greater) self other }
    {
        Vectors {
            x: self.x.max(other.x),
            y: self.y.max(other.y),
            z: self.z.max(other.z),
        }
    }

    #[inline(always)]
    pub fn least(self) -> Vectors
        ensures { result ≡ map_axes (fold lesser) self }
    {
        Vectors {
            x: self.x.least(),
            y: self.y.least(),
            z: self.z.least(),
        }
    }

    #[inline(always)]
    pub fn most(self) -> Vectors
        ensures { result ≡ map_axes (fold greater) self }
    {
        Vectors {
            x: self.x.most(),
            y: self.y.most(),
            z: self.z.most(),
        }
    }

    #[inline(always)]
    pub fn dot(self, other: Vectors) -> Floats
        ensures { result ≡ dot self other }
    {
        self.z
            .mul_add(other.z, self.y.mul_add(other.y, self.x * other.x))
    }

    #[inline(always)]
    pub fn mul_add(self, factor: Floats, term: Vectors) -> Vectors
        ensures { result ≡ zip_axes (λ axis. fused axis factor) self term }
    {
        let (x, y) = (
            self.x.mul_add(factor, term.x),
            self.y.mul_add(factor, term.y),
        );
        Vectors {
            x,
            y,
            z: self.z.mul_add(factor, term.z),
        }
    }
}

impl Add for Vectors {
    type Output = Vectors;
    ghost gives = { λ a b result. result ≡ zip_axes (zip plus) a b };

    #[inline(always)]
    fn add(self, other: Vectors) -> Vectors {
        Vectors {
            x: self.x + other.x,
            y: self.y + other.y,
            z: self.z + other.z,
        }
    }
}

impl Sub for Vectors {
    type Output = Vectors;
    ghost gives = { λ a b result. result ≡ zip_axes (zip minus) a b };

    #[inline(always)]
    fn sub(self, other: Vectors) -> Vectors {
        Vectors {
            x: self.x - other.x,
            y: self.y - other.y,
            z: self.z - other.z,
        }
    }
}

impl Mul for Vectors {
    type Output = Vectors;
    ghost gives = { λ a b result. result ≡ zip_axes (zip times) a b };

    #[inline(always)]
    fn mul(self, other: Vectors) -> Vectors {
        Vectors {
            x: self.x * other.x,
            y: self.y * other.y,
            z: self.z * other.z,
        }
    }
}

impl Div for Vectors {
    type Output = Vectors;
    ghost gives = { λ a b result. result ≡ zip_axes (zip over) a b };

    #[inline(always)]
    fn div(self, other: Vectors) -> Vectors {
        Vectors {
            x: self.x / other.x,
            y: self.y / other.y,
            z: self.z / other.z,
        }
    }
}

impl Mul<Floats> for Vectors {
    type Output = Vectors;
    ghost gives = { λ a b result. result ≡ zip_axes (zip times) a (axes b b b) };

    #[inline(always)]
    fn mul(self, other: Floats) -> Vectors {
        Vectors {
            x: self.x * other,
            y: self.y * other,
            z: self.z * other,
        }
    }
}
