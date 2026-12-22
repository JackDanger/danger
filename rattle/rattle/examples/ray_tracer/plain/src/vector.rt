// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Vectors of floats.

#![dialect(Rust)]

use core::ops::{Add, Div, Mul, Sub};

ghost { from Rattle.plain.specs.Operators use By, Difference, Dot, Each, Product, Quotient, Sum };
ghost { from Rattle.plain.specs.Refines use IsModest, direction_of, mirrored, ◌allows◌, ◌∼◌, ◌≋◌ };

#[derive(Clone, Copy)]
pub struct Vec3 {
    pub x: f64,
    pub y: f64,
    pub z: f64,
}

pub const ZERO: Vec3 = Vec3 {
    x: 0.0,
    y: 0.0,
    z: 0.0,
};

impl<level l> Vec3
where
    l >= 1,
    logic l
{
    pub fn dot(self, v: Vec3) -> f64
        ensures { Dot self v result }
    {
        self.x * v.x + self.y * v.y + self.z * v.z
    }

    pub fn mirrored(self, normal: Vec3) -> Vec3
        ensures { (v n : _) → self ≋ v → normal ≋ n → result ∼ mirrored v n }
    {
        self - normal * (2.0 * self.dot(normal))
    }

    pub fn unit(self) -> Vec3
        ensures { IsModest self → direction_of self allows (result ≋◌) }
    {
        self / self.dot(self).sqrt()
    }
}

impl Add for Vec3 {
    type Output = Vec3;
    ghost gives = { Each Sum };

    fn add(self, v: Vec3) -> Vec3 {
        Vec3 {
            x: self.x + v.x,
            y: self.y + v.y,
            z: self.z + v.z,
        }
    }
}

impl Sub for Vec3 {
    type Output = Vec3;
    ghost gives = { Each Difference };

    fn sub(self, v: Vec3) -> Vec3 {
        Vec3 {
            x: self.x - v.x,
            y: self.y - v.y,
            z: self.z - v.z,
        }
    }
}

impl Mul for Vec3 {
    type Output = Vec3;
    ghost gives = { Each Product };

    fn mul(self, v: Vec3) -> Vec3 {
        Vec3 {
            x: self.x * v.x,
            y: self.y * v.y,
            z: self.z * v.z,
        }
    }
}

impl Mul<f64> for Vec3 {
    type Output = Vec3;
    ghost gives = { By Product };

    fn mul(self, k: f64) -> Vec3 {
        Vec3 {
            x: self.x * k,
            y: self.y * k,
            z: self.z * k,
        }
    }
}

impl Div<f64> for Vec3 {
    type Output = Vec3;
    ghost gives = { By Quotient };

    fn div(self, k: f64) -> Vec3 {
        Vec3 {
            x: self.x / k,
            y: self.y / k,
            z: self.z / k,
        }
    }
}
