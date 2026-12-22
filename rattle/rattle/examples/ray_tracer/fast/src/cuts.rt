// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where to cut a group of things in two. Any cut gives a right picture, so it has no contract.

#![dialect(Rust)]

use crate::boxes::Boxes;
use crate::plan::Item;
use lanes::{Flags, Floats, Vectors};
use optics::{Point, Shape};

/// A giant, such as a wall, has this many times the area of an average thing.
const GIANT: f64 = 1024.0;

/// About where some shapes are, in few bytes, and whether they are all balls.
#[derive(Clone, Copy)]
pub struct Hint {
    faces: [i16; 6],
    size: u16,
    pub is_round: bool,
}

#[derive(Clone, Copy)]
pub enum Cut {
    /// On the left, this face of each box is below `place`.
    Face { face: usize, place: i16 },
    /// On the left, each box has more than this area.
    Size { area: f32 },
}

impl Hint {
    pub fn of(shape: Shape) -> Hint {
        let (low, high, is_round) = match shape {
            Shape::Ball { center, radius } => {
                (
                    moved(center, 0i16.saturating_sub(radius)),
                    moved(center, radius),
                    true,
                )
            }
            Shape::Block { low, high } => (low, high, false),
        };
        let size = low
            .x
            .abs_diff(high.x)
            .max(low.y.abs_diff(high.y))
            .max(low.z.abs_diff(high.z));
        Hint {
            faces: [low.x, low.y, low.z, high.x, high.y, high.z],
            size,
            is_round,
        }
    }

    pub fn around(items: &[Item]) -> Hint {
        let (low, high) = (i16::MAX, i16::MIN);
        let mut all = Hint {
            faces: [low, low, low, high, high, high],
            size: 0,
            is_round: true,
        };
        for item in items {
            all = all.join(item.hint);
        }
        all
    }

    #[inline(always)]
    pub fn join(self, other: Hint) -> Hint {
        let (a, b) = (self.faces, other.faces);
        let faces = [
            a[0].min(b[0]),
            a[1].min(b[1]),
            a[2].min(b[2]),
            a[3].max(b[3]),
            a[4].max(b[4]),
            a[5].max(b[5]),
        ];
        Hint {
            faces,
            size: self.size.max(other.size),
            is_round: self.is_round & other.is_round,
        }
    }

    /// Rays meet a box about as often as this says.
    pub fn area(self) -> f32 {
        area(self.boxes()).get(0)
    }

    #[inline(always)]
    fn boxes(self) -> Boxes {
        let [x, y, z, far_x, far_y, far_z] = self.faces;
        Boxes {
            low: corner(x, y, z),
            high: corner(far_x, far_y, far_z),
        }
    }
}

impl Cut {
    /// Each lane tries its own place.
    pub fn best(items: &[Item], is_first: bool) -> Cut {
        if let Some(cut) = if is_first { Cut::giants(items) } else { None } {
            return cut;
        }
        let (sample, in_rows) = (
            sample(items),
            items.len() < 256 && Hint::around(items).is_round,
        );
        let tries = Floats::from_array([0.01, 0.15, 0.29, 0.43, 0.57, 0.71, 0.85, 0.99]);
        let (mut best, mut lowest) = (Cut::Face { face: 0, place: 0 }, f32::MAX);
        for face in 0..6 {
            let (mut low, mut high) = (Floats::all(f32::MAX), Floats::all(f32::MIN));
            for it in &sample {
                low = low.min(place_of(it, face));
                high = high.max(place_of(it, face));
            }
            let place = low + (high - low) * tries;
            let cost = cost(&sample, face, place, in_rows);
            for lane in 0..8 {
                if low.get(0) < high.get(0) && cost.get(lane) < lowest {
                    best = Cut::Face {
                        face,
                        place: place.get(lane).ceil() as i16,
                    };
                    lowest = cost.get(lane);
                }
            }
        }
        best
    }

    fn giants(items: &[Item]) -> Option<Cut> {
        let (mut sum, mut most) = (0.0f64, 0.0f32);
        for item in items {
            let area = item.hint.area();
            sum += area as f64;
            most = most.max(area);
        }
        let area = (GIANT * sum / items.len() as f64) as f32;
        if area < most {
            Some(Cut::Size { area })
        } else {
            None
        }
    }

    pub fn is_by_size(self) -> bool {
        matches!(self, Cut::Size { .. })
    }

    #[inline(always)]
    pub fn is_left(self, item: &Item) -> bool {
        match self {
            Cut::Face { face, place } => item.hint.faces[face % 6] < place,
            Cut::Size { area } => area < item.hint.area(),
        }
    }
}

/// The largest of each run stands for it, since one large box can spoil a branch.
fn sample(items: &[Item]) -> Vec<Boxes> {
    let mut sample = Vec::with_capacity(items.len().min(256));
    for run in items.chunks(items.len().isqrt() / 16 + 1) {
        let mut largest = run[0].hint;
        for item in run {
            if largest.size < item.hint.size {
                largest = item.hint;
            }
        }
        sample.push(largest.boxes());
    }
    sample
}

#[inline(never)]
fn cost(sample: &[Boxes], face: usize, place: Floats, in_rows: bool) -> Floats {
    let bounds = Boxes {
        low: Vectors::all(32768.0),
        high: Vectors::all(-32768.0),
    };
    let mut left = Side {
        bounds,
        count: Floats::all(0.0),
    };
    let mut right = left;
    for it in sample {
        left.add_if(place_of(it, face).below(place), it);
        right.add_if(!place_of(it, face).below(place), it);
    }
    left.cost(in_rows) + right.cost(in_rows)
}

#[derive(Clone, Copy)]
struct Side {
    bounds: Boxes,
    count: Floats,
}

impl Side {
    #[inline(always)]
    fn add_if(&mut self, wanted: Flags, it: &Boxes) {
        self.bounds = Boxes::select(wanted, self.bounds.join(*it), self.bounds);
        self.count = self.count + Floats::all(1.0).only(wanted);
    }

    /// A ray that meets a box pays for a part of what is in it, and for a row as if it were full.
    #[inline(always)]
    fn cost(self, in_rows: bool) -> Floats {
        // Floats this large are multiples of 8.
        let (count, large) = (self.count, Floats::all(1e8));
        let count = if in_rows {
            count + Floats::all(3.5) + large - large
        } else {
            count
        };
        area(self.bounds) * (count * count.sqrt()).sqrt()
    }
}

#[inline(always)]
fn area(boxes: Boxes) -> Floats {
    let size = boxes.high - boxes.low + Vectors::all(1.0);
    size.x * size.y + size.y * size.z + size.z * size.x
}

#[inline(always)]
fn place_of(it: &Boxes, face: usize) -> Floats {
    let corner = if face < 3 { &it.low } else { &it.high };
    match face % 3 {
        0 => corner.x,
        1 => corner.y,
        _ => corner.z
    }
}

#[inline(always)]
fn corner(x: i16, y: i16, z: i16) -> Vectors {
    Vectors {
        x: Floats::all(x as f32),
        y: Floats::all(y as f32),
        z: Floats::all(z as f32),
    }
}

fn moved(p: Point, by: i16) -> Point {
    Point {
        x: p.x.saturating_add(by),
        y: p.y.saturating_add(by),
        z: p.z.saturating_add(by),
    }
}
