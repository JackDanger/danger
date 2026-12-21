// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A word that is gathered from a computed float and a number passes the check of shared words.

use o3_sources::Builder;

const SOURCE: &str = "#![dialect(Rust)]
#[inline(never)] fn part(x: f32) -> [f32; 16] { [x; 16] }
fn main() -> u8 { let mut o = part(2.0); f(&part(1.0), &part(3.0), &mut o); o[1] as u8 }
#[inline(always)] fn g(x: f32, o: f32, d: f32) -> f32 { x / (o * o + 1.0) / (d * d + 1.0) }
#[inline(never)] fn f(a: &[f32; 16], b: &[f32; 16], o: &mut [f32; 16]) {
    let y0 = a[0] + 1.5 - b[0];
    let y1 = a[1] + 1.5 - b[1];
    let x15 = g(a[15], o[15], b[15] - y0);
    let x14 = g(a[14], o[14], b[14] - y0);
    let x12 = g(a[12], o[12], b[12] - y0);
    let x7 = g(a[7], o[7], b[7] - y0);
    let x6 = g(a[6], o[6], b[6] - y0);
    o[1] = g(a[1], o[1], y1 - y0);
    let y14 = x14 / 31.25;
    (o[6], o[7]) = (x6 + x6, x7 + x7);
    (o[12], o[13], o[14], o[15]) = (x12 + x12, y14 + y14, x14 + x14, x15 + x15);
}";

fn main() {
    let notes = Builder::new(1).whole(SOURCE);
    let refused = notes.iter().filter(|it| it.contains("simplif")).count();
    println!("functions that are not simplified whole: {refused}");
}
