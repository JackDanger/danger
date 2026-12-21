// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A slice's length fits an `isize` if each element holds a scalar, and `Invariants.antt` asks for that.

struct Id {
    index: u32,
}

enum Region {
    Static,
    Declared(Id),
    Inferred,
}

#[derive(Drop)]
struct Both<'a> {
    ids: &'a [Id],
    regions: &'a mut [Region],
}

fn of_data(ids: &[Id], regions: &[Region]) -> usize {
    ids.len() + regions.len()
}

fn of_generics<T>(pairs: &[(Id, Vec<T>)], found: &[Option<u8>]) -> usize {
    pairs.len() + found.len()
}

fn of_floats(wide: &[f64], narrow: &mut [f32]) -> usize {
    wide.len() + narrow.len()
}

fn of_points(points: &[(f32, f32)]) -> usize {
    points.len() + points.len()
}

fn of_references<T>(shared: &[&T], unique: &mut [(&mut T, ())]) -> usize {
    shared.len() + unique.len()
}

fn in_fields(both: &Both<'_>) -> usize {
    both.ids.len() + both.regions.len()
}

fn same<T>(items: &[T]) -> &[T] {
    items
}

fn of_results(ids: &[Id], rows: &Vec<&[Id]>) -> usize {
    same(ids).len() + rows.len()
}
