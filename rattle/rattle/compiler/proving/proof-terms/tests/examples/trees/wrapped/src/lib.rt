// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type with a model recurs through this crate's generic types, which keep it in library types.

use std::cell::Cell;
use std::collections::HashMap;
use std::marker::Model;
use std::rc::Rc;

#[derive(Drop)]
pub struct Layers<T> {
    bottom_up: Vec<Rc<T>>,
}

#[derive(Drop)]
pub struct Framed<Border, T> {
    border: Border,
    layers: Layers<T>,
}

#[derive(Drop)]
pub struct Legend<T> {
    by_symbol: HashMap<char, T>,
}

#[derive(Drop)]
pub struct Key<T> {
    legend: Option<Legend<T>>,
}

#[derive(Drop)]
pub struct Redraws<T> {
    count: Cell<T>,
}

#[derive(Drop)]
pub enum Picture<Color> {
    Fill(Color, Redraws<u8>),
    Overlay(Framed<Color, Picture<Color>>),
    Chart(Key<Picture<Color>>, Legend<Cell<u8>>),
}

impl<Color> Model for Picture<Color> {
    ghost Value = { Bool };
    ghost Fill = { λ _ _. false };
    ghost Overlay = { λ _. true };
    ghost Chart = { λ _ _. true };
}

pub fn framed_fill<Color>(fill: Color, border: Color) -> Picture<Color> {
    let count = Cell::new(0);
    let mut bottom_up = Vec::new();
    bottom_up.push(Rc::new(Picture::Fill(fill, Redraws { count })));
    Picture::Overlay(Framed {
        border,
        layers: Layers { bottom_up },
    })
}

pub fn detail<Color>(picture: &Picture<Color>, symbol: char) -> Option<&Picture<Color>> {
    match picture {
        Picture::Fill(..) => None,
        Picture::Overlay(framed) => Some(&**framed.layers.bottom_up.last()?),
        Picture::Chart(key, _) => key.legend.as_ref()?.by_symbol.get(&symbol),
    }
}
