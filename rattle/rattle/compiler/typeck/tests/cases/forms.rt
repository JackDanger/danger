// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Paths that don't say which form of `Box` they mean.

trait Shape {}

#[derive(Clone, Copy)]
struct Square;

#[derive(Clone, Copy)]
struct Side;

impl Shape for Square {}

impl From<Side> for Box<dyn Shape> { fn from(_side: Side) -> Self { Box::new(Square) } }

fn by_the_expected_type() -> Box<dyn Shape> { Box::from(Side) }

fn by_a_later_use() -> Box<dyn Shape> { let shape = Box::from(Side); shape }

fn as_a_value() -> fn(Side) -> Box<dyn Shape> { Box::from }

fn the_origin() -> Box<Side> { let side = Box::from(Side); side }

// AnnotationNeeded
fn either() -> Box<Side> { let side: Box<_> = Box::from(Side); side }

// MismatchedTypes
fn no_box() -> Side { let side = Box::from(Side); side }

fn text_by_path(text: Option<&str>) -> Option<String> { text.map(str::to_string) }
