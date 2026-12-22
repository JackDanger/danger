// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

pub use parts::Label;
use parts::Open;

pub struct Builder<T> {
    held: [T; 1],
    open: Option<Open>,
}

impl<T> Builder<T> {
    pub const fn new(held: T) -> Self {
        Builder {
            held: [held],
            open: Some(Open(Label::new(""))),
        }
    }

    pub const fn len(&self) -> usize {
        self.held.len() + self.open.is_some() as usize
    }
}

pub const fn measurer(label: Label) -> impl Fn() -> usize {
    move || label.len()
}

pub trait Weighed: Sync {
    fn weight(&self) -> usize;
}

pub trait Shipped: Weighed {}

impl Weighed for usize {
    fn weight(&self) -> usize {
        *self
    }
}

impl Shipped for usize {}

pub const SHIPPED: &dyn Shipped = &16usize;
pub const WEIGHED: &dyn Weighed = SHIPPED;
