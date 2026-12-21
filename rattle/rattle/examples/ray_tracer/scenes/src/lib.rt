// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Scenes to render. Every `Scene` is valid, so this is in the Rust dialect, with no contracts.
//!
//! The stairs and the town show their balls and blocks. The others are made of millions, most too
//! small to see. In all of them y is up, and the numbers were chosen by eye.

#![dialect(Rust)]

mod desk;
mod hall;
mod room;
mod stairs;
mod tools;
mod town;

use optics::Scene;

/// Each is framed for a picture of 16 by 9.
pub fn named(name: &str, width: u16, height: u16) -> Option<Scene> {
    match name {
        "stairs" => Some(stairs::scene(width, height)),
        "town" => Some(town::scene(width, height)),
        "room" => Some(room::scene(width, height)),
        "hall" => Some(hall::scene(width, height)),
        "desk" => Some(desk::scene(width, height)),
        _ => None,
    }
}
