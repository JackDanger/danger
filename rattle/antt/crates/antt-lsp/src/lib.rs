// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt lsp`: the Language Server Protocol over stdio (`docs/tooling.md`). This crate is the
//! protocol side only — message framing, the request loop, the open-document store, position
//! and token encoding — and knows nothing about antt's languages: every answer comes from an
//! [`antt_ide::FrontEnd`] the binary hands in (the surface language's and the core text
//! format's). What it serves: document sync (full text), diagnostics published after each open
//! and change (and again, with a note, when a file the analysis read has changed on disk),
//! semantic tokens (full), hover, go-to-definition, whole-document formatting, shutdown/exit.
//! Requests it does not know get `MethodNotFound`; notifications it does not know are ignored, as
//! the protocol asks.
//!
//! Messages are built and read as `serde_json::Value`s against the specification's JSON shapes
//! (3.17) rather than through a protocol-types crate: the server answers seven message kinds, each
//! literal mirrors the specification text, and the editor is the conformance test
//! (`docs/tooling.md`, "Dependencies"). Single-threaded: one message at a time, analysis
//! inline — adequate for the file sizes antt has and the simplest thing that is correct.

#![forbid(unsafe_code)]
// (these macros panic when a write fails: a line for standard error goes through `server::log`)
#![cfg_attr(
    not(test),
    deny(clippy::print_stderr, clippy::print_stdout, clippy::dbg_macro)
)]

mod framing;
pub mod info;
mod position;
pub mod server;

pub use framing::{read_message, write_message};
pub use position::LineIndex;
pub use server::{Server, run};

#[cfg(test)]
mod tests;
