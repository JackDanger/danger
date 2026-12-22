// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `==` and `Debug` by loops, for trees that nest deep.
//!
//! The `==` and the `Debug` that the compiler derives for a tree call themselves at each level of nesting, on the
//! stack of whatever thread compares or prints, and neither can refuse. A front end can nest a pattern far deeper
//! than that thread has stack for ([`crate::ast::Pat`]). So such a tree says how one level of it is compared and
//! printed, and [`equal`] and [`write`] go down it by a work list.

use Piece::{Text, Tree};
use std::fmt;

/// Whether `alike` holds of `first` and of every pair that it adds to the list. `alike` compares one pair of trees
/// without the trees directly under them, and adds those in pairs. Each caller's `alike` names every field in the
/// arm that compares two trees of one variant, and lists every variant in its last arm, so that a new field or
/// variant is compared or `alike` does not compile.
pub(crate) fn equal<P>(first: P, alike: impl Fn(P, &mut Vec<P>) -> bool) -> bool {
    let mut todo = vec![first];
    while let Some(pair) = todo.pop() {
        if !alike(pair, &mut todo) {
            return false;
        }
    }
    true
}

/// One piece of a tree's text.
pub(crate) enum Piece<'a, T> {
    /// written as it stands
    Text(&'static str),
    /// a field that holds no tree: written by its own `Debug`
    Field(&'a dyn fmt::Debug),
    /// a tree that stands directly under the one being written
    Tree(T),
    /// a list of such trees: `[a, b]`
    Trees(Vec<T>),
}

/// Writes `root`. `pieces` adds the text of one tree to the list, in reading order: by [`tuple`] or [`record`],
/// so that it is what the derived `Debug` writes for `{:?}`. For `{:#?}` the text is the same, all on one line,
/// and a width, a precision or `{:x?}` does not reach the fields.
pub(crate) fn write<'a, T>(
    f: &mut fmt::Formatter<'_>,
    root: T,
    pieces: impl Fn(T, &mut Vec<Piece<'a, T>>),
) -> fmt::Result {
    let mut todo = vec![Tree(root)];
    while let Some(piece) = todo.pop() {
        let added = todo.len();
        match piece {
            Text(text) => f.write_str(text)?,
            Piece::Field(field) => write!(f, "{field:?}")?,
            Tree(tree) => pieces(tree, &mut todo),
            Piece::Trees(trees) => {
                todo.push(Text("["));
                listed(&mut todo, trees.into_iter().map(|tree| [Tree(tree)]));
                todo.push(Text("]"));
            }
        }
        // (the list's last piece is the next to be written)
        todo[added..].reverse();
    }
    Ok(())
}

/// Adds `name(a, b)`.
pub(crate) fn tuple<'a, T, const N: usize>(
    out: &mut Vec<Piece<'a, T>>,
    name: &'static str,
    fields: [Piece<'a, T>; N],
) {
    out.extend([Text(name), Text("(")]);
    listed(out, fields.map(|field| [field]));
    out.push(Text(")"));
}

/// Adds `name { x: a, y: b }`.
pub(crate) fn record<'a, T, const N: usize>(
    out: &mut Vec<Piece<'a, T>>,
    name: &'static str,
    fields: [(&'static str, Piece<'a, T>); N],
) {
    out.extend([Text(name), Text(" { ")]);
    listed(
        out,
        fields.map(|(label, field)| [Text(label), Text(": "), field]),
    );
    out.push(Text(" }"));
}

/// Adds each item's pieces, with `, ` between items.
fn listed<'a, T, const N: usize>(
    out: &mut Vec<Piece<'a, T>>,
    items: impl IntoIterator<Item = [Piece<'a, T>; N]>,
) {
    for (k, item) in items.into_iter().enumerate() {
        if k > 0 {
            out.push(Text(", "));
        }
        out.extend(item);
    }
}
