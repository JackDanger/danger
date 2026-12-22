// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compares two files' abstract syntax.

ghost { from Rattle.syntax.specs.Ast use Sort };
ghost {
  from Rattle.syntax.specs.Internal.Compare use
    AddsChildren, AgreeBefore, AllEqual, AllSameItems, EqualBefore
};
ghost { from Rattle.syntax.specs.Internal.Meaning use many_in };
ghost { from Rattle.syntax.specs.Internal.Subtree use IsSource, children_of, tree_at };
ghost { from Rattle.syntax.specs.Internal.Tree use ast_in };
ghost { from Rattle.syntax.specs.Programs use SameProgram, SameSyntax, read_body };
ghost { from Rattle.syntax.specs.Views use body_text_of, errors_of };

use crate::form::Form;
use crate::parser::{parse_body_text, parse_borrowed};
use crate::tree::Scratch;
use crate::view::any::AnyNode;
use crate::view::items::BodyText;
use crate::view::{File, View};
use base::SourceFile;

/// Nodes that are still to be compared, each with its counterpart in the other file.
type Pairs<'a> = Vec<(AnyNode<'a>, AnyNode<'a>)>;

#[partial]
pub fn is_same_program(left: &SourceFile, right: &SourceFile) -> bool
    ensures { result ≡ true → SameProgram left.now right.now }
{
    let (left, right) = (parse_borrowed(left), parse_borrowed(right));
    if error_count(&left) > 0 || error_count(&right) > 0 {
        return false;
    }
    same_items(left.root(), right.root())
}

fn error_count(file: &File<'_>) -> usize
    ensures { result ≡ length (errors_of file.now) }
{
    file.errors().len()
}

#[partial]
fn same_items<'a>(left: AnyNode<'a>, right: AnyNode<'a>) -> bool
    ensures {
        result ≡ true
        → SameSyntax
            (many_in (tree_at left.node) Sort.item)
            (many_in (tree_at right.node) Sort.item)
    }
{
    let (mut items, mut scratch) = (Vec::new(), Vec::new());
    if !add_all_children(left, right, &mut items) {
        return false;
    }
    while let Some((left, right)) = items.pop() {
        if !same_item(left, right, &mut items, &mut scratch) {
            return false;
        }
    }
    true
}

/// Nested items are added to `items`, to be compared later.
#[partial]
fn same_item<'a>(
    left: AnyNode<'a>,
    right: AnyNode<'a>,
    items: &mut Pairs<'a>,
    scratch: &mut Pairs<'a>,
) -> bool
    ensures {
        result ≡ true
        → AllSameItems items.new
        → AllSameItems items.old
          × SameSyntax
              (ast_in (tree_at left.node) Sort.item)
              (ast_in (tree_at right.node) Sort.item)
    }
{
    match (left.form(), right.form()) {
        (Form::Item, Form::Item) => {
            equal_children(left, right, 7, scratch)
                && same_declaration(left.child(7), right.child(7), items, scratch)
        }
        _ => equal(left, right, scratch),
    }
}

/// A declaration's body or items are its last child.
#[partial]
fn same_declaration<'a>(
    left: AnyNode<'a>,
    right: AnyNode<'a>,
    items: &mut Pairs<'a>,
    scratch: &mut Pairs<'a>,
) -> bool
    ensures {
        result ≡ true
        → AllSameItems items.new
        → AllSameItems items.old
          × SameSyntax
              (ast_in (tree_at left.node) Sort.declaration)
              (ast_in (tree_at right.node) Sort.declaration)
    }
{
    match (left.form(), right.form()) {
        (Form::Function, Form::Function) if agree_before(left, right, 7, scratch) => {
            same_body(
                View::of(left.child(7).node()),
                View::of(right.child(7).node()),
            )
        }
        (Form::Impl, Form::Impl) if agree_before(left, right, 6, scratch) => {
            add_all_children(left.child(6), right.child(6), items)
        }
        (Form::Trait, Form::Trait) if agree_before(left, right, 4, scratch) => {
            add_all_children(left.child(4), right.child(4), items)
        }
        (Form::Module, Form::Module) if agree_before(left, right, 1, scratch) => {
            add_all_children(left.child(1), right.child(1), items)
        }
        _ => equal(left, right, scratch),
    }
}

/// Whether this child is present in both, and the ones before it are equal.
#[partial]
fn agree_before<'a>(
    left: AnyNode<'a>,
    right: AnyNode<'a>,
    last: usize,
    scratch: &mut Pairs<'a>,
) -> bool
    requires { (last < length (children_of left.node)) × (last < length (children_of right.node)) }
    ensures {
        result ≡ true
        → AgreeBefore last (children_of left.node) (children_of right.node)
    }
{
    !left.child(last).node().has_form(Form::Absent)
        && !right.child(last).node().has_form(Form::Absent)
        && equal_children(left, right, last, scratch)
}

#[partial]
fn same_body(left: BodyText<'_>, right: BodyText<'_>) -> bool
    ensures {
        result ≡ true → read_body (body_text_of left) ≡ read_body (body_text_of right)
    }
{
    let mut scratch = Scratch::new();
    let left = parse_body_text(left, &mut scratch);
    let right = parse_body_text(right, &mut scratch);
    let (Ok(left), Ok(right)) = (left, right) else {
        return false;
    };
    equal(left.root(), right.root(), &mut Vec::new())
}

#[partial]
fn equal<'a>(left: AnyNode<'a>, right: AnyNode<'a>, scratch: &mut Pairs<'a>) -> bool
    ensures { result ≡ true → tree_at left.node ≡ tree_at right.node }
{
    scratch.clear();
    scratch.push((left, right));
    all_equal(scratch)
}

#[partial]
fn equal_children<'a>(
    left: AnyNode<'a>,
    right: AnyNode<'a>,
    count: usize,
    scratch: &mut Pairs<'a>,
) -> bool
    requires {
        (count ≤ length (children_of left.node)) × (count ≤ length (children_of right.node))
    }
    ensures {
        result ≡ true
        → EqualBefore count (children_of left.node) (children_of right.node)
    }
{
    scratch.clear();
    add_children(left, right, count, scratch);
    all_equal(scratch)
}

#[partial]
fn all_equal(pending: &mut Pairs<'_>) -> bool
    ensures { result ≡ true → AllEqual pending.old }
{
    while let Some((left, right)) = pending.pop() {
        if left.form() != right.form()
            || left.token() != right.token()
            || left.bytes() != right.bytes()
            || !are_source(left, right)
            || !add_all_children(left, right, pending)
        {
            return false;
        }
    }
    true
}

fn are_source(left: AnyNode<'_>, right: AnyNode<'_>) -> bool
    ensures {
        result ≡ true → IsSource (tree_at left.node) × IsSource (tree_at right.node)
    }
{
    left.is_source() && right.is_source()
}

/// If the numbers of children differ, it adds nothing and is false.
fn add_all_children<'a, level l>(
    left: AnyNode<'a>,
    right: AnyNode<'a>,
    pending: &mut Pairs<'a>,
) -> bool
where
    l >= 1,
    logic l
    ensures {
        result ≡ true
        → (length (children_of left.node) ≡ length (children_of right.node))
          × AddsChildren
              (length (children_of left.node))
              left right pending.old pending.new
    }
{
    let count = left.child_count();
    if count != right.child_count() {
        return false;
    }
    add_children(left, right, count, pending);
    true
}

fn add_children<'a, level l>(
    left: AnyNode<'a>,
    right: AnyNode<'a>,
    count: usize,
    pending: &mut Pairs<'a>,
)
where
    l >= 1,
    logic l
    requires {
        (count ≤ length (children_of left.node)) × (count ≤ length (children_of right.node))
    }
    ensures { AddsChildren count left right pending.old pending.new }
{
    for index in 0..count {
        pending.push((left.child(index), right.child(index)));
    }
}
