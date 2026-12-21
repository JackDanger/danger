// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a derived `Debug` calls. It is public only for that.
//!
//! A field's `label` is its name, or empty in a tuple. Nothing is written after an error.

use crate::fmt::{Debug, Formatter, Result};

pub fn first<T: Debug>(f: &mut Formatter<'_>, name: &str, label: &str, value: &T) -> Result
    ensures {
        specs.debug.Told (Ok tt) (specs.debug.first_field name.now label.now (T-Debug.shows.text value.now))
          f.old result f.new
    }
{
    open(f, name, label);
    let outcome = T::fmt(value, f);
    end_field(f, outcome)
}

pub fn next<T: Debug>(so_far: Result, f: &mut Formatter<'_>, label: &str, value: &T) -> Result
    ensures {
        specs.debug.Told so_far (specs.debug.next_field label.now (T-Debug.shows.text value.now)) f.old result f.new
    }
{
    if let Err(_) = so_far {
        return so_far;
    }
    separate(f, label);
    let outcome = T::fmt(value, f);
    end_field(f, outcome)
}

pub fn last(so_far: Result, f: &mut Formatter<'_>, is_named: bool) -> Result
    ensures { specs.debug.Told so_far (specs.debug.closer is_named) f.old result f.new }
{
    so_far?;
    f.write_str(match (is_named, f.alternate()) {
        (true, true) => "}",
        (true, false) => " }",
        (false, _) => ")",
    })
}

// These aren't generic, and have returned before a field is shown. So a deep value takes less code and stack.

fn open(f: &mut Formatter<'_>, name: &str, label: &str)
    ensures {
        let lead = name.now ++ specs.debug.opener label.now in
        specs.debug.Pushes (lead ++ specs.debug.label label.now) f.old f.new
    }
{
    f.push_str(name);
    f.push_str(match (label.is_empty(), f.alternate()) {
        (true, true) => "(\n",
        (true, false) => "(",
        (false, true) => " {\n",
        (false, false) => " { ",
    });
    start_field(f, label);
}

fn separate(f: &mut Formatter<'_>, label: &str)
    ensures { specs.debug.Pushes ([ 44, 32 ] ++ specs.debug.label label.now) f.old f.new }
{
    if !f.alternate() {
        f.push_str(", ");
    }
    start_field(f, label);
}

fn start_field(f: &mut Formatter<'_>, label: &str)
    ensures { specs.debug.Pushes (specs.debug.label label.now) f.old f.new }
{
    if f.alternate() {
        f.indent();
    }
    if !label.is_empty() {
        f.push_str(label);
        f.push_str(": ");
    }
}

fn end_field(f: &mut Formatter<'_>, outcome: Result) -> Result
    ensures same { result ≡ outcome }
    ensures idle { (f.new.out.new ≡ f.old.out.new) × (f.old.is_plain ≡ true → f.new ≡ f.old) }
{
    if f.alternate() {
        if let Ok(()) = outcome {
            f.push_str(",\n");
        }
        f.outdent();
    }
    outcome
}
