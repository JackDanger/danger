// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Some public functions take a place, a depth or a level as a plain number. Arithmetic on those
//! numbers must not wrap, or the function would go on with another place.
//! Each is held here beside an honest call.

use crate::judged::judged;
use antt_text::print;

use antt_terms::Globals;
use antt_terms::syntax::{Ix, Terms, Tm, TmId};
use print::{Names, Printer, Scope};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;

fn var(ts: &Terms, i: u32) -> TmId {
    ts.add(Tm::Var(Ix(i)))
}

/// The words with which `call` is refused in the session `g`.
fn refusal_in<T>(g: &Globals, call: impl FnOnce(&Globals) -> T) -> String {
    let Err(panic) = catch_unwind(AssertUnwindSafe(|| call(g))) else {
        return String::from("(it was not refused)");
    };
    let words = panic.downcast_ref::<String>().cloned();
    words.unwrap_or_else(|| (*panic.downcast_ref::<&str>().expect("a message")).into())
}

fn refusal<T>(call: impl FnOnce(&Globals) -> T) -> String {
    refusal_in(
        &judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        call,
    )
}

/// What `ask` says of the scope `[a, b]`, below which one name is reserved.
fn in_a_scope_of_two<T>(g: &Globals, ask: impl FnOnce(&Printer<'_>, &Scope, &Terms) -> T) -> T {
    let ts = g.terms();
    let printer = Printer::new(ts, g.items(), antt_terms::StackBudget::UNLIMITED);
    let names = [Some(ts.name("a")), Some(ts.name("b"))];
    let scope = printer.scope(&names, &[], &[], &[Arc::from("reserved")], &[]);
    ask(&printer, &scope, ts)
}

/// `usize::MAX` wrapped to the place before the scope's first, which is the reserved name's.
#[test]
fn a_scope_has_no_name_past_its_last() {
    let name = |g: &Globals, lvl| in_a_scope_of_two(g, |_, scope, _| scope.name(lvl).to_string());
    assert_eq!(
        name(&judged(Globals::on(antt_terms::StackBudget::UNLIMITED)), 1),
        "b"
    );
    let past = refusal(|g| name(g, 2));
    assert!(past.contains("index out of bounds"), "{past}");
    assert!(refusal(|g| name(g, usize::MAX)).contains("index out of bounds"));
}

/// A term is printed over the first `depth` binders of a scope. One binder too many was printed by
/// the whole scope, and `usize::MAX` by none of it: the bound `Var(0)` came out as `#0`.
#[test]
fn a_term_is_not_printed_deeper_than_its_scope() {
    let at =
        |g: &Globals, depth| in_a_scope_of_two(g, |p, s, ts| p.term_in_at(s, depth, var(ts, 0)));
    let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    assert_eq!((at(&g, 2), at(&g, 1)), ("b".to_string(), "a".to_string()));
    for depth in [3, usize::MAX] {
        let words = refusal(|g| at(g, depth));
        assert!(words.contains("a scope of 2 binder(s)"), "{depth}: {words}");
    }
}

/// Giving back a name that was never taken left its count at 2³² − 1, and the name read as taken.
#[test]
fn a_name_that_was_never_taken_is_not_taken_when_given_back() {
    let mut names = Names::default();
    names.unreserve_quiet("x");
    assert_eq!((names.contains("x"), names.count_of("x")), (false, 0));
    names.reserve_quiet("y");
    assert!(names.contains("y"));
    names.unreserve_quiet("y");
    assert!(!names.contains("y"));
}
