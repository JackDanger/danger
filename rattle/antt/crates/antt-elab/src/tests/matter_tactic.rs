// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the elaborator itself refuses of a tactic's call, as data: each row is a text, the text at the error's place, and the whole finding as the report writes it, so that
//! every field is asserted, printed or not; and each text's words, whole: no old expression stands beside these findings any more, so these tests hold their words. (What a TACTIC refuses is
//! another matter.)

use serde_json::json;

use super::matter_decl::{NAT, PATH, bare, first_error, hold};

/// A call that is only ever checked, where nothing supplies a type: an untyped `let` asks its term for one. (None of `Prim`'s tactics has one way alone of being called under a goal: the fifth
/// finding, of a call at its full arity, is drawn by a plug-in's tactic in `tests/tactics.rs`.)
#[test]
fn a_call_that_has_no_goal() {
    let at = |call: &str| {
        format!("{NAT}{PATH}t : (p : Path ℕ zero zero) → ℕ\nt p = let y = {call} in zero\n")
    };
    hold(&[
        (
            &at("search depth 7"),
            "search depth 7",
            json!({
                "code": "tactic-call-ended-by-an-option-has-no-goal",
                "tactic": bare("search"),
                "options": [{ "word": "depth", "number": 7 }],
                "took": 0,
                "longest": "L",
            }),
        ),
        (
            &at("search"),
            "search",
            json!({ "code": "tactic-with-no-argument-has-no-goal", "tactic": bare("search") }),
        ),
        (
            &at("search p"),
            "search p",
            json!({ "code": "tactic-that-could-take-fewer-has-no-goal", "tactic": bare("search"), "took": 1, "shorter": "" }),
        ),
        (
            &at("rw p"),
            "rw p",
            json!({ "code": "tactic-that-could-take-more-has-no-goal", "tactic": bare("rw"), "took": 1 }),
        ),
        (
            &at("rw p zero"),
            "rw p zero",
            json!({ "code": "tactic-that-could-take-fewer-has-no-goal", "tactic": bare("rw"), "took": 2, "shorter": "L" }),
        ),
    ]);
}

/// What each of those texts is told, whole: what was found, then `; `, then the advice.
#[test]
fn what_a_call_that_has_no_goal_is_told() {
    const NOWHERE: &str = "can only be checked against a known type, and nothing at this position supplies one (as the head of an application, or as the value of a `let` with no type, it has none)";
    const TAKES: &str =
        "A call takes the items after it for as long as it has a place for them: this one took";
    const IN_PARENTHESES: &str = "if an item after the call belongs to its list, put it inside the list's parentheses, as in `rw (f x, g) t` or `omega (h, f x)`";
    for (call, told) in [
        (
            "search depth 7",
            format!(
                "`search` {NOWHERE}. An option ends its call: nothing after `depth 7` belongs to the call; if something after the options was meant for the call, write it before them, `search L depth 7`; or bind the call with a typed `let x : T = search depth 7 in …`"
            ),
        ),
        (
            "search",
            format!(
                "`search` {NOWHERE}; bind it with a typed `let x : T = search in …`; or, if you meant a set or a function of that name, bring it in by a `use` line"
            ),
        ),
        (
            "search p",
            format!(
                "`search` {NOWHERE}. {TAKES} 1; {IN_PARENTHESES}; or bind it with a typed `let x : T = search … in …`"
            ),
        ),
        (
            "rw p",
            format!("`rw` {NOWHERE}; bind it with a typed `let x : T = rw … in …`"),
        ),
        (
            "rw p zero",
            format!(
                "`rw` {NOWHERE}. {TAKES} 2; {IN_PARENTHESES}; or bind it with a typed `let x : T = rw … in …`"
            ),
        ),
    ] {
        let text =
            format!("{NAT}{PATH}t : (p : Path ℕ zero zero) → ℕ\nt p = let y = {call} in zero\n");
        assert_eq!(
            *first_error(&text).expect("refused").words(),
            told,
            "{call}"
        );
    }
}
