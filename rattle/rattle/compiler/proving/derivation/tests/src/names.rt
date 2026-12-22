// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The names of steps, and which edits keep them. `proof-terms` names goals and facts after these, but
//! has its own for an index, an operator's result and a reference's end.

use crate::outline::names;

#[unconfined]
#[test]
fn a_call_has_its_callee_and_its_variable() {
    check(
        "let a = get(n); get(a); let b = get(a) + 1;",
        "get-a get get-2 overflow_add-b returns",
    );
}

#[unconfined]
#[test]
fn an_operator_has_its_goal_and_its_destination() {
    check(
        "let a = n * n / 2; pair.left += items[i];",
        "overflow_mul-a nonzero_div-a bounds-items-i overflow_add-left returns",
    );
}

#[unconfined]
#[test]
fn a_borrow_has_its_variable_or_its_call() {
    check(
        "let p = &mut pair.left; bump(&mut pair.right); let q = &pair.left;",
        "borrow-p end-p borrow-bump bump returns",
    );
}

#[unconfined]
#[test]
fn a_loop_has_its_label_or_what_its_first_exit_tests() {
    check(
        "let mut t = 0; loop { t = 1; if flag { t = 2; } if n == 0 { break; } }",
        "after-loop-n loop-n if-flag if-n-eq0 returns",
    );
    check(
        "while let Some(a) = find(n) {}",
        "after-loop-n loop-n after-match-find not-in-Some find match-find in-Some in-None returns",
    );
    check(
        "let mut k = 0; while k < n { k += 1; }",
        "after-loop-k loop-k loop-k-test overflow_add-k returns",
    );
    check(
        "'search: while flag {}",
        "after-search search search-test returns",
    );
    check(
        "let mut k = 0; loop { let step = 1; if k == n { break; } k += step; }",
        "after-loop-k loop-k if-k-n overflow_add-k returns",
    );
}

#[unconfined]
#[test]
fn a_return_has_its_arm() {
    check(
        "if n < 5 { return None; }",
        "if-n-lt5 returns-then-n-lt5 returns",
    );
    check(
        "match find(n) { Some(_) => {} None => return None }",
        "find match-find in-Some in-None returns-in-None returns",
    );
    check(
        "if let Some(a) = find(n) { return None; }",
        "after-match-find not-in-Some find match-find in-Some in-None returns-in-Some returns",
    );
    check(
        "let Some(a) = find(n) else { return None; };",
        "after-match-find not-in-Some find-a match-find in-Some in-None returns-else-find returns",
    );
    check(
        "let a = find(n)?;",
        "find-a try-a in_ok-a in_err-a returns-in_err-a returns",
    );
    check(
        "if !flag { return None; }",
        "if-not-flag returns-then-not-flag returns",
    );
    check(
        "if flag || n == 0 { return None; }",
        "after-if-flag not-then-n-eq0 after-if-flag-2 not-then-flag if-flag if-n-eq0 returns-then-n-eq0 returns",
    );
}

#[unconfined]
#[test]
fn a_drop_has_its_arm() {
    check(
        "let token = Token(0); if flag { return None; }",
        "if-flag drop-token-then-flag returns-then-flag drop-token returns",
    );
}

#[unconfined]
#[test]
fn a_repeat_adds_its_arm_and_then_a_count() {
    check(
        "get(n); get(n); if flag { get(n); get(n); }",
        "get get-2 if-flag get-then-flag get-then-flag-2 returns",
    );
}

#[unconfined]
#[test]
fn no_name_is_another_steps_goal() {
    check("get(n); let smaller = get(n);", "get get-smaller-1 returns");
}

#[unconfined]
#[test]
fn other_edits_keep_a_name() {
    let body = "let a = get(n); if a < 5 { return None; } let b = a + 1;";
    assert!(keeps(
        body,
        &format!("let z = get(0) + 1; if flag {{ return None; }} {body}")
    ));
    assert!(keeps(body, &format!("{body} {body}")));
    assert!(keeps(body, &format!("while flag {{ {body} }}")));
    assert!(keeps(
        body,
        "let b = n + 2; let a = get(get(b)); if a < 5 { get(a); return None; }"
    ));
    assert!(keeps(
        body,
        "let mut a = get(n); bump(&mut a); if a < 5 { return None; } let b = a + 1;"
    ));
}

#[unconfined]
#[test]
fn a_new_variable_or_test_changes_a_name() {
    assert!(!keeps("let a = get(n);", "let b = get(n);"));
    assert!(!keeps(
        "if n < 5 { return None; }",
        "if n < 6 { return None; }"
    ));
}

#[unconfined]
#[test]
fn an_earlier_step_takes_a_name() {
    check("let a = get(0); find(a);", "get-a find returns");
    check(
        "find(0); let a = get(0); find(a);",
        "find get-a find-2 returns",
    );
}

#[unconfined]
fn keeps(before: &str, after: &str) -> bool {
    let (old, new) = (names(before), format!(" {} ", names(after)));
    for name in old.split(" ") {
        if !new.contains(format!(" {name} ").as_str()) {
            return false;
        }
    }
    true
}

#[unconfined]
fn check(body: &str, expected: &str) {
    assert_eq!(names(body).as_str(), expected);
}
