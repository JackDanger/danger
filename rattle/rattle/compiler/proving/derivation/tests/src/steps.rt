// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where ghost steps and proofs by hand go.

use crate::outline::outline;

#[unconfined]
#[test]
fn lifetimes_end_in_any_order() {
    check(
        "let p = &mut pair.left; let q = &mut pair.right; *p = 1; get(pair.left); *q = 1;",
        "[begin 0] borrow-p [begin 1] borrow-q end-p [end 0] get end-q [end 1] returns",
    );
}

#[unconfined]
#[test]
fn a_reborrow_ends_before_its_lender() {
    check(
        "let p = &mut pair.left; let q = &mut *p; *q = 1; get(pair.left);",
        "[begin 0] borrow-p [begin 1] [like a move] borrow-q end-q [end 1] end-p [end 0] get returns",
    );
}

#[unconfined]
#[test]
fn a_returned_borrow_needs_no_lifetime() {
    check(
        "if flag { return Some(&pair.left); }",
        "if-flag returns-then-flag returns",
    );
}

#[unconfined]
#[test]
fn a_borrow_may_be_returned_on_one_path() {
    check(
        "let p = &pair.left; if flag { return Some(p); } pair.left = 1;",
        "[begin 0] if-flag [give 0] returns-then-flag [end 0] returns",
    );
}

#[unconfined]
#[test]
fn an_invariant_is_asked_for_as_late_as_possible() {
    check(
        "if flag { sorted.high = 9; } sorted.low = 1; get(n); look(sorted); sorted.low = 0;",
        "if-flag get [begin 0] invariant_of-sorted look [end 0] invariant_of-sorted-2 returns",
    );
}

#[unconfined]
#[test]
fn a_raw_pointer_is_followed_by_hand() {
    check(
        "let a = unsafe { *raw }; get(a);",
        "[RawPointer] read-raw get returns",
    );
}

#[unconfined]
#[test]
fn an_author_may_take_over_a_block() {
    check(
        "'unusual: { get(n); } 'usual: { get(n); }",
        "[Requested] unusual usual get returns",
    );
}

#[unconfined]
#[test]
fn giving_away_an_invariant_lifetime_takes_a_whole_proof() {
    check(
        "let mut p = &pair.left; let q = &mut p; if flag { let r: &'a u8 = *q; get(**q); return Some(r); } pair.left = 1;",
        "[FixedLifetime] all by hand",
    );
}

#[unconfined]
#[test]
fn a_part_gives_its_last_value_before_it_is_lost() {
    check(
        "let mut both = (&mut pair.left, 0); both.0 = &mut pair.right; *both.0 = 1;",
        "[begin 0] borrow-left [begin 1] borrow-both end-both end-both-2 [end 1] [end 0] returns",
    );
    check(
        "let both = (&mut pair.left, 0); if flag { let p = both.0; } get(both.1);",
        "[begin 0] borrow-left if-flag end-p-then-flag end-both end-both-2 [end 0] get returns",
    );
}

#[unconfined]
#[test]
fn a_loop_lists_what_an_iteration_changes() {
    check(
        "let (mut a, mut b, mut c) = (0, 0, 0); while flag { a = 1; bump(&mut b); if flag { c = 1; break; } }",
        "after-loop-flag [changes a] [changes b] [begins 0] loop-flag loop-flag-test [begin 0] borrow-bump bump [end 0] if-flag returns",
    );
}

#[unconfined]
#[test]
fn a_last_reborrow_is_like_a_move() {
    check(
        "let p = &mut pair.left; bump(p); bump(p);",
        "[begin 0] borrow-p [begin 1] borrow-bump bump [end 1] [begin 2] [like a move] borrow-bump-2 bump-2 [end 2] end-p [end 0] returns",
    );
}

#[unconfined]
#[test]
fn a_proof_by_hand_reaches_back_to_the_borrow() {
    check(
        "let mut a = 0; { let p = &a; let q = &raw const a; get(*p); } get(a);",
        "[RawPointer] address_of-a get returns",
    );
}

#[unconfined]
#[test]
fn a_requested_block_is_never_widened() {
    check(
        "'outer: { 'unusual: { if flag { break 'outer; } } get(n); } find(n);",
        "[Requested] it leaves an outer block or loop",
    );
    check(
        "'unusual: { if flag { return None; } }",
        "[Requested] it returns",
    );
}

#[unconfined]
#[test]
fn every_way_to_a_join_pins_alike() {
    check(
        "let mut f = opaque; while flag { poll(&pin mut f); }",
        "after-loop-flag [pin] [changes f] [begins 0] loop-flag loop-flag-test [begin 0] borrow-poll poll [end 0] returns",
    );
    check(
        "let mut f = opaque; if flag { poll(&pin mut f); } else { get(n); }",
        "if-flag [begin 0] [pin] borrow-poll poll [end 0] get [pin] returns",
    );
}

#[unconfined]
#[test]
fn a_loan_covers_the_same_part_of_every_element() {
    check(
        "get(n); { let p = &mut pairs[i].left; pairs[0].right = 1; *p = 1; } find(n);",
        "get [begin 0] bounds-pairs-i borrow-p bounds-pairs end-p [end 0] find returns",
    );
}

#[unconfined]
#[test]
fn an_elements_invariant_is_restored_late() {
    check(
        "ranges[i].high = 9; ranges[i].low = 1;",
        "bounds-ranges-i bounds-ranges-i-2 invariant_of-ranges returns",
    );
    check(
        "bump(&mut ranges[i].high);",
        "[begin 0] bounds-ranges-i borrow-bump bump [end 0] invariant_of-ranges returns",
    );
}

#[unconfined]
#[test]
fn a_value_may_be_dropped_after_its_loan_ends() {
    check(
        "{ let both = (&mut pair.left, Token(0)); pair.left = 1; }",
        "[begin 0] borrow-left end-both [end 0] drop-both returns",
    );
}

#[unconfined]
#[test]
fn a_loan_lasts_until_the_drop_if_it_can() {
    check(
        "{ let both = (&pair.left, Token(0)); get(n); } pair.left = 1;",
        "[begin 0] get drop-both [end 0] returns",
    );
}

#[unconfined]
fn check(body: &str, expected: &str) {
    assert_eq!(outline(body).as_str(), expected);
}
