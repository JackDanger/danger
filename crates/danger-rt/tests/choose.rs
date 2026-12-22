use danger_rt::native::choose_range;
use danger_rt::oracle::{Oracle, STEP_FUEL};

#[test]
fn a_choice_stays_in_its_range() {
    for _ in 0..1000 {
        assert!((3..7).contains(&choose_range(3u8..7)));
        assert!((10..11).contains(&choose_range(10usize..11)));
    }
}

#[test]
fn a_range_wider_than_64_bits_takes_the_random_value_whole() {
    for _ in 0..1000 {
        let chosen = choose_range(5u128..u128::MAX);
        assert!((5..5 + (1u128 << 64)).contains(&chosen));
    }
}

#[test]
fn oracle_replays_both_sides_of_a_range_wider_than_usize() {
    let width = usize::MAX as u128 + 2;
    let range = (u128::MAX - width)..u128::MAX;
    let mid = range.start + width / 2;
    let half = (width / 2) as usize;
    let mut left = Oracle::new(vec![0, half - 1]);
    assert_eq!(left.choose_range(range.clone()), mid - 1);
    let mut right = Oracle::new(left.next_prefix().unwrap());
    assert_eq!(right.choose_range(range.clone()), mid);
    assert_eq!(right.choices_made(), &[1, 0]);
    let mut last = Oracle::new(vec![1, half]);
    assert_eq!(last.choose_range(range), u128::MAX - 1);
    assert_eq!(last.next_prefix(), None);
}

#[test]
fn oracle_preserves_single_digit_choices_and_splits_repeatedly_when_needed() {
    let mut exact = Oracle::new(vec![usize::MAX - 1]);
    assert_eq!(exact.choose_range(0..usize::MAX), usize::MAX - 1);
    assert_eq!(exact.next_prefix(), None);
    let mut first = Oracle::new(vec![]);
    assert_eq!(first.choose_range(0..u128::MAX), 0);
    let mut second = Oracle::new(first.next_prefix().unwrap());
    assert_eq!(second.choose_range(0..u128::MAX), 1);
}

#[test]
fn a_step_can_spend_its_entire_budget() {
    let mut oracle = Oracle::new(vec![]);
    for _ in 0..STEP_FUEL {
        oracle.tick();
    }
    assert!(std::panic::catch_unwind(move || oracle.tick()).is_err());
}
