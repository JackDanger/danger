use danger_rt::native::choose_range;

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
