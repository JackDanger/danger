// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::Debug;

/// `nth` gives what single steps do, and leaves the same items.
fn check<I: Iterator + Clone>(items: I)
where
    I::Item: Debug,
{
    for index in [0, 1, 2, 6, 7, 8, 255, 256, 257] {
        let (mut jumped, mut stepped) = (items.clone(), items.clone());
        for _ in 0..index {
            stepped.next();
        }
        let found = format!("{:?} {:?} {:?}", jumped.nth(index), jumped.size_hint(), jumped.next());
        let wanted = format!("{:?} {:?} {:?}", stepped.next(), stepped.size_hint(), stepped.next());
        assert!(found == wanted);
    }
}

fn check_both_ends<I: DoubleEndedIterator + Clone>(items: I)
where
    I::Item: Debug,
{
    check(items.clone());
    check(items.rev());
}

macro_rules! check_ranges {
    ($ends:expr) => {
        for start in $ends {
            for end in $ends {
                check_both_ends(start..end);
                check_both_ends(start..=end);
            }
        }
    };
}

macro_rules! check_integers {
    ($($integer:ident)*) => {$(
        check_ranges!([$integer::MIN, 0, 7, $integer::MAX - 7, $integer::MAX]);
    )*};
}

fn main() {
    check_integers!(u8 i8 u32 u64 i64 i128 usize isize);
    check_ranges!(['a', '\u{d7fe}', '\u{e003}', char::MAX]);

    let mut numbers = [0, 1, 2, 3, 4, 5, 6];
    check_both_ends(numbers.iter().copied());
    check("héllo".bytes());
    for size in 1..4 {
        check(numbers.windows(size));
        check(numbers.chunks(size));
        check(numbers.iter().skip(size));
        check(numbers.iter().take(size));
    }

    let mut items = numbers.iter_mut();
    *items.nth(1).unwrap() += 10;
    *items.nth_back(2).unwrap() += 10;
    println!("{} {:?}", items.len(), items.nth(2));
    println!("{:?} {} {:?}", numbers, "héé€".chars().count(), "héé€".chars().last());

    // Single steps would take years.
    let far = 1 << 60;
    println!("{:?} {:?}", (0..u64::MAX).nth(far), (i128::MIN..=0).nth_back(far));
    println!("{:?} {:?}", (3u64..).step_by(far).nth(2), (0..=u64::MAX).skip(far).next());
    println!("{} {:?}", (0..far).count(), (0..=far).last());
}
