// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

fn changed_through_borrow() -> u8 {
    let mut flag = true;
    match &flag {
        false => 1,
        _ if { flag = false; false } => 2,
        true => 3,
    }
}

fn pointer_to_a_later_binding<'a>(mut r: &'a u8, other: &'a u8) -> u8 {
    match *r {
        _ if { r = other; false } => 1,
        n => n,
    }
}

fn assigned_by_an_earlier_guard(holds: bool) -> u8 {
    let n;
    match () {
        () if { n = 3; holds } => n,
        () => n,
    }
}

unsafe fn written_between_tests(pair: *mut (u8, u8), write: fn() -> bool) -> u8 {
    unsafe {
        match *pair {
            (0, _) if write() => 1,
            (_, 1) => 2,
            _ => 3,
        }
    }
}

fn moved_under_another_key<T: Drop>(n: u8, value: T, take: fn(T) -> bool) -> bool {
    match n {
        0 => true,
        1 if take(value) => true,
        2 => take(value),
        5..=9 => true,
        _ => false,
    }
}

fn moved_after_a_range<T: Drop>(n: u8, value: T, take: fn(T) -> bool) -> bool {
    match n {
        0 => true,
        5..=9 => take(value),
        1 if take(value) => true,
        _ => false,
    }
}

fn changed_by_a_later_guard(mut pair: (u8, u8), holds: bool) -> u8 {
    match pair {
        (0, 0) if holds => 1,
        (1, _) if holds => 2,
        (2, _) if { pair.1 = 0; holds } => 3,
        _ => 4,
    }
}

fn borrowed_until_a_range(mut pair: (u8, u8)) {
    let second = &mut pair.1;
    match pair {
        (0, _) => {}
        (1..=2, _) => *second = 1,
        (3, 0) => {}
        _ => {}
    }
}

fn changed_through_a_borrowed_binding(mut value: Option<u8>, look: fn(&&mut Option<u8>)) -> u8 {
    match value {
        ref mut it @ Some(_) if { look(&it); *it = None; false } => 1,
        Some(n) => n,
        None => 2,
    }
}
