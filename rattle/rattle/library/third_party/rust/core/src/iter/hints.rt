// Modified by Anthropic, 2026-12-14

//! Arithmetic on what `size_hint` gives. An upper bound that doesn't fit is no bound.

type Hint = (usize, Option<usize>);

#[inline]
pub(crate) fn exactly(count: usize) -> Hint {
    (count, Some(count))
}

#[inline]
pub(super) fn endless() -> Hint {
    (!0, None)
}

/// Of an iterator that is dropped once it has ended.
pub(super) fn of_slot<I: Iterator>(slot: &Option<I>) -> Hint {
    match slot {
        Some(iter) => I::size_hint(iter),
        None => exactly(0),
    }
}

#[inline]
pub(super) fn sum(left: Hint, right: Hint) -> Hint {
    let upper = match (left.1, right.1) {
        (Some(one), Some(other)) => one.checked_add(other),
        _ => None,
    };
    (left.0.saturating_add(right.0), upper)
}

#[inline]
pub(super) fn lesser(left: Hint, right: Hint) -> Hint {
    let upper = match (left.1, right.1) {
        (Some(one), Some(other)) => Some(one.min(other)),
        (one, other) => one.or(other),
    };
    (left.0.min(right.0), upper)
}

/// Of the items that are left by skipping `first` of them, and then `gap` after each.
pub(super) fn thinned(hint: Hint, first: usize, gap: usize) -> Hint {
    let upper = match hint.1 {
        Some(count) => Some(kept(count, first, gap)),
        None => None,
    };
    (kept(hint.0, first, gap), upper)
}

fn kept(count: usize, first: usize, gap: usize) -> usize {
    if count <= first {
        return 0;
    }

    let later = count - first - 1;
    if later <= gap {
        return 1;
    }
    (later / (gap + 1)).saturating_add(1)
}
