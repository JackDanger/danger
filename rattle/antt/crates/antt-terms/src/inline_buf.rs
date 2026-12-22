// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A short sequence held inline while short ([`InlineBuf`]).

/// A short sequence built in one step and read as a slice: up to `N` elements live in the buffer
/// itself (on the caller's frame, or in the value that owns it), and only a longer sequence
/// touches the heap. Which of the two variants holds a sequence is not canonical (one of `N` or
/// fewer may sit in a spilled vector): readers go through the slice, and so do equality,
/// hashing and `Debug`. No `unsafe`: the inline array is pre-filled with clones of
/// a caller-supplied value of `T`, of which only the first `len` slots are ever read (for the
/// `Copy` element types a clone is the copy).
#[derive(Clone)]
pub(crate) enum InlineBuf<T, const N: usize> {
    Inline { len: u32, buf: [T; N] },
    Spilled(Vec<T>),
}

impl<T: Clone, const N: usize> InlineBuf<T, N> {
    /// Empty. `fill` only initializes the inline slots and is never read back.
    #[inline]
    pub(crate) fn new(fill: T) -> Self {
        InlineBuf::Inline {
            len: 0,
            buf: std::array::from_fn(|_| fill.clone()),
        }
    }

    /// Empty, with room for `n` elements: inline if they fit, else one heap vector of that
    /// capacity (for a sequence whose final length is known before it is built).
    #[inline]
    pub(crate) fn with_capacity(n: usize, fill: T) -> Self {
        if n <= N {
            InlineBuf::new(fill)
        } else {
            InlineBuf::Spilled(Vec::with_capacity(n))
        }
    }

    /// The one-element sequence `[x]` (`x` also fills the unused slots).
    #[inline]
    pub(crate) fn with_first(x: T) -> Self {
        const { assert!(N > 0) };
        InlineBuf::Inline {
            len: 1,
            buf: std::array::from_fn(|_| x.clone()),
        }
    }

    #[inline(always)]
    pub(crate) fn push(&mut self, x: T) {
        match self {
            InlineBuf::Inline { len, buf } if (*len as usize) < N => {
                buf[*len as usize] = x;
                *len += 1;
            }
            _ => self.push_on_the_heap(x),
        }
    }

    #[inline(never)]
    fn push_on_the_heap(&mut self, x: T) {
        match self {
            // full (len == N): move to the heap once, with room for as many again
            InlineBuf::Inline { len, buf } => {
                let mut spill = Vec::with_capacity(2 * N);
                spill.extend_from_slice(&buf[..*len as usize]);
                spill.push(x);
                *self = InlineBuf::Spilled(spill);
            }
            InlineBuf::Spilled(spill) => spill.push(x),
        }
    }
}

impl<T, const N: usize> InlineBuf<T, N> {}

impl<T, const N: usize> std::ops::Deref for InlineBuf<T, N> {
    type Target = [T];
    #[inline]
    fn deref(&self) -> &[T] {
        match self {
            InlineBuf::Inline { len, buf } => &buf[..*len as usize],
            InlineBuf::Spilled(spill) => spill,
        }
    }
}

impl<T, const N: usize> std::ops::DerefMut for InlineBuf<T, N> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [T] {
        match self {
            InlineBuf::Inline { len, buf } => &mut buf[..*len as usize],
            InlineBuf::Spilled(spill) => spill,
        }
    }
}

impl<T: PartialEq, const N: usize> PartialEq for InlineBuf<T, N> {
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}
impl<T: Eq, const N: usize> Eq for InlineBuf<T, N> {}
impl<T: std::hash::Hash, const N: usize> std::hash::Hash for InlineBuf<T, N> {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        (**self).hash(h);
    }
}
impl<T: std::fmt::Debug, const N: usize> std::fmt::Debug for InlineBuf<T, N> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        (**self).fmt(f)
    }
}

#[cfg(test)]
mod tests {
    use super::InlineBuf;

    #[test]
    fn spills_in_order_and_reads_as_a_slice() {
        let mut b = InlineBuf::<String, 2>::new(String::new());
        assert!(b.is_empty());
        for i in 0..5 {
            b.push(i.to_string());
            assert_eq!(b.len(), i + 1);
        }
        assert!(matches!(b, InlineBuf::Spilled(_)));
        assert_eq!(&*b, &["0", "1", "2", "3", "4"]);
        let one = InlineBuf::<u8, 3>::with_first(7);
        assert_eq!(&*one, &[7]);
        assert!(matches!(
            InlineBuf::<u8, 3>::with_capacity(3, 0),
            InlineBuf::Inline { len: 0, .. }
        ));
        assert!(matches!(
            InlineBuf::<u8, 3>::with_capacity(4, 0),
            InlineBuf::Spilled(_)
        ));
    }
}
