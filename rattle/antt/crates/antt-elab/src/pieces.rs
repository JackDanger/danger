// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Long lists that begin alike. A host can state the same few hundred imports for thousands of modules, and a check keeps lists over those imports for each.

use std::hash::BuildHasher;
use std::sync::Arc;

/// A list in pieces of `N`, which other lists may hold too ([`Pieces::cut`]), and what is left over.
pub(crate) struct InPieces<T, const N: usize> {
    whole: Box<[Arc<[T; N]>]>,
    rest: Box<[T]>,
}

impl<T, const N: usize> Default for InPieces<T, N> {
    fn default() -> Self {
        Vec::new().into()
    }
}

/// It shares nothing.
impl<T, const N: usize> From<Vec<T>> for InPieces<T, N> {
    fn from(mut rest: Vec<T>) -> Self {
        crate::hash::fit(&mut rest);
        let (whole, rest) = (Box::default(), rest.into());
        InPieces { whole, rest }
    }
}

impl<T, const N: usize> InPieces<T, N> {
    pub(crate) fn iter(&self) -> impl Iterator<Item = &T> {
        (self.whole.iter().flat_map(|piece| piece.iter())).chain(&self.rest)
    }

    pub(crate) fn get(&self, at: usize) -> Option<&T> {
        match self.whole.get(at / N) {
            Some(piece) => Some(&piece[at % N]),
            None => self.rest.get(at - self.whole.len() * N),
        }
    }

    /// The entries that nothing else holds (no other list, and no [`Pieces`]), for whoever frees a chain of such lists by a loop.
    pub(crate) fn into_its_own(self) -> impl Iterator<Item = T> {
        let alone = self.whole.into_iter().filter_map(Arc::into_inner);
        alone.flatten().chain(self.rest)
    }
}

/// The pieces cut so far, by a hash of their entries' marks. A piece kept here stays alive, so the addresses in its marks stay its own.
pub(crate) struct Pieces<T, const N: usize>(crate::hash::Map<u64, Arc<[T; N]>>);

impl<T, const N: usize> Default for Pieces<T, N> {
    fn default() -> Self {
        Pieces(Default::default())
    }
}

impl<T, const N: usize> Pieces<T, N> {
    /// `list` in pieces, sharing each that was cut before. Entries with equal marks must be interchangeable, and an entry must keep alive the addresses in its mark.
    pub(crate) fn cut<M: std::hash::Hash + Eq>(
        &mut self,
        list: Vec<T>,
        mark: impl Fn(&T) -> M,
    ) -> InPieces<T, N> {
        let (pieces, mut list) = (list.len() / N, list.into_iter());
        let piece = |_| {
            let its: [T; N] = std::array::from_fn(|_| list.next().expect("they were counted"));
            let marks = its.each_ref().map(&mark);
            let hash = antt_terms::store::FixedState::default().hash_one(&marks);
            match self.0.get(&hash) {
                Some(kept) if kept.each_ref().map(&mark) == marks => Arc::clone(kept),
                _ => {
                    let its = Arc::new(its);
                    self.0.insert(hash, Arc::clone(&its));
                    its
                }
            }
        };
        let whole = (0..pieces).map(piece).collect();
        // (a block of its own size: `collect` would keep the list's)
        let mut rest = Vec::with_capacity(list.len());
        rest.extend(list);
        let rest = rest.into();
        InPieces { whole, rest }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lists_that_begin_alike_share_their_pieces_and_read_as_they_were_given() {
        let all = Vec::from_iter((0..9).map(Arc::new));
        let mut pieces = Pieces::<Arc<u32>, 3>::default();
        let mut cut = |at: &[usize]| {
            let list = at.iter().map(|&at| Arc::clone(&all[at])).collect();
            pieces.cut(list, Arc::as_ptr)
        };
        let (a, b) = (cut(&[0, 1, 2, 3, 4, 5, 6]), cut(&[0, 1, 2, 3, 4, 7, 8, 6]));
        assert!(Arc::ptr_eq(&a.whole[0], &b.whole[0]) && !Arc::ptr_eq(&a.whole[1], &b.whole[1]));
        assert!(b.iter().map(|it| **it).eq([0, 1, 2, 3, 4, 7, 8, 6]));
        assert!((0..9).all(|at| b.get(at) == b.iter().nth(at)));
        drop(pieces);
        assert!(a.into_its_own().map(|it| *it).eq([3, 4, 5, 6]));
    }
}
