// Modified by Anthropic, 2026-12-14

//! A queue or a linked list compares and hashes as a slice of its elements does.

use super::{LooseEq, LooseHash, LooseOrd, LoosePartialEq, LoosePartialOrd};
use crate::collections::{LinkedList, VecDeque};
use crate::vec::Vec;
use core::cmp::Ordering;
use core::hash::{Hash, Hasher};

impl<T: LoosePartialEq> LoosePartialEq for VecDeque<T> {
    #[partial]
    #[never_panics]
    fn eq(&self, other: &Self) -> bool {
        if self.len() != other.len() {
            return false;
        }
        let (ours, theirs) = self.cut_alike(other);
        LoosePartialEq::eq(&ours.0, &theirs.0)
            && LoosePartialEq::eq(&ours.1, &theirs.1)
            && LoosePartialEq::eq(&ours.2, &theirs.2)
    }
}

impl<T: LoosePartialEq> LoosePartialEq for LinkedList<T> {
    #[partial]
    #[never_panics]
    fn eq(&self, other: &Self) -> bool {
        if self.len() != other.len() {
            return false;
        }
        for (one, another) in self.iter().zip(other.iter()) {
            if !T::eq(one, another) {
                return false;
            }
        }
        true
    }
}

macro_rules! by_elements {
    ($Queue:ident) => {
        impl<T: LooseEq> LooseEq for $Queue<T> {}

        impl<T: LoosePartialOrd> LoosePartialOrd for $Queue<T> {
            #[partial]
            #[never_panics]
            fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
                for (one, another) in self.iter().zip(other.iter()) {
                    match T::partial_cmp(one, another)? {
                        Ordering::Equal => {}
                        unequal => return Some(unequal),
                    }
                }
                Some(Ord::cmp(&self.len(), &other.len()))
            }
        }

        impl<T: LooseOrd> LooseOrd for $Queue<T> {
            #[partial]
            #[never_panics]
            fn cmp(&self, other: &Self) -> Ordering {
                for (one, another) in self.iter().zip(other.iter()) {
                    match T::cmp(one, another) {
                        Ordering::Equal => {}
                        unequal => return unequal,
                    }
                }
                Ord::cmp(&self.len(), &other.len())
            }
        }

        impl<T: LooseHash> LooseHash for $Queue<T> {
            #[partial]
            #[never_panics]
            fn hash<H: Hasher>(&self, state: &mut H) {
                Hash::hash(&self.len(), state);
                for element in self.iter() {
                    T::hash(element, state);
                }
            }
        }
    };
}

by_elements!(VecDeque);
by_elements!(LinkedList);

fn has_elements<T: LoosePartialEq<U>, U>(queue: &VecDeque<T>, elements: &[U]) -> bool {
    let (front, back) = queue.as_slices();
    match elements.split_at_checked(front.len()) {
        Some((first, rest)) if rest.len() == back.len() => {
            LoosePartialEq::eq(&front, &first) && LoosePartialEq::eq(&back, &rest)
        }
        _ => false,
    }
}

macro_rules! equal_to_slices {
    ($([$($more:tt)*] $other:ty),*) => {$(
        impl<$($more)*> LoosePartialEq<$other> for VecDeque<T>
        where
            T: LoosePartialEq<U>,
        {
            fn eq(&self, other: &$other) -> bool {
                has_elements(self, &other[..])
            }
        }
    )*};
}

equal_to_slices! {
    [T, U] Vec<U>,
    ['a, T, U] &'a [U],
    ['a, T, U] &'a mut [U],
    [T, U, const N: usize] [U; N],
    ['a, T, U, const N: usize] &'a [U; N],
    ['a, T, U, const N: usize] &'a mut [U; N]
}
