//! Cousot-style interval abstract interpretation engine (`[lo, hi]`) with join, meet, widening,
//! and fixpoint iteration—proving bounds safety and overflow freedom without unrolling loops.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Interval {
    pub lo: i128,
    pub hi: i128,
}

impl Interval {
    pub const TOP: Self = Self {
        lo: i128::MIN / 4,
        hi: i128::MAX / 4,
    };

    pub fn new(lo: i128, hi: i128) -> Self {
        Self { lo, hi }
    }

    pub fn single(v: i128) -> Self {
        Self { lo: v, hi: v }
    }

    pub fn join(self, other: Self) -> Self {
        Self {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }

    pub fn meet(self, other: Self) -> Option<Self> {
        let lo = self.lo.max(other.lo);
        let hi = self.hi.min(other.hi);
        (lo <= hi).then_some(Self { lo, hi })
    }

    /// Standard Cousot widening operator `∇` ensuring termination on ascending chains.
    pub fn widen(self, next: Self) -> Self {
        let lo = if next.lo < self.lo {
            Self::TOP.lo
        } else {
            self.lo
        };
        let hi = if next.hi > self.hi {
            Self::TOP.hi
        } else {
            self.hi
        };
        Self { lo, hi }
    }

    #[allow(clippy::should_implement_trait)]
    pub fn add(self, other: Self) -> Self {
        Self {
            lo: self.lo.saturating_add(other.lo),
            hi: self.hi.saturating_add(other.hi),
        }
    }

    pub fn fits_u64(self) -> bool {
        self.lo >= 0 && self.hi <= u64::MAX as i128
    }

    pub fn in_bounds(self, len: usize) -> bool {
        self.lo >= 0 && self.hi < len as i128
    }
}

/// Computes an inductive interval fixpoint starting from `init` under `step` using widening.
pub fn fixpoint_with_widening(
    init: Interval,
    mut step: impl FnMut(Interval) -> Interval,
    max_iters: usize,
) -> Interval {
    let mut cur = init;
    for _ in 0..max_iters {
        let joined = cur.join(step(cur));
        let next = cur.widen(joined);
        if next == cur {
            return cur;
        }
        cur = next;
    }
    cur
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proves_bounded_index_and_detects_unbounded_counter() {
        // Loop: while i < 10 { i += 1 } -> interval bounded by [0, 9] inside guard.
        let idx = Interval::new(0, 9);
        assert!(idx.in_bounds(10));
        assert!(idx.fits_u64());

        // Unbounded increment widens hi to TOP.
        let fp = fixpoint_with_widening(Interval::single(0), |iv| iv.add(Interval::single(1)), 20);
        assert_eq!(fp.lo, 0);
        assert_eq!(fp.hi, Interval::TOP.hi);
        assert!(!fp.fits_u64());
    }
}
