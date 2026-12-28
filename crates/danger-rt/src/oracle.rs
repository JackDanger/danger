/// Resolves the nondeterministic choices inside one step.
///
/// The explorer re-executes a step from the same pre-state once per path through its choice tree:
/// each run follows `prefix`, takes choice 0 past it, and records every choice point's arity, so
/// `next_prefix` can enumerate the remaining paths depth-first.
pub struct Oracle {
    pub received_from: Option<usize>,
    /// Set when a `cas_weak` failed spuriously in this step. A behavior may not do that forever.
    pub spurious: bool,
    prefix: Vec<usize>,
    arities: Vec<usize>,
    position: usize,
    fuel: u64,
}

pub const STEP_FUEL: u64 = 1_000_000;

/// The checker exhausted its own budget while executing a model step.
pub(crate) struct StepLimit;

impl Oracle {
    pub fn new(prefix: Vec<usize>) -> Self {
        Oracle {
            received_from: None,
            spurious: false,
            prefix,
            arities: Vec::new(),
            position: 0,
            fuel: STEP_FUEL,
        }
    }

    pub fn choose(&mut self, arity: usize) -> usize {
        assert!(arity > 0, "choose over an empty range");
        let choice = match self.prefix.get(self.position) {
            Some(&c) => c,
            None => {
                self.prefix.push(0);
                0
            }
        };
        self.arities.push(arity);
        self.position += 1;
        choice
    }

    pub fn choose_range<T>(&mut self, range: std::ops::Range<T>) -> T
    where
        T: TryFrom<u128> + TryInto<u128> + Copy,
    {
        let mut lo: u128 = range
            .start
            .try_into()
            .ok()
            .expect("choose: range start out of bounds");
        let mut hi: u128 = range
            .end
            .try_into()
            .ok()
            .expect("choose: range end out of bounds");
        assert!(hi > lo, "choose over an empty range");
        // A prefix digit holds a usize. Split larger ranges into adjacent
        // halves so depth-first replay still visits each value in order.
        let picked = loop {
            let width = hi - lo;
            if let Ok(arity) = usize::try_from(width) {
                break lo + self.choose(arity) as u128;
            }
            let mid = lo + width / 2;
            if self.choose(2) == 0 {
                hi = mid;
            } else {
                lo = mid;
            }
        };
        T::try_from(picked)
            .ok()
            .expect("choose: value out of bounds")
    }

    pub fn tick(&mut self) {
        if self.fuel == 0 {
            // Return through the step's unwind boundary without invoking
            // the panic hook that records failures in the model.
            std::panic::resume_unwind(Box::new(StepLimit));
        }
        self.fuel -= 1;
    }

    pub fn choices_made(&self) -> &[usize] {
        &self.prefix[..self.position]
    }

    pub fn next_prefix(&self) -> Option<Vec<usize>> {
        let taken = &self.prefix[..self.position];
        (0..taken.len())
            .rev()
            .find(|&i| taken[i] + 1 < self.arities[i])
            .map(|i| {
                let mut next = taken[..=i].to_vec();
                next[i] += 1;
                next
            })
    }
}
