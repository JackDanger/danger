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
    /// Set when the fuel ran out: the step stops at its next [`Oracle::tick`], as the injected
    /// step-limit panic stopped it, and the search reports it the same way.
    limit: bool,
    /// Set when a replay asked for a choice the step does not offer.
    invalid: bool,
    sample: Option<Random>,
}

pub const STEP_FUEL: u64 = 1_000_000;

impl Oracle {
    pub fn new(prefix: Vec<usize>) -> Self {
        Oracle { received_from: None, spurious: false, prefix, arities: Vec::new(), position: 0, fuel: STEP_FUEL, limit: false, invalid: false, sample: None }
    }

    pub(crate) fn sampled(seed: u64) -> Self {
        Self { sample: Some(Random(seed)), ..Self::new(Vec::new()) }
    }

    pub fn choose(&mut self, arity: usize) -> usize {
        if arity == 0 {
            crate::check::fault(format_args!("choose over an empty range"));
            return 0;
        }
        // A faulted step makes no more choices: what it asked before the fault is the whole
        // of its answer, exactly as a panic there would have frozen it.
        if crate::check::faulted() {
            return 0;
        }
        let choice = match self.prefix.get(self.position) {
            Some(&c) if c < arity => c,
            // A trace, or a deletion while shrinking it, may ask for an impossible
            // choice. Never feed it back into the model, even for one instruction.
            Some(_) => {
                self.invalid = true;
                return 0;
            }
            None => {
                let c = self.sample.as_mut().map_or(0, |rng| rng.index(arity));
                self.prefix.push(c);
                c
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
        let mut lo: u128 = match range.start.try_into() {
            Ok(lo) => lo,
            Err(_) => {
                crate::check::fault(format_args!("choose: range start out of bounds"));
                return range.start;
            }
        };
        let mut hi: u128 = match range.end.try_into() {
            Ok(hi) => hi,
            Err(_) => {
                crate::check::fault(format_args!("choose: range end out of bounds"));
                return range.start;
            }
        };
        if hi <= lo {
            crate::check::fault(format_args!("choose over an empty range"));
            return range.start;
        }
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
        T::try_from(picked).ok().expect("choose: value out of bounds")
    }

    /// False once the step is over without a state: its fuel ran out, or its code faulted.
    /// The generated step returns at the next tick after either, and the search reads the
    /// flags. What a step did before then stands, as it did when a panic ended it there.
    pub fn tick(&mut self) -> bool {
        if crate::check::faulted() {
            return false;
        }
        if self.fuel == 0 {
            self.limit = true;
            return false;
        }
        self.fuel -= 1;
        true
    }

    /// Whether the step's fuel ran out: the checker exhausted its own budget executing it.
    pub(crate) fn ran_out(&self) -> bool {
        self.limit
    }

    /// Whether a replay asked for a choice the step does not offer.
    pub(crate) fn invalid_choice(&self) -> bool {
        self.invalid
    }

    pub fn choices_made(&self) -> &[usize] {
        &self.prefix[..self.position]
    }

    pub fn next_prefix(&self) -> Option<Vec<usize>> {
        let taken = &self.prefix[..self.position];
        (0..taken.len()).rev().find(|&i| taken[i] + 1 < self.arities[i]).map(|i| {
            let mut next = taken[..=i].to_vec();
            next[i] += 1;
            next
        })
    }
}

/// SplitMix64. Freeze the stream here so a seed replays without a host RNG.
pub(crate) struct Random(pub(crate) u64);

impl Random {
    pub(crate) fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    }

    pub(crate) fn index(&mut self, n: usize) -> usize {
        ((self.next() as u128 * n as u128) >> 64) as usize
    }
}
