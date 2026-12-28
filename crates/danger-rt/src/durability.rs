//! Crash-cut and recovery-replay engine (FSCQ / Yggdrasil / PerenniAL style).
//!
//! Models a durable store with an unflushed write buffer. Writes stay buffered until `persist()`
//! / `fsync()`. At any crash point, `crash_cuts()` yields every reachable durable disk image
//! corresponding to persisting any subset of the pending unflushed writes (simulating arbitrary
//! block reordering and partial flushes). `check_recovery_idempotent()` verifies that crashing
//! again during recovery and re-running recovery converges to the same durable state.

use std::collections::BTreeMap;

/// A durable key/value disk image with an ordered buffer of unflushed writes.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DurableStore {
    durable: BTreeMap<u64, u64>,
    pending: Vec<(u64, u64)>,
}

impl DurableStore {
    pub fn new(initial: impl IntoIterator<Item = (u64, u64)>) -> Self {
        Self {
            durable: initial.into_iter().collect(),
            pending: Vec::new(),
        }
    }

    /// Reads the latest visible value (pending write if present, else durable).
    pub fn read(&self, loc: u64) -> Option<u64> {
        self.pending
            .iter()
            .rev()
            .find(|(k, _)| *k == loc)
            .map(|(_, v)| *v)
            .or_else(|| self.durable.get(&loc).copied())
    }

    /// Reads the durable (on-disk) value, ignoring unflushed writes.
    pub fn read_durable(&self, loc: u64) -> Option<u64> {
        self.durable.get(&loc).copied()
    }

    /// Buffers a write to `loc` without making it durable yet.
    pub fn write(&mut self, loc: u64, val: u64) {
        self.pending.push((loc, val));
    }

    /// Flushes all pending writes to durable storage in order (`fsync` / `persist`).
    pub fn persist(&mut self) {
        for (loc, val) in self.pending.drain(..) {
            self.durable.insert(loc, val);
        }
    }

    /// Number of unflushed pending writes currently buffered.
    pub fn pending_len(&self) -> usize {
        self.pending.len()
    }

    /// Returns the underlying durable map.
    pub fn snapshot(&self) -> &BTreeMap<u64, u64> {
        &self.durable
    }

    /// Enumerates all `2^k` crash-cut durable images obtained by persisting any subset of the
    /// pending unflushed writes in program order. Caps at `max_pending` to avoid blowup.
    pub fn crash_cuts(&self, max_pending: usize) -> Vec<DurableStore> {
        let k = self.pending.len().min(max_pending);
        let slice = &self.pending[..k];
        let total = 1usize << k;
        let mut cuts = Vec::with_capacity(total);
        for mask in 0..total {
            let mut img = self.durable.clone();
            for (i, &(loc, val)) in slice.iter().enumerate() {
                if (mask & (1usize << i)) != 0 {
                    img.insert(loc, val);
                }
            }
            cuts.push(DurableStore {
                durable: img,
                pending: Vec::new(),
            });
        }
        cuts
    }
}

/// Checks a durable invariant across all crash cuts after running `recovery`, and checks
/// idempotence under a nested crash during recovery.
///
/// Returns `Ok(cuts_checked)` if every crash cut satisfies `inv` and recovers idempotently, or
/// `Err((cut_index, reason))` on the first counterexample.
pub fn check_crash_safety<R, I>(
    store: &DurableStore,
    max_pending: usize,
    mut recover: R,
    mut invariant: I,
) -> Result<usize, (usize, String)>
where
    R: FnMut(&mut DurableStore),
    I: FnMut(&DurableStore) -> bool,
{
    let cuts = store.crash_cuts(max_pending);
    for (idx, cut) in cuts.iter().enumerate() {
        let mut recovered = cut.clone();
        recover(&mut recovered);
        recovered.persist();

        if !invariant(&recovered) {
            return Err((
                idx,
                format!(
                    "invariant violated after crash cut {idx}: {:?}",
                    recovered.snapshot()
                ),
            ));
        }

        // Nested crash-during-recovery idempotence check.
        let mut before_nested = cut.clone();
        recover(&mut before_nested);
        for nested in before_nested.crash_cuts(max_pending) {
            let mut twice = nested;
            recover(&mut twice);
            twice.persist();
            if twice.snapshot() != recovered.snapshot() {
                return Err((
                    idx,
                    format!(
                        "non-idempotent recovery on crash cut {idx}: first={:?}, second={:?}",
                        recovered.snapshot(),
                        twice.snapshot()
                    ),
                ));
            }
        }
    }
    Ok(cuts.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn catches_flip_before_flush_crash_cut() {
        // Slot 0 = durable payload (10), Slot 1 = pending payload (20), loc 2 = primary_bit (0 -> 1).
        let mut store = DurableStore::new([(0, 10), (1, 0), (2, 0)]);
        // Unflushed write to slot 1 AND unflushed flip of primary_bit to 1.
        store.write(1, 20);
        store.write(2, 1);

        let res = check_crash_safety(
            &store,
            8,
            |_s| {},
            |s| {
                let primary = s.read_durable(2).unwrap_or(0);
                let payload = s.read_durable(primary).unwrap_or(0);
                payload == 10 || payload == 20
            },
        );
        assert!(
            res.is_err(),
            "crash cut where primary flipped before slot 1 persisted must fail"
        );
    }

    #[test]
    fn passes_when_persisted_before_flip() {
        let mut store = DurableStore::new([(0, 10), (1, 0), (2, 0)]);
        store.write(1, 20);
        store.persist();
        store.write(2, 1);

        let res = check_crash_safety(
            &store,
            8,
            |_s| {},
            |s| {
                let primary = s.read_durable(2).unwrap_or(0);
                let payload = s.read_durable(primary).unwrap_or(0);
                payload == 10 || payload == 20
            },
        );
        assert_eq!(res, Ok(2));
    }

    #[test]
    fn catches_non_idempotent_primary_unflushed_recovery_on_nested_crash() {
        // Loc 0 = slot0, loc 1 = slot1, loc 2 = primary_bit, loc 3 = primary_unflushed.
        let mut store = DurableStore::new([(0, 10), (1, 0), (2, 0), (3, 0)]);
        store.write(1, 20);
        store.write(2, 1);
        store.write(3, 1);

        // Broken: flipping `primary_bit` without persisting before clearing `primary_unflushed`
        // lets a nested crash during recovery flip `primary_bit` twice!
        let broken = check_crash_safety(
            &store,
            8,
            |s| {
                if s.read_durable(3) == Some(1) {
                    let p = s.read_durable(2).unwrap_or(0);
                    s.write(2, 1 - p);
                    s.write(3, 0);
                }
            },
            |s| s.read_durable(3) == Some(0),
        );
        assert!(broken.is_err());

        // Fixed: idempotent recovery (sets primary_bit to durable slot 0, then clears flag).
        let fixed = check_crash_safety(
            &store,
            8,
            |s| {
                if s.read_durable(3) == Some(1) {
                    s.write(2, 0);
                    s.persist();
                    s.write(3, 0);
                }
            },
            |s| s.read_durable(3) == Some(0),
        );
        assert!(fixed.is_ok(), "unexpected failure: {fixed:?}");
    }
}
