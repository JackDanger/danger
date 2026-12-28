//! Happens-before for the robustness test. The explorer runs sequentially consistent steps only.
//! A program that uses weaker orderings is checked against RC11's DRF-SC theorem (Lahav et al.,
//! PLDI 2017): if in every sequentially consistent execution every race is between two `seqcst`
//! accesses, the program has only sequentially consistent behaviors. This module finds races that
//! involve a weaker access, in each explored execution.
//!
//! Happens-before here is under-approximated, which can only report more races: program order,
//! release writes read by acquire reads, and unlock-to-lock. Release sequences, fences and
//! messages add nothing.

use std::cell::RefCell;

/// One access to a location, as the tracker needs it.
pub struct Access {
    pub reads: bool,
    pub writes: bool,
    pub weak: bool,
    pub acquire: bool,
    pub release: bool,
}

const WRITE: usize = 0;
const WEAK_WRITE: usize = 1;
const READ: usize = 2;
const WEAK_READ: usize = 3;

/// Vector clocks, release views and per-location access stamps, kept canonical: in each clock
/// component, every value in use is replaced by its rank, so states that order the same events the
/// same way compare equal.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Hb {
    clocks: Vec<Vec<u32>>,
    release: Vec<Vec<u32>>,
    stamps: Vec<Vec<[u32; 4]>>,
}

impl Hb {
    /// `tracked[l]` says whether location `l` has a weak access somewhere, so races on it matter.
    pub fn new(processes: usize, tracked: Vec<bool>) -> Self {
        Hb {
            clocks: vec![vec![0; processes]; processes],
            release: vec![vec![0; processes]; tracked.len()],
            stamps: tracked
                .iter()
                .map(|&t| {
                    if t {
                        vec![[0; 4]; processes]
                    } else {
                        Vec::new()
                    }
                })
                .collect(),
        }
    }

    /// Records an access by `pid` to `location`, and returns a process whose earlier access races
    /// with it, if one does and either of the two is weak.
    pub fn access(&mut self, pid: usize, location: usize, access: Access) -> Option<usize> {
        if access.reads && access.acquire {
            let view = self.release[location].clone();
            for (mine, theirs) in self.clocks[pid].iter_mut().zip(view) {
                *mine = (*mine).max(theirs);
            }
        }
        let mut racer = None;
        if !self.stamps[location].is_empty() {
            for (other, stamps) in self.stamps[location].iter().enumerate() {
                if other == pid {
                    continue;
                }
                let unordered = |stamp: u32| stamp != 0 && stamp > self.clocks[pid][other];
                let (write, read) = if access.weak {
                    (WRITE, READ)
                } else {
                    (WEAK_WRITE, WEAK_READ)
                };
                if unordered(stamps[write]) || (access.writes && unordered(stamps[read])) {
                    racer = Some(other);
                    break;
                }
            }
        }
        self.clocks[pid][pid] += 1;
        let stamp = self.clocks[pid][pid];
        if let Some(stamps) = self.stamps[location].get_mut(pid) {
            if access.writes {
                stamps[WRITE] = stamp;
                if access.weak {
                    stamps[WEAK_WRITE] = stamp;
                }
            }
            if access.reads {
                stamps[READ] = stamp;
                if access.weak {
                    stamps[WEAK_READ] = stamp;
                }
            }
        }
        if access.writes {
            self.release[location] = if access.release {
                self.clocks[pid].clone()
            } else {
                vec![0; self.clocks.len()]
            };
        }
        self.canonicalize();
        racer
    }

    /// Taking a lock acquires what its last unlock released.
    pub fn lock(&mut self, pid: usize, location: usize) {
        self.access(
            pid,
            location,
            Access {
                reads: true,
                writes: false,
                weak: false,
                acquire: true,
                release: false,
            },
        );
    }

    pub fn unlock(&mut self, pid: usize, location: usize) {
        self.access(
            pid,
            location,
            Access {
                reads: false,
                writes: true,
                weak: false,
                acquire: false,
                release: true,
            },
        );
    }

    fn canonicalize(&mut self) {
        for component in 0..self.clocks.len() {
            let mut values: Vec<u32> = Vec::new();
            values.extend(self.clocks.iter().map(|c| c[component]));
            values.extend(self.release.iter().map(|r| r[component]));
            for location in self.stamps.iter().filter(|s| !s.is_empty()) {
                values.extend(location[component]);
            }
            values.sort_unstable();
            values.dedup();
            let rank = |v: u32| {
                if v == 0 {
                    0
                } else {
                    values.iter().filter(|&&x| x != 0 && x <= v).count() as u32
                }
            };
            for c in &mut self.clocks {
                c[component] = rank(c[component]);
            }
            for r in &mut self.release {
                r[component] = rank(r[component]);
            }
            for location in self.stamps.iter_mut().filter(|s| !s.is_empty()) {
                for s in &mut location[component] {
                    *s = rank(*s);
                }
            }
        }
    }
}

thread_local! {
    static RACE: RefCell<Option<String>> = const { RefCell::new(None) };
}

/// Records a race on a weak access found in the current step. The explorer takes it after the
/// step; it is not part of the state.
pub fn report(message: String) {
    RACE.with(|race| {
        race.borrow_mut().get_or_insert(message);
    });
}

pub fn take() -> Option<String> {
    RACE.with(|race| race.borrow_mut().take())
}
