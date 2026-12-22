// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Many doors race on one session.
use antt_proved::{Door, Kernel};
use std::sync::Barrier;

// The axioms are a type A, two functions from A to A (1 and 2), and a point of A.
const A: u64 = 0;
const POINT: u64 = 3;
/// Of bodies: never shelved, shelved as a gift, always shelved.
const SIZES: [u64; 3] = if cfg!(miri) { [16; 3] } else { [4, 40, 8200] };
const THREADS: u64 = if cfg!(miri) { 2 } else { 12 };
const ROUNDS: u64 = if cfg!(miri) { 1 } else { 30 };
const STACK: usize = 1 << 28;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Said {
    Yes,
    Differ,
    No,
    Late,
    Shut,
}
use Said::*;

/// What each thread answers, when all begin at once.
fn race<X: Send>(work: impl Fn(u64) -> X + Sync) -> Vec<X> {
    let threads = THREADS;
    let (start, work) = (&Barrier::new(threads as usize), &work);
    std::thread::scope(|s| {
        let spawn = |k| {
            std::thread::Builder::new()
                .stack_size(STACK)
                .spawn_scoped(s, move || (start.wait(), work(k)).1)
                .unwrap()
        };
        Vec::from_iter((0..threads).map(spawn))
            .into_iter()
            .map(|it| it.join().unwrap())
            .collect()
    })
}

/// The nodes of a part. The first three are A and the functions.
struct Text(Vec<[u64; 3]>);

impl Text {
    fn new() -> Text {
        Text(Vec::from_iter((0..3).map(|id| [1, id, 0])))
    }

    /// The functions that the seeds pick, applied to a definition.
    fn term(&mut self, base: u64, seeds: &[u64], size: u64) -> u64 {
        self.0.push([1, base, 0]);
        for bit in seeds
            .iter()
            .flat_map(|seed| (0..size).map(move |k| seed >> (k % 20) & 1))
        {
            self.0.push([7, self.0.len() as u64 - 1 - bit, 1]);
        }
        self.0.len() as u64 - 1
    }

    fn part(&self, head: &[u64], tail: &[u64]) -> Vec<u64> {
        [head, &[self.0.len() as u64], self.0.as_flattened(), tail].concat()
    }
}

fn define(id: u64, base: u64, seed: u64, size: u64) -> Vec<u64> {
    let mut t = Text::new();
    let body = t.term(base, &[seed], size);
    t.part(&[1, id], &[0, id, 0, A, body])
}

fn late(id: u64) -> Vec<u64> {
    Text::new().part(&[1, id], &[0, id, 4, A])
}

fn gift(id: u64, base: u64, seed: u64, size: u64) -> Vec<u64> {
    let mut t = Text::new();
    let body = t.term(base, &[seed], size);
    t.part(&[4, id], &[body])
}

fn equal(id: u64, base: u64, seeds: &[u64], size: u64) -> Vec<u64> {
    let mut t = Text::new();
    let (a, b) = (t.term(id, &[], 0), t.term(base, seeds, size));
    t.part(&[5], &[0, 0, 2, a, b, A])
}

fn tell(door: &mut Door, part: &[u64]) -> Said {
    let (mut frame, mut answer) = (Vec::new(), Vec::new());
    for &(mut n) in [1 << 30, 1 << 30].iter().chain(part) {
        while n >= 128 {
            frame.push(n as u8 | 128);
            n >>= 7;
        }
        frame.push(n as u8);
    }
    match (door.exchange(&frame, 0, &mut answer), &answer[..]) {
        (true, [0, ..]) => Yes,
        (true, [1, ..]) => Differ,
        (true, [2, ..]) => No,
        (true, [3, 4, ..]) => Late,
        (false, []) => Shut,
        _ => panic!("{}", answer.escape_ascii()),
    }
}

/// Each round gets a way to send a part, an id from which on all are free, and a size.
fn rounds(round: impl Fn(&(dyn Fn(Vec<u64>) -> Said + Sync), u64, u64)) {
    let kernel = Kernel::open();
    let ask = |part: Vec<u64>| tell(&mut kernel.connect(), &part);
    let function = |id| vec![1, id, 2, 1, A, 0, 5, 0, 0, 1, 1, 0, 0, 1, 1];
    for axiom in [
        vec![1, A, 1, 4, 0, 0, 0, 0, 0, 1, 0],
        function(1),
        function(2),
        Text::new().part(&[1, POINT], &[0, 0, 1, A]),
    ] {
        assert_eq!(ask(axiom), Yes);
    }
    (1..=ROUNDS).for_each(|k| round(&ask, k << 8, SIZES[k as usize % 3]));
}

/// The one thread that got this answer.
fn only(all: &[Said], said: Said) -> u64 {
    assert_eq!(all.iter().filter(|&&it| it == said).count(), 1, "{all:?}");
    all.iter().position(|&it| it == said).unwrap() as u64
}

#[test]
fn threads_find_equal_terms_equal() {
    rounds(|ask, id, size| {
        race(|k| {
            // (those on trust fill the pool while the others are drafted)
            let mut part = define(id + k, POINT, id, size);
            part[0] += k % 2 * 16;
            assert_eq!(ask(part), Yes);
            assert_eq!(
                [id, id + 1].map(|seed| ask(equal(id + k, POINT, &[seed], size))),
                [Yes, Differ]
            );
            // (lists of A)
            assert_eq!(
                ask(Text::new().part(
                    &[2, id + k],
                    &[
                        0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, A, 1, 0, 0, 0, 0, 0, 0, 0, 0
                    ]
                )),
                Yes
            );
        });
        race(|k| assert_eq!(ask(equal(id + k, id + k / 2, &[], 0)), Yes));
    });
}

#[test]
fn threads_give_one_id_one_body() {
    rounds(|ask, id, size| {
        assert_eq!(ask(late(id + 1)), Yes);
        for (id, part) in [(id, define as fn(_, _, _, _) -> _), (id + 1, gift)] {
            let first = only(&race(|k| ask(part(id, POINT, id + k, size + 4))), Yes);
            race(|k| {
                assert_eq!(
                    ask(equal(id, POINT, &[id + k], size + 4)),
                    if k == first { Yes } else { Differ }
                )
            });
        }
    });
}

#[test]
fn threads_cannot_close_a_circle_of_gifts() {
    rounds(|ask, id, size| {
        // (a gift goes on the shelf far below this, and a judgment here spells out the bodies of all threads)
        let size = size.min(600);
        let n = race(|k| assert_eq!(ask(late(id + k)), Yes)).len() as u64;
        let last = only(
            &race(|k| ask(gift(id + k, id + (k + n - 1) % n, id + k, size))),
            No,
        );
        race(|k| {
            let seeds = Vec::from_iter((0..=k).map(|j| id + (last + j) % n));
            if k == 0 {
                assert_eq!(ask(gift(id + last, A, 0, size)), No);
                assert_eq!(ask(gift(id + last, POINT, id + last, size)), Yes);
            }
            let settled = |part: Vec<u64>| {
                (0..100_000)
                    .map(|_| ask(part.clone()))
                    .find(|&it| it != Late)
            };
            assert_eq!(
                settled(equal(seeds[k as usize], POINT, &seeds, size)),
                Some(Yes)
            );
            assert_eq!(
                settled(equal(seeds[k as usize], POINT, &seeds[1..], size)),
                Some(Differ)
            );
        });
    });
}

#[test]
fn threads_read_trees_that_outlast_a_shut_door() {
    rounds(|ask, id, size| {
        race(|k| {
            let (kept, shelved) = (id + 2 * k, id + 2 * k + 1);
            assert_eq!(
                ask([&[17], &define(kept, POINT, kept, size)[1..], &[99]].concat()),
                Shut
            );
            assert_eq!(ask(define(shelved, kept, k, size)), Yes);
            assert_eq!(ask(vec![99]), Shut);
        });
        race(|k| {
            assert_eq!(
                ask(equal(id + 2 * k + 1, POINT, &[id + 2 * k, k], size)),
                Yes
            )
        });
    });
}

#[test]
#[cfg_attr(miri, ignore = "slow")]
fn a_symbol_entails_the_closure_of_its_wide_bound() {
    let all = |ids: &[u64]| {
        Vec::from_iter(
            [23].into_iter()
                .chain(ids.iter().flat_map(|&q| [49, q, 21, 2, 1])),
        )
    };
    rounds(|ask, id, _| {
        if id > 2 << 8 {
            return;
        }
        race(|k| {
            let (first, mut seed) = ((id + k) << 8, id + k);
            let mut pick = |count, of: u64| {
                Vec::from_iter((0..count).map(|_| {
                    seed = seed * 48271 % 0x7FFF_FFFF;
                    first + seed % of
                }))
            };
            let mut below = Vec::<Vec<u64>>::new();
            for p in 0..256 {
                let bound = pick(if p % 8 == 7 { 12 } else { 0 }, p);
                let n = 2 * bound.len() as u64;
                assert_eq!(
                    ask([&[1, first + p, n + 1], &all(&bound)[..], &[0, 0, 3, n]].concat()),
                    Yes
                );
                let its = bound
                    .iter()
                    .flat_map(|q| below[(q - first) as usize].clone());
                below.push(its.chain([first + p]).collect());
                // [φ] → A against [φ ∧ q] → A
                let (phi, q) = (pick(10, p + 1), pick(1, p + 1)[0]);
                let types = [
                    49, q, 21, 2, 1, 25, 3, 25, 2, 1, A, 0, 5, 0, 0, 3, 1, 5, 0, 3, 2,
                ];
                let holds = phi
                    .iter()
                    .any(|it| below[(it - first) as usize].contains(&q));
                let said = ask([&[5, 28], &all(&phi)[..], &types, &[0, 0, 1, 26, 27]].concat());
                assert_eq!(said, if holds { Yes } else { Differ });
            }
        });
    });
}
