// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An array pattern uses up the linear structs that it takes apart, unless something next to them is left.

struct Seed {
    weight: u8,
}

struct Bulb {
    width: u8,
    height: u8,
}

struct Pot {
    seed: Seed,
    depth: u8,
}

enum Bed {
    Bare,
    Sown([Seed; 2]),
}

enum Tray {
    Empty,
    Filled([Seed; 2], Bulb),
}

enum Plan {
    Rows([(Seed, u8); 2]),
    Fallow,
}

fn check(holds: bool) {
    if !holds {
        abort();
    }
}

fn seeds(first: u8, second: u8) -> [Seed; 2] {
    [Seed { weight: first }, Seed { weight: second }]
}

fn bulb(width: u8, height: u8) -> Bulb {
    Bulb { width, height }
}

fn pot(weight: u8, depth: u8) -> Pot {
    Pot {
        seed: Seed { weight },
        depth,
    }
}

fn plant(seed: Seed) -> u8 {
    let Seed { weight } = seed;
    weight
}

/// The order of its arguments shows in the result.
fn digits(tens: u8, ones: u8) -> u8 {
    tens.wrapping_mul(10).wrapping_add(ones)
}

fn weigh(sachet: [Seed; 2]) -> u8 {
    let [Seed { weight: first }, Seed { weight: second }] = sachet;
    digits(first, second)
}

fn keep_last(sachet: [Seed; 2]) -> (u8, Seed) {
    let [Seed { weight }, last] = sachet;
    (weight, last)
}

fn compost(bulbs: [Bulb; 2]) {
    let [
        Bulb {
            width: _,
            height: _,
        },
        Bulb {
            width: _,
            height: _,
        },
    ] = bulbs;
}

fn deeper(pots: [Pot; 2]) -> u8 {
    match pots {
        [
            Pot {
                seed: Seed { weight },
                depth: 0,
            },
            Pot {
                seed: Seed { weight: _ },
                depth: _,
            },
        ] => weight,
        [
            Pot {
                seed: Seed { weight: _ },
                depth,
            },
            Pot {
                seed: Seed { weight },
                depth: _,
            },
        ] => digits(depth, weight),
    }
}

fn harvest(bed: Bed) -> u8 {
    match bed {
        Bed::Bare => 0,
        Bed::Sown([Seed { weight: first }, Seed { weight: second }]) => digits(first, second),
    }
}

/// The first `match` leaves the bulb, so the tray is still whole for the second.
fn unload(tray: Tray) -> u8 {
    let seen = match tray {
        Tray::Empty => 9,
        Tray::Filled([Seed { weight }, Seed { weight: _ }], _) => weight,
    };
    let taken = match tray {
        Tray::Empty => 0,
        Tray::Filled([Seed { weight: _ }, last], Bulb { width: _, height }) => plant(last) ^ height,
    };
    digits(seen, taken)
}

/// The elements are tuples, so the first `match` only reads them. The second moves each seed out.
fn follow(plan: Plan) -> u8 {
    let spacing = match plan {
        Plan::Rows([(Seed { weight: _ }, _), (Seed { weight: _ }, spacing)]) => spacing,
        Plan::Fallow => 8,
    };
    let weight = match plan {
        Plan::Rows([(first, _), (second, _)]) => plant(first) ^ plant(second),
        Plan::Fallow => 1,
    };
    digits(spacing, weight)
}

fn inspect_and_weigh(sachet: [Seed; 2]) -> u8 {
    let whole @ [Seed { weight: _ }, Seed { weight: _ }] = sachet;
    weigh(whole)
}

fn glance(sachet: &[Seed; 2]) -> u8 {
    let [Seed { weight: first }, Seed { weight: second }] = *sachet;
    digits(second, first)
}

fn main() {
    check(weigh(seeds(1, 2)) == 12);

    let (weight, last) = keep_last(seeds(3, 4));
    check(weight == 3);
    check(plant(last) == 4);

    compost([bulb(1, 2), bulb(3, 4)]);

    check(deeper([pot(5, 0), pot(6, 1)]) == 5);
    check(deeper([pot(5, 2), pot(6, 1)]) == 26);

    check(harvest(Bed::Bare) == 0);
    check(harvest(Bed::Sown(seeds(7, 8))) == 78);

    check(unload(Tray::Empty) == 90);
    check(unload(Tray::Filled(seeds(2, 1), bulb(8, 4))) == 25);

    check(follow(Plan::Fallow) == 81);
    check(follow(Plan::Rows([(Seed { weight: 2 }, 4), (Seed { weight: 5 }, 6)])) == 67);

    check(inspect_and_weigh(seeds(4, 7)) == 47);

    let spare = seeds(1, 9);
    check(glance(&spare) == 91);
    check(weigh(spare) == 19);
}
