// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The constants of sine, cosine and tangent.

use crate::factors::Monic;
use crate::fit::{Equation, least_squares, nodes, weighted_fit};
use crate::fixed::{Fixed, Wide, exact, ratio};
use crate::functions::{cos, pi, precise_pi, sin, tan, to_places, two_to};
use crate::listing::{file, heading, numbers, row};

pub fn print() {
    print_wide();
    print_narrow();
}

/// A 128th of a turn.
fn step() -> Wide {
    pi().over(64)
}

fn print_wide() {
    let (zero, one) = (exact(0.0), exact(1.0));
    file("trig.rt");
    numbers("steps in a radian", &[(one / step()).nearest()]);
    numbers("a step", &step().pair());

    let (rest, small) = (ratio(1, 40), ratio(1, 4));
    numbers(
        "the sine of a rest",
        &weighted_fit(|x| sin(x) - x, sin, zero, rest, &[3, 5, 7]),
    );
    numbers(
        "the cosine of a rest",
        &weighted_fit(|x| cos(x) - one, cos, zero, rest, &[2, 4, 6]),
    );

    let sine = weighted_fit(|x| sin(x) - x, sin, zero, small, &[3, 5, 7, 9, 11]);
    let cosine = weighted_fit(|x| cos(x) - one, cos, zero, small, &[2, 4, 6, 8, 10]);
    let tangent = weighted_fit(
        |x| tan(x) - x,
        tan,
        zero,
        small,
        &[3, 5, 7, 9, 11, 13, 15, 17],
    );
    numbers("a small angle's sine", &sine);
    numbers("a small angle's cosine", &cosine);
    numbers("a small angle's tangent", &tangent);

    file("tables/sine.rt");
    heading("SINES");
    for j in 0..160 {
        row(&sin(pi() * ratio(j, 64)).pair());
    }

    file("quarter_turns.rt");
    heading("TWO_OVER_PI");
    let digits = Fixed::<25>::new(2.0) / precise_pi::<25>();
    for index in 0..20 {
        println!("    {:#018x}", digits.word_after_point(index));
    }
}

fn print_narrow() {
    file("narrow/trig.rt");
    print_small();
    print_half_turns();
    print_marks();

    // An `f32` whose exponent's bits are at least 8 * j is a multiple of 2^(8 * j - 150), so its product with
    // the period is whole turns.
    let rate = exact(1.0) / pi();
    numbers("half turns in a radian", &to_places(rate, 30));
    heading("RATES");
    for j in 16..32 {
        let period = two_to(151 - 8 * j);
        row(&(rate - (rate / period).floor() * period).pair());
    }
}

fn print_small() {
    let eighth = ratio(786, 1000);
    let sine = fitted("a small angle's sine", sin, eighth, &[1, 3, 5, 7, 9]);
    let (first, rest) = sine.least_root();
    let (second, rest) = rest.least_root();
    let (middle, radius) = ((first + second).over(2), (second - first).over(2));
    let other = rest.moved(-middle);
    nearest(
        "its factors",
        &[-middle, -radius * radius, other[1], other[0]],
    );

    // The cosine is c + lead * (factor + w) * (factor * (moved + a) + b). That is linear in the rest once w is
    // fixed, and a search chose w.
    let (w, mut equations) = (exact(2201.05), Vec::new());
    for x in nodes(-eighth, eighth) {
        let moved = x * x - middle;
        let factor = moved * moved - radius * radius;
        let outer = factor + w;
        let terms = vec![exact(1.0), outer, outer * factor, outer * factor * moved];
        equations.push(Equation::new(terms, cos(x)));
    }
    let it = least_squares(&equations);
    let lead = it[3];
    nearest(
        "its cosine",
        &[it[2] / lead, it[1] / lead, lead, lead * w, it[0]],
    );

    let tangent = weighted_fit(
        |x| tan(x) - x,
        tan,
        exact(0.0),
        ratio(1, 4),
        &[3, 5, 7, 9, 11],
    );
    numbers("a small angle's tangent", &tangent);
}

fn print_half_turns() {
    let (pi, half) = (pi(), ratio(501, 1000));
    let square = |x: Wide| x * x;
    let roots = |r: Wide| r * r - ratio(1, 4);
    let poles = |r: Wide| square(r * r - exact(4.6)) - exact(5.5225);

    let sine = fitted("a rest's sine", |r| sin(pi * r), half, &[1, 3, 5, 7, 9, 11]);
    let (root, rest) = sine.least_root();
    let quartic = rest.adapted();
    nearest("its root, moved", &[root + exact(quartic[0])]);
    numbers("its quartic", &quartic);

    let cosine = fitted(
        "a rest's cosine",
        |r| cos(pi * r) / roots(r),
        half,
        &[0, 2, 4, 6, 8, 10],
    );
    let (root, rest) = cosine.least_root();
    numbers("its next root", &[root.nearest()]);
    numbers("its quartic", &rest.adapted());

    let dividend = |r: Wide| tan(pi * r) * roots(r) * poles(r);
    let tangent = fitted("a rest's tangent", dividend, half, &[1, 3, 5, 7, 9]);
    numbers("its quartic", &tangent.adapted());
}

fn print_marks() {
    let (pi, most) = (pi(), ratio(32, 1000));
    let sine = weighted_fit(
        |r| sin(pi * r),
        |r| sin(pi * r),
        exact(0.0),
        most,
        &[1, 3, 5],
    );
    let a = (exact(sine[1]) / exact(sine[2])).over(2);
    let b = Monic::new(&sine).moved(a)[0];
    nearest("the factor of a short rest's sine", &[a, b]);

    let mut equations = Vec::new();
    for r in nodes(-most, most) {
        let moved = r * r + a;
        let factor = moved * moved + b;
        equations.push(Equation::new(vec![exact(1.0), factor, factor * moved], cos(pi * r)));
    }
    let it = least_squares(&equations);
    let lead = it[2];
    nearest(
        "its cosine and sine, over the former's last coefficient",
        &[it[1] / lead, it[0] / lead, exact(sine[2]) / lead],
    );

    heading("MARKS");
    for j in 0..48 {
        let mark = if j % 16 == 0 {
            exact(0.0)
        } else {
            lead * sin(pi * ratio(j, 16))
        };
        println!("    {:?},", mark.nearest());
    }
}

fn nearest(name: &str, values: &[Wide]) {
    let floats: Vec<f64> = values.iter().map(|it| it.nearest()).collect();
    numbers(name, &floats);
}

/// It fits with a small relative error up to `most`, prints the last coefficient, and gives the polynomial over that.
fn fitted(name: &str, function: impl Fn(Wide) -> Wide, most: Wide, powers: &[usize]) -> Monic {
    let coefficients = weighted_fit(|x| function(x), |x| function(x), exact(0.0), most, powers);
    numbers(name, &[coefficients[powers.len() - 1]]);
    Monic::new(&coefficients)
}
