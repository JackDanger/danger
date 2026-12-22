// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs the correctly rounded functions on hard arguments. The results were computed with 320 bits or more.

fn check(result: f64, nearest: f64) {
    assert!(result.to_bits() == nearest.to_bits());
}

fn exp() {
    // Ordinary, and the special cases
    check(f64::exp_nearest(1.0), 2.718281828459045);
    check(f64::exp_nearest(-10.5), 2.7536449349747158e-5);
    check(f64::exp_nearest(0.0), 1.0);
    check(f64::exp_nearest(-0.0), 1.0);
    check(f64::exp_nearest(5e-324), 1.0);
    check(f64::exp_nearest(f64::INFINITY), f64::INFINITY);
    check(f64::exp_nearest(f64::NEG_INFINITY), 0.0);
    assert!(f64::NAN.exp_nearest().is_nan());

    // Near 0, where the series' first terms end at a tie
    check(f64::exp_nearest(1.1102230246251565e-16), 1.0000000000000002);
    check(f64::exp_nearest(2.2204460492503128e-16), 1.0000000000000002);
    check(f64::exp_nearest(-5.551115123125783e-17), 1.0);
    check(f64::exp_nearest(-5.551115123125784e-17), 0.9999999999999999);
    check(f64::exp_nearest(-4.440892098500627e-16), 0.9999999999999996);

    // Found by searches for values near a tie
    check(f64::exp_nearest(7.541752774995959e-10), 1.0000000007541754);
    check(f64::exp_nearest(-0.003029585002563368), 0.9969749995591387);
    check(f64::exp_nearest(0.003981049616063911), 1.0039889845203418);
    check(f64::exp_nearest(-0.004908668925184666), 0.9951033589018692);

    // Around overflow
    check(f64::exp_nearest(690.0), 4.60460640478299e299);
    check(f64::exp_nearest(709.782712893384), 1.7976931348622732e308);
    check(f64::exp_nearest(709.7827128933841), f64::INFINITY);
    check(f64::exp_nearest(745.4), f64::INFINITY);
    check(f64::exp_nearest(745.5), f64::INFINITY);

    // Subnormal, and around 0
    check(f64::exp_nearest(-708.5), 2.006132305331306e-308);
    check(f64::exp_nearest(-730.25), 7.18546e-318);
    check(f64::exp_nearest(-745.1332191019411), 5e-324);
    check(f64::exp_nearest(-745.1332191019412), 0.0);
    check(f64::exp_nearest(-745.4999999999999), 0.0);
    check(f64::exp_nearest(-745.5), 0.0);
    check(f64::exp_nearest(-745.9), 0.0);
}

fn ln() {
    // Ordinary, and the special cases
    check(f64::ln_nearest(2.0), 0.6931471805599453);
    check(f64::ln_nearest(0.1), -2.3025850929940455);
    check(f64::ln_nearest(1.0), 0.0);
    check(f64::ln_nearest(0.0), f64::NEG_INFINITY);
    check(f64::ln_nearest(-0.0), f64::NEG_INFINITY);
    check(f64::ln_nearest(f64::INFINITY), f64::INFINITY);
    assert!(f64::NAN.ln_nearest().is_nan());
    assert!((-1.0f64).ln_nearest().is_nan());

    // The ends of the range
    check(f64::ln_nearest(5e-324), -744.4400719213812);
    check(f64::ln_nearest(1e-310), -713.8013788281542);
    check(f64::ln_nearest(2.2250738585072014e-308), -708.3964185322641);
    check(f64::ln_nearest(1.7976931348623157e308), 709.782712893384);

    // Near 1
    check(f64::ln_nearest(1.0000000000000002), 2.2204460492503128e-16);
    check(f64::ln_nearest(0.9999999999999999), -1.1102230246251565e-16);
    check(f64::ln_nearest(0.9999999999999998), -2.2204460492503136e-16);
    check(f64::ln_nearest(1.0000000000000013), 1.332267629550187e-15);

    // Found by searches for values near a tie
    check(f64::ln_nearest(1.7374296064433466e204), 470.2797657541442);
    check(f64::ln_nearest(4.009793462309856e-116), -265.7111310529757);
    check(f64::ln_nearest(8.878658286637157e41), 96.58963926449695);
    check(f64::ln_nearest(1.8438039221804456e38), 88.11006432038045);
    check(f64::ln_nearest(4.273915726582691e232), 535.6522720136288);
}

fn exp_m1() {
    check(f64::exp_m1_nearest(1.0), 1.7182818284590453);
    check(f64::exp_m1_nearest(-2.5), -0.9179150013761012);
    check(f64::exp_m1_nearest(-0.0), -0.0);
    check(f64::exp_m1_nearest(1e-300), 1e-300);
    check(f64::exp_m1_nearest(-39.5), -1.0);
    check(f64::exp_m1_nearest(-40.0), -1.0);
    check(f64::exp_m1_nearest(700.5), 1.6721859620674984e304);
    check(f64::exp_m1_nearest(710.0), f64::INFINITY);
    check(f64::exp_m1_nearest(f64::NEG_INFINITY), -1.0);

    // Near a tie
    check(
        f64::exp_m1_nearest(-1.1102230246251565e-16),
        -1.1102230246251565e-16,
    );
    check(f64::exp_m1_nearest(0.8387740884054798), 1.313529055522796);
    check(
        f64::exp_m1_nearest(-0.2708965860728223),
        -0.23730463435009197,
    );
    check(f64::exp_m1_nearest(10.009135209557884), 22227.604057621284);
    check(
        f64::exp_m1_nearest(456.1668743614843),
        1.290495107061397e198,
    );
    check(
        f64::exp_m1_nearest(-8.140289677804273e-14),
        -8.140289677803941e-14,
    );
}

fn ln_1p() {
    check(f64::ln_1p_nearest(3.0), 1.3862943611198906);
    check(f64::ln_1p_nearest(-0.25), -0.2876820724517809);
    check(f64::ln_1p_nearest(1e-12), 9.999999999995e-13);
    check(f64::ln_1p_nearest(-0.0), -0.0);
    check(f64::ln_1p_nearest(-0.9999999999999999), -36.7368005696771);
    check(f64::ln_1p_nearest(-1.0), f64::NEG_INFINITY);
    assert!((-2.0f64).ln_1p_nearest().is_nan());
    check(f64::ln_1p_nearest(1e308), 709.1962086421661);
    check(f64::ln_1p_nearest(f64::INFINITY), f64::INFINITY);

    // Near a tie
    check(
        f64::ln_1p_nearest(1.1102230246251565e-16),
        1.1102230246251565e-16,
    );
    check(f64::ln_1p_nearest(0.7005823761304041), 0.5309707665913842);
    check(
        f64::ln_1p_nearest(-0.15116494625096238),
        -0.1638903945272829,
    );
    check(f64::ln_1p_nearest(17.17682524906158), 2.900147444735465);
    check(
        f64::ln_1p_nearest(1.3322676295501884e-15),
        1.3322676295501877e-15,
    );
}

fn tanh() {
    check(f64::tanh_nearest(0.5), 0.46211715726000974);
    check(f64::tanh_nearest(-3.0), -0.9950547536867305);
    check(f64::tanh_nearest(-0.0), -0.0);
    check(f64::tanh_nearest(1e-10), 1e-10);
    check(f64::tanh_nearest(19.0), 0.9999999999999999);
    check(f64::tanh_nearest(20.0), 1.0);
    check(f64::tanh_nearest(f64::NEG_INFINITY), -1.0);

    // Near a tie
    check(f64::tanh_nearest(-19.061547465398498), -1.0);
    check(f64::tanh_nearest(0.1120336286061899), 0.11156723873240534);
    check(f64::tanh_nearest(-0.3052564508037052), -0.29611558598306287);
    check(f64::tanh_nearest(4.577165722530011), 0.999788500943318);
    check(
        f64::tanh_nearest(4.470348358154416e-7),
        4.4703483581541185e-7,
    );
}

fn atanh() {
    check(f64::atanh_nearest(0.5), 0.5493061443340549);
    check(f64::atanh_nearest(-0.001), -0.0010000003333335333);
    check(f64::atanh_nearest(-0.0), -0.0);
    check(f64::atanh_nearest(1e-10), 1e-10);
    check(f64::atanh_nearest(0.9999999999999999), 18.714973875118524);
    check(f64::atanh_nearest(-1.0), f64::NEG_INFINITY);
    assert!(2.0f64.atanh_nearest().is_nan());

    // Near a tie
    check(f64::atanh_nearest(4.470348358154297e-8), 4.4703483581543e-8);
    check(f64::atanh_nearest(0.9775985816922715), 2.2402571379554597);
    check(f64::atanh_nearest(-0.49064612716131306), -0.536910970417359);
    check(
        f64::atanh_nearest(2.460127509306838e-8),
        2.4601275093068385e-8,
    );
}

fn asin() {
    check(f64::asin_nearest(0.5), 0.5235987755982989);
    check(f64::asin_nearest(-0.9), -1.1197695149986342);
    check(f64::asin_nearest(-0.0), -0.0);
    check(f64::asin_nearest(1e-10), 1e-10);
    check(f64::asin_nearest(0.9999999999999999), 1.5707963118937354);
    check(f64::asin_nearest(-1.0), -1.5707963267948966);
    assert!(2.0f64.asin_nearest().is_nan());

    // Near a tie
    check(f64::asin_nearest(0.8203416069848479), 0.9620081098871427);
    check(
        f64::asin_nearest(-0.01427773699538128),
        -0.014278222134980912,
    );
    check(
        f64::asin_nearest(2.149119332890821e-8),
        2.1491193328908213e-8,
    );
}

fn acos() {
    check(f64::acos_nearest(0.5), 1.0471975511965979);
    check(f64::acos_nearest(-0.9), 2.6905658417935308);
    check(f64::acos_nearest(0.0), 1.5707963267948966);
    check(f64::acos_nearest(1e-18), 1.5707963267948966);
    check(f64::acos_nearest(0.9999999999999999), 1.4901161193847656e-8);
    check(f64::acos_nearest(-0.9999999999999999), 3.141592638688632);
    check(f64::acos_nearest(1.0), 0.0);
    check(f64::acos_nearest(-1.0), 3.141592653589793);
    assert!(2.0f64.acos_nearest().is_nan());

    // Near a tie
    check(f64::acos_nearest(-0.4444974633734026), 2.0314095050442873);
    check(f64::acos_nearest(0.6313296046192667), 0.8875298287978721);
    check(
        f64::acos_nearest(-4.9789962505147994e-17),
        1.5707963267948966,
    );
}

fn atan() {
    check(f64::atan_nearest(0.5), 0.4636476090008061);
    check(f64::atan_nearest(-30.0), -1.5374753309166493);
    check(f64::atan_nearest(-0.0), -0.0);
    check(f64::atan_nearest(1e-10), 1e-10);
    check(f64::atan_nearest(1e16), 1.5707963267948966);
    check(f64::atan_nearest(1e300), 1.5707963267948966);
    check(f64::atan_nearest(f64::NEG_INFINITY), -1.5707963267948966);

    // Near a tie
    check(
        f64::atan_nearest(-4.470348358154297e-8),
        -4.470348358154294e-8,
    );
    check(f64::atan_nearest(0.3675217647068976), 0.3521983448867828);
    check(
        f64::atan_nearest(-0.12001525160587496),
        -0.11944396109163966,
    );
    check(f64::atan_nearest(12.155582151591863), 1.488714435046964);
    check(f64::atan_nearest(253356150261352.88), 1.5707963267948926);
}

fn angle(y: f64, x: f64, nearest: f64) {
    check(y.atan2_nearest(x), nearest);
    check((-y).atan2_nearest(x), -nearest);
}

fn atan2() {
    angle(1.0, 2.0, 0.4636476090008061);
    angle(1e300, 2e300, 0.4636476090008061);
    angle(1.0, -1e-40, 1.5707963267948966);
    angle(0.0, 1.0, 0.0);
    angle(0.0, -0.0, 3.141592653589793);
    angle(1.0, 0.0, 1.5707963267948966);
    angle(1.0, f64::MIN, 3.141592653589793);
    angle(f64::INFINITY, f64::NEG_INFINITY, 2.356194490192345);
    assert!(f64::NAN.atan2_nearest(1.0).is_nan());

    // The slope is a tie, and the angle just below it
    angle(5e-324, 2.0, 0.0);
    angle(1.5e-323, 2.0, 5e-324);

    // From the continued fraction of a tie's tangent
    angle(1.8846407814648545, -0.9672479975544184, 2.0449692311572742);
    angle(1.2769639425256132, 0.9930292484437471, 0.9098336378467308);
    angle(
        2.3898741951095613e-25,
        0.6367506902047612,
        3.7532337724534616e-25,
    );
    angle(
        4.288178452900781e-255,
        -1.059504842591623e-255,
        1.8130208523472475,
    );
}

fn cbrt() {
    check(f64::cbrt_nearest(-27.0), -3.0);
    check(f64::cbrt_nearest(-0.0), -0.0);
    check(f64::cbrt_nearest(5e-324), 1.7031839360032603e-108);
    check(f64::cbrt_nearest(f64::MAX), 5.643803094122362e102);
    check(f64::cbrt_nearest(f64::NEG_INFINITY), f64::NEG_INFINITY);
    assert!(f64::NAN.cbrt_nearest().is_nan());

    // The rounded cubes of ties
    check(f64::cbrt_nearest(1.0000000000000004), 1.0000000000000002);
    check(f64::cbrt_nearest(7.9999999999999964), 1.9999999999999998);
}

fn diagonal(x: f64, y: f64, nearest: f64) {
    check(x.hypot_nearest(y), nearest);
    check(y.hypot_nearest(x), nearest);
}

fn hypot() {
    diagonal(-3.0, 4.0, 5.0);
    diagonal(-0.0, 0.0, 0.0);
    diagonal(5e-324, 5e-324, 5e-324);
    diagonal(f64::NAN, f64::NEG_INFINITY, f64::INFINITY);
    assert!(f64::NAN.hypot_nearest(1.0).is_nan());

    // At a tie
    diagonal(
        5432780926453797.0,
        1.3603937512145004e16,
        1.4648625342645164e16,
    );
    diagonal(6669253470069639.0, 6495112032096920.0, 9309426521409688.0);

    // Near a tie
    diagonal(70.53936357936992, 1.0012115897897096e-6, 70.53936357936993);
    diagonal(
        1.8031926436290993,
        2.0009727588309295e-8,
        1.8031926436290993,
    );
    diagonal(f64::MAX, 1.8941775056029054e300, f64::MAX);
    diagonal(f64::MAX, 1.8941775056029057e300, f64::INFINITY);
}

fn main() {
    exp();
    ln();
    exp_m1();
    ln_1p();
    tanh();
    atanh();
    asin();
    acos();
    atan();
    atan2();
    cbrt();
    hypot();
}
