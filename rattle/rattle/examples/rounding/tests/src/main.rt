// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs each function on its hardest arguments. The results were computed with 400 bits.

use rounding::{
    acos, acosh, asin, asinh, atan, atanh, cbrt, cos, cosh, exp, exp2, exp_m1, ln, ln_1p, log10,
    log2, sin, sinh, tan, tanh,
};

fn check(result: f32, nearest: f32) {
    assert!(result.to_bits() == nearest.to_bits());
}

fn missed_by_core() {
    check(exp2(0.0029695758), 1.0020605);
    check(ln(0.011794383), -4.4401317);
    check(log10(6.284548e-30), -29.201727);
    check(ln_1p(7.152559e-7), 7.152557e-7);
    check(sinh(0.0005589425), 0.0005589425);
    check(asinh(2.9018954e7), 17.876608);
    check(acosh(6.391892e22), 53.20505);
    check(acos(1.5893255e-8), 1.5707964);
    check(atan(0.069052), 0.06894257);
}

fn near_ties() {
    check(exp(-14.56709), 4.7162106e-7);
    check(exp2(-150.0), 0.0);
    check(exp_m1(0.09488461), 0.09953197);
    check(ln(2.3520355e8), 19.275963);
    check(log2(0.3134363), -1.6737559);
    check(log10(1.5380644e21), 21.186974);
    check(ln_1p(1.0470998e13), 29.97963);
    check(sinh(0.0027872396), 0.0027872433);
    check(cosh(0.00091349054), 1.0000005);
    check(tanh(0.0014914835), 0.0014914825);
    check(asinh(1.1760178e8), 19.275963);
    check(acosh(2.9018954e7), 17.876606);
    check(atanh(0.0009227936), 0.0009227939);
    check(asin(0.53213656), 0.56112206);
    check(acos(-0.01174469), 1.5825412);
    check(atan(0.003846871), 0.003846852);
    check(cbrt(2.051984), 1.2707438);
    check(sin(0.47560927), 0.45788017);
    check(cos(0.008819556), 0.99996114);
    check(tan(4.0455155), 1.2703611);
}

fn main() {
    missed_by_core();
    near_ties();
}
