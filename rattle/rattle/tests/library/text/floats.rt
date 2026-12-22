// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn show(text: &str) {
    let (single, double) = (text.parse::<f32>(), text.parse::<f64>());
    match (single, double) {
        (Ok(single), Ok(double)) => println!("{:08x} {:016x}", single.to_bits(), double.to_bits()),
        (_, error) => println!("{error:?}"),
    }
}

fn main() {
    let forms = "0 -0 +.5 5. 0.1 1E+2 12.5e-1 007 inf -Infinity NaN -nan";
    let mistakes = " + . e5 1e 1e+ 1e5e5 1E5e5 1.2.3 +-1 1_0 0x1 infinite";
    let ends = "1e-45 7e-46 3.4028235e38 3.4028236e38 2.4703282292062327e-324 2.4703282292062328e-324 \
                2.2250738585072011e-308 1.7976931348623158e308 1.7976931348623159e308 \
                0e99999999999999999999 1e99999999999999999999 1e-99999999999999999999";
    let ties = "16777217 16777219 9007199254740993 9007199254740995";
    for line in [forms, mistakes, ends, ties] {
        for text in line.split(' ') {
            print!("{text}: ");
            show(text);
        }
    }

    // The last digit breaks a tie, though it is too far along to be kept.
    show(&format!("9007199254740993.{}1", "0".repeat(760)));
}
