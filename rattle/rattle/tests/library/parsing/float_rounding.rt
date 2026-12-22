// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 ^ (self.0 >> 29)
    }
}

/// The digits of `number * factor^count`.
fn times(number: u64, factor: u32, count: u32) -> String {
    let mut digits: Vec<u32> = number
        .to_string()
        .bytes()
        .rev()
        .map(|digit| (digit - b'0') as u32)
        .collect();
    for _ in 0..count {
        let mut carry = 0;
        for digit in digits.iter_mut() {
            let product = *digit * factor + carry;
            *digit = product % 10;
            carry = product / 10;
        }
        if carry > 0 {
            digits.push(carry);
        }
    }
    digits
        .iter()
        .rev()
        .map(|digit| (b'0' + *digit as u8) as char)
        .collect()
}

/// The digits of `odd * 2^exponent`, and the power of ten that they are scaled by.
fn exactly(odd: u64, exponent: i32) -> (String, i32) {
    if exponent >= 0 {
        (times(odd, 2, exponent as u32), 0)
    } else {
        (times(odd, 5, -exponent as u32), exponent)
    }
}

/// The same number, with its point at a place that the choice picks.
fn written(digits: &str, power: i32, choice: u64) -> String {
    let at = (choice >> 8) as usize % (digits.len() + 1);
    let power = power + (digits.len() - at) as i32;
    match choice % 3 {
        0 => format!("{}.{}e{}", &digits[..at], &digits[at..], power),
        1 => format!("000{}.{}000E{:+}", &digits[..at], &digits[at..], power),
        _ => format!("0.00{}e{}", digits, power + at as i32 + 2),
    }
}

fn one_less(digits: &str) -> String {
    let kept = digits.trim_end_matches('0');
    let last = kept.as_bytes()[kept.len() - 1] - 1;
    format!("{}{}{}", &kept[..kept.len() - 1], last as char, "9".repeat(digits.len() - kept.len()))
}

/// At the point above the float with these bits, just below it and just above it.
fn around_tie(
    bits: u64,
    fraction_bits: u32,
    lowest: i32,
    random: &mut Random,
    parse: fn(&str) -> u64,
) -> bool {
    let (field, fraction) = (bits >> fraction_bits, bits & ((1 << fraction_bits) - 1));
    let significand = if field == 0 {
        fraction
    } else {
        fraction | 1 << fraction_bits
    };
    let (digits, power) = exactly(2 * significand + 1, field.max(1) as i32 - 2 - lowest);
    let zeros = random.next() as usize % 40;
    let above = format!("{}{}1", digits, "0".repeat(zeros));
    let below = format!("{}{}", one_less(&digits), "9".repeat(zeros));
    parse(&written(&digits, power, random.next())) == bits + bits % 2
        && parse(&written(&above, power - zeros as i32 - 1, random.next())) == bits + 1
        && parse(&written(&below, power - zeros as i32, random.next())) == bits
}

fn double(text: &str) -> u64 {
    text.parse::<f64>().unwrap().to_bits()
}

fn single(text: &str) -> u64 {
    text.parse::<f32>().unwrap().to_bits() as u64
}

fn ties(random: &mut Random) {
    let mut wrong = 0;
    for field in (0..2047).step_by(31).chain(1015..1100).chain([1, 2, 2046]) {
        for fraction in [0, 1, (1 << 52) - 1, random.next() >> 12] {
            wrong += !around_tie(field << 52 | fraction, 52, 1074, random, double) as u32;
        }
    }
    for field in 0..255 {
        for fraction in [0, 1, (1 << 23) - 1, random.next() >> 41] {
            wrong += !around_tie(field << 23 | fraction, 23, 149, random, single) as u32;
        }
    }
    println!("ties: {wrong} wrong");
}

/// Each count of digits up to 40, at each power of ten.
fn powers(random: &mut Random) {
    for count in 1..=40 {
        let mut sum = 0u64;
        for power in -365 - count..=315 - count {
            let digits: String = (0..count)
                .map(|_| (b'0' + (random.next() >> 20) as u8 % 10) as char)
                .collect();
            let text = written(&digits, power, random.next());
            sum = sum.wrapping_mul(31) ^ double(&text) ^ single(&text) << 7;
        }
        println!("{count} digits: {sum:016x}");
    }
}

fn edges() {
    let long = [
        format!("0.{}1e1000", "0".repeat(1000)),
        format!("1{}e-1000", "0".repeat(1000)),
        format!("{}.{}", "0".repeat(500), "3".repeat(500)),
        format!("1e{}5", "0".repeat(100)),
        format!("1e-{}", "9".repeat(100)),
        format!("-0.0e{}", "9".repeat(100)),
        format!("{}e{}", "9".repeat(400), "9".repeat(30)),
    ];
    let short = "9007199254740992 9007199254740993.0 18014398509481986 90071992547409930e-1 4503599627370497.5 \
                 9007199254740993e3 1e22 1e23 9007199254740993e22 9007199254740991e-22 123456789012345678 \
                 999999999999999999 1000000000000000000 9999999999999999999 18446744073709551616 8388608.5 \
                 16777216 16777217.0 33554434 1e10 1e11 16777215e-10 +inf INF -iNfInItY +NAN 1e342 1e-342 1e-343 \
                 73786976294838206464e-73786976294838206464";
    for text in long
        .iter()
        .map(|text| text.as_str())
        .chain(short.split(' '))
    {
        println!("{:016x} {:08x}", double(text), single(text));
    }
    for text in [
        "",
        "-",
        "-.",
        ".e1",
        "1e1.5",
        "1 ",
        " 1",
        "1e 1",
        "1/",
        "1:",
        "in",
        "infinity1",
        "nan0",
        "--1",
        "1é",
    ] {
        println!("{:?} {:?}", text.parse::<f64>(), text.parse::<f32>());
    }
}

fn main() {
    let mut random = Random(1);
    ties(&mut random);
    powers(&mut random);
    edges();
}
