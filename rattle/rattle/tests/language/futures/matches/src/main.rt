// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A future that matches an enum whose tags have gaps. This exits with 0 if it finds each variant.

use core::future::Future;
use core::task::{Context, Poll, Waker};

#[derive(Clone, Copy)]
enum Code {
    A = -300,
    B = 7,
    C = 8,
    D = 9,
    E = 10,
    F = 11,
    G = 12,
    H = 1000,
    I = -1,
    J = 30000,
}

async fn digit(code: Code) -> u64 {
    match code {
        Code::A => 0,
        Code::B => 1,
        Code::C => 2,
        Code::D => 3,
        Code::E => 4,
        Code::F => 5,
        Code::G => 6,
        Code::H => 7,
        Code::I => 8,
        Code::J => 9,
    }
}

async fn number(codes: &[Code]) -> u64 {
    let mut digits: u64 = 0;
    for code in codes {
        digits = digits * 10 + digit(*code).await;
    }
    digits
}

fn run<F: Future<Output = u64> + Drop>(mut future: F) -> u64 {
    let mut context = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(digits) = F::poll(&pin mut future, &mut context) {
            return digits;
        }
    }
}

fn main() -> u8 {
    let codes = [
        Code::J,
        Code::I,
        Code::H,
        Code::G,
        Code::F,
        Code::E,
        Code::D,
        Code::C,
        Code::B,
        Code::A,
    ];
    if run(number(&codes)) == 9876543210 {
        0
    } else {
        1
    }
}
