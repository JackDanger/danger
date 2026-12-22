// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[macro_derive(attributes(code, default))]
macro_rules! Coded { derive() ($($item:tt)*) => {}; }

#[derive(Coded)]
struct Undeclared(#[other] u8);

struct Underived(#[code] u8);

enum AlsoUnderived {
    #[code]
    Only,
}

#[code]
#[derive(Coded)]
struct TooEarly;

#[derive(Coded, Default)]
enum TwoMeanings {
    #[default]
    Only,
}
