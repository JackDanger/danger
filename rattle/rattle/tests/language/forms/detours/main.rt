// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Code that only a jump goes over. Each step prints a letter, so a line shows the way taken.

#![dialect(Rust)]

use std::hint::black_box;

#[inline(never)]
fn say(letter: char) {
    print!("{letter}");
}

struct Farewell(char);

impl Drop for Farewell {
    fn drop(&mut self) {
        say(self.0);
    }
}

/// Two ways out of one block, and a value that lives across both.
#[inline(never)]
fn two_exits(first: bool, second: bool, base: u32) -> u32 {
    let kept = base ^ 0x30;
    let found = 'out: {
        if first {
            say('a');
        } else {
            say('b');
            break 'out 1;
        }
        if second {
            say('c');
        } else {
            say('d');
            break 'out 2;
        }
        say('e');
        3
    };
    say('f');
    kept ^ found
}

/// Each refusal goes on to `u`, which what passes jumps over.
#[inline(never)]
fn refusals(number: u32) {
    'all: {
        'passed: {
            'refused: {
                if number == 1 {
                    say('g');
                    break 'refused;
                }
                if number > 3 {
                    if number == 5 {
                        say('h');
                    }
                    say('i');
                    break 'refused;
                }
                say('j');
                if number == 2 {
                    say('k');
                    break 'refused;
                }
                say('l');
                break 'passed;
            }
            say('u');
            break 'all;
        }
        say('p');
    }
    say('z');
}

/// The test before the refusal goes past the start of what follows the refusal.
#[inline(never)]
fn past_the_start(number: u32) {
    'all: {
        'passed: {
            'refused: {
                'late: {
                    'early: {
                        if number == 0 {
                            break 'early;
                        }
                        if number == 1 {
                            break 'late;
                        }
                        say('g');
                        break 'refused;
                    }
                    say('h');
                }
                say('i');
                break 'passed;
            }
            say('u');
            break 'all;
        }
        say('p');
    }
    say('z');
}

/// It passes over what is above nine, and stops at zero.
#[inline(never)]
fn sift(numbers: &[u8]) -> u8 {
    let mut mixed = 0;
    for &number in numbers {
        let _round = Farewell(',');
        if number <= 9 {
            say('m');
        } else {
            say('n');
            continue;
        }
        if number != 0 {
            say('o');
        } else {
            let _stopping = Farewell('!');
            say('q');
            break;
        }
        mixed ^= number;
    }
    mixed
}

#[inline(always)]
fn halved(number: u32) -> u32 {
    let _outer = Farewell(')');
    if number % 2 == 0 {
        say('r');
    } else {
        let _inner = Farewell(']');
        say('s');
        return 0;
    }
    say('t');
    number / 2
}

/// The early returns are jumps here.
#[inline(never)]
fn halve_twice(mut number: u32) -> u32 {
    let _all = Farewell('.');
    let mut seen = 0;
    while number != 0 {
        seen |= number;
        number = halved(halved(number));
    }
    seen
}

fn main() {
    for (first, second) in [(true, true), (true, false), (false, true)] {
        println!(" {}", two_exits(black_box(first), black_box(second), black_box(0x70)));
    }
    for number in 1..7 {
        refusals(black_box(number));
        println!();
    }
    for number in 0..3 {
        past_the_start(black_box(number));
        println!();
    }
    let lists: [&[u8]; 5] = [&[], &[1, 2], &[4, 70, 3], &[10, 20, 30], &[8, 0, 5]];
    for numbers in lists {
        println!(" {}", sift(black_box(numbers)));
    }
    for number in [0, 3, 6, 16] {
        println!(" {}", halve_twice(black_box(number)));
    }
}
