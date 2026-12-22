// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::Debug;

// Many temporaries of each generic type are alive at once, so each needs a place of its own.
#[inline(never)]
fn rotate<A: Clone + Debug, B: Clone + Debug>(turns: u32, a: [A; 4], b: [B; 3]) -> (A, B) {
    let [mut first, mut second, mut third, mut fourth] = a;
    let [mut x, mut y, mut z] = b;
    for _ in 0..turns {
        let (kept, held) = (first.clone(), x.clone());
        (first, second, third, fourth) = (second, third, fourth, kept);
        (x, y, z) = (y, z, held);
    }
    println!("{first:?} {second:?} {third:?} {fourth:?} {x:?} {y:?} {z:?}");
    (third, y)
}

#[inline(never)]
fn pick<T: Clone, E>(arm: u32, get: impl Fn(u32) -> Result<T, E>) -> Result<(T, T), E> {
    match arm {
        0 => Ok((get(0)?, get(1)?)),
        1 => Ok((get(3)?, get(2)?)),
        2 => {
            let one = get(4)?;
            Ok((one.clone(), one))
        }
        _ => {
            let inner = pick(arm - 3, get)?;
            Ok((inner.1, inner.0))
        }
    }
}

fn main() {
    println!("{:?}", rotate(1, [1u8, 2, 3, 4], [(); 3]));
    println!("{:?}", rotate(2, [1u128 << 100, 2, 3, 4], [0.5f32, 1.5, 2.5]));
    println!("{:?}", rotate(3, [[1u8; 15], [2; 15], [3; 15], [4; 15]], [[5u8; 16], [6; 16], [7; 16]]));
    println!("{:?}", rotate(5, ["a", "b", "c", "d"].map(String::from), [[1u8; 17], [2; 17], [3; 17]]));

    for arm in 0..8 {
        let numbers = pick(arm, |k| if k == 4 { Err("four") } else { Ok(k * 10) });
        let texts = pick::<_, ()>(arm, |k| Ok(format!("<{k}>")));
        println!("{numbers:?} {texts:?}");
    }
}
