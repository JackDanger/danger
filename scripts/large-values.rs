//! Large values that live across loops, arms, early exits and turns of a loop, so that a back end which
//! puts two of them in one stack slot at the wrong time prints another sum.
#[derive(Clone, Copy, PartialEq)]
struct Big {
    a: [u64; 24],
}
#[inline(never)]
fn make(s: u64) -> Big {
    let mut a = [0u64; 24];
    for i in 0..24 {
        a[i] = s.wrapping_mul(i as u64 + 1) ^ (s >> 3);
    }
    Big { a }
}
#[inline(never)]
fn sum(b: Big) -> u64 {
    let mut t = 0u64;
    for x in b.a {
        t = t.wrapping_mul(31).wrapping_add(x);
    }
    t
}
#[inline(never)]
fn mix(x: Big, y: Big) -> Big {
    let mut a = x.a;
    for i in 0..24 {
        a[i] = a[i].rotate_left(5) ^ y.a[23 - i];
    }
    Big { a }
}
fn carried(n: u64) -> u64 {
    let mut prev = make(1);
    let mut older = make(2);
    let mut t = 0u64;
    for i in 0..n {
        let now = mix(prev, older);
        if i % 3 == 0 {
            let side = make(i);
            t = t.wrapping_add(sum(side));
            older = side;
        } else {
            let other = mix(now, now);
            t ^= sum(other);
        }
        if i % 7 == 5 {
            continue;
        }
        older = prev;
        prev = now;
    }
    t ^ sum(prev) ^ sum(older).rotate_left(1)
}
fn late(n: u64) -> u64 {
    let found;
    let mut i = 0;
    loop {
        let c = make(i);
        if sum(c) % 11 == 3 || i > n {
            found = c;
            break;
        }
        let d = mix(c, c);
        if sum(d) % 13 == 1 {
            found = d;
            break;
        }
        i += 1;
    }
    let after = make(99);
    sum(found) ^ sum(after).rotate_left(7)
}
fn maybe(n: u64) -> u64 {
    let mut kept: Option<Big> = None;
    let mut t = 0;
    for i in 0..n {
        let x = make(i);
        match i % 4 {
            0 => {
                kept = Some(x);
            }
            1 => {
                if let Some(k) = kept {
                    t ^= sum(k);
                }
                let y = mix(x, x);
                t += sum(y) & 0xff;
            }
            2 => {
                let y = make(i + 7);
                kept = kept.map(|k| mix(k, y));
            }
            _ => {
                let z = kept.take();
                t = t.rotate_left(3) ^ z.map(sum).unwrap_or(5);
            }
        }
    }
    t
}
fn deep(n: u64) -> u64 {
    if n == 0 {
        return 1;
    }
    let b = make(n);
    let r = deep(n - 1);
    let c = mix(b, make(r));
    sum(b) ^ sum(c).rotate_left((r % 60) as u32)
}
fn main() {
    println!("{} {} {} {}", carried(1000), late(500), maybe(4001), deep(200));
}
