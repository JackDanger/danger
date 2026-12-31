// Contracted slice clamp + safe bounded access + dot product kernel.
// Exercises `danger opt-report`, `danger check --prove`, and proof-guided release elision.

#[ensures(|r| r <= 1024)]
fn clamp_1024(x: u32) -> u32 {
    if x < 1024 { x } else { 1024 }
}

#[ensures(|r| r == if i < a.len() { a[i] } else { 0 })]
fn safe_read(a: &[u32], i: usize) -> u32 {
    if i < a.len() { a[i] } else { 0 }
}

#[ensures(|r| r <= 2048)]
fn bounded_mix(a: u32, b: u32) -> u32 {
    let ca = if a < 1024 { a } else { 1024 };
    let cb = if b < 1024 { b } else { 1024 };
    ca + cb
}

fn dot_norm(xs: &[u32], ys: &[u32], out: &mut [u32]) -> u64 {
    let n = xs.len().min(ys.len()).min(out.len());
    let mut acc: u64 = 0;
    let mut i = 0;
    while i < n {
        let a = clamp_1024(safe_read(xs, i));
        let b = clamp_1024(safe_read(ys, i));
        let m = bounded_mix(a, b);
        out[i] = m;
        acc = acc.wrapping_add((a as u64).wrapping_mul(b as u64).wrapping_add(m as u64));
        i += 1;
    }
    acc
}

fn main() {
    const N: usize = 262_144;
    let mut xs = vec![0u32; N];
    let mut ys = vec![0u32; N];
    let mut out = vec![0u32; N];
    let mut s = 0x1357_9bdf_2468_ace0u64;
    for i in 0..N {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1);
        xs[i] = ((s >> 48) & 0x7ff) as u32;
        ys[i] = ((s >> 32) & 0x7ff) as u32;
    }
    let mut total = 0u64;
    for round in 0..16u32 {
        xs[(round as usize) * 31] = xs[(round as usize) * 31].wrapping_add(round);
        total = total.wrapping_add(dot_norm(&xs, &ys, &mut out));
    }
    let mut out_hash = 0u64;
    for &v in &out {
        out_hash = out_hash.wrapping_mul(31).wrapping_add(v as u64);
    }
    println!("dot_norm {total:016x} {out_hash:016x}");
}
