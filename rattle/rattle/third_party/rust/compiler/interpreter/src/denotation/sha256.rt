// Modified by Anthropic, 2026-12-14

//! Four rounds of SHA-256, and four words of its message schedule (FIPS 180-4, section 6.2.2). See
//! `Sha256.antt`.

/// `sum` is the round's constant plus its word of the schedule.
fn round(variables: [u32; 8], sum: u32) -> [u32; 8] {
    let [a, b, c, d, e, f, g, h] = variables;
    let big_sigma0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
    let big_sigma1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
    let choice = (e & f) ^ (!e & g);
    let majority = (a & b) ^ (a & c) ^ (b & c);

    let temp1 = h
        .wrapping_add(big_sigma1)
        .wrapping_add(choice)
        .wrapping_add(sum);
    let temp2 = big_sigma0.wrapping_add(majority);
    [
        temp1.wrapping_add(temp2),
        a,
        b,
        c,
        d.wrapping_add(temp1),
        e,
        f,
        g,
    ]
}

pub(crate) fn rounds(state: &[u32], sums: &[u32]) -> Option<[u32; 8]> {
    let (&[a, b, c, d, e, f, g, h], &[first, second, third, fourth]) = (state, sums) else {
        return None;
    };
    Some(round(
        round(round(round([a, b, c, d, e, f, g, h], first), second), third),
        fourth,
    ))
}

/// A word of the schedule, from those 2, 7, 15 and 16 before it.
fn next(w2: u32, w7: u32, w15: u32, w16: u32) -> u32 {
    let small_sigma0 = w15.rotate_right(7) ^ w15.rotate_right(18) ^ (w15 >> 3);
    let small_sigma1 = w2.rotate_right(17) ^ w2.rotate_right(19) ^ (w2 >> 10);
    small_sigma1
        .wrapping_add(w7)
        .wrapping_add(small_sigma0)
        .wrapping_add(w16)
}

/// The four words that follow sixteen.
pub(crate) fn schedule(w: &[u32]) -> Option<[u32; 4]> {
    if w.len() != 16 {
        return None;
    }

    let first = next(w[14], w[9], w[1], w[0]);
    let second = next(w[15], w[10], w[2], w[1]);
    Some([
        first,
        second,
        next(first, w[11], w[3], w[2]),
        next(second, w[12], w[4], w[3]),
    ])
}
