// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Many variables in scope at each kind of cut, and a struct with many fields.

macro_rules! wide {
    ($($field:ident)*) => {
        pub struct Wide {
            $(pub $field: u8,)*
        }
    };
}

wide!(
    a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
    e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
    g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15
    j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
    k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15
    l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15
    m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
    n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15
    o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15
    p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
    q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15
    r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15
    t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
);

/// This reaches antt's step limit if the struct is decoded once for each field.
pub fn one_field(wide: &mut Wide, is_set: bool)
    ensures { wide.new.t15 ≡ wide.old.t15 }
{
    if is_set {
        wide.a0 = 1;
    }
    wide.a1 = 2;
    if is_set {
        wide.a2 = 3;
    }
}

/// Eighty copies of `$seed` are in scope in `$between`, and are all read after it.
macro_rules! around {
    ($seed:ident, $sum:ident, $between:block) => {
        around!($seed, $sum, $between,
            a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
            c0 c1 c2 c3 c4 c5 c6 c7 d0 d1 d2 d3 d4 d5 d6 d7
            e0 e1 e2 e3 e4 e5 e6 e7 f0 f1 f2 f3 f4 f5 f6 f7
            g0 g1 g2 g3 g4 g5 g6 g7 h0 h1 h2 h3 h4 h5 h6 h7
            i0 i1 i2 i3 i4 i5 i6 i7 j0 j1 j2 j3 j4 j5 j6 j7
        )
    };
    ($seed:ident, $sum:ident, $between:block, $($copy:ident)*) => {
        $(let $copy = $seed;)*
        $between
        $($sum ^= $copy;)*
    };
}

pub fn across_a_branch(seed: u8, mut sum: u8, is_early: bool) -> u8
    ensures { result ≡ seed }
{
    let (kept, mut changed) = (seed, seed);
    around!(seed, sum, {
        if is_early {
            return kept;
        }
        if sum > 7 {
            changed = 0;
        } else {
            around!(seed, sum, {});
        }
    });
    if sum == changed { seed } else { kept }
}

pub fn across_a_loop(seed: u8, mut sum: u8) -> u8
    ensures { result ≡ seed }
{
    let (kept, mut left) = (seed, seed);
    around!(seed, sum, {
        while left > 0 {
            around!(left, sum, {});
            left -= 1;
        }
    });
    if sum > 7 { seed } else { kept }
}

#[total]
async fn pause() {}

pub async fn across_an_await(seed: u8, mut sum: u8) -> u8
    ensures { result ≡ seed }
{
    let kept = seed;
    around!(seed, sum, {
        pause().await;
    });
    if sum > 7 { seed } else { kept }
}

pub trait Counter {
    fn count(&self) -> u8;

    final fn again(&self) -> u8 {
        self.count()
    }
}

pub fn across_an_opening(seed: u8, mut sum: u8, counter: &dyn Counter) -> u8
    ensures { result ≡ seed }
{
    let kept = seed;
    around!(seed, sum, {
        if seed > 7 {
            let counted = counter.again();
            around!(counted, sum, {});
        }
    });
    if sum > 7 { seed } else { kept }
}
