// Use an AVX-capable host for the rustc oracle. The Rattle implementation
// also runs on machines that have no AVX instructions.
use std::arch::x86_64::{__m128, __m256d, _mm256_cvtpd_ps, _mm256_cvtps_pd};
use std::hint::black_box;
use std::mem::transmute;

fn main() {
    let narrow = black_box([-0.0f32, 1.25, f32::from_bits(1), f32::MAX]);
    let v: __m128 = unsafe { transmute(narrow) };
    let wide: [f64; 4] = unsafe { transmute(_mm256_cvtps_pd(v)) };
    for i in 0..4 {
        assert_eq!(wide[i].to_bits(), (narrow[i] as f64).to_bits());
    }
    for lanes in [
        wide,
        [16777217.0, 16777219.0, -2.5, f64::MAX],
        [f64::INFINITY, f64::NEG_INFINITY, -1.0e-300, f64::NAN],
    ] {
        let v: __m256d = unsafe { transmute(black_box(lanes)) };
        let actual: [f32; 4] = unsafe { transmute(_mm256_cvtpd_ps(v)) };
        for i in 0..4 {
            if lanes[i].is_nan() {
                assert!(actual[i].is_nan());
            } else {
                assert_eq!(actual[i].to_bits(), (lanes[i] as f32).to_bits());
            }
        }
    }
    println!("all lanes match");
}
