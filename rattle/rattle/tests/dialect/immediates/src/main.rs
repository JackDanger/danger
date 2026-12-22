use std::arch::x86_64::*;

const HIGH: i32 = 1;

const fn order(z: u32, y: u32, x: u32, w: u32) -> i32 {
    ((z << 6) | (y << 4) | (x << 2) | w) as i32
}

fn lanes(v: __m128i) -> [u64; 2] {
    let mut out = [0u64; 2];
    unsafe { _mm_storeu_si128(out.as_mut_ptr() as *mut __m128i, v) };
    out
}

fn wide_lanes(v: __m256i) -> [u64; 4] {
    let mut out = [0u64; 4];
    unsafe { _mm256_storeu_si256(out.as_mut_ptr() as *mut __m256i, v) };
    out
}

#[target_feature(enable = "sse2")]
fn shifted<const BYTES: i32>(x: __m128i) -> __m128i {
    _mm_srli_si128::<BYTES>(x)
}

#[target_feature(enable = "sse2")]
fn shifted_legacy<const BYTES: i32>(x: __m128i) -> __m128i {
    _mm_srli_si128(x, BYTES)
}

#[target_feature(enable = "sse2,ssse3,sse4.1,pclmulqdq,avx,avx2,vpclmulqdq")]
fn run() {
    let x = _mm_set_epi64x(0x0f0e_0d0c_0b0a_0908, 0x0706_0504_0302_0100);
    let y = _mm_set_epi64x(0x1111_2222_3333_4444, 0x5555_6666_7777_8888u64 as i64);
    let wide = _mm256_set_epi64x(4, 3, 2, 1);

    println!("{:?} {:?}", lanes(_mm_srli_si128::<8>(x)), lanes(_mm_srli_si128(x, 8)));
    println!("{:?} {:?}", lanes(_mm_slli_si128::<3>(x)), lanes(_mm_slli_si128(x, 3)));
    println!("{:?} {:?}", lanes(shifted::<4>(x)), lanes(shifted_legacy::<4>(x)));
    println!("{:?}", lanes(_mm_srli_si128(x, 16)));
    println!(
        "{} {} {} {}",
        _mm_extract_epi32::<1>(x),
        _mm_extract_epi32(x, 3),
        _mm_extract_epi16(x, 7),
        _mm_extract_epi64::<1>(x),
    );
    println!(
        "{:?} {:?}",
        lanes(_mm_shuffle_epi32(x, order(2, 3, 0, 1))),
        lanes(_mm_shuffle_epi32::<0x1b>(x)),
    );
    println!(
        "{:?} {:?}",
        lanes(_mm_slli_epi32::<{ 3 + 1 }>(x)),
        lanes(_mm_srli_epi64(x, 60)),
    );
    println!("{:?} {:?}", lanes(_mm_slli_epi16(x, 16)), lanes(_mm_srli_epi16::<1>(x)));
    println!(
        "{:?} {:?}",
        lanes(_mm_alignr_epi8::<4>(x, y)),
        lanes(_mm_alignr_epi8(x, y, 20)),
    );
    println!(
        "{:?} {:?}",
        lanes(_mm_blend_epi16::<0xf0>(x, y)),
        lanes(_mm_blend_epi16(x, y, 0x0f)),
    );
    println!(
        "{:?} {:?} {:?}",
        lanes(_mm_clmulepi64_si128::<0x00>(x, y)),
        lanes(_mm_clmulepi64_si128(x, y, 0x10)),
        lanes(_mm_clmulepi64_si128(x, y, 0x10 | 0x01)),
    );
    println!(
        "{:?} {:?}",
        wide_lanes(_mm256_clmulepi64_epi128::<0x11>(wide, wide)),
        wide_lanes(_mm256_clmulepi64_epi128(wide, wide, 0x00)),
    );
    println!(
        "{:?} {:?}",
        lanes(_mm256_extracti128_si256::<1>(wide)),
        lanes(_mm256_extracti128_si256(wide, HIGH)),
    );
    println!(
        "{:?} {:?}",
        wide_lanes(_mm256_inserti128_si256::<0>(wide, x)),
        wide_lanes(_mm256_insertf128_si256(wide, x, 1)),
    );
    println!(
        "{:?} {:?}",
        wide_lanes(_mm256_permute4x64_epi64::<0x1b>(wide)),
        wide_lanes(_mm256_permute4x64_epi64(wide, 0b01_00_11_10)),
    );
    println!(
        "{:?} {:?}",
        wide_lanes(_mm256_slli_epi64::<8>(wide)),
        wide_lanes(_mm256_srli_epi32(wide, 1)),
    );
    println!(
        "{:?} {:?}",
        wide_lanes(_mm256_slli_epi16(wide, 15)),
        wide_lanes(_mm256_srli_epi64::<64>(wide)),
    );
    let table: [i32; 8] = [10, 11, 12, 13, 14, 15, 16, 17];
    let offsets = _mm256_set_epi32(0, 1, 2, 3, 4, 5, 6, 7);
    let gathered = unsafe { _mm256_i32gather_epi32::<4>(table.as_ptr(), offsets) };
    let halved = unsafe { _mm256_i32gather_epi32(table.as_ptr(), _mm256_srli_epi32::<1>(offsets), 8) };
    println!("{:?} {:?}", wide_lanes(gathered), wide_lanes(halved));
    let (left, right) = ([1.0, 2.0, f64::NAN, 4.0], [1.0, 3.0, 5.0, f64::NAN]);
    let (a, b) = unsafe { (_mm256_loadu_pd(left.as_ptr()), _mm256_loadu_pd(right.as_ptr())) };
    println!(
        "{} {} {} {} {} {}",
        _mm256_movemask_pd(_mm256_cmp_pd::<_CMP_EQ_OQ>(a, b)),
        _mm256_movemask_pd(_mm256_cmp_pd(a, b, _CMP_LT_OS)),
        _mm256_movemask_pd(_mm256_cmp_pd(a, b, _CMP_NLT_US)),
        _mm256_movemask_pd(_mm256_cmp_pd::<_CMP_UNORD_Q>(a, b)),
        _mm256_movemask_pd(_mm256_cmp_pd(a, b, _CMP_NEQ_OQ)),
        _mm256_movemask_pd(_mm256_cmp_pd::<_CMP_TRUE_US>(a, b)),
    );
    _mm_prefetch(table.as_ptr() as *const i8, _MM_HINT_T0);
    _mm_prefetch::<_MM_HINT_NTA>(table.as_ptr() as *const i8);
}

fn main() {
    unsafe { run() }
}
