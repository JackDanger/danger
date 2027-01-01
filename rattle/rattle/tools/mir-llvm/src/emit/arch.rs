// Modified by Jack Danger for Danger, 2026.
use super::*;
use std::sync::OnceLock;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Isa {
    X86,
    Arm,
}

struct Row {
    isa: Isa,
    name: &'static str,
    params: &'static str,
    needs: &'static [&'static str],
}

const fn x86(name: &'static str, params: &'static str, needs: &'static [&'static str]) -> Row {
    Row { isa: Isa::X86, name, params, needs }
}

const fn arm(name: &'static str, params: &'static str, needs: &'static [&'static str]) -> Row {
    Row { isa: Isa::Arm, name, params, needs }
}

const B16: &str = "bbbbbbbbbbbbbbbb";
const B32: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

static ROWS: &[Row] = &[
    x86("_mm_prefetch", "pI", &[]),
    x86("_mm_loadu_ps", "p", &[]),
    x86("_mm_storeu_ps", "pv", &[]),
    x86("_mm_load_si128", "p", &[]),
    x86("_mm_loadu_si128", "p", &[]),
    x86("_mm_lddqu_si128", "p", &[]),
    x86("_mm_store_si128", "pv", &[]),
    x86("_mm_storeu_si128", "pv", &[]),
    x86("_mm_storel_epi64", "pv", &[]),
    x86("_mm_setzero_si128", "", &[]),
    x86("_mm_set1_epi8", "b", &[]),
    x86("_mm_set1_epi16", "h", &[]),
    x86("_mm_set1_epi32", "w", &[]),
    x86("_mm_set1_epi64x", "q", &[]),
    x86("_mm_set_epi64x", "qq", &[]),
    x86("_mm_set_epi32", "wwww", &[]),
    x86("_mm_setr_epi32", "wwww", &[]),
    x86("_mm_set_epi8", B16, &[]),
    x86("_mm_setr_epi8", B16, &[]),
    x86("_mm_cvtsi32_si128", "w", &[]),
    x86("_mm_cvtsi128_si32", "v", &[]),
    x86("_mm_cvtsi64_si128", "q", &[]),
    x86("_mm_cvtsi128_si64", "v", &[]),
    x86("_mm_and_si128", "vv", &[]),
    x86("_mm_andnot_si128", "vv", &[]),
    x86("_mm_or_si128", "vv", &[]),
    x86("_mm_xor_si128", "vv", &[]),
    x86("_mm_add_epi8", "vv", &[]),
    x86("_mm_add_epi16", "vv", &[]),
    x86("_mm_add_epi32", "vv", &[]),
    x86("_mm_add_epi64", "vv", &[]),
    x86("_mm_sub_epi8", "vv", &[]),
    x86("_mm_min_epu8", "vv", &[]),
    x86("_mm_max_epu8", "vv", &[]),
    x86("_mm_cmpeq_epi8", "vv", &[]),
    x86("_mm_movemask_epi8", "v", &[]),
    x86("_mm_slli_si128", "vI", &[]),
    x86("_mm_srli_si128", "vI", &[]),
    x86("_mm_slli_epi16", "vI", &[]),
    x86("_mm_srli_epi16", "vI", &[]),
    x86("_mm_slli_epi32", "vI", &[]),
    x86("_mm_srli_epi32", "vI", &[]),
    x86("_mm_slli_epi64", "vI", &[]),
    x86("_mm_srli_epi64", "vI", &[]),
    x86("_mm_shuffle_epi32", "vI", &[]),
    x86("_mm_unpacklo_epi8", "vv", &[]),
    x86("_mm_unpackhi_epi8", "vv", &[]),
    x86("_mm_unpacklo_epi64", "vv", &[]),
    x86("_mm_unpackhi_epi64", "vv", &[]),
    x86("_mm_sad_epu8", "vv", &["sse2"]),
    x86("_mm_madd_epi16", "vv", &["sse2"]),
    x86("_mm_extract_epi16", "vI", &[]),
    x86("_mm_shuffle_epi8", "vv", &["ssse3"]),
    x86("_mm_maddubs_epi16", "vv", &["ssse3"]),
    x86("_mm_alignr_epi8", "vvI", &[]),
    x86("_mm_blendv_epi8", "vvv", &[]),
    x86("_mm_blend_epi16", "vvI", &[]),
    x86("_mm_extract_epi32", "vI", &[]),
    x86("_mm_extract_epi64", "vI", &[]),
    x86("_mm_testz_si128", "vv", &[]),
    x86("_mm_clmulepi64_si128", "vvI", &["pclmul"]),
    x86("_mm_sha256rnds2_epu32", "vvv", &["sha"]),
    x86("_mm_sha256msg1_epu32", "vv", &["sha"]),
    x86("_mm_sha256msg2_epu32", "vv", &["sha"]),
    x86("_mm256_zeroupper", "", &["avx"]),
    x86("_mm256_loadu_pd", "p", &[]),
    x86("_mm256_storeu_pd", "pv", &[]),
    x86("_mm256_set1_pd", "d", &[]),
    x86("_mm256_add_pd", "vv", &[]),
    x86("_mm256_min_pd", "vv", &[]),
    x86("_mm256_cmp_pd", "vvI", &["avx"]),
    x86("_mm256_movemask_pd", "v", &[]),
    x86("_mm256_cvtps_pd", "v", &[]),
    x86("_mm256_cvtpd_ps", "v", &[]),
    x86("_mm256_loadu_si256", "p", &[]),
    x86("_mm256_lddqu_si256", "p", &[]),
    x86("_mm256_storeu_si256", "pv", &[]),
    x86("_mm256_setzero_si256", "", &[]),
    x86("_mm256_set1_epi8", "b", &[]),
    x86("_mm256_set1_epi16", "h", &[]),
    x86("_mm256_set1_epi32", "w", &[]),
    x86("_mm256_set1_epi64x", "q", &[]),
    x86("_mm256_set_epi64x", "qqqq", &[]),
    x86("_mm256_set_epi32", "wwwwwwww", &[]),
    x86("_mm256_setr_epi32", "wwwwwwww", &[]),
    x86("_mm256_set_epi8", B32, &[]),
    x86("_mm256_setr_epi8", B32, &[]),
    x86("_mm256_set_m128i", "vv", &[]),
    x86("_mm256_castsi128_si256", "v", &[]),
    x86("_mm256_castsi256_si128", "v", &[]),
    x86("_mm256_insertf128_si256", "vvI", &[]),
    x86("_mm256_and_si256", "vv", &[]),
    x86("_mm256_andnot_si256", "vv", &[]),
    x86("_mm256_or_si256", "vv", &[]),
    x86("_mm256_xor_si256", "vv", &[]),
    x86("_mm256_add_epi8", "vv", &[]),
    x86("_mm256_add_epi16", "vv", &[]),
    x86("_mm256_add_epi32", "vv", &[]),
    x86("_mm256_add_epi64", "vv", &[]),
    x86("_mm256_sub_epi8", "vv", &[]),
    x86("_mm256_subs_epu8", "vv", &[]),
    x86("_mm256_min_epu8", "vv", &[]),
    x86("_mm256_max_epu8", "vv", &[]),
    x86("_mm256_mullo_epi16", "vv", &[]),
    x86("_mm256_mulhi_epu16", "vv", &[]),
    x86("_mm256_madd_epi16", "vv", &["avx2"]),
    x86("_mm256_maddubs_epi16", "vv", &["avx2"]),
    x86("_mm256_sad_epu8", "vv", &["avx2"]),
    x86("_mm256_cmpeq_epi8", "vv", &[]),
    x86("_mm256_cmpeq_epi16", "vv", &[]),
    x86("_mm256_cmpeq_epi32", "vv", &[]),
    x86("_mm256_cmpgt_epi8", "vv", &[]),
    x86("_mm256_cmpgt_epi16", "vv", &[]),
    x86("_mm256_movemask_epi8", "v", &[]),
    x86("_mm256_shuffle_epi8", "vv", &["avx2"]),
    x86("_mm256_blendv_epi8", "vvv", &[]),
    x86("_mm256_packus_epi16", "vv", &["avx2"]),
    x86("_mm256_permutevar8x32_epi32", "vv", &["avx2"]),
    x86("_mm256_permute4x64_epi64", "vI", &[]),
    x86("_mm256_slli_epi16", "vI", &[]),
    x86("_mm256_srli_epi16", "vI", &[]),
    x86("_mm256_slli_epi32", "vI", &[]),
    x86("_mm256_srli_epi32", "vI", &[]),
    x86("_mm256_slli_epi64", "vI", &[]),
    x86("_mm256_srli_epi64", "vI", &[]),
    x86("_mm256_extracti128_si256", "vI", &[]),
    x86("_mm256_inserti128_si256", "vvI", &[]),
    x86("_mm256_broadcastsi128_si256", "v", &[]),
    x86("_mm256_i32gather_epi32", "pvI", &["avx2"]),
    x86("_mm256_clmulepi64_epi128", "vvI", &["vpclmulqdq", "avx"]),
    x86("_bzhi_u32", "ww", &["bmi2"]),
    x86("_bzhi_u64", "qw", &["bmi2"]),
    x86("_pdep_u32", "ww", &["bmi2"]),
    x86("_pdep_u64", "qq", &["bmi2"]),
    x86("_pext_u32", "ww", &["bmi2"]),
    x86("_pext_u64", "qq", &["bmi2"]),
    arm("vld1_u8", "p", &[]),
    arm("vst1_u8", "pv", &[]),
    arm("vld1_u16", "p", &[]),
    arm("vst1_u16", "pv", &[]),
    arm("vld1q_u8", "p", &[]),
    arm("vld1q_u16", "p", &[]),
    arm("vld1q_u32", "p", &[]),
    arm("vld1q_u64", "p", &[]),
    arm("vst1q_u8", "pv", &[]),
    arm("vst1q_u16", "pv", &[]),
    arm("vst1q_u32", "pv", &[]),
    arm("vst1q_u64", "pv", &[]),
    arm("vld1q_dup_u8", "p", &[]),
    arm("vld1q_dup_u16", "p", &[]),
    arm("vld1q_dup_u32", "p", &[]),
    arm("vld1q_dup_u64", "p", &[]),
    arm("vld1q_u8_x2", "p", &[]),
    arm("vst1q_u8_x2", "pv", &[]),
    arm("vld1_f32", "p", &[]),
    arm("vst1_f32", "pv", &[]),
    arm("vld1q_f64", "p", &[]),
    arm("vst1q_f64", "pv", &[]),
    arm("vdupq_n_f64", "d", &[]),
    arm("vcvt_f64_f32", "v", &[]),
    arm("vcvt_f32_f64", "v", &[]),
    arm("vaddq_f64", "vv", &[]),
    arm("vcltq_f64", "vv", &[]),
    arm("vminq_f64", "vv", &[]),
    arm("vmaxq_f32", "vv", &[]),
    arm("vminq_f32", "vv", &[]),
    arm("vdup_n_u8", "b", &[]),
    arm("vdupq_n_u8", "b", &[]),
    arm("vdupq_n_s8", "b", &[]),
    arm("vdupq_n_u16", "h", &[]),
    arm("vdupq_n_u32", "w", &[]),
    arm("vdupq_n_u64", "q", &[]),
    arm("vceq_u8", "vv", &[]),
    arm("vceqq_u8", "vv", &[]),
    arm("vceqq_u16", "vv", &[]),
    arm("vceqq_u32", "vv", &[]),
    arm("vceqq_u64", "vv", &[]),
    arm("vceqzq_u8", "v", &[]),
    arm("vcltz_s8", "v", &[]),
    arm("vcgez_s8", "v", &[]),
    arm("vcgtzq_s8", "v", &[]),
    arm("vcgtq_u8", "vv", &[]),
    arm("vcgtq_u16", "vv", &[]),
    arm("vcgtq_u64", "vv", &[]),
    arm("vcleq_u8", "vv", &[]),
    arm("vcltq_u8", "vv", &[]),
    arm("vcltq_u16", "vv", &[]),
    arm("vcltq_u32", "vv", &[]),
    arm("vcltq_u64", "vv", &[]),
    arm("vcltq_s8", "vv", &[]),
    arm("vcltq_s16", "vv", &[]),
    arm("vcltq_s32", "vv", &[]),
    arm("vcltq_s64", "vv", &[]),
    arm("vandq_u8", "vv", &[]),
    arm("vorr_u8", "vv", &[]),
    arm("vorr_u32", "vv", &[]),
    arm("vorrq_u8", "vv", &[]),
    arm("veorq_u8", "vv", &[]),
    arm("vbicq_u8", "vv", &[]),
    arm("vmvnq_u8", "v", &[]),
    arm("vtst_u8", "vv", &[]),
    arm("vbslq_u8", "vvv", &[]),
    arm("vbslq_u32", "vvv", &[]),
    arm("vandq_u64", "vv", &[]),
    arm("vorrq_u64", "vv", &[]),
    arm("veorq_u64", "vv", &[]),
    arm("vaddq_u8", "vv", &[]),
    arm("vaddq_u16", "vv", &[]),
    arm("vsubq_u8", "vv", &[]),
    arm("vsubq_u16", "vv", &[]),
    arm("vsubq_u32", "vv", &[]),
    arm("vsubq_u64", "vv", &[]),
    arm("vaddq_u32", "vv", &[]),
    arm("vaddq_u64", "vv", &[]),
    arm("vmulq_s16", "vv", &[]),
    arm("vmulq_s32", "vv", &[]),
    arm("vmaxq_u8", "vv", &[]),
    arm("vmaxq_u16", "vv", &[]),
    arm("vmaxq_u32", "vv", &[]),
    arm("vminq_u8", "vv", &[]),
    arm("vminq_u16", "vv", &[]),
    arm("vminq_u32", "vv", &[]),
    arm("vmaxq_s8", "vv", &[]),
    arm("vmaxq_s16", "vv", &[]),
    arm("vmaxq_s32", "vv", &[]),
    arm("vminq_s8", "vv", &[]),
    arm("vminq_s16", "vv", &[]),
    arm("vminq_s32", "vv", &[]),
    arm("vqaddq_u8", "vv", &[]),
    arm("vqaddq_u16", "vv", &[]),
    arm("vqaddq_u32", "vv", &[]),
    arm("vqsubq_u8", "vv", &[]),
    arm("vqsubq_u16", "vv", &[]),
    arm("vqsubq_u32", "vv", &[]),
    arm("vqaddq_s8", "vv", &[]),
    arm("vqaddq_s16", "vv", &[]),
    arm("vqaddq_s32", "vv", &[]),
    arm("vqsubq_s8", "vv", &[]),
    arm("vqsubq_s16", "vv", &[]),
    arm("vqsubq_s32", "vv", &[]),
    arm("vaddw_u8", "vv", &[]),
    arm("vmovl_u8", "v", &[]),
    arm("vmlal_u16", "vvv", &[]),
    arm("vmla_n_s32", "vvw", &[]),
    arm("vmlaq_n_s32", "vvw", &[]),
    arm("vmlaq_n_s16", "vvh", &[]),
    arm("vqdmulh_n_s32", "vw", &["neon"]),
    arm("vqdmulhq_n_s32", "vw", &["neon"]),
    arm("vqdmulhq_n_s16", "vh", &["neon"]),
    arm("vaddlv_u8", "v", &[]),
    arm("vaddvq_u32", "v", &[]),
    arm("vmaxvq_u8", "v", &[]),
    arm("vmaxvq_u16", "v", &[]),
    arm("vminvq_u8", "v", &[]),
    arm("vpaddlq_u8", "v", &["neon"]),
    arm("vpadalq_u8", "vv", &["neon"]),
    arm("vpadalq_u16", "vv", &["neon"]),
    arm("vpadd_u32", "vv", &["neon"]),
    arm("vpmax_u32", "vv", &["neon"]),
    arm("vpmin_u8", "vv", &["neon"]),
    arm("vpmaxq_u8", "vv", &["neon"]),
    arm("vrhaddq_u8", "vv", &["neon"]),
    arm("vrev16q_u8", "v", &[]),
    arm("vrev32q_u8", "v", &[]),
    arm("vrev64q_u8", "v", &[]),
    arm("vqtbl1q_u8", "vv", &["neon"]),
    arm("vtbl2_u8", "vv", &["neon"]),
    arm("vqtbl2q_u8", "vv", &["neon"]),
    arm("vshrn_n_u16", "vI", &[]),
    arm("vshll_n_u16", "vI", &[]),
    arm("vshr_n_u32", "vI", &[]),
    arm("vshrq_n_u8", "vI", &[]),
    arm("vshlq_n_u8", "vI", &[]),
    arm("vshrq_n_u16", "vI", &[]),
    arm("vshlq_n_u16", "vI", &[]),
    arm("vshrq_n_u32", "vI", &[]),
    arm("vshlq_n_u32", "vI", &[]),
    arm("vshrq_n_u64", "vI", &[]),
    arm("vshlq_n_u64", "vI", &[]),
    arm("vreinterpretq_u8_u16", "v", &[]),
    arm("vreinterpretq_u16_u8", "v", &[]),
    arm("vreinterpretq_u8_u32", "v", &[]),
    arm("vreinterpretq_u32_u8", "v", &[]),
    arm("vreinterpretq_u8_u64", "v", &[]),
    arm("vreinterpretq_u64_u8", "v", &[]),
    arm("vreinterpretq_u32_u64", "v", &[]),
    arm("vreinterpretq_u64_u32", "v", &[]),
    arm("vreinterpretq_u8_p128", "v", &[]),
    arm("vreinterpretq_s32_u32", "v", &[]),
    arm("vreinterpretq_s16_s32", "v", &[]),
    arm("vreinterpretq_u8_s16", "v", &[]),
    arm("vreinterpretq_u16_s8", "v", &[]),
    arm("vreinterpretq_s8_u8", "v", &[]),
    arm("vreinterpretq_u8_s8", "v", &[]),
    arm("vreinterpretq_s32_u8", "v", &[]),
    arm("vreinterpretq_u8_s32", "v", &[]),
    arm("vreinterpretq_s16_u8", "v", &[]),
    arm("vreinterpretq_s16_u16", "v", &[]),
    arm("vreinterpretq_u16_s16", "v", &[]),
    arm("vreinterpret_u64_u8", "v", &[]),
    arm("vreinterpret_s8_u8", "v", &[]),
    arm("vreinterpret_s32_u64", "v", &[]),
    arm("vreinterpret_u32_s32", "v", &[]),
    arm("vreinterpret_s32_u32", "v", &[]),
    arm("vreinterpret_u16_s32", "v", &[]),
    arm("vgetq_lane_u8", "vI", &[]),
    arm("vgetq_lane_u16", "vI", &[]),
    arm("vgetq_lane_u32", "vI", &[]),
    arm("vgetq_lane_u64", "vI", &[]),
    arm("vget_lane_u32", "vw", &[]),
    arm("vget_lane_u64", "vI", &[]),
    arm("vsetq_lane_u32", "wvI", &[]),
    arm("vget_low_u8", "v", &[]),
    arm("vget_high_u8", "v", &[]),
    arm("vget_low_u16", "v", &[]),
    arm("vget_high_u16", "v", &[]),
    arm("vget_low_u32", "v", &[]),
    arm("vget_high_u32", "v", &[]),
    arm("vuzp1_u8", "vv", &[]),
    arm("vuzp_u8", "vv", &[]),
    arm("vuzp1q_u8", "vv", &[]),
    arm("vuzp2q_u8", "vv", &[]),
    arm("vuzpq_u8", "vv", &[]),
    arm("vzip1q_u8", "vv", &[]),
    arm("vzip2q_u8", "vv", &[]),
    arm("vzipq_u8", "vv", &[]),
    arm("vzip1q_u16", "vv", &[]),
    arm("vzip2q_u16", "vv", &[]),
    arm("vzipq_u16", "vv", &[]),
    arm("vzip1q_u32", "vv", &[]),
    arm("vzip2q_u32", "vv", &[]),
    arm("vzipq_u32", "vv", &[]),
    arm("vextq_u8", "vvI", &[]),
    arm("vpaddq_u8", "vv", &["neon"]),
    arm("vmull_p64", "qq", &["aes"]),
    arm("vmull_high_p64", "vv", &["aes"]),
    arm("vaesdq_u8", "vv", &["aes"]),
    arm("vaesimcq_u8", "v", &["aes"]),
    arm("vaeseq_u8", "vv", &["aes"]),
    arm("vaesmcq_u8", "v", &["aes"]),
    arm("__crc32b", "wb", &["crc"]),
    arm("__crc32h", "wh", &["crc"]),
    arm("__crc32w", "ww", &["crc"]),
    arm("__crc32d", "wq", &["crc"]),
    arm("__crc32cb", "wb", &["crc"]),
    arm("__crc32ch", "wh", &["crc"]),
    arm("__crc32cw", "ww", &["crc"]),
    arm("__crc32cd", "wq", &["crc"]),
];

fn module_of(isa: Isa) -> [&'static str; 3] {
    match isa {
        Isa::X86 => ["core", "arch", "x86_64"],
        Isa::Arm => ["core", "arch", "aarch64"],
    }
}

fn rows_by_id() -> &'static FxHashMap<ItemId, (usize, bool)> {
    static TABLE: OnceLock<FxHashMap<ItemId, (usize, bool)>> = OnceLock::new();
    TABLE.get_or_init(|| {
        let mut table = FxHashMap::default();
        for (index, row) in ROWS.iter().enumerate() {
            let [first, second, third] = module_of(row.isa);
            let declared = format!("extern-{}", row.name);
            table.insert(crate::program::item_id(&[first, second, third, row.name]), (index, false));
            table.insert(crate::program::item_id(&[first, second, third, declared.as_str()]), (index, true));
        }
        table
    })
}

pub(super) fn needs_of(id: ItemId) -> Option<&'static [&'static str]> {
    rows_by_id().get(&id).map(|&(index, _)| ROWS[index].needs)
}

fn cpuid_id() -> ItemId {
    crate::program::item_id(&["core", "arch", "x86_64", "__cpuid_count"])
}

fn getauxval_id() -> ItemId {
    crate::program::item_id(&["std", "arch", "detect", "getauxval"])
}

fn xgetbv_id() -> ItemId {
    crate::program::item_id(&["core", "arch", "x86_64", "_xgetbv"])
}

pub(super) fn constant_locals(function: &Function) -> crate::fx::FxHashMap<Local, u128> {
    let mut writes: crate::fx::FxHashMap<Local, u32> = crate::fx::FxHashMap::default();
    let mut constants = crate::fx::FxHashMap::default();
    count_writes(&function.body, &mut writes, &mut constants);
    let parameters = function.parameters.len() as Local;
    constants.retain(|local, _| *local >= parameters && writes.get(local) == Some(&1));
    constants
}

fn count_writes(body: &[Statement], writes: &mut crate::fx::FxHashMap<Local, u32>, constants: &mut crate::fx::FxHashMap<Local, u128>) {
    for statement in body {
        match statement {
            Statement::Assign(local, rvalue) => {
                *writes.entry(*local).or_default() += 1;
                if let Rvalue::Operand(Operand::Constant(_, bits)) = rvalue {
                    constants.insert(*local, *bits);
                }
            }
            Statement::Vector(local, _) | Statement::Bulk(local, ..) | Statement::Call(local, ..) | Statement::ReadConstant(local, ..) => {
                *writes.entry(*local).or_default() += 1;
            }
            Statement::WithStorage(local, _, inner) => {
                *writes.entry(*local).or_default() += 1;
                count_writes(inner, writes, constants);
            }
            Statement::WithWitness(_, _, _, _, inner) | Statement::Block(inner) | Statement::Loop(inner) => count_writes(inner, writes, constants),
            Statement::Cond(_, yes, no) => {
                count_writes(yes, writes, constants);
                count_writes(no, writes, constants);
            }
            Statement::Switch(_, arms, otherwise) => {
                for arm in arms {
                    count_writes(&arm.body, writes, constants);
                }
                count_writes(otherwise, writes, constants);
            }
            _ => {}
        }
    }
}

enum Out {
    Nothing,
    Vector(String, String),
    Pair(String, String, String, u64),
    Scalar(Ty, String),
}

struct Code {
    prefix: String,
    next: u32,
    lines: Vec<String>,
    declares: Vec<String>,
    args: Vec<String>,
    imm: i64,
}

const Q2: &str = "<2 x i64>";
const D4: &str = "<4 x i32>";
const W8: &str = "<8 x i16>";
const V16: &str = "<16 x i8>";
const Q4: &str = "<4 x i64>";
const D8: &str = "<8 x i32>";
const W16: &str = "<16 x i16>";
const V32: &str = "<32 x i8>";
const PD4: &str = "<4 x double>";
const PS4: &str = "<4 x float>";

fn element_of(vector: &str) -> (u64, &str) {
    let inner = vector.trim_start_matches('<').trim_end_matches('>');
    let (count, element) = inner.split_once(" x ").expect("a vector type");
    (count.parse().expect("a lane count"), element)
}

fn shuffle_mask(indices: impl Iterator<Item = i64>) -> String {
    let parts: Vec<String> = indices.map(|index| format!("i32 {index}")).collect();
    format!("<{} x i32> <{}>", parts.len(), parts.join(", "))
}

fn same_lanes(vector: &str, value: &str) -> String {
    let (count, element) = element_of(vector);
    let parts: Vec<String> = (0..count).map(|_| format!("{element} {value}")).collect();
    format!("<{}>", parts.join(", "))
}

fn immediate_byte(value: i64) -> i64 {
    value as u8 as i8 as i64
}

impl Code {
    fn fresh(&mut self) -> String {
        self.next += 1;
        format!("%{}{}", self.prefix, self.next)
    }

    fn op(&mut self, text: impl AsRef<str>) -> String {
        let value = self.fresh();
        self.lines.push(format!("{value} = {}", text.as_ref()));
        value
    }

    fn load(&mut self, index: usize, ty: &str) -> String {
        let pointer = self.args[index].clone();
        self.op(format!("load {ty}, ptr {pointer}, align 1"))
    }

    fn load_at(&mut self, index: usize, offset: u64, ty: &str) -> String {
        let base = self.args[index].clone();
        let pointer = if offset == 0 {
            base
        } else {
            self.op(format!("getelementptr inbounds i8, ptr {base}, i64 {offset}"))
        };
        self.op(format!("load {ty}, ptr {pointer}, align 1"))
    }

    fn splat_val(&mut self, ty: &str, scalar: &str) -> String {
        let (count, element) = element_of(ty);
        let one = self.op(format!("insertelement {ty} poison, {element} {scalar}, i64 0"));
        self.op(format!("shufflevector {ty} {one}, {ty} poison, <{count} x i32> zeroinitializer"))
    }

    fn store(&mut self, index: usize, ty: &str, value: &str, align: u32) {
        let pointer = self.args[index].clone();
        self.lines.push(format!("store {ty} {value}, ptr {pointer}, align {align}"));
    }

    fn call(&mut self, result: &str, name: &str, arguments: &[(&str, &str)]) -> String {
        let types: Vec<&str> = arguments.iter().map(|(ty, _)| *ty).collect();
        let values: Vec<String> = arguments.iter().map(|(ty, value)| format!("{ty} {value}")).collect();
        self.declares.push(format!("declare {result} @{name}({})", types.join(", ")));
        if result == "void" {
            self.lines.push(format!("call void @{name}({})", values.join(", ")));
            return String::new();
        }
        self.op(format!("call {result} @{name}({})", values.join(", ")))
    }

    fn binary(&mut self, instruction: &str, ty: &str) -> Out {
        let (a, b) = (self.load(0, ty), self.load(1, ty));
        Out::Vector(ty.into(), self.op(format!("{instruction} {ty} {a}, {b}")))
    }

    fn andnot(&mut self, ty: &str) -> Out {
        let (a, b) = (self.load(0, ty), self.load(1, ty));
        let inverted = self.op(format!("xor {ty} {a}, {}", same_lanes(ty, "-1")));
        Out::Vector(ty.into(), self.op(format!("and {ty} {inverted}, {b}")))
    }

    fn compare(&mut self, predicate: &str, ty: &str) -> Out {
        let (a, b) = (self.load(0, ty), self.load(1, ty));
        let (count, _) = element_of(ty);
        let holds = self.op(format!("icmp {predicate} {ty} {a}, {b}"));
        Out::Vector(ty.into(), self.op(format!("sext <{count} x i1> {holds} to {ty}")))
    }

    fn intrinsic(&mut self, name: &str, result: &str, ty: &str, count: usize) -> Out {
        let values: Vec<String> = (0..count).map(|index| self.load(index, ty)).collect();
        let arguments: Vec<(&str, &str)> = values.iter().map(|value| (ty, value.as_str())).collect();
        Out::Vector(result.into(), self.call(result, name, &arguments))
    }

    fn lane_intrinsic(&mut self, name: &str, ty: &str) -> Out {
        let (count, element) = element_of(ty);
        let suffix = format!("v{count}{element}");
        self.intrinsic(&format!("{name}.{suffix}"), ty, ty, 2)
    }

    fn splat(&mut self, ty: &str, scalar: &str) -> Out {
        let (count, element) = element_of(ty);
        let one = self.op(format!("insertelement {ty} poison, {element} {scalar}, i64 0"));
        Out::Vector(ty.into(), self.op(format!("shufflevector {ty} {one}, {ty} poison, <{count} x i32> zeroinitializer")))
    }

    fn build(&mut self, ty: &str, reversed: bool) -> Out {
        let (count, element) = element_of(ty);
        let mut vector = "poison".to_string();
        for lane in 0..count as usize {
            let argument = if reversed { self.args[count as usize - 1 - lane].clone() } else { self.args[lane].clone() };
            vector = self.op(format!("insertelement {ty} {vector}, {element} {argument}, i64 {lane}"));
        }
        Out::Vector(ty.into(), vector)
    }

    fn shift_lanes(&mut self, instruction: &str, ty: &str) -> Out {
        let (_, element) = element_of(ty);
        let width: i64 = element.trim_start_matches('i').parse().expect("an integer lane");
        let amount = self.imm & 0xff;
        if amount >= width {
            return Out::Vector(ty.into(), "zeroinitializer".into());
        }
        let a = self.load(0, ty);
        Out::Vector(ty.into(), self.op(format!("{instruction} {ty} {a}, {}", same_lanes(ty, &amount.to_string()))))
    }

    fn shuffle(&mut self, ty: &str, result: &str, second: Option<&str>, indices: impl Iterator<Item = i64>) -> Out {
        let a = self.load(0, ty);
        let b = second.map(str::to_string).unwrap_or_else(|| "poison".to_string());
        Out::Vector(result.into(), self.op(format!("shufflevector {ty} {a}, {ty} {b}, {}", shuffle_mask(indices))))
    }

    fn insert_half(&mut self) -> Out {
        let a = self.load(0, Q4);
        let b = self.load(1, Q2);
        let wide = self.op(format!("shufflevector {Q2} {b}, {Q2} poison, {}", shuffle_mask([0, 1, 0, 1].into_iter())));
        let mask = if self.imm & 1 == 0 { [4, 5, 2, 3] } else { [0, 1, 4, 5] };
        Out::Vector(Q4.into(), self.op(format!("shufflevector {Q4} {a}, {Q4} {wide}, {}", shuffle_mask(mask.into_iter()))))
    }

    fn extract(&mut self, ty: &str, lane: i64, result: Ty) -> Out {
        let (_, element) = element_of(ty);
        let a = self.load(0, ty);
        let picked = self.op(format!("extractelement {ty} {a}, i64 {lane}"));
        let wanted = value_type(result);
        if wanted == element {
            return Out::Scalar(result, picked);
        }
        Out::Scalar(result, self.op(format!("zext {element} {picked} to {wanted}")))
    }

    fn movemask(&mut self, ty: &str, as_integers: Option<&str>) -> Out {
        let (count, _) = element_of(ty);
        let mut a = self.load(0, ty);
        let mut compared = ty.to_string();
        if let Some(integers) = as_integers {
            a = self.op(format!("bitcast {ty} {a} to {integers}"));
            compared = integers.to_string();
        }
        let negative = self.op(format!("icmp slt {compared} {a}, zeroinitializer"));
        let word = self.op(format!("bitcast <{count} x i1> {negative} to i{count}"));
        if count == 32 {
            return Out::Scalar(Ty::Int(IntTy::I32), word);
        }
        Out::Scalar(Ty::Int(IntTy::I32), self.op(format!("zext i{count} {word} to i32")))
    }

    fn blendv(&mut self, ty: &str) -> Out {
        let (count, _) = element_of(ty);
        let (a, b, mask) = (self.load(0, ty), self.load(1, ty), self.load(2, ty));
        let chosen = self.op(format!("icmp slt {ty} {mask}, zeroinitializer"));
        Out::Vector(ty.into(), self.op(format!("select <{count} x i1> {chosen}, {ty} {b}, {ty} {a}")))
    }

    fn scalar_call(&mut self, name: &str, ty: Ty, arguments: &[(&str, usize)]) -> Out {
        let t = value_type(ty);
        let values: Vec<String> = arguments.iter().map(|&(_, index)| self.args[index].clone()).collect();
        let typed: Vec<(&str, &str)> = arguments.iter().zip(&values).map(|(&(ty, _), value)| (ty, value.as_str())).collect();
        Out::Scalar(ty, self.call(t, name, &typed))
    }
}

fn x86_body(name: &str, c: &mut Code) -> Result<Out> {
    let imm8 = c.imm & 0xff;
    Ok(match name {
        "_mm_prefetch" => {
            let (write, locality) = match c.imm & 7 {
                0 => (0, 0),
                1 => (0, 1),
                2 => (0, 2),
                3 => (0, 3),
                6 => (1, 2),
                7 => (1, 3),
                _ => return Ok(Out::Nothing),
            };
            let pointer = c.args[0].clone();
            c.call("void", "llvm.prefetch.p0", &[("ptr", &pointer), ("i32", &write.to_string()), ("i32", &locality.to_string()), ("i32", "1")]);
            Out::Nothing
        }
        "_mm_loadu_ps" => Out::Vector(PS4.into(), c.load(0, PS4)),
        "_mm_storeu_ps" | "_mm_storeu_si128" | "_mm256_storeu_pd" | "_mm256_storeu_si256" => {
            let ty = match name {
                "_mm_storeu_ps" => PS4,
                "_mm_storeu_si128" => Q2,
                "_mm256_storeu_pd" => PD4,
                _ => Q4,
            };
            let a = c.load(1, ty);
            c.store(0, ty, &a, 1);
            Out::Nothing
        }
        "_mm_load_si128" => {
            let pointer = c.args[0].clone();
            Out::Vector(Q2.into(), c.op(format!("load {Q2}, ptr {pointer}, align 16")))
        }
        "_mm_loadu_si128" | "_mm_lddqu_si128" => Out::Vector(Q2.into(), c.load(0, Q2)),
        "_mm_store_si128" => {
            let a = c.load(1, Q2);
            c.store(0, Q2, &a, 16);
            Out::Nothing
        }
        "_mm_storel_epi64" => {
            let a = c.load(1, Q2);
            let low = c.op(format!("extractelement {Q2} {a}, i64 0"));
            c.store(0, "i64", &low, 1);
            Out::Nothing
        }
        "_mm_setzero_si128" => Out::Vector(Q2.into(), "zeroinitializer".into()),
        "_mm256_setzero_si256" => Out::Vector(Q4.into(), "zeroinitializer".into()),
        "_mm_set1_epi8" => c.splat(V16, &c.args[0].clone()),
        "_mm_set1_epi16" => c.splat(W8, &c.args[0].clone()),
        "_mm_set1_epi32" => c.splat(D4, &c.args[0].clone()),
        "_mm_set1_epi64x" => c.splat(Q2, &c.args[0].clone()),
        "_mm256_set1_epi8" => c.splat(V32, &c.args[0].clone()),
        "_mm256_set1_epi16" => c.splat(W16, &c.args[0].clone()),
        "_mm256_set1_epi32" => c.splat(D8, &c.args[0].clone()),
        "_mm256_set1_epi64x" => c.splat(Q4, &c.args[0].clone()),
        "_mm256_set1_pd" => c.splat(PD4, &c.args[0].clone()),
        "_mm_set_epi64x" => c.build(Q2, true),
        "_mm_set_epi32" => c.build(D4, true),
        "_mm_setr_epi32" => c.build(D4, false),
        "_mm_set_epi8" => c.build(V16, true),
        "_mm_setr_epi8" => c.build(V16, false),
        "_mm256_set_epi64x" => c.build(Q4, true),
        "_mm256_set_epi32" => c.build(D8, true),
        "_mm256_setr_epi32" => c.build(D8, false),
        "_mm256_set_epi8" => c.build(V32, true),
        "_mm256_setr_epi8" => c.build(V32, false),
        "_mm_cvtsi32_si128" => {
            let a = c.args[0].clone();
            Out::Vector(D4.into(), c.op(format!("insertelement {D4} zeroinitializer, i32 {a}, i64 0")))
        }
        "_mm_cvtsi64_si128" => {
            let a = c.args[0].clone();
            Out::Vector(Q2.into(), c.op(format!("insertelement {Q2} zeroinitializer, i64 {a}, i64 0")))
        }
        "_mm_cvtsi128_si32" => c.extract(D4, 0, Ty::Int(IntTy::I32)),
        "_mm_cvtsi128_si64" => c.extract(Q2, 0, Ty::Int(IntTy::I64)),
        "_mm_and_si128" => c.binary("and", Q2),
        "_mm_or_si128" => c.binary("or", Q2),
        "_mm_xor_si128" => c.binary("xor", Q2),
        "_mm_andnot_si128" => c.andnot(Q2),
        "_mm256_and_si256" => c.binary("and", Q4),
        "_mm256_or_si256" => c.binary("or", Q4),
        "_mm256_xor_si256" => c.binary("xor", Q4),
        "_mm256_andnot_si256" => c.andnot(Q4),
        "_mm_add_epi8" => c.binary("add", V16),
        "_mm_add_epi16" => c.binary("add", W8),
        "_mm_add_epi32" => c.binary("add", D4),
        "_mm_add_epi64" => c.binary("add", Q2),
        "_mm_sub_epi8" => c.binary("sub", V16),
        "_mm256_add_epi8" => c.binary("add", V32),
        "_mm256_add_epi16" => c.binary("add", W16),
        "_mm256_add_epi32" => c.binary("add", D8),
        "_mm256_add_epi64" => c.binary("add", Q4),
        "_mm256_sub_epi8" => c.binary("sub", V32),
        "_mm256_mullo_epi16" => c.binary("mul", W16),
        "_mm256_add_pd" => c.binary("fadd", PD4),
        "_mm_min_epu8" => c.lane_intrinsic("llvm.umin", V16),
        "_mm_max_epu8" => c.lane_intrinsic("llvm.umax", V16),
        "_mm256_min_epu8" => c.lane_intrinsic("llvm.umin", V32),
        "_mm256_max_epu8" => c.lane_intrinsic("llvm.umax", V32),
        "_mm256_subs_epu8" => c.lane_intrinsic("llvm.usub.sat", V32),
        "_mm_cmpeq_epi8" => c.compare("eq", V16),
        "_mm256_cmpeq_epi8" => c.compare("eq", V32),
        "_mm256_cmpeq_epi16" => c.compare("eq", W16),
        "_mm256_cmpeq_epi32" => c.compare("eq", D8),
        "_mm256_cmpgt_epi8" => c.compare("sgt", V32),
        "_mm256_cmpgt_epi16" => c.compare("sgt", W16),
        "_mm_movemask_epi8" => c.movemask(V16, None),
        "_mm256_movemask_epi8" => c.movemask(V32, None),
        "_mm256_movemask_pd" => c.movemask(PD4, Some(Q4)),
        "_mm_slli_si128" => {
            if imm8 > 15 {
                return Ok(Out::Vector(V16.into(), "zeroinitializer".into()));
            }
            let a = c.load(0, V16);
            let mask = shuffle_mask((0..16).map(|lane| if lane < imm8 { lane } else { 16 + lane - imm8 }));
            Out::Vector(V16.into(), c.op(format!("shufflevector {V16} zeroinitializer, {V16} {a}, {mask}")))
        }
        "_mm_srli_si128" => {
            if imm8 > 15 {
                return Ok(Out::Vector(V16.into(), "zeroinitializer".into()));
            }
            c.shuffle(V16, V16, Some("zeroinitializer"), (0..16).map(|lane| lane + imm8))
        }
        "_mm_slli_epi16" => c.shift_lanes("shl", W8),
        "_mm_srli_epi16" => c.shift_lanes("lshr", W8),
        "_mm_slli_epi32" => c.shift_lanes("shl", D4),
        "_mm_srli_epi32" => c.shift_lanes("lshr", D4),
        "_mm_slli_epi64" => c.shift_lanes("shl", Q2),
        "_mm_srli_epi64" => c.shift_lanes("lshr", Q2),
        "_mm256_slli_epi16" => c.shift_lanes("shl", W16),
        "_mm256_srli_epi16" => c.shift_lanes("lshr", W16),
        "_mm256_slli_epi32" => c.shift_lanes("shl", D8),
        "_mm256_srli_epi32" => c.shift_lanes("lshr", D8),
        "_mm256_slli_epi64" => c.shift_lanes("shl", Q4),
        "_mm256_srli_epi64" => c.shift_lanes("lshr", Q4),
        "_mm_shuffle_epi32" => c.shuffle(D4, D4, None, (0..4).map(|lane| (imm8 >> (2 * lane)) & 3)),
        "_mm256_permute4x64_epi64" => c.shuffle(Q4, Q4, None, (0..4).map(|lane| (imm8 >> (2 * lane)) & 3)),
        "_mm_unpacklo_epi8" | "_mm_unpackhi_epi8" => {
            let base = if name == "_mm_unpacklo_epi8" { 0 } else { 8 };
            let b = c.load(1, V16);
            c.shuffle(V16, V16, Some(&b), (0..16).map(|lane| base + lane / 2 + (lane % 2) * 16))
        }
        "_mm_unpacklo_epi64" | "_mm_unpackhi_epi64" => {
            let base = if name == "_mm_unpacklo_epi64" { 0 } else { 1 };
            let b = c.load(1, Q2);
            c.shuffle(Q2, Q2, Some(&b), [base, base + 2].into_iter())
        }
        "_mm_extract_epi16" => c.extract(W8, c.imm & 7, Ty::Int(IntTy::I32)),
        "_mm_extract_epi32" => c.extract(D4, c.imm & 3, Ty::Int(IntTy::I32)),
        "_mm_extract_epi64" => c.extract(Q2, c.imm & 1, Ty::Int(IntTy::I64)),
        "_mm_alignr_epi8" => {
            if imm8 >= 32 {
                return Ok(Out::Vector(V16.into(), "zeroinitializer".into()));
            }
            let (a, b) = (c.load(0, V16), c.load(1, V16));
            let (first, second, start) = if imm8 >= 16 { (a, "zeroinitializer".to_string(), imm8 - 16) } else { (b, a, imm8) };
            let mask = shuffle_mask((0..16).map(|lane| lane + start));
            Out::Vector(V16.into(), c.op(format!("shufflevector {V16} {first}, {V16} {second}, {mask}")))
        }
        "_mm_blendv_epi8" => c.blendv(V16),
        "_mm256_blendv_epi8" => c.blendv(V32),
        "_mm_blend_epi16" => {
            let b = c.load(1, W8);
            c.shuffle(W8, W8, Some(&b), (0..8).map(|lane| if (imm8 >> lane) & 1 == 1 { 8 + lane } else { lane }))
        }
        "_mm_testz_si128" => {
            let (a, b) = (c.load(0, Q2), c.load(1, Q2));
            let both = c.op(format!("and {Q2} {a}, {b}"));
            let word = c.op(format!("bitcast {Q2} {both} to i128"));
            let zero = c.op(format!("icmp eq i128 {word}, 0"));
            Out::Scalar(Ty::Int(IntTy::I32), c.op(format!("zext i1 {zero} to i32")))
        }
        "_mm_sad_epu8" => c.intrinsic("llvm.x86.sse2.psad.bw", Q2, V16, 2),
        "_mm_madd_epi16" => c.intrinsic("llvm.x86.sse2.pmadd.wd", D4, W8, 2),
        "_mm_shuffle_epi8" => c.intrinsic("llvm.x86.ssse3.pshuf.b.128", V16, V16, 2),
        "_mm_maddubs_epi16" => c.intrinsic("llvm.x86.ssse3.pmadd.ub.sw.128", W8, V16, 2),
        "_mm256_madd_epi16" => c.intrinsic("llvm.x86.avx2.pmadd.wd", D8, W16, 2),
        "_mm256_maddubs_epi16" => c.intrinsic("llvm.x86.avx2.pmadd.ub.sw", W16, V32, 2),
        "_mm256_sad_epu8" => c.intrinsic("llvm.x86.avx2.psad.bw", Q4, V32, 2),
        "_mm256_shuffle_epi8" => c.intrinsic("llvm.x86.avx2.pshuf.b", V32, V32, 2),
        "_mm256_packus_epi16" => c.intrinsic("llvm.x86.avx2.packuswb", V32, W16, 2),
        "_mm256_permutevar8x32_epi32" => c.intrinsic("llvm.x86.avx2.permd", D8, D8, 2),
        "_mm_sha256rnds2_epu32" => c.intrinsic("llvm.x86.sha256rnds2", D4, D4, 3),
        "_mm_sha256msg1_epu32" => c.intrinsic("llvm.x86.sha256msg1", D4, D4, 2),
        "_mm_sha256msg2_epu32" => c.intrinsic("llvm.x86.sha256msg2", D4, D4, 2),
        "_mm_clmulepi64_si128" | "_mm256_clmulepi64_epi128" => {
            let (ty, function) = if name == "_mm_clmulepi64_si128" { (Q2, "llvm.x86.pclmulqdq") } else { (Q4, "llvm.x86.pclmulqdq.256") };
            let (a, b) = (c.load(0, ty), c.load(1, ty));
            let selector = immediate_byte(imm8).to_string();
            Out::Vector(ty.into(), c.call(ty, function, &[(ty, &a), (ty, &b), ("i8", &selector)]))
        }
        "_mm256_zeroupper" => {
            c.call("void", "llvm.x86.avx.vzeroupper", &[]);
            Out::Nothing
        }
        "_mm256_loadu_pd" => Out::Vector(PD4.into(), c.load(0, PD4)),
        "_mm256_loadu_si256" | "_mm256_lddqu_si256" => Out::Vector(Q4.into(), c.load(0, Q4)),
        "_mm256_min_pd" => {
            let (a, b) = (c.load(0, PD4), c.load(1, PD4));
            let less = c.op(format!("fcmp olt {PD4} {a}, {b}"));
            Out::Vector(PD4.into(), c.op(format!("select <4 x i1> {less}, {PD4} {a}, {PD4} {b}")))
        }
        "_mm256_cmp_pd" => {
            let (a, b) = (c.load(0, PD4), c.load(1, PD4));
            let predicate = (c.imm & 0x1f).to_string();
            Out::Vector(PD4.into(), c.call(PD4, "llvm.x86.avx.cmp.pd.256", &[(PD4, &a), (PD4, &b), ("i8", &predicate)]))
        }
        "_mm256_cvtps_pd" => {
            let a = c.load(0, PS4);
            Out::Vector(PD4.into(), c.op(format!("fpext {PS4} {a} to {PD4}")))
        }
        "_mm256_cvtpd_ps" => {
            let a = c.load(0, PD4);
            Out::Vector(PS4.into(), c.op(format!("fptrunc {PD4} {a} to {PS4}")))
        }
        "_mm256_set_m128i" => {
            let (high, low) = (c.load(0, Q2), c.load(1, Q2));
            Out::Vector(Q4.into(), c.op(format!("shufflevector {Q2} {low}, {Q2} {high}, {}", shuffle_mask(0..4))))
        }
        "_mm256_castsi128_si256" => c.shuffle(Q2, Q4, Some("zeroinitializer"), 0..4),
        "_mm256_castsi256_si128" => c.shuffle(Q4, Q2, None, 0..2),
        "_mm256_extracti128_si256" => {
            let start = (c.imm & 1) * 2;
            c.shuffle(Q4, Q2, None, start..start + 2)
        }
        "_mm256_insertf128_si256" | "_mm256_inserti128_si256" => c.insert_half(),
        "_mm256_broadcastsi128_si256" => c.shuffle(Q2, Q4, None, [0, 1, 0, 1].into_iter()),
        "_mm256_mulhi_epu16" => {
            let (a, b) = (c.load(0, W16), c.load(1, W16));
            let wide = "<16 x i32>";
            let (wa, wb) = (c.op(format!("zext {W16} {a} to {wide}")), c.op(format!("zext {W16} {b} to {wide}")));
            let product = c.op(format!("mul {wide} {wa}, {wb}"));
            let high = c.op(format!("lshr {wide} {product}, {}", same_lanes(wide, "16")));
            Out::Vector(W16.into(), c.op(format!("trunc {wide} {high} to {W16}")))
        }
        "_mm256_i32gather_epi32" => {
            let scale = c.imm;
            if !matches!(scale, 1 | 2 | 4 | 8) {
                return Err(format!("_mm256_i32gather_epi32's scale is {scale}, not 1, 2, 4 or 8"));
            }
            let base = c.args[0].clone();
            let offsets = c.load(1, D8);
            let all = same_lanes(D8, "-1");
            Out::Vector(
                D8.into(),
                c.call(D8, "llvm.x86.avx2.gather.d.d.256", &[(D8, "zeroinitializer"), ("ptr", &base), (D8, &offsets), (D8, &all), ("i8", &scale.to_string())]),
            )
        }
        "_bzhi_u32" => c.scalar_call("llvm.x86.bmi.bzhi.32", Ty::Int(IntTy::U32), &[("i32", 0), ("i32", 1)]),
        "_bzhi_u64" => {
            let index = c.args[1].clone();
            c.args[1] = c.op(format!("zext i32 {index} to i64"));
            c.scalar_call("llvm.x86.bmi.bzhi.64", Ty::Int(IntTy::U64), &[("i64", 0), ("i64", 1)])
        }
        "_pdep_u32" => c.scalar_call("llvm.x86.bmi.pdep.32", Ty::Int(IntTy::U32), &[("i32", 0), ("i32", 1)]),
        "_pdep_u64" => c.scalar_call("llvm.x86.bmi.pdep.64", Ty::Int(IntTy::U64), &[("i64", 0), ("i64", 1)]),
        "_pext_u32" => c.scalar_call("llvm.x86.bmi.pext.32", Ty::Int(IntTy::U32), &[("i32", 0), ("i32", 1)]),
        "_pext_u64" => c.scalar_call("llvm.x86.bmi.pext.64", Ty::Int(IntTy::U64), &[("i64", 0), ("i64", 1)]),
        _ => return Err(format!("no lowering for {name}")),
    })
}

fn arm_body(name: &str, c: &mut Code) -> Result<Out> {
    const V8: &str = "<8 x i8>";
    const W4: &str = "<4 x i16>";
    const D2: &str = "<2 x i32>";
    const F32X2: &str = "<2 x float>";
    const F64X2: &str = "<2 x double>";
    Ok(match name {
        "vld1_u8" | "vld1_u16" => Out::Vector(V8.into(), c.load(0, V8)),
        "vst1_u8" | "vst1_u16" => {
            let a = c.load(1, V8);
            c.store(0, V8, &a, 1);
            Out::Nothing
        }
        "vld1_f32" => Out::Vector(F32X2.into(), c.load(0, F32X2)),
        "vld1q_f64" => Out::Vector(F64X2.into(), c.load(0, F64X2)),
        "vst1_f32" | "vst1q_f64" => {
            let ty = if name == "vst1_f32" { F32X2 } else { F64X2 };
            let a = c.load(1, ty);
            c.store(0, ty, &a, 1);
            Out::Nothing
        }
        "vld1q_dup_u8" => {
            let s = c.load(0, "i8");
            c.splat(V16, &s)
        }
        "vld1q_dup_u16" => {
            let s = c.load(0, "i16");
            c.splat(W8, &s)
        }
        "vld1q_dup_u32" => {
            let s = c.load(0, "i32");
            c.splat(D4, &s)
        }
        "vld1q_dup_u64" => {
            let s = c.load(0, "i64");
            c.splat(Q2, &s)
        }
        "vld1q_u8_x2" => {
            let lo = c.load_at(0, 0, V16);
            let hi = c.load_at(0, 16, V16);
            Out::Pair(V16.into(), lo, hi, 16)
        }
        "vst1q_u8_x2" => {
            let lo = c.load_at(1, 0, V16);
            let hi = c.load_at(1, 16, V16);
            let dst = c.args[0].clone();
            c.lines.push(format!("store {V16} {lo}, ptr {dst}, align 1"));
            let dst_hi = c.op(format!("getelementptr inbounds i8, ptr {dst}, i64 16"));
            c.lines.push(format!("store {V16} {hi}, ptr {dst_hi}, align 1"));
            Out::Nothing
        }
        "vdupq_n_f64" => c.splat(F64X2, &c.args[0].clone()),
        "vcvt_f64_f32" => {
            let a = c.load(0, F32X2);
            Out::Vector(F64X2.into(), c.op(format!("fpext {F32X2} {a} to {F64X2}")))
        }
        "vcvt_f32_f64" => {
            let a = c.load(0, F64X2);
            Out::Vector(F32X2.into(), c.op(format!("fptrunc {F64X2} {a} to {F32X2}")))
        }
        "vaddq_f64" => c.binary("fadd", F64X2),
        "vcltq_f64" => {
            let (a, b) = (c.load(0, F64X2), c.load(1, F64X2));
            let lt = c.op(format!("fcmp olt {F64X2} {a}, {b}"));
            Out::Vector(Q2.into(), c.op(format!("sext <2 x i1> {lt} to {Q2}")))
        }
        "vminq_f64" => c.intrinsic("llvm.minimum.v2f64", F64X2, F64X2, 2),
        "vmaxq_f32" => c.intrinsic("llvm.maximum.v4f32", PS4, PS4, 2),
        "vminq_f32" => c.intrinsic("llvm.minimum.v4f32", PS4, PS4, 2),
        "vld1q_u8" | "vld1q_u16" | "vld1q_u32" | "vld1q_u64" => Out::Vector(V16.into(), c.load(0, V16)),
        "vst1q_u8" | "vst1q_u16" | "vst1q_u32" | "vst1q_u64" => {
            let a = c.load(1, V16);
            c.store(0, V16, &a, 1);
            Out::Nothing
        }
        "vdup_n_u8" => c.splat(V8, &c.args[0].clone()),
        "vdupq_n_u8" | "vdupq_n_s8" => c.splat(V16, &c.args[0].clone()),
        "vdupq_n_u16" => c.splat(W8, &c.args[0].clone()),
        "vdupq_n_u32" => c.splat(D4, &c.args[0].clone()),
        "vdupq_n_u64" => c.splat(Q2, &c.args[0].clone()),
        "vceq_u8" => c.compare("eq", V8),
        "vceqq_u8" => c.compare("eq", V16),
        "vceqq_u16" => c.compare("eq", W8),
        "vceqq_u32" => c.compare("eq", D4),
        "vceqq_u64" => c.compare("eq", Q2),
        "vceqzq_u8" => {
            let a = c.load(0, V16);
            let eq = c.op(format!("icmp eq {V16} {a}, zeroinitializer"));
            Out::Vector(V16.into(), c.op(format!("sext <16 x i1> {eq} to {V16}")))
        }
        "vcltz_s8" => {
            let a = c.load(0, V8);
            let lt = c.op(format!("icmp slt {V8} {a}, zeroinitializer"));
            Out::Vector(V8.into(), c.op(format!("sext <8 x i1> {lt} to {V8}")))
        }
        "vcgez_s8" => {
            let a = c.load(0, V8);
            let ge = c.op(format!("icmp sge {V8} {a}, zeroinitializer"));
            Out::Vector(V8.into(), c.op(format!("sext <8 x i1> {ge} to {V8}")))
        }
        "vcgtzq_s8" => {
            let a = c.load(0, V16);
            let gt = c.op(format!("icmp sgt {V16} {a}, zeroinitializer"));
            Out::Vector(V16.into(), c.op(format!("sext <16 x i1> {gt} to {V16}")))
        }
        "vcgtq_u8" => c.compare("ugt", V16),
        "vcgtq_u16" => c.compare("ugt", W8),
        "vcgtq_u64" => c.compare("ugt", Q2),
        "vcleq_u8" => c.compare("ule", V16),
        "vcltq_u8" => c.compare("ult", V16),
        "vcltq_u16" => c.compare("ult", W8),
        "vcltq_u32" => c.compare("ult", D4),
        "vcltq_u64" => c.compare("ult", Q2),
        "vcltq_s8" => c.compare("slt", V16),
        "vcltq_s16" => c.compare("slt", W8),
        "vcltq_s32" => c.compare("slt", D4),
        "vcltq_s64" => c.compare("slt", Q2),
        "vandq_u8" => c.binary("and", V16),
        "vorr_u8" => c.binary("or", V8),
        "vorr_u32" => c.binary("or", D2),
        "vorrq_u8" => c.binary("or", V16),
        "veorq_u8" => c.binary("xor", V16),
        "vandq_u64" => c.binary("and", Q2),
        "vorrq_u64" => c.binary("or", Q2),
        "veorq_u64" => c.binary("xor", Q2),
        "vbicq_u8" => {
            let (a, b) = (c.load(0, V16), c.load(1, V16));
            let inverted = c.op(format!("xor {V16} {b}, {}", same_lanes(V16, "-1")));
            Out::Vector(V16.into(), c.op(format!("and {V16} {a}, {inverted}")))
        }
        "vmvnq_u8" => {
            let a = c.load(0, V16);
            Out::Vector(V16.into(), c.op(format!("xor {V16} {a}, {}", same_lanes(V16, "-1"))))
        }
        "vtst_u8" => {
            let (a, b) = (c.load(0, V16), c.load(1, V16));
            let and = c.op(format!("and {V16} {a}, {b}"));
            let nz = c.op(format!("icmp ne {V16} {and}, zeroinitializer"));
            Out::Vector(V16.into(), c.op(format!("sext <16 x i1> {nz} to {V16}")))
        }
        "vbslq_u8" => {
            let (mask, a, b) = (c.load(0, V16), c.load(1, V16), c.load(2, V16));
            let diff = c.op(format!("xor {V16} {a}, {b}"));
            let selected = c.op(format!("and {V16} {mask}, {diff}"));
            Out::Vector(V16.into(), c.op(format!("xor {V16} {b}, {selected}")))
        }
        "vbslq_u32" => {
            let (mask, a, b) = (c.load(0, D4), c.load(1, D4), c.load(2, D4));
            let diff = c.op(format!("xor {D4} {a}, {b}"));
            let selected = c.op(format!("and {D4} {mask}, {diff}"));
            Out::Vector(D4.into(), c.op(format!("xor {D4} {b}, {selected}")))
        }
        "vaddq_u8" => c.binary("add", V16),
        "vaddq_u16" => c.binary("add", W8),
        "vsubq_u8" => c.binary("sub", V16),
        "vsubq_u16" => c.binary("sub", W8),
        "vsubq_u32" => c.binary("sub", D4),
        "vsubq_u64" => c.binary("sub", Q2),
        "vaddq_u32" => c.binary("add", D4),
        "vaddq_u64" => c.binary("add", Q2),
        "vmulq_s16" => c.binary("mul", W8),
        "vmulq_s32" => c.binary("mul", D4),
        "vmaxq_u8" => c.lane_intrinsic("llvm.umax", V16),
        "vmaxq_u16" => c.lane_intrinsic("llvm.umax", W8),
        "vmaxq_u32" => c.lane_intrinsic("llvm.umax", D4),
        "vminq_u8" => c.lane_intrinsic("llvm.umin", V16),
        "vminq_u16" => c.lane_intrinsic("llvm.umin", W8),
        "vminq_u32" => c.lane_intrinsic("llvm.umin", D4),
        "vmaxq_s8" => c.lane_intrinsic("llvm.smax", V16),
        "vmaxq_s16" => c.lane_intrinsic("llvm.smax", W8),
        "vmaxq_s32" => c.lane_intrinsic("llvm.smax", D4),
        "vminq_s8" => c.lane_intrinsic("llvm.smin", V16),
        "vminq_s16" => c.lane_intrinsic("llvm.smin", W8),
        "vminq_s32" => c.lane_intrinsic("llvm.smin", D4),
        "vqaddq_u8" => c.lane_intrinsic("llvm.uadd.sat", V16),
        "vqaddq_u16" => c.lane_intrinsic("llvm.uadd.sat", W8),
        "vqaddq_u32" => c.lane_intrinsic("llvm.uadd.sat", D4),
        "vqsubq_u8" => c.lane_intrinsic("llvm.usub.sat", V16),
        "vqsubq_u16" => c.lane_intrinsic("llvm.usub.sat", W8),
        "vqsubq_u32" => c.lane_intrinsic("llvm.usub.sat", D4),
        "vqaddq_s8" => c.lane_intrinsic("llvm.sadd.sat", V16),
        "vqaddq_s16" => c.lane_intrinsic("llvm.sadd.sat", W8),
        "vqaddq_s32" => c.lane_intrinsic("llvm.sadd.sat", D4),
        "vqsubq_s8" => c.lane_intrinsic("llvm.ssub.sat", V16),
        "vqsubq_s16" => c.lane_intrinsic("llvm.ssub.sat", W8),
        "vqsubq_s32" => c.lane_intrinsic("llvm.ssub.sat", D4),
        "vaddw_u8" => {
            let a = c.load(0, W8);
            let b = c.load(1, V8);
            let wide = c.op(format!("zext {V8} {b} to {W8}"));
            Out::Vector(W8.into(), c.op(format!("add {W8} {a}, {wide}")))
        }
        "vmovl_u8" => {
            let b = c.load(0, V8);
            Out::Vector(W8.into(), c.op(format!("zext {V8} {b} to {W8}")))
        }
        "vmlal_u16" => {
            let a = c.load(0, D4);
            let b = c.load(1, W4);
            let rhs = c.load(2, W4);
            let wb = c.op(format!("zext {W4} {b} to {D4}"));
            let wc = c.op(format!("zext {W4} {rhs} to {D4}"));
            let prod = c.op(format!("mul {D4} {wb}, {wc}"));
            Out::Vector(D4.into(), c.op(format!("add {D4} {a}, {prod}")))
        }
        "vmla_n_s32" | "vmlaq_n_s32" | "vmlaq_n_s16" => {
            let ty = match name {
                "vmla_n_s32" => D2,
                "vmlaq_n_s32" => D4,
                _ => W8,
            };
            let a = c.load(0, ty);
            let b = c.load(1, ty);
            let scalar = c.args[2].clone();
            let rhs = c.splat_val(ty, &scalar);
            let prod = c.op(format!("mul {ty} {b}, {rhs}"));
            Out::Vector(ty.into(), c.op(format!("add {ty} {a}, {prod}")))
        }
        "vqdmulh_n_s32" | "vqdmulhq_n_s32" | "vqdmulhq_n_s16" => {
            let (ty, intr) = match name {
                "vqdmulh_n_s32" => (D2, "llvm.aarch64.neon.sqdmulh.v2i32"),
                "vqdmulhq_n_s32" => (D4, "llvm.aarch64.neon.sqdmulh.v4i32"),
                _ => (W8, "llvm.aarch64.neon.sqdmulh.v8i16"),
            };
            let a = c.load(0, ty);
            let scalar = c.args[1].clone();
            let b = c.splat_val(ty, &scalar);
            Out::Vector(ty.into(), c.call(ty, intr, &[(ty, &a), (ty, &b)]))
        }
        "vaddlv_u8" => {
            let a = c.load(0, V8);
            let wide = c.op(format!("zext {V8} {a} to {W8}"));
            Out::Scalar(Ty::Int(IntTy::U16), c.call("i16", "llvm.vector.reduce.add.v8i16", &[(W8, &wide)]))
        }
        "vaddvq_u32" => {
            let a = c.load(0, D4);
            Out::Scalar(Ty::Int(IntTy::U32), c.call("i32", "llvm.vector.reduce.add.v4i32", &[(D4, &a)]))
        }
        "vmaxvq_u8" | "vminvq_u8" => {
            let a = c.load(0, V16);
            let function = if name == "vmaxvq_u8" { "llvm.vector.reduce.umax.v16i8" } else { "llvm.vector.reduce.umin.v16i8" };
            Out::Scalar(Ty::Int(IntTy::U8), c.call("i8", function, &[(V16, &a)]))
        }
        "vmaxvq_u16" => {
            let a = c.load(0, W8);
            Out::Scalar(Ty::Int(IntTy::U16), c.call("i16", "llvm.vector.reduce.umax.v8i16", &[(W8, &a)]))
        }
        "vpaddlq_u8" => c.intrinsic("llvm.aarch64.neon.uaddlp.v8i16.v16i8", W8, V16, 1),
        "vpadalq_u8" => {
            let a = c.load(0, W8);
            let b = c.load(1, V16);
            let wide = c.call(W8, "llvm.aarch64.neon.uaddlp.v8i16.v16i8", &[(V16, &b)]);
            Out::Vector(W8.into(), c.op(format!("add {W8} {a}, {wide}")))
        }
        "vpadalq_u16" => {
            let a = c.load(0, D4);
            let b = c.load(1, W8);
            let wide = c.call(D4, "llvm.aarch64.neon.uaddlp.v4i32.v8i16", &[(W8, &b)]);
            Out::Vector(D4.into(), c.op(format!("add {D4} {a}, {wide}")))
        }
        "vpadd_u32" => c.intrinsic("llvm.aarch64.neon.addp.v2i32", D2, D2, 2),
        "vpmax_u32" => c.intrinsic("llvm.aarch64.neon.umaxp.v2i32", D2, D2, 2),
        "vpmin_u8" => c.intrinsic("llvm.aarch64.neon.uminp.v8i8", V8, V8, 2),
        "vpmaxq_u8" => c.intrinsic("llvm.aarch64.neon.umaxp.v16i8", V16, V16, 2),
        "vpaddq_u8" => c.intrinsic("llvm.aarch64.neon.addp.v16i8", V16, V16, 2),
        "vrhaddq_u8" => c.intrinsic("llvm.aarch64.neon.urhadd.v16i8", V16, V16, 2),
        "vrev16q_u8" => c.shuffle(V16, V16, None, [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14].into_iter()),
        "vrev32q_u8" => c.shuffle(V16, V16, None, [3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12].into_iter()),
        "vrev64q_u8" => c.shuffle(V16, V16, None, [7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8].into_iter()),
        "vqtbl1q_u8" => c.intrinsic("llvm.aarch64.neon.tbl1.v16i8", V16, V16, 2),
        "vtbl2_u8" => {
            // `uint8x8x2_t` is 16 contiguous bytes (t.0 ++ t.1), matching a 16-byte TBL1 table.
            let table = c.load(0, V16);
            let idx = c.load(1, V8);
            Out::Vector(V8.into(), c.call(V8, "llvm.aarch64.neon.tbl1.v8i8", &[(V16, &table), (V8, &idx)]))
        }
        "vqtbl2q_u8" => {
            let t0 = c.load_at(0, 0, V16);
            let t1 = c.load_at(0, 16, V16);
            let idx = c.load(1, V16);
            Out::Vector(V16.into(), c.call(V16, "llvm.aarch64.neon.tbl2.v16i8", &[(V16, &t0), (V16, &t1), (V16, &idx)]))
        }
        "vshrn_n_u16" => {
            let amount = c.imm;
            if !(1..=8).contains(&amount) {
                return Err(format!("vshrn_n_u16 shifts by {amount}, not 1 to 8"));
            }
            let a = c.load(0, W8);
            let shifted = c.op(format!("lshr {W8} {a}, {}", same_lanes(W8, &amount.to_string())));
            Out::Vector(V8.into(), c.op(format!("trunc {W8} {shifted} to {V8}")))
        }
        "vshll_n_u16" => {
            let a = c.load(0, W4);
            let wide = c.op(format!("zext {W4} {a} to {D4}"));
            let shift = c.imm.clamp(0, 31);
            if shift == 0 {
                Out::Vector(D4.into(), wide)
            } else {
                Out::Vector(D4.into(), c.op(format!("shl {D4} {wide}, {}", same_lanes(D4, &shift.to_string()))))
            }
        }
        "vshr_n_u32" => {
            let a = c.load(0, D2);
            if c.imm <= 0 {
                Out::Vector(D2.into(), a)
            } else if c.imm >= 32 {
                Out::Vector(D2.into(), "zeroinitializer".into())
            } else {
                Out::Vector(D2.into(), c.op(format!("lshr {D2} {a}, {}", same_lanes(D2, &c.imm.to_string()))))
            }
        }
        "vshrq_n_u8" | "vshlq_n_u8" | "vshrq_n_u16" | "vshlq_n_u16" | "vshrq_n_u32" | "vshlq_n_u32" | "vshrq_n_u64" | "vshlq_n_u64" => {
            let (ty, width) = if name.ends_with("u8") {
                (V16, 8)
            } else if name.ends_with("u16") {
                (W8, 16)
            } else if name.ends_with("u32") {
                (D4, 32)
            } else {
                (Q2, 64)
            };
            let right = name.starts_with("vshr");
            let amount = c.imm;
            let allowed = if right { 1..=width } else { 0..=width - 1 };
            if !allowed.contains(&amount) {
                return Err(format!("{name} shifts by {amount}"));
            }
            if amount == width {
                return Ok(Out::Vector(ty.into(), "zeroinitializer".into()));
            }
            let a = c.load(0, ty);
            let instruction = if right { "lshr" } else { "shl" };
            Out::Vector(ty.into(), c.op(format!("{instruction} {ty} {a}, {}", same_lanes(ty, &amount.to_string()))))
        }
        name if name.starts_with("vreinterpretq_") => Out::Vector(V16.into(), c.load(0, V16)),
        name if name.starts_with("vreinterpret_") => Out::Vector(V8.into(), c.load(0, V8)),
        "vgetq_lane_u8" => c.extract(V16, c.imm & 15, Ty::Int(IntTy::U8)),
        "vgetq_lane_u16" => c.extract(W8, c.imm & 7, Ty::Int(IntTy::U16)),
        "vgetq_lane_u32" => c.extract(D4, c.imm & 3, Ty::Int(IntTy::U32)),
        "vgetq_lane_u64" => c.extract(Q2, c.imm & 1, Ty::Int(IntTy::U64)),
        "vget_lane_u32" => {
            let v = c.load(0, D2);
            let lane = c.args[1].clone();
            let idx = c.op(format!("and i32 {lane}, 1"));
            Out::Scalar(Ty::Int(IntTy::U32), c.op(format!("extractelement {D2} {v}, i32 {idx}")))
        }
        "vget_lane_u64" => c.extract("<1 x i64>", 0, Ty::Int(IntTy::U64)),
        "vsetq_lane_u32" => {
            let val = c.args[0].clone();
            let v = c.load(1, D4);
            if (0..4).contains(&c.imm) {
                Out::Vector(D4.into(), c.op(format!("insertelement {D4} {v}, i32 {val}, i64 {}", c.imm)))
            } else {
                Out::Vector(D4.into(), v)
            }
        }
        "vget_low_u8" => c.shuffle(V16, V8, None, 0..8),
        "vget_high_u8" => c.shuffle(V16, V8, None, 8..16),
        "vget_low_u16" => c.shuffle(W8, W4, None, 0..4),
        "vget_high_u16" => c.shuffle(W8, W4, None, 4..8),
        "vget_low_u32" => c.shuffle(D4, D2, None, 0..2),
        "vget_high_u32" => c.shuffle(D4, D2, None, 2..4),
        "vuzp1_u8" => {
            let b = c.load(1, V8);
            c.shuffle(V8, V8, Some(&b), [0, 2, 4, 6, 8, 10, 12, 14].into_iter())
        }
        "vuzp_u8" => {
            let (a, b) = (c.load(0, V8), c.load(1, V8));
            let even = c.op(format!("shufflevector {V8} {a}, {V8} {b}, {}", shuffle_mask([0, 2, 4, 6, 8, 10, 12, 14].into_iter())));
            let odd = c.op(format!("shufflevector {V8} {a}, {V8} {b}, {}", shuffle_mask([1, 3, 5, 7, 9, 11, 13, 15].into_iter())));
            Out::Pair(V8.into(), even, odd, 8)
        }
        "vuzp1q_u8" => {
            let b = c.load(1, V16);
            c.shuffle(V16, V16, Some(&b), (0..16).map(|i| i * 2))
        }
        "vuzp2q_u8" => {
            let b = c.load(1, V16);
            c.shuffle(V16, V16, Some(&b), (0..16).map(|i| i * 2 + 1))
        }
        "vuzpq_u8" => {
            let (a, b) = (c.load(0, V16), c.load(1, V16));
            let even = c.op(format!("shufflevector {V16} {a}, {V16} {b}, {}", shuffle_mask((0..16).map(|i| i * 2))));
            let odd = c.op(format!("shufflevector {V16} {a}, {V16} {b}, {}", shuffle_mask((0..16).map(|i| i * 2 + 1))));
            Out::Pair(V16.into(), even, odd, 16)
        }
        "vzip1q_u8" => {
            let b = c.load(1, V16);
            c.shuffle(V16, V16, Some(&b), [0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23].into_iter())
        }
        "vzip2q_u8" => {
            let b = c.load(1, V16);
            c.shuffle(V16, V16, Some(&b), [8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31].into_iter())
        }
        "vzipq_u8" => {
            let (a, b) = (c.load(0, V16), c.load(1, V16));
            let lo = c.op(format!("shufflevector {V16} {a}, {V16} {b}, {}", shuffle_mask([0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23].into_iter())));
            let hi = c.op(format!("shufflevector {V16} {a}, {V16} {b}, {}", shuffle_mask([8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31].into_iter())));
            Out::Pair(V16.into(), lo, hi, 16)
        }
        "vzip1q_u16" => {
            let b = c.load(1, W8);
            c.shuffle(W8, W8, Some(&b), [0, 8, 1, 9, 2, 10, 3, 11].into_iter())
        }
        "vzip2q_u16" => {
            let b = c.load(1, W8);
            c.shuffle(W8, W8, Some(&b), [4, 12, 5, 13, 6, 14, 7, 15].into_iter())
        }
        "vzipq_u16" => {
            let (a, b) = (c.load(0, W8), c.load(1, W8));
            let lo = c.op(format!("shufflevector {W8} {a}, {W8} {b}, {}", shuffle_mask([0, 8, 1, 9, 2, 10, 3, 11].into_iter())));
            let hi = c.op(format!("shufflevector {W8} {a}, {W8} {b}, {}", shuffle_mask([4, 12, 5, 13, 6, 14, 7, 15].into_iter())));
            Out::Pair(W8.into(), lo, hi, 16)
        }
        "vzip1q_u32" | "vzip2q_u32" => {
            let start = if name == "vzip1q_u32" { 0 } else { 2 };
            let b = c.load(1, D4);
            c.shuffle(D4, D4, Some(&b), [0, 4, 1, 5].into_iter().map(|i| i + start))
        }
        "vzipq_u32" => {
            let (a, b) = (c.load(0, D4), c.load(1, D4));
            let lo = c.op(format!("shufflevector {D4} {a}, {D4} {b}, {}", shuffle_mask([0, 4, 1, 5].into_iter())));
            let hi = c.op(format!("shufflevector {D4} {a}, {D4} {b}, {}", shuffle_mask([2, 6, 3, 7].into_iter())));
            Out::Pair(D4.into(), lo, hi, 16)
        }
        "vextq_u8" => {
            let start = c.imm & 15;
            let b = c.load(1, V16);
            c.shuffle(V16, V16, Some(&b), (0..16).map(|lane| lane + start))
        }
        "vmull_p64" | "vmull_high_p64" => {
            let (a, b) = if name == "vmull_p64" {
                (c.args[0].clone(), c.args[1].clone())
            } else {
                let (a, b) = (c.load(0, Q2), c.load(1, Q2));
                (c.op(format!("extractelement {Q2} {a}, i64 1")), c.op(format!("extractelement {Q2} {b}, i64 1")))
            };
            let bytes = c.call(V16, "llvm.aarch64.neon.pmull64", &[("i64", &a), ("i64", &b)]);
            Out::Scalar(Ty::Int(IntTy::U128), c.op(format!("bitcast {V16} {bytes} to i128")))
        }
        "vaesdq_u8" => c.intrinsic("llvm.aarch64.crypto.aesd", V16, V16, 2),
        "vaesimcq_u8" => c.intrinsic("llvm.aarch64.crypto.aesimc", V16, V16, 1),
        "vaeseq_u8" => c.intrinsic("llvm.aarch64.crypto.aese", V16, V16, 2),
        "vaesmcq_u8" => c.intrinsic("llvm.aarch64.crypto.aesmc", V16, V16, 1),
        "__crc32b" | "__crc32h" | "__crc32w" | "__crc32cb" | "__crc32ch" | "__crc32cw" => {
            let castagnoli = name.starts_with("__crc32c");
            let size = name.chars().last().unwrap_or('b');
            let width = match size {
                'b' => 8,
                'h' => 16,
                _ => 32,
            };
            let data = c.args[1].clone();
            if width < 32 {
                c.args[1] = c.op(format!("zext i{width} {data} to i32"));
            }
            let function = format!("llvm.aarch64.crc32{}{size}", if castagnoli { "c" } else { "" });
            c.scalar_call(&function, Ty::Int(IntTy::U32), &[("i32", 0), ("i32", 1)])
        }
        "__crc32d" => c.scalar_call("llvm.aarch64.crc32x", Ty::Int(IntTy::U32), &[("i32", 0), ("i64", 1)]),
        "__crc32cd" => c.scalar_call("llvm.aarch64.crc32cx", Ty::Int(IntTy::U32), &[("i32", 0), ("i64", 1)]),
        _ => return Err(format!("no lowering for {name}")),
    })
}

fn body(row: &Row, c: &mut Code) -> Result<Out> {
    match row.isa {
        Isa::X86 => x86_body(row.name, c),
        Isa::Arm => arm_body(row.name, c),
    }
}

fn parameter_type(kind: char) -> &'static str {
    match kind {
        'b' => "i8",
        'h' => "i16",
        'w' => "i32",
        'q' => "i64",
        'd' => "double",
        _ => "ptr",
    }
}

impl FunctionEmitter<'_, '_, '_> {
    pub(super) fn arch_call(&mut self, target: Local, callee: &FunctionRef, arguments: &[Operand]) -> Result<bool> {
        let FunctionRef::Function(id, generics) = callee else { return Ok(false) };
        if self.module.target == Target::X86_64 && *id == cpuid_id() {
            self.cpuid(target, arguments)?;
            return Ok(true);
        }
        if self.module.target == Target::X86_64 && *id == xgetbv_id() {
            self.xgetbv(target, arguments)?;
            return Ok(true);
        }
        if self.module.target == Target::Aarch64 && *id == getauxval_id() {
            self.getauxval(target, arguments)?;
            return Ok(true);
        }
        let Some(&(index, declared)) = rows_by_id().get(id) else { return Ok(false) };
        let row = &ROWS[index];
        let native = matches!((row.isa, self.module.target), (Isa::X86, Target::X86_64) | (Isa::Arm, Target::Aarch64));
        let enabled = row.needs.is_empty() || (native && self.module.features.has_all(self.feature_set, row.needs));
        if !enabled && !declared {
            if native {
                let missing_features: Vec<&'static str> = row
                    .needs
                    .iter()
                    .copied()
                    .filter(|need| !self.module.features.has(self.feature_set, need))
                    .collect();
                if !missing_features.is_empty() {
                    let caller_id = self.module.instance_key(self.instance).0;
                    let caller_path = self
                        .module
                        .program
                        .functions
                        .get(&caller_id)
                        .map(|(name, _)| name.clone())
                        .unwrap_or_else(|| format!("{caller_id:#x}"));
                    let [first, second, third] = module_of(row.isa);
                    let intrinsic_path = format!("{first}::{second}::{third}::{}", row.name);
                    self.module.record_intrinsic_fallback(IntrinsicFallback {
                        caller_path,
                        intrinsic_path,
                        missing_features,
                    });
                }
            }
            return Ok(false);
        }
        if !native && !row.needs.is_empty() {
            self.line("call void @rattle_unsupported()");
            self.terminate("unreachable");
            return Ok(true);
        }
        let operands = row.params.chars().filter(|kind| *kind != 'I').count();
        let generic_immediate = operands < row.params.len() && arguments.len() == operands;
        if row.params.len() != arguments.len() && !generic_immediate {
            return Err(format!("{} takes {} arguments, not {}", row.name, row.params.len(), arguments.len()));
        }
        let mut args = Vec::new();
        let mut imm = 0;
        if generic_immediate {
            imm = self.generic_immediate(row, generics)?;
        }
        let mut given = arguments.iter();
        for kind in row.params.chars() {
            if generic_immediate && kind == 'I' {
                args.push(String::new());
                continue;
            }
            let operand = given.next().ok_or_else(|| format!("{} lacks an argument", row.name))?;
            args.push(match kind {
                'v' => match self.operand(operand)? {
                    Value::Memory(_, pointer) => pointer,
                    other => return Err(format!("{}'s vector argument is {other:?}", row.name)),
                },
                'p' => self.pointer_operand(operand)?,
                'I' => {
                    let bits = self.constant_of(operand).ok_or_else(|| format!("{}'s immediate is not a constant", row.name))?;
                    imm = bits as u32 as i32 as i64;
                    String::new()
                }
                'd' => self.scalar_operand(operand)?.1,
                kind => {
                    let width = parameter_type(kind).trim_start_matches('i').parse().unwrap_or(64);
                    self.integer_operand(operand, width)?
                }
            });
        }
        if enabled {
            let prefix = format!("{}.", &self.fresh()[1..]);
            let mut code = Code { prefix, next: 0, lines: Vec::new(), declares: Vec::new(), args, imm };
            let out = body(row, &mut code)?;
            for line in &code.declares {
                self.module.declare(line);
            }
            for line in &code.lines {
                self.line(line);
            }
            return self.arch_result(target, out);
        }
        self.arch_helper_call(target, row, imm, args)
    }

    /// The immediate of an intrinsic that takes it as Rust's `const IMM8: i32`, which
    /// `#[rustc_legacy_const_generics]` makes of a trailing argument too: the one constant among
    /// the callee's generic arguments.
    fn generic_immediate(&mut self, row: &Row, generics: &[GenericArg]) -> Result<i64> {
        let mut constants = Vec::new();
        for argument in self.known_arguments(generics)? {
            if let Ok(value) = self.module.terms.as_const(argument) {
                constants.push(value);
            }
        }
        match constants.as_slice() {
            [value] => Ok(*value as u32 as i32 as i64),
            other => Err(format!("{} has {} constant generic arguments, not 1", row.name, other.len())),
        }
    }

    fn arch_result(&mut self, target: Local, out: Out) -> Result<bool> {
        match out {
            Out::Nothing => {}
            Out::Vector(ty, value) => {
                if let Some(slot) = self.locals[target as usize].slot.clone() {
                    self.line(&format!("store {ty} {value}, ptr {slot}, align 1"));
                }
            }
            Out::Pair(ty, first, second, stride) => {
                if let Some(slot) = self.locals[target as usize].slot.clone() {
                    self.line(&format!("store {ty} {first}, ptr {slot}, align 1"));
                    let hi = self.fresh();
                    self.line(&format!("{hi} = getelementptr inbounds i8, ptr {slot}, i64 {stride}"));
                    self.line(&format!("store {ty} {second}, ptr {hi}, align 1"));
                }
            }
            Out::Scalar(ty, value) => self.write_local(target, Value::Scalar(ty, value))?,
        }
        Ok(true)
    }

    fn arch_helper_call(&mut self, target: Local, row: &Row, imm: i64, args: Vec<String>) -> Result<bool> {
        let kinds: Vec<char> = row.params.chars().collect();
        let names: Vec<String> = kinds.iter().enumerate().map(|(index, _)| format!("%p{index}")).collect();
        let mut code = Code { prefix: "t".into(), next: 0, lines: Vec::new(), declares: Vec::new(), args: names, imm };
        let out = body(row, &mut code)?;
        let mut parameters = Vec::new();
        let mut passed = Vec::new();
        let result = match &out {
            Out::Vector(ty, value) => {
                code.lines.push(format!("store {ty} {value}, ptr %out, align 1"));
                parameters.push("ptr %out".to_string());
                let slot = match self.locals[target as usize].slot.clone() {
                    Some(slot) => slot,
                    None => self.alloca(32, 32),
                };
                passed.push(format!("ptr {slot}"));
                "void".to_string()
            }
            Out::Pair(ty, first, second, stride) => {
                code.lines.push(format!("store {ty} {first}, ptr %out, align 1"));
                code.lines.push(format!("%out.hi = getelementptr inbounds i8, ptr %out, i64 {stride}"));
                code.lines.push(format!("store {ty} {second}, ptr %out.hi, align 1"));
                parameters.push("ptr %out".to_string());
                let slot = match self.locals[target as usize].slot.clone() {
                    Some(slot) => slot,
                    None => self.alloca((stride * 2).max(32), 32),
                };
                passed.push(format!("ptr {slot}"));
                "void".to_string()
            }
            Out::Scalar(ty, value) => {
                code.lines.push(format!("ret {} {value}", value_type(*ty)));
                value_type(*ty).to_string()
            }
            Out::Nothing => "void".to_string(),
        };
        if result == "void" {
            code.lines.push("ret void".into());
        }
        for (index, kind) in kinds.iter().enumerate() {
            if *kind == 'I' {
                continue;
            }
            let ty = parameter_type(*kind);
            parameters.push(format!("{ty} %p{index}"));
            passed.push(format!("{ty} {}", args[index]));
        }
        let name = format!("@\"arch.{}.{imm}\"", row.name);
        let attributes = self.module.features.needs_attribute(row.needs);
        let mut text = format!("define internal {result} {name}({}) inlinehint nounwind {attributes} {{\n", parameters.join(", "));
        for line in &code.lines {
            text.push_str(&format!("  {line}\n"));
        }
        text.push('}');
        for line in &code.declares {
            self.module.declare(line);
        }
        self.module.declare(&text);
        match out {
            Out::Scalar(ty, _) => {
                let value = self.fresh();
                self.line(&format!("{value} = call {result} {name}({})", passed.join(", ")));
                self.write_local(target, Value::Scalar(ty, value))?;
            }
            _ => self.line(&format!("call void {name}({})", passed.join(", "))),
        }
        Ok(true)
    }

    fn constant_of(&mut self, operand: &Operand) -> Option<u128> {
        match operand {
            Operand::Constant(_, bits) => Some(*bits),
            Operand::Copy(local) => {
                if self.constants.is_none() {
                    let map = self
                        .function_id
                        .and_then(|id| self.module.program.functions.get(&id))
                        .map(|(_, f)| constant_locals(f))
                        .unwrap_or_default();
                    self.constants = Some(map);
                }
                self.constants.as_ref().and_then(|m| m.get(local).copied())
            }
        }
    }

    fn cpuid(&mut self, target: Local, arguments: &[Operand]) -> Result<()> {
        let [leaf, sub_leaf] = arguments else { return Err("__cpuid_count takes two arguments".into()) };
        let leaf = self.integer_operand(leaf, 32)?;
        let sub_leaf = self.integer_operand(sub_leaf, 32)?;
        let registers = self.fresh();
        self.line(&format!(
            "{registers} = call {{ i32, i64, i32, i32 }} asm sideeffect \"movq %rbx, $1\\0Acpuid\\0Axchgq %rbx, $1\", \"={{ax}},=r,={{cx}},={{dx}},0,2,~{{dirflag}},~{{fpsr}},~{{flags}}\"(i32 {leaf}, i32 {sub_leaf})"
        ));
        let target_ty = self.locals[target as usize].ty;
        let layout = self.module.layout(target_ty)?;
        let shape = layout.variants().first().ok_or("CpuidResult has no fields")?.clone();
        if shape.offsets.len() != 4 {
            return Err("CpuidResult does not have four fields".into());
        }
        let slot = match self.locals[target as usize].slot.clone() {
            Some(slot) => slot,
            None => return Ok(()),
        };
        for (field, &offset) in shape.offsets.iter().enumerate() {
            let value = self.fresh();
            if field == 1 {
                let wide = self.fresh();
                self.line(&format!("{wide} = extractvalue {{ i32, i64, i32, i32 }} {registers}, 1"));
                self.line(&format!("{value} = trunc i64 {wide} to i32"));
            } else {
                self.line(&format!("{value} = extractvalue {{ i32, i64, i32, i32 }} {registers}, {field}"));
            }
            let at = self.offset_pointer(&slot, offset);
            self.line(&format!("store i32 {value}, ptr {at}, align 4"));
        }
        Ok(())
    }

    /// `std::arch::detect::getauxval` on AArch64: the runtime's, which reads the auxiliary vector
    /// that the kernel put after the environment, where `AT_HWCAP` and `AT_HWCAP2` say what
    /// `is_aarch64_feature_detected!` asks.
    fn getauxval(&mut self, target: Local, arguments: &[Operand]) -> Result<()> {
        let [kind] = arguments else { return Err("getauxval takes one argument".into()) };
        let kind = self.integer_operand(kind, 64)?;
        self.module.declare("declare i64 @rattle_getauxval(i64)");
        let value = self.fresh();
        self.line(&format!("{value} = call i64 @rattle_getauxval(i64 {kind})"));
        self.write_local(target, Value::Scalar(Ty::Int(IntTy::U64), value))
    }

    fn xgetbv(&mut self, target: Local, arguments: &[Operand]) -> Result<()> {
        let [register] = arguments else { return Err("_xgetbv takes one argument".into()) };
        let register = self.integer_operand(register, 32)?;
        let (pair, low, high, low_wide, high_wide, shifted, word) =
            (self.fresh(), self.fresh(), self.fresh(), self.fresh(), self.fresh(), self.fresh(), self.fresh());
        self.line(&format!(
            "{pair} = call {{ i32, i32 }} asm sideeffect \"xgetbv\", \"={{ax}},={{dx}},{{cx}},~{{dirflag}},~{{fpsr}},~{{flags}}\"(i32 {register})"
        ));
        self.line(&format!("{low} = extractvalue {{ i32, i32 }} {pair}, 0"));
        self.line(&format!("{high} = extractvalue {{ i32, i32 }} {pair}, 1"));
        self.line(&format!("{low_wide} = zext i32 {low} to i64"));
        self.line(&format!("{high_wide} = zext i32 {high} to i64"));
        self.line(&format!("{shifted} = shl i64 {high_wide}, 32"));
        self.line(&format!("{word} = or i64 {shifted}, {low_wide}"));
        self.write_local(target, Value::Scalar(Ty::Int(IntTy::U64), word))
    }
}

#[cfg(test)]
mod tests {
    // Modified by Jack Danger for Danger, 2026.
use super::*;

    #[test]
    fn every_row_has_a_lowering() {
        for row in ROWS {
            let args = row.params.chars().enumerate().map(|(index, _)| format!("%p{index}")).collect();
            let imm = if row.name == "_mm256_i32gather_epi32" { 4 } else if row.name.starts_with("vshr") { 1 } else { 0 };
            let mut code = Code { prefix: "t".into(), next: 0, lines: Vec::new(), declares: Vec::new(), args, imm };
            assert!(body(row, &mut code).is_ok(), "{}", row.name);
        }
    }

    #[test]
    fn ids_follow_the_documented_hash() {
        assert_eq!(crate::program::item_id(&["core", "arch", "x86_64", "extern-_mm_set_epi64x"]), 0x9e3a108a3e25e2fd);
        let (index, declared) = rows_by_id()[&crate::program::item_id(&["core", "arch", "x86_64", "_mm_clmulepi64_si128"])];
        assert_eq!(ROWS[index].needs, &["pclmul"]);
        assert!(!declared);
    }

    #[test]
    fn the_encryption_aes_rows_ask_for_aes() {
        for name in ["vaeseq_u8", "vaesmcq_u8"] {
            let (index, declared) = rows_by_id()[&crate::program::item_id(&["core", "arch", "aarch64", name])];
            assert_eq!(ROWS[index].needs, &["aes"], "{name}");
            assert!(!declared);
        }
    }

    #[test]
    fn a_byte_shift_reads_its_immediate() {
        let mut code = Code { prefix: "t".into(), next: 0, lines: Vec::new(), declares: Vec::new(), args: vec!["%a".into(), String::new()], imm: 8 };
        let Out::Vector(_, _) = x86_body("_mm_srli_si128", &mut code).unwrap() else { panic!() };
        assert!(code.lines[1].contains("i32 8, i32 9"), "{}", code.lines[1]);
        let mut code = Code { prefix: "t".into(), next: 0, lines: Vec::new(), declares: Vec::new(), args: vec!["%a".into(), String::new()], imm: 16 };
        let Out::Vector(_, zero) = x86_body("_mm_srli_si128", &mut code).unwrap() else { panic!() };
        assert_eq!(zero, "zeroinitializer");
    }

    #[test]
    fn a_pairwise_add_and_the_aes_rounds_name_their_instructions() {
        for (name, instruction, arguments) in [
            ("vpaddq_u8", "@llvm.aarch64.neon.addp.v16i8", 2),
            ("vaesdq_u8", "@llvm.aarch64.crypto.aesd", 2),
            ("vaesimcq_u8", "@llvm.aarch64.crypto.aesimc", 1),
            ("vaeseq_u8", "@llvm.aarch64.crypto.aese", 2),
            ("vaesmcq_u8", "@llvm.aarch64.crypto.aesmc", 1),
        ] {
            let index = ROWS.iter().position(|row| row.name == name).unwrap();
            let args = ROWS[index].params.chars().enumerate().map(|(at, _)| format!("%p{at}")).collect();
            let mut code = Code { prefix: "t".into(), next: 0, lines: Vec::new(), declares: Vec::new(), args, imm: 0 };
            let Out::Vector(_, _) = body(&ROWS[index], &mut code).unwrap() else { panic!("{name}") };
            assert!(code.lines.iter().any(|line| line.contains(&format!("= call <16 x i8> {instruction}("))), "{name}: {:?}", code.lines);
            assert_eq!(code.declares.len(), 1, "{name}: {:?}", code.declares);
            assert!(code.declares[0].starts_with(&format!("declare <16 x i8> {instruction}(")), "{name}: {:?}", code.declares);
            assert_eq!(code.declares[0].matches("<16 x i8>").count(), arguments + 1, "{name}: {}", code.declares[0]);
        }
    }

    #[test]
    fn unfeatured_aes_intrinsic_records_fallback_and_featured_caller_emits_hw_instruction() {
        let vec_type_id = 100;
        let caller_id = 200;
        let vaesdq_id = crate::program::item_id(&["core", "arch", "aarch64", "vaesdq_u8"]);

        let vec16 = TypeDefinition {
            generics: Generics::default(),
            variants: vec![vec![Ty::Int(IntTy::U64), Ty::Int(IntTy::U64)]],
            repr: Repr {
                orders: vec![vec![0, 1]],
                discriminants: vec![0],
                tag: None,
                align: 16,
                valid: None,
                pack: None,
                form: Form::Rust,
            },
            hides_niche: false,
        };
        let vec_generics = Generics { parameter_count: 0, terms: vec![Term::Named(vec_type_id, vec![])] };

        let portable_body = Function {
            generics: vec_generics.clone(),
            parameters: vec![Ty::Term(0), Ty::Term(0)],
            result: Ty::Term(0),
            variables: vec![],
            entry: Entry::Start,
            body: vec![Statement::Return(Operand::Copy(0))],
        };
        let caller = Function {
            generics: vec_generics,
            parameters: vec![Ty::Term(0), Ty::Term(0)],
            result: Ty::Term(0),
            variables: vec![Ty::Term(0)],
            entry: Entry::Start,
            body: vec![
                Statement::Call(
                    2,
                    FunctionRef::Function(vaesdq_id, vec![]),
                    vec![Operand::Copy(0), Operand::Copy(1)],
                ),
                Statement::Return(Operand::Copy(2)),
            ],
        };

        let mut program = Program::load(&[]).unwrap();
        program.types.insert(vec_type_id, ("uint8x16_t".into(), vec16));
        program.functions.insert(vaesdq_id, ("core::arch::aarch64::vaesdq_u8".into(), portable_body));
        program.functions.insert(caller_id, ("demo::aes_round".into(), caller));

        // Without #[target_feature(enable = "aes")], the caller falls back to the portable body
        // and records a fallback diagnostic naming the caller, intrinsic, and missing feature.
        let mut unfeatured = Module::new(&program, Target::Aarch64);
        let inst = unfeatured.instance(caller_id, vec![]);
        let ir = unfeatured.instance_text(inst, caller_id, &[], "@demo_aes_round").unwrap();
        assert!(
            !ir.contains("@llvm.aarch64.crypto.aesd"),
            "unfeatured caller should fall back to portable body, got:\n{ir}"
        );
        assert_eq!(
            unfeatured.intrinsic_fallbacks,
            vec![IntrinsicFallback {
                caller_path: "demo::aes_round".into(),
                intrinsic_path: "core::arch::aarch64::vaesdq_u8".into(),
                missing_features: vec!["aes"],
            }]
        );

        // With #[target_feature(enable = "aes")], the caller emits the hardware instruction
        // with zero fallbacks.
        let mut featured = Module::new(&program, Target::Aarch64);
        featured
            .features
            .add("test.features", &format!("features {caller_id:#x} aes\n"))
            .unwrap();
        let inst = featured.instance(caller_id, vec![]);
        let ir = featured.instance_text(inst, caller_id, &[], "@demo_aes_round").unwrap();
        assert!(
            ir.contains("@llvm.aarch64.crypto.aesd"),
            "featured caller should emit hardware AES instruction, got:\n{ir}"
        );
        assert!(
            featured.intrinsic_fallbacks.is_empty(),
            "featured caller should have zero fallbacks, got: {:?}",
            featured.intrinsic_fallbacks
        );
    }

    #[test]
    fn unfeatured_x86_avx2_intrinsic_records_fallback_and_featured_caller_emits_hw_instruction() {
        let vec_type_id = 101;
        let caller_id = 201;
        let shuf_id = crate::program::item_id(&["core", "arch", "x86_64", "_mm256_shuffle_epi8"]);

        let vec32 = TypeDefinition {
            generics: Generics::default(),
            variants: vec![vec![
                Ty::Int(IntTy::U64),
                Ty::Int(IntTy::U64),
                Ty::Int(IntTy::U64),
                Ty::Int(IntTy::U64),
            ]],
            repr: Repr {
                orders: vec![vec![0, 1, 2, 3]],
                discriminants: vec![0],
                tag: None,
                align: 32,
                valid: None,
                pack: None,
                form: Form::Rust,
            },
            hides_niche: false,
        };
        let vec_generics = Generics { parameter_count: 0, terms: vec![Term::Named(vec_type_id, vec![])] };

        let portable_body = Function {
            generics: vec_generics.clone(),
            parameters: vec![Ty::Term(0), Ty::Term(0)],
            result: Ty::Term(0),
            variables: vec![],
            entry: Entry::Start,
            body: vec![Statement::Return(Operand::Copy(0))],
        };
        let caller = Function {
            generics: vec_generics,
            parameters: vec![Ty::Term(0), Ty::Term(0)],
            result: Ty::Term(0),
            variables: vec![Ty::Term(0)],
            entry: Entry::Start,
            body: vec![
                Statement::Call(
                    2,
                    FunctionRef::Function(shuf_id, vec![]),
                    vec![Operand::Copy(0), Operand::Copy(1)],
                ),
                Statement::Return(Operand::Copy(2)),
            ],
        };

        let mut program = Program::load(&[]).unwrap();
        program.types.insert(vec_type_id, ("__m256i".into(), vec32));
        program.functions.insert(shuf_id, ("core::arch::x86_64::_mm256_shuffle_epi8".into(), portable_body));
        program.functions.insert(caller_id, ("demo::avx2_shuffle".into(), caller));

        // Baseline x86_64 lacks avx2 -> fallback recorded.
        let mut unfeatured = Module::new(&program, Target::X86_64);
        let inst = unfeatured.instance(caller_id, vec![]);
        let ir = unfeatured.instance_text(inst, caller_id, &[], "@demo_avx2_shuffle").unwrap();
        assert!(!ir.contains("@llvm.x86.avx2.pshuf.b"), "expected fallback, got:\n{ir}");
        assert_eq!(
            unfeatured.intrinsic_fallbacks,
            vec![IntrinsicFallback {
                caller_path: "demo::avx2_shuffle".into(),
                intrinsic_path: "core::arch::x86_64::_mm256_shuffle_epi8".into(),
                missing_features: vec!["avx2"],
            }]
        );

        // With #[target_feature(enable = "avx2")] -> emits hardware intrinsic with zero fallbacks.
        let mut featured = Module::new(&program, Target::X86_64);
        featured
            .features
            .add("test.features", &format!("features {caller_id:#x} avx2\n"))
            .unwrap();
        let inst = featured.instance(caller_id, vec![]);
        let ir = featured.instance_text(inst, caller_id, &[], "@demo_avx2_shuffle").unwrap();
        assert!(ir.contains("@llvm.x86.avx2.pshuf.b"), "expected AVX2 intrinsic, got:\n{ir}");
        assert!(featured.intrinsic_fallbacks.is_empty());
    }

    #[test]
    fn neon_families_emit_native_llvm_intrinsics_and_pairs() {
        let check = |name: &str, needle: &str| {
            let index = ROWS.iter().position(|row| row.name == name).unwrap_or_else(|| panic!("missing row {name}"));
            let args = ROWS[index].params.chars().enumerate().map(|(at, _)| format!("%p{at}")).collect();
            let mut code = Code { prefix: "t".into(), next: 0, lines: Vec::new(), declares: Vec::new(), args, imm: 1 };
            let out = body(&ROWS[index], &mut code).unwrap_or_else(|e| panic!("{name}: {e}"));
            let combined = format!("{}\n{}", code.declares.join("\n"), code.lines.join("\n"));
            assert!(combined.contains(needle), "{name}: expected `{needle}` in:\n{combined}");
            out
        };

        check("vqaddq_u8", "@llvm.uadd.sat.v16i8");
        check("vqsubq_s16", "@llvm.ssub.sat.v8i16");
        check("vmaxq_u32", "@llvm.umax.v4i32");
        check("vminq_s8", "@llvm.smin.v16i8");
        check("vpaddlq_u8", "@llvm.aarch64.neon.uaddlp.v8i16.v16i8");
        check("vpadalq_u16", "@llvm.aarch64.neon.uaddlp.v4i32.v8i16");
        check("vpadd_u32", "@llvm.aarch64.neon.addp.v2i32");
        check("vpmax_u32", "@llvm.aarch64.neon.umaxp.v2i32");
        check("vpmin_u8", "@llvm.aarch64.neon.uminp.v8i8");
        check("vrhaddq_u8", "@llvm.aarch64.neon.urhadd.v16i8");
        check("vtbl2_u8", "@llvm.aarch64.neon.tbl1.v8i8");
        check("vqtbl2q_u8", "@llvm.aarch64.neon.tbl2.v16i8");
        check("vqdmulhq_n_s32", "@llvm.aarch64.neon.sqdmulh.v4i32");
        check("vaddvq_u32", "@llvm.vector.reduce.add.v4i32");

        // Pair-returning NEON ops produce `Out::Pair` with exact stride.
        assert!(matches!(check("vld1q_u8_x2", "getelementptr inbounds i8, ptr %p0, i64 16"), Out::Pair(_, _, _, 16)));
        assert!(matches!(check("vuzp_u8", "shufflevector <8 x i8>"), Out::Pair(_, _, _, 8)));
        assert!(matches!(check("vuzpq_u8", "shufflevector <16 x i8>"), Out::Pair(_, _, _, 16)));
        assert!(matches!(check("vzipq_u8", "shufflevector <16 x i8>"), Out::Pair(_, _, _, 16)));
        assert!(matches!(check("vzipq_u16", "shufflevector <8 x i16>"), Out::Pair(_, _, _, 16)));
        assert!(matches!(check("vzipq_u32", "shufflevector <4 x i32>"), Out::Pair(_, _, _, 16)));
    }
}
