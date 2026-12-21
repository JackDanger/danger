// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The pattern of throws.

ghost { from Rattle.fast.specs.Net use thrown };

/// Each throw is the exclusive or of some of these rows, with a byte for each die.
///
/// The spec allows many patterns, so we searched for a fast one. Only the last three rows tell a
/// packet's lanes apart, and they are small for dice 4, 5, 7, 8, 10 and 11, which scatter light.
/// So a packet's paths stay close, meet the same boxes and end together.
const ROWS: [u128; 8] = [
    0x28_ab_43_5b_3d_a9_08_3b_de_86_c0_73_cc_6f_55_b1,
    0xf4_23_9e_4d_d4_d9_a3_fc_a8_e1_2f_6b_9a_a6_0b_69,
    0x4e_e6_7f_f3_b5_aa_70_c1_56_4a_3f_b7_ef_d7_09_e8,
    0x2b_c2_b1_37_73_05_69_96_4a_e0_b6_9f_6c_c8_da_1f,
    0x4b_7f_fd_40_c3_81_de_87_ee_cb_cf_8c_08_c0_34_97,
    0x7d_a0_ca_f0_10_08_f4_23_25_dd_19_10_33_a9_fb_74,
    0x5c_71_96_ba_3b_17_76_0c_36_fe_42_19_de_f4_d9_a0,
    0x82_47_f0_35_0a_10_a9_1a_2d_46_6e_2e_7b_6b_9e_49,
];

pub fn thrown(throw: usize, die: usize) -> u32
    requires { die < 16 }
    ensures { result ≡ thrown throw die }
{
    let mut bytes = 0;
    for row in 0..8 {
        bytes ^= ((throw >> row) % 2) as u128 * ROWS[row];
    }
    ((bytes >> (8 * (15 - die))) % 256) as u32 * 256
}
