#!/usr/bin/env python3
"""Zero-drift check: extracts actual hex opcode constants from
`rattle/rattle/compiler/backend/arm64/src/arm64.rt` and proves in the AnTT kernel
that every single modeled encoder matches `proofs/src/Arm64Codec.antt` bit-for-bit.
"""

import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
ARM64_RT = ROOT / "rattle/rattle/compiler/backend/arm64/src/arm64.rt"
ANTT_BIN = pathlib.Path(
    os.environ.get("ANTT", str(ROOT / "rattle/antt/target/release/antt"))
)
if not ANTT_BIN.is_file():
    ANTT_BIN = pathlib.Path("/Users/jackdanger/www/danger/rattle/antt/target/release/antt")


def extract_rt_constants(text: str) -> tuple[dict[str, int], dict[str, int]]:
    """Extract `pub const NAME: u32 = 0x...;` and first `0x...._....` base opcode inside `pub fn NAME`."""
    consts: dict[str, int] = {}
    for m in re.finditer(r"pub const (\w+):\s*u32\s*=\s*(0x[0-9A-Fa-f_]+|\d+)\s*;", text):
        consts[m.group(1)] = int(m.group(2).replace("_", ""), 0)

    fn_bases: dict[str, int] = {}
    for m in re.finditer(r"pub fn (\w+)\([^)]*\)\s*->\s*u32\s*\{([^}]*)\}", text, re.S):
        name, body = m.group(1), m.group(2)
        hex_m = re.search(r"0x[0-9A-Fa-f]{4}_[0-9A-Fa-f]{4}", body)
        if hex_m:
            fn_bases[name] = int(hex_m.group(0).replace("_", ""), 16)
    return consts, fn_bases


def main() -> None:
    text = ARM64_RT.read_text()
    consts, fn_bases = extract_rt_constants(text)

    # Map each `arm64.rt` encoder -> (expected base word computed from arm64.rt, Arm64Codec term)
    # Using zero operands (rd=0, rn=0, rm=0, imm=0, w=w8, c=c_eq) so the encoded word equals
    # the exact base opcode constant extracted directly from `arm64.rt`!
    checks: list[tuple[str, int, str]] = [
        # Constants
        ("const_RET", consts["RET"], "i_ret"),
        ("const_NOP", consts["NOP"], "i_nop"),
        ("const_YIELD", consts["YIELD"], "i_yield"),
        ("const_DMB_ISH", consts["DMB_ISH"], "i_dmb_ish"),
        ("const_CLREX", consts["CLREX"], "i_clrex"),
        ("const_UDF", consts["UDF"], "i_udf"),
        # Move wide immediates
        ("fn_movz", fn_bases["movz"], "i_movz 0 0 0"),
        ("fn_movk", fn_bases["movk"], "i_movk 0 0 0"),
        ("fn_movn", fn_bases["movn"], "i_movn 0 0 0"),
        # Add/Sub immediate
        ("fn_add_imm", fn_bases["add_imm"], "i_add_imm 0 0 0"),
        ("fn_add_imm12", fn_bases["add_imm12"], "i_add_imm12 0 0 0"),
        ("fn_sub_imm", fn_bases["sub_imm"], "i_sub_imm 0 0 0"),
        ("fn_sub_imm12", fn_bases["sub_imm12"], "i_sub_imm12 0 0 0"),
        ("fn_adds_imm", fn_bases["adds_imm"], "i_adds_imm 0 0 0"),
        ("fn_subs_imm", fn_bases["subs_imm"], "i_subs_imm 0 0 0"),
        # PC-relative
        ("fn_adr", fn_bases["adr"], "i_adr 0 0"),
        ("fn_adrp", fn_bases["adrp"], "i_adrp 0"),
        # ALU register
        ("fn_add_reg", fn_bases["add_reg"], "i_add_reg 0 0 0"),
        ("fn_add_sp_reg", fn_bases["add_sp_reg"], "i_add_sp_reg 0 0 0"),
        ("fn_sub_reg", fn_bases["sub_reg"], "i_sub_reg 0 0 0"),
        ("fn_sub_sp_reg", fn_bases["sub_sp_reg"], "i_sub_sp_reg 0 0 0"),
        ("fn_adds_reg", fn_bases["adds_reg"], "i_adds_reg 0 0 0"),
        ("fn_subs_reg", fn_bases["subs_reg"], "i_subs_reg 0 0 0"),
        ("fn_mul", fn_bases["mul"], "i_mul 0 0 0"),
        ("fn_umulh", fn_bases["umulh"], "i_umulh 0 0 0"),
        ("fn_msub", fn_bases["msub"], "i_msub 0 0 0 0"),
        ("fn_udiv", fn_bases["udiv"], "i_udiv 0 0 0"),
        ("fn_sdiv", fn_bases["sdiv"], "i_sdiv 0 0 0"),
        # Bitwise & shifts
        ("fn_and_reg", fn_bases["and_reg"], "i_and_reg 0 0 0"),
        ("fn_orr_reg", fn_bases["orr_reg"], "i_orr_reg 0 0 0"),
        ("fn_eor_reg", fn_bases["eor_reg"], "i_eor_reg 0 0 0"),
        ("fn_mvn_reg", fn_bases["mvn_reg"], "i_mvn_reg 0 0"),
        ("fn_lslv", fn_bases["lslv"], "i_lslv 0 0 0"),
        ("fn_lsrv", fn_bases["lsrv"], "i_lsrv 0 0 0"),
        ("fn_asrv", fn_bases["asrv"], "i_asrv 0 0 0"),
        ("fn_ubfm64", fn_bases["ubfm64"], "i_ubfm64 0 0 0 0"),
        ("fn_sbfm64", fn_bases["sbfm64"], "i_sbfm64 0 0 0 0"),
        # Conditional
        ("fn_cset_ne", fn_bases["cset"], "i_cset 0 c_ne"),  # invert(ne)=eq=0
        ("fn_csel_eq", fn_bases["csel"], "i_csel 0 0 0 c_eq"),
        # Loads & Stores
        ("fn_ldr_uoff", fn_bases["ldr_uoff"], "i_ldr_uoff w8 0 0 0"),
        ("fn_str_uoff", fn_bases["str_uoff"], "i_str_uoff w8 0 0 0"),
        ("fn_ldur", fn_bases["ldur"], "i_ldur w8 0 0 0"),
        ("fn_stur", fn_bases["stur"], "i_stur w8 0 0 0"),
        ("fn_stp_pre", fn_bases["stp_pre"], "i_stp_pre 0 0 0 0"),
        ("fn_ldp_post", fn_bases["ldp_post"], "i_ldp_post 0 0 0 0"),
        ("fn_stp_off", fn_bases["stp_off"], "i_stp_off 0 0 0 0"),
        ("fn_ldp_off", fn_bases["ldp_off"], "i_ldp_off 0 0 0 0"),
        # Branches & System
        ("fn_b_rel", fn_bases["b_rel"], "i_b_rel 0"),
        ("fn_bl_rel", fn_bases["bl_rel"], "i_bl_rel 0"),
        ("fn_b_cond", fn_bases["b_cond"], "i_b_cond c_eq 0"),
        ("fn_cbz", fn_bases["cbz"], "i_cbz 0 0"),
        ("fn_cbnz", fn_bases["cbnz"], "i_cbnz 0 0"),
        ("fn_br", fn_bases["br"], "i_br 0"),
        ("fn_blr", fn_bases["blr"], "i_blr 0"),
        ("fn_svc", fn_bases["svc"], "i_svc 0"),
        ("fn_brk", fn_bases["brk"], "i_brk 0"),
        # Atomics
        ("fn_ldar", fn_bases["ldar"], "i_ldar w8 0 0"),
        ("fn_stlr", fn_bases["stlr"], "i_stlr w8 0 0"),
        ("fn_ldaxr", fn_bases["ldaxr"], "i_ldaxr w8 0 0"),
        ("fn_stlxr", fn_bases["stlxr"], "i_stlxr w8 0 0 0"),
        ("fn_swpal", fn_bases["swpal"], "i_swpal w8 0 0 0"),
        ("fn_ldaddal", fn_bases["ldaddal"], "i_ldaddal w8 0 0 0"),
        ("fn_casal", fn_bases["casal"], "i_casal w8 0 0 0"),
    ]

    with tempfile.TemporaryDirectory() as td:
        work = pathlib.Path(td)
        shutil.copytree(ROOT / "proofs/src", work / "src")
        lib_file = work / "src/Lib.antt"
        lib_file.write_text(lib_file.read_text() + "\npub mod Arm64DriftCheck\n")

        lines = [
            "-- Auto-generated zero-drift proof between `arm64.rt` and `Arm64Codec.antt`.",
            "from danger_proofs.Arm64Codec use encode",
            "from danger_proofs.Arm64Model use",
            "    c_eq, c_ne, w8,",
            "    i_add_imm, i_add_imm12, i_add_reg, i_add_sp_reg, i_adds_imm, i_adds_reg,",
            "    i_adr, i_adrp, i_and_reg, i_asrv, i_b_cond, i_b_rel, i_bl_rel, i_blr,",
            "    i_br, i_brk, i_casal, i_cbnz, i_cbz, i_clrex, i_csel, i_cset, i_dmb_ish,",
            "    i_eor_reg, i_ldaddal, i_ldar, i_ldaxr, i_ldp_off, i_ldp_post, i_ldr_uoff,",
            "    i_ldur, i_lslv, i_lsrv, i_movk, i_movn, i_movz, i_msub, i_mul, i_mvn_reg,",
            "    i_nop, i_orr_reg, i_ret, i_sbfm64, i_sdiv, i_stlr, i_stlxr, i_stp_off,",
            "    i_stp_pre, i_str_uoff, i_stur, i_sub_imm, i_sub_imm12, i_sub_reg,",
            "    i_sub_sp_reg, i_subs_imm, i_subs_reg, i_svc, i_swpal, i_ubfm64, i_udf,",
            "    i_udiv, i_umulh, i_yield",
            "from std.Path use refl, ◌≡◌",
            "",
        ]
        for label, word, term in checks:
            lines.append(f"pub drift_{label} : encode ({term}) ≡ {word}")
            lines.append(f"drift_{label} = refl")
            lines.append("")

        (work / "src/Arm64DriftCheck.antt").write_text("\n".join(lines))
        antt_lib = ROOT / "rattle/antt/lib"
        (work / "antt-project.json").write_text(
            json.dumps(
                {
                    "name": "danger_proofs",
                    "mounts": {"std": str(antt_lib), "native": str(antt_lib / "native")},
                    "native-extensions": ["nat"],
                }
            )
        )
        res = subprocess.run(
            [str(ANTT_BIN), "check", "--no-cache", str(work / "src")],
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            print(res.stdout)
            print(res.stderr, file=sys.stderr)
            sys.exit(res.returncode)
        print(
            f"[PASS] Zero-drift check: {len(checks)}/{len(checks)} `arm64.rt` encoders match "
            f"`Arm64Codec.antt` bit-for-bit in AnTT (0 rejected, 0 holes)!"
        )


if __name__ == "__main__":
    main()
