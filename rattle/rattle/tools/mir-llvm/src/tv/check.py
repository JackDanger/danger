#!/usr/bin/env python3
"""Exercise both CLIs, real tool failures, cross-stage mutations and replay.

Run with DANGER, MIR_LLVM, LLVM_BIN, DANGER_Z3 and ANTT set as in README.md.
Everything built or altered by this test is inside a fresh scratch directory.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def run(*command, rejects=None, overrides=None):
    env = {k: v for k, v in dict(os.environ, **(overrides or {})).items() if v is not None}
    result = subprocess.run(command, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=300)
    if rejects is None:
        require(result.returncode == 0, f"{command}\n{result.stdout}")
    else:
        require(result.returncode > 0 and rejects in result.stdout,
                f"expected a diagnostic containing {rejects!r} from {command}\n{result.stdout}")
    return result.stdout


# For the IR test change the output of the actual optimizer. For the assembly
# test compile different code while leaving the trusted optimized IR intact.
# A plausible object and its true disassembly must still fail validation.
WRAPPER = r"""#!/usr/bin/env python3
import os
from pathlib import Path
import subprocess
import sys

tool = Path(sys.argv[0]).name
cmd = [str(Path(os.environ["TV_LLVM"]) / tool)] + sys.argv[1:]
if tool == "llvm-objdump":
    # Keep the original bytes, symbol addresses and relocations. Falsify
    # only the decoded opcode of the return instruction.
    text = subprocess.check_output(cmd, text=True)
    if "\tret" not in text:
        sys.exit("no return instruction to mutate")
    sys.stdout.write(text.replace("\tret", "\tnop"))
    sys.exit(0)
if tool == "llc" and os.environ.get("TV_ABI_PROBE"):
    # Leave all instructions, labels and relocations alone.
    import struct
    subprocess.run(cmd, check=True)
    path = Path("code.o")
    obj = bytearray(path.read_bytes())
    if obj.startswith(b"\x7fELF"):
        if os.environ["TV_ABI_PROBE"] == "alignment":
            base, = struct.unpack_from("<Q", obj, 40)
            size, count = struct.unpack_from("<HH", obj, 58)
            sections = [base + i * size for i in range(count)]
            text, = [p for p in sections if struct.unpack_from("<Q", obj, p + 8)[0] == 6]
            struct.pack_into("<Q", obj, text + 48, 1)
        else:
            obj[7] = 9  # ELFOSABI_FREEBSD
    else:
        at = 32
        for _ in range(struct.unpack_from("<I", obj, 16)[0]):
            command, size = struct.unpack_from("<II", obj, at)
            if command == 0x32:
                struct.pack_into("<I", obj, at + 8, 2)  # PLATFORM_IOS
                break
            at += size
        else:
            sys.exit("no platform to mutate")
    path.write_bytes(obj)
    sys.exit(0)
path = Path("optimized.ll")
if tool == "opt":
    subprocess.run(cmd, check=True)
text = path.read_text()
old = os.environ.get("TV_MUTATE_FROM", "and i32 %arg0, 255")
if text.count(old) != 1:
    sys.exit("mutation did not match optimized IR")
wrong = text.replace(old, os.environ.get("TV_MUTATE_TO", "and i32 %arg0, 127"))
if tool == "opt":
    path.write_text(wrong + os.environ.get("TV_APPEND_METADATA", ""))
else:
    cmd[cmd.index("optimized.ll")] = "-"
    subprocess.run(cmd, input=wrong, text=True, check=True)
"""


def overflow(tmp, llvm, mirror):
    # One module per target. Optimize and prove the overflow flag on all
    # 24 overloads, including the implicit AX result of a byte multiply.
    definitions = {}
    for width in (8, 16, 32, 64):
        ty = f"i{width}"
        pair = f"{{{ty}, i1}}"
        for op in ("sadd", "uadd", "ssub", "usub", "smul", "umul"):
            intrinsic = f"@llvm.{op}.with.overflow.{ty}"
            name = f"check_{op}{width}"
            definitions[name] = (
                f"declare {pair} {intrinsic}({ty}, {ty})\n"
                f"define i32 @{name}({ty} %a, {ty} %b) {{\nentry:\n"
                f"  %p = call {pair} {intrinsic}({ty} %a, {ty} %b)\n"
                f"  %ov = extractvalue {pair} %p, 1\n"
                f"  %{name} = zext i1 %ov to i32\n"
                f"  ret i32 %{name}\n}}\n")
    for target in ("aarch64", "x86_64"):
        path = tmp / f"overflow-{target}.ll"
        path.write_text("".join(definitions.values()))
        run(mirror, "verify-codegen", path, "--target", target)
        report = json.loads(Path(str(path) + ".tvcert.json").read_text())
        require(sorted(f["name"] for f in report["functions"]) == sorted(definitions),
                "missing overflow proof")
        print("PASS  24 signed and unsigned overflow flags for", target)
        # Swap only the callee, leaving both declarations intact. Also
        # suppress the observed flag, independently in the real backend.
        for tool, label, name, old, new in (
            ("opt", "ir-opt", "check_sadd32", "@llvm.sadd.with.overflow.i32(i32 %a, i32 %b)",
             "@llvm.uadd.with.overflow.i32(i32 %a, i32 %b)"),
            ("llc", "opt-asm", "check_smul64", "ret i32 %check_smul64", "ret i32 0"),
        ):
            bad = tmp / f"wrong-{tool}-{target}.ll"
            shutil.copyfile(path, bad)
            run(mirror, "verify-codegen", bad, "--target", target, "--fn", name,
                rejects=f"{label}: translation counterexample",
                overrides={"LLVM_BIN": str(tmp / tool), "TV_LLVM": str(llvm),
                           "TV_MUTATE_FROM": old, "TV_MUTATE_TO": new})
            require(not Path(str(bad) + ".tvcert.json").exists() and
                    not Path(str(bad) + ".tvcert.json.tv").exists(),
                    "published an incorrect overflow result")
            print("PASS  rejected incorrect overflow flag for", target, label)


def relocated(tmp, llvm, mirror, obj):
    # Reproduce the optional scripts/release.sh layout away from the build
    # tree. The real checker leaves a marker via its launcher so an accidental
    # fallback to the original compiler's checker cannot pass this test.
    home = Path(os.environ.get("ANTT_HOME", Path(__file__).resolve().parents[5] / "antt"))
    checker = os.getenv("ANTT") or str(home / "target/release/antt")
    installed = tmp / "relocated kit/toolchain"
    copy = installed / "mir-llvm/target/release/mir-llvm"
    copy.parent.mkdir(parents=True)
    shutil.copy2(mirror, copy)
    launcher = installed / "antt/target/release/antt"
    launcher.parent.mkdir(parents=True)
    (installed / "antt/lib").symlink_to((home / "lib").resolve(strict=True))
    marker = installed / "ran"
    launcher.write_text("""#!/bin/sh
set -eu
echo checked > "$TV_LAUNCH"
exec "$TV_ANTT" "$@"
""")
    launcher.chmod(0o700)
    env = {"ANTT_HOME": None, "ANTT": None, "LLVM_BIN": os.path.relpath(llvm),
           "TV_ANTT": checker, "TV_LAUNCH": str(marker)}
    run(copy, "replay-codegen", obj, overrides=env)
    require(marker.read_text().strip() == "checked", "missed relocated AnTT")
    marker.unlink()
    run(copy, "replay-codegen", obj, rejects="set ANTT_HOME",
        overrides={**env, "ANTT_HOME": str(tmp / "absent")})
    run(copy, "replay-codegen", obj, rejects="cannot run",
        overrides={**env, "ANTT": str(tmp / "absent")})
    require(not marker.exists(), "ignored explicit AnTT settings")
    print("PASS  relocated toolchain, relative LLVM_BIN and explicit checker precedence")


def exercise(tmp):
    llvm = Path(os.environ["LLVM_BIN"]).resolve(strict=True)
    mirror = os.environ["MIR_LLVM"]
    danger = os.environ["DANGER"]
    short = run(danger, "build", "--verify-codegen", "--help")
    require("--verify-codegen" in short and "replay-codegen" in short, "missing verification help")
    for command in [("+stable", "b", "-h", "--verify-codegen"), ("b", "-h", "--verify-codegen"), ("build", "--release", "--verify-codegen", "--help"),
                    ("build", "missing.rs", "--verify-codegen", "-h", "-r")]:
        require(run(danger, *command) == short, f"option order changed help for {command}")
    for command in [("build", "--help"), ("b", "-h"), ("help", "build"), ("help", "b")]:
        text = run(danger, *command)
        require("Usage: danger build" in text and text.count(short) == 1, f"wrong help for {command}")
    print("PASS  verified build help, aliases and option order")
    # Standalone input can establish two links. It must not produce a
    # build receipt, inherit a substring match or use a native host default.
    premises = tmp / "inc.pfacts"
    premises.write_text("format 1\nparam_range inc 0 0 1000 s\n")
    for target in ("aarch64", "x86_64"):
        raw = tmp / f"standalone-{target}.ll"
        raw.write_text("define internal i32 @inc(i32 %arg0) {\n"
                       "  %r = add nsw i32 %arg0, 1\n  ret i32 %r\n}\n"
                       "define i32 @inc_more(i32 %arg0) {\n"
                       "  %r = add nsw i32 %arg0, 1\n  ret i32 %r\n}\n")
        command = [mirror, "verify-codegen", "--ll", raw, "--target", target]
        report = Path(str(raw) + ".tvcert.json")
        evidence = Path(str(report) + ".tv")
        run(*command, "--fn", "inc", rejects="translation counterexample")
        command.extend(("--proof-facts", premises))
        run(*command, "--fn", "inc_more", rejects="translation counterexample")
        run(*command, "--fn", "in", rejects="missing LLVM definition")
        run(*command, "--fn", "inc", "--fn", "inc_more",
            rejects="inc_more: ir-opt: translation counterexample")
        run(*command, rejects="cannot run", overrides={"ANTT": str(tmp / "missing-antt")})
        for key in ("DANGER_TV_JOBS", "DANGER_TV_ANTT_JOBS"):
            run(*command, rejects=key, overrides={key: "129"})
        require(not report.exists() and not evidence.exists(), "published failed standalone TV")
        run(*command)
        data = json.loads(report.read_text())
        require(data["scope"] == "llvm-to-object" and data["target"].lower() == target,
                "standalone target or scope changed")
        result, = data["functions"]
        receipt = evidence / "inc.ircert"
        require(result["name"] == "inc" and result["z3_queries"] == 3 and
                result["ircert_sha256"] == hashlib.sha256(receipt.read_bytes()).hexdigest() and
                not list(evidence.glob("*.tvcert")), "wrong standalone evidence")
        run(*command, "--fn", "inc", overrides={"DANGER_TV_JOBS": "1", "DANGER_TV_ANTT_JOBS": "1"})
        run(*command, "--fn", "inc", overrides={"DANGER_TV_JOBS": "3", "DANGER_TV_ANTT_JOBS": "3"})
        receipt.write_bytes(receipt.read_bytes() + b"\n")
        run(*command, rejects="TV replay mismatch")
    print("PASS  two standalone IR targets, exact domains, split assurance and tamper rejection")

    source = tmp / "tiny.rs"
    source.write_text("#[ensures(|r| r <= 255)]\n"
                      "pub fn mask(x: u32) -> u32 { x & 255 }\n"
                      "#[ensures(|r| r <= 127)]\n"
                      "pub fn small(x: u32) -> u32 { (x >> 3) & 127 }\n")
    args = [danger, "build", source, "--release", "--backend", "llvm",
            "--lib", "--verify-codegen", "-o"]
    obj = tmp / "test.o"
    bundle = tmp / "test.o.tv"
    run(*args, obj, rejects="needs the pinned external Z3",
        overrides={"DANGER_Z3": "builtin"})
    require(not obj.exists() and not bundle.exists(), "published after a solver error")
    run(*args, obj)
    replay = [mirror, "replay-codegen", obj]
    run(*replay)
    require(obj.read_bytes() == (bundle / "code.o").read_bytes(), "different object")
    relocated(tmp, llvm, mirror, obj)
    rustup = tmp / "rustup"
    rustup.write_text("""#!/bin/sh
set -eu
test "$1" = run && test "$2" = stable || exit 22
shift 2
printf '%s\\n' "$@" > "$TV_ROUTED"
exec "$@"
""")
    rustup.chmod(0o700)
    routed = tmp / "arguments"
    overrides = {"PATH": str(tmp) + os.pathsep + os.environ["PATH"], "TV_ROUTED": str(routed)}
    run(danger, "+stable", "b", "--verify-codegen", "--help", overrides=overrides)
    require(not routed.exists(), "help unexpectedly invoked rustup")
    run(danger, "+stable", "b", *args[2:], obj, overrides=overrides)
    require(routed.read_text().splitlines()[1:] == ["b", *map(str, args[2:]), str(obj)],
            "wrong verified rustup arguments")
    print("PASS  verified toolchain prefix and short command")
    receipts = list(bundle.glob("*.tvcert"))
    require({p.stem for p in receipts} == {"mask", "small"}, "missing function receipt")
    for path in receipts:
        records = path.read_text().splitlines()
        verdicts = [l.split()[2] for l in records if l.startswith("query ")]
        require(verdicts == ["sat", "unsat", "unsat", "unsat"], f"{path}: {verdicts}")
        require(sum(l.startswith("antt-unsat ") for l in records) == 3, str(path))
        require(sum(l.startswith("antt-sat 0 ") for l in records) == 1, str(path))
        links = [l for l in records if l.startswith("link ")]
        require(links == ["link mir-ir 1", "link ir-opt 2", "link opt-asm 3"],
                f"missing or misplaced stage proof {links}")

    original = path.read_text()
    for replacement in ("", "link opt-asm 1"):
        path.write_text(original.replace("link opt-asm 3", replacement))
        run(*replay, rejects="TV replay mismatch")
    path.write_text(original)
    run(*replay)
    print("PASS  missing and substituted assembly refutations refused")

    # Ensure validation introduces no instrumentation between opt and llc.
    control = tmp / "control"
    control.mkdir()
    shutil.copyfile(bundle / "input.ll", control / "input.ll")
    for cmd in ([llvm / "opt", "-O3", "-S", "input.ll", "-o", "optimized.ll"],
                [llvm / "llc", "-O3", "-filetype=obj", "optimized.ll", "-o", "code.o"]):
        subprocess.run(cmd, cwd=control, check=True)
    for name in ("optimized.ll", "code.o"):
        require((control / name).read_bytes() == (bundle / name).read_bytes(), name)
    print("PASS  two receipts, replay, identical -O3 code")

    for tool, label in (("opt", "ir-opt"), ("llc", "opt-asm"),
                        ("llvm-objdump", "disassembly")):
        wrappers = tmp / tool
        wrappers.mkdir()
        for name in ("opt", "llc", "llvm-objdump"):
            exe = wrappers / name
            if name == tool:
                exe.write_text(WRAPPER)
                exe.chmod(0o700)
            else:
                exe.symlink_to(llvm / name)
        out = wrappers / "incorrect.o"
        message = ("instruction operands disagree with object"
                   if tool == "llvm-objdump" else f"{label}: translation counterexample")
        run(*args, out, rejects=message,
            overrides={"LLVM_BIN": str(wrappers), "TV_LLVM": str(llvm)})
        require(not out.exists() and not (wrappers / "incorrect.o.tv").exists(),
                "failed validation published an artifact")
        print("PASS  rejected incorrect code at", label)

    overflow(tmp, llvm, mirror)

    platform_probe = {"LLVM_BIN": str(tmp / "llc"), "TV_LLVM": str(llvm),
                      "TV_ABI_PROBE": "platform"}
    diagnostic = ("unexpected Mach-O build platform" if platform.system() == "Darwin"
                  else "expected matching little-endian relocatable ELF")
    run(*args, tmp / "foreign.o", rejects=diagnostic, overrides=platform_probe)
    require(not (tmp / "foreign.o").exists() and not (tmp / "foreign.o.tv").exists(),
            "published an object for a different platform")
    print("PASS  rejected ABI substitution with identical instruction bytes")
    if platform.system() == "Linux":
        run(*args[:-1], "--target", "aarch64", "-o", tmp / "misaligned.o",
            rejects="invalid ELF instruction alignment",
            overrides={**platform_probe, "TV_ABI_PROBE": "alignment"})
        require(not (tmp / "misaligned.o").exists() and not (tmp / "misaligned.o.tv").exists(),
                "published an underaligned ARM64 object")
        print("PASS  rejected ARM64 text with alignment 1")

    # Make the actual optimizer compute the wrong constant. A dishonest
    # solver reports UNSAT even when the counterexample query is SAT.
    # Keep domain answers intact and require a rejection by the kernel.
    liar = tmp / "false-unsat"
    liar.write_text(r"""#!/usr/bin/env python3
import os
from pathlib import Path
import subprocess
import sys

question = sys.stdin.read()
answer = subprocess.check_output([os.environ["REAL_SOLVER"], *sys.argv[1:]], input=question, text=True)
domains = {f.read_text() for f in Path(os.environ["TV_QUERIES"]).glob("*-0.smt2")}
if question not in domains and answer.strip() == "sat":
    Path(os.environ["TV_LIED"]).write_text(question)
    answer = "unsat\n"
sys.stdout.write(answer)
""")
    liar.chmod(0o700)
    counterexample = tmp / "witness.smt2"
    run(*replay, rejects="AnTT rejected translation evidence", overrides={
        "LLVM_BIN": str(tmp / "opt"), "TV_LLVM": str(llvm),
        "DANGER_Z3": str(liar), "REAL_SOLVER": os.getenv("DANGER_Z3", "z3"),
        "TV_QUERIES": str(bundle / "queries"), "TV_LIED": str(counterexample),
    })
    require(counterexample.is_file() and
            run(os.getenv("DANGER_Z3", "z3"), "-smt2", counterexample).strip() == "sat",
            "false-UNSAT test never concealed a real counterexample")
    print("PASS  AnTT rejected false UNSAT for a miscompiled function")

    # Exercise the requested transformations in the real optimizer pipeline.
    # The signed increment is safe on -8..=8. A nuw promise fails at -1.
    choice = tmp / "choice.rs"
    choice.write_text("""#[ensures(|r| r == x + 1)]
#[requires(x >= -8 && x <= 8)]
fn offset(x: i32) -> i32 { x + 1 }

#[ensures(|r| r == 23 || r == 29)]
pub fn threshold(x: u32) -> u32 { if x < 100 { 23 } else { 29 } }

#[ensures(|r| r <= 127)]
pub fn low(x: u8) -> u8 { x & 127 }

#[ensures(|r| r <= 128)]
pub fn increment_low(x: u8) -> u8 { low(x) + 1 }
""")
    cases = [danger, "build", choice, "--release", "--verify-codegen", "-o"]
    run(*cases, tmp / "choice.o")
    normal = (tmp / "choice.o.tv" / "optimized.ll").read_text()
    ext = ("@low(i8 zeroext %arg0)", "@low(i8 %arg0)")
    if ext[0] not in normal:
        # Linux entry points accept arbitrary register padding.
        ext = ext[::-1]
    mismatch = "ir-opt: translation counterexample"
    branch = "icmp ult i32 %arg0, "
    for kind, old, new, error in [
        ("signedness", "add nsw i32 %arg0, 1", "add nuw i32 %arg0, 1", mismatch),
        ("stronger", branch + "100", branch + "99", mismatch),
        ("weaker", branch + "100", branch + "101", mismatch),
        ("extension", *ext, "LLVM argument ABI extension mismatch"),
    ]:
        require(normal.count(old) == 1, f"unexpected optimizer output for {kind}")
        out = tmp / f"{kind}.o"
        run(*cases, out, rejects=error, overrides={
            "LLVM_BIN": str(tmp / "opt"), "TV_LLVM": str(llvm),
            "TV_MUTATE_FROM": old, "TV_MUTATE_TO": new,
        })
        require(not out.exists() and not Path(str(out) + ".tv").exists(),
                f"published {kind} mutation")
        print("PASS  rejected", kind, "mutation")

    # On x86-64 the LLVM result still has an explicit extension, even
    # though excess bits in an incoming argument are unconstrained.
    low = next(line for line in normal.splitlines() if line.startswith("define ") and " @low(" in line)
    if "zeroext " in low.split(" @low(")[0]:
        out = tmp / "missing-result-extension.o"
        run(*cases, out, rejects="LLVM return ABI extension mismatch", overrides={
            "LLVM_BIN": str(tmp / "opt"), "TV_LLVM": str(llvm),
            "TV_MUTATE_FROM": low, "TV_MUTATE_TO": low.replace("zeroext ", "", 1),
        })
        require(not out.exists() and not Path(str(out) + ".tv").exists(),
                "published missing result extension")
        print("PASS  rejected dropped zeroext on narrow result")

    abi = tmp / "widths.rs"
    abi.write_text("""#[ensures(|r| r == (x < y))]
pub fn less(x: i32, y: i32) -> bool { x < y }

#[ensures(|r| r == !x)]
pub fn invert(x: bool) -> bool { !x }

#[ensures(|r| r == 17 || r == 22)]
pub fn answer(x: bool) -> i32 { if x { 17 } else { 22 } }
#[ensures(|r| r == (x as i32))]
pub fn widen_signed(x: i16) -> i32 { x as i32 }

#[ensures(|r| r == (x as u32))]
pub fn widen_unsigned(x: u16) -> u32 { x as u32 }
""")
    compiled = tmp / "widths.o"
    run(danger, "build", abi, "--release", "--verify-codegen", "-o", compiled)
    require(len(list((tmp / "widths.o.tv").glob("*.tvcert"))) == 5, "incomplete ABI proof")
    print("PASS  Boolean parameters and returns, signed and unsigned widening")
    if platform.system() == "Linux" and platform.machine() == "x86_64":
        # Force arbitrary padding. An ordinary C caller often establishes
        # the very extension whose omission in the callee we want to catch.
        harness = tmp / "caller.c"
        harness.write_text(r"""#include <stdint.h>
extern int32_t signed_padding(uint32_t);
extern uint32_t unsigned_padding(uint32_t);
extern uint8_t bool_padding(uint32_t);
__asm__(".text\n"
        "signed_padding: jmp widen_signed\n"
        "unsigned_padding: jmp widen_unsigned\n"
        "bool_padding: jmp invert\n");
int main(void) {
    for (uint32_t n = 0; n < 65536; ++n) {
        uint32_t high = n << 16;
        if (signed_padding(high | 0x8000) != -32768 ||
            signed_padding(high | 0x7fff) != 32767 ||
            unsigned_padding(high | 0xfedc) != 0xfedc ||
            bool_padding((n << 8) | 1) != 0 ||
            bool_padding(n << 8) != 1) return 1;
    }
    return 0;
}
""")
        run("cc", "-O2", "-no-pie", harness, compiled, "-o", tmp / "caller")
        run(tmp / "caller")
        print("PASS  327680 System V calls with arbitrary padding")

    array = tmp / "array.rs"
    array.write_text("""#[requires(i < 4)]
#[ensures(|r| r <= 255)]
pub fn byte(x: u8, y: u8, z: u8, w: u8, i: usize) -> u32 {
    let data = [x, y, z, w];
    data[i] as u32
}
""")
    array_args = [danger, "build", array, "--release", "--verify-codegen", "-o"]
    run(*array_args, tmp / "array.o")
    run(mirror, "replay-codegen", tmp / "array.o")
    for tool, label in (("opt", "ir-opt"), ("llc", "opt-asm")):
        damaged = tmp / f"array-{tool}.o"
        run(*array_args, damaged, rejects=f"{label}: translation counterexample",
            overrides={"LLVM_BIN": str(tmp / tool), "TV_LLVM": str(llvm),
                       "TV_MUTATE_FROM": "store i8 %arg1, ptr",
                       "TV_MUTATE_TO": "store i8 %arg2, ptr"})
        require(not damaged.exists() and not Path(str(damaged) + ".tv").exists(),
                "published a corrupted array read")
    print("PASS  private byte array, rejected swapped local value at both stages")

    shifts = tmp / "shifts.rs"
    shifts.write_text("""#[requires(k < 32)]
#[ensures(|r| r <= x)]
pub fn shrink(x: u32, k: u32) -> u32 { x >> k }

#[requires(k < 64)]
#[ensures(|r| r == (x << k))]
pub fn shifted(x: u64, k: u32) -> u64 { x << k }

#[requires(k < 32)]
#[ensures(|r| r == (x >> k))]
pub fn signed_shrink(x: i32, k: u32) -> i32 { x >> k }
""")
    run(danger, "build", shifts, "--release", "--verify-codegen", "-o", tmp / "shifts.o")
    require({p.stem for p in (tmp / "shifts.o.tv").glob("*.tvcert")} ==
            {"shrink", "shifted", "signed_shrink"}, "incomplete variable shift proof")
    print("PASS  variable shifts at signed and unsigned widths")

    guards = tmp / "guards.rs"
    guards.write_text("""#[requires(flag == true)]
#[ensures(|r| r == v)]
pub fn only_true(flag: bool, v: i32) -> i32 { if flag { v } else { 7 } }
#[requires(!flag)]
#[ensures(|r| r == v)]
pub fn only_false(flag: bool, v: i32) -> i32 { if flag { 8 } else { v } }
#[requires(ready)]
#[ensures(|r| r)]
pub fn yes(ready: bool) -> bool { ready }

#[requires(n != 0 && (n & (n - 1)) == 0)]
#[ensures(|r| r == (n - 1))]
fn mask(n: u32) -> u32 { n - 1 }

#[ensures(|r| r == 15)]
pub fn low_four() -> u32 { mask(16) }

#[requires(0 <= x && 31 >= x)]
#[ensures(|r| r == x)]
pub fn rev(x: i32) -> i32 { x }
#[requires(bytes.len() > i && 0 < bytes.len())]
#[ensures(|r| r <= 255)]
pub fn revslice(bytes: &[u8], i: usize) -> u32 { bytes[i] as u32 }
""")
    checked = tmp / "guards.o"
    run(danger, "build", guards, "--release", "--verify-codegen", "-o", checked)
    evidence = tmp / "guards.o.tv"
    facts = (evidence / "inputs/0.pfacts").read_text().splitlines()
    for fact in ("param_nonzero mask 0", "param_pow2 mask 0", "param_range only_false 0 0 0 u",
                 "param_range only_true 0 1 1 u", "param_range yes 0 1 1 u",
                 "param_range rev 0 0 31 s", "tv_compare revslice len0 > const0",
                 "tv_compare revslice len0 > arg1"):
        require(facts.count(fact) == 1, f"missing or duplicated {fact}")
    require(len(list(evidence.glob("*.tvcert"))) == 7, "missing guard proof")
    # low_four has no arguments. It must be discovered through the same
    # deterministic reference list as functions with arguments.
    raw = (evidence / "input.ll").read_text()
    require(raw.count("::__danger_tv_roots::list#") == 1, "missing dedicated TV root")
    run(mirror, "replay-codegen", checked)
    print("PASS  Boolean domains, reversed bounds and a guarded power-of-two mask")

    # LLVM 19 and 22 infer different lower limits. Tightening either to
    # [0, 1) makes the call poison for every admitted power of two.
    population = "i32 @llvm.ctpop.i32"
    optimized = (evidence / "optimized.ll").read_text()
    if population in optimized:
        variants = [f"range(i32 {lo}, 33) {population}" for lo in (0, 1)]
        matched = [pattern for pattern in variants if pattern in optimized]
        require(len(matched) == 1, "unknown ctpop range")
        out = tmp / "bad-count.o"
        run(danger, "build", guards, "--release", "--verify-codegen", "-o", out,
            rejects="ir-opt: translation counterexample",
            overrides={"LLVM_BIN": str(tmp / "opt"), "TV_LLVM": str(llvm),
                       "TV_MUTATE_FROM": matched[0], "TV_MUTATE_TO": f"range(i32 0, 1) {population}"})
        require(not out.exists() and not (tmp / "bad-count.o.tv").exists(),
                "published poison from a false intrinsic result range")
        print("PASS  rejected a false population count range")

    relations = tmp / "relcases.rs"
    relations.write_text("""#[requires(i < bytes.len())]
#[ensures(|r| r <= 255)]
pub fn checked_byte(bytes: &[u8], i: usize) -> u32 { bytes[i] as u32 }

#[requires(x <= y)]
#[ensures(|r| r == y - x)]
pub fn gap(x: u32, y: u32) -> u32 { y - x }
""")
    target = tmp / "relations.o"
    ref = tmp / "relations.o.tv"
    run(danger, "build", relations, "--release", "--verify-codegen", "-o", target)
    run(mirror, "replay-codegen", target)
    version, crate, arch, triple, layout, count, files = (ref / "inputs.tv").read_text().splitlines()[:7]
    require((version, files) == ("tv1", "1"), "unexpected evidence format")
    facts = (ref / "inputs/0.pfacts").read_text()
    bound = "tv_compare checked_byte arg1 < len0"
    require(facts.splitlines().count(bound) == 1 and "tv_compare gap arg0 <= arg1" in facts,
            "missing relational premises")
    print("PASS  slice index and dependent scalar contracts, replay")

    def reject_input(label, text, reason, overrides=None):
        path = tmp / f"{label}.pfacts"
        path.write_text(text)
        out = tmp / f"{label}.o"
        run(mirror, "--proof-facts", path, "--verify-codegen", "--crate", crate,
            "--target", arch, "--target-triple", triple, "--target-datalayout", layout,
            "--output", out, *(ref / "inputs" / f"{i}.rtm" for i in range(int(count))),
            rejects=reason, overrides=overrides)
        require(not out.exists() and not Path(str(out) + ".tv").exists(),
                f"published invalid {label} premise")
        print("PASS  rejected", label)

    # Adding a promise that the function never uses is still a semantic
    # change when that promise can be false. Check both the parameter and
    # the selected byte, using a genuine LLVM assume bundle on the latter.
    optimized = (ref / "optimized.ll").read_text()
    block = optimized.split("@checked_byte(", 1)[1].split("\n}", 1)[0]
    load, = [line for line in block.splitlines() if " = load i8, ptr " in line]
    byte = load.split("ptr ", 1)[1].split(",", 1)[0]
    for label, old, new in [
        ("two-byte-argument", "@checked_byte(ptr ", "@checked_byte(ptr dereferenceable(2) "),
        ("misaligned-byte", load,
         f'  call void @llvm.assume(i1 true) [ "align"(ptr {byte}, i64 2) ]\n{load}'),
        ("two-byte-access", load,
         f'  call void @llvm.assume(i1 true) [ "dereferenceable"(ptr {byte}, i64 2) ]\n{load}'),
    ]:
        reject_input(label, facts, "checked_byte: ir-opt: translation counterexample", {
            "LLVM_BIN": str(tmp / "opt"), "TV_LLVM": str(llvm),
            "TV_MUTATE_FROM": old, "TV_MUTATE_TO": new,
        })

    # Exclude just byte 255. The first mutation poisons an observed
    # value. The second adds an unused load whose noundef obligation
    # still has to be established even if llc deletes it altogether.
    require("!70000" not in optimized and "!70001" not in optimized,
            "metadata identifier collision")
    extra_load = f"  %tv_unused = load i8, ptr {byte}, align 1"
    for label, replacement in [
        ("false-byte-range", f"{load}, !range !70000"),
        ("unused-byte-noundef", f"{extra_load}, !range !70000, !noundef !70001\n{load}"),
    ]:
        reject_input(label, facts, "checked_byte: ir-opt: translation counterexample", {
            "LLVM_BIN": str(tmp / "opt"), "TV_LLVM": str(llvm),
            "TV_MUTATE_FROM": load, "TV_MUTATE_TO": replacement,
            "TV_APPEND_METADATA": "\n!70000 = !{i8 0, i8 -1}\n!70001 = !{}\n",
        })

    # Exactly one readable byte follows from i < bytes.len(). Check and
    # replay this true strengthening with the same opt transformation.
    valid = tmp / "one-byte.o"
    one_byte = {
        "LLVM_BIN": str(tmp / "opt"), "TV_LLVM": str(llvm),
        "TV_MUTATE_FROM": load,
        "TV_MUTATE_TO": (f'  call void @llvm.assume(i1 true) [ "align"(ptr {byte}, i64 1), '
                         f'"dereferenceable"(ptr {byte}, i64 1) ]\n{load}'),
    }
    run(danger, "build", relations, "--release", "--verify-codegen", "-o", valid,
        overrides=one_byte)
    run(mirror, "replay-codegen", valid, overrides=one_byte)
    print("PASS  proved the selected byte was accessible and replayed its assumptions")

    # Recheck the same two functions from a format 2 document. Use the
    # canonical decoded-MIR digest, not the hash of the enclosing .rtm.
    bindings = {}
    for name in ("checked_byte", "gap"):
        lines = (ref / f"{name}.tvcert").read_text().splitlines()
        digest, = [line.split()[1] for line in lines if line.startswith("mir ")]
        bindings[name] = f"bind {name} mir_sha256 {digest}\n"
    bound_text = facts.replace("format 1\n", "format 2\n" + "".join(bindings.values()))
    bound_path = tmp / "bound.pfacts"
    bound_path.write_text(bound_text)
    out = tmp / "bound.o"
    run(mirror, "--proof-facts", bound_path, "--verify-codegen", "--crate", crate,
        "--target", arch, "--target-triple", triple, "--target-datalayout", layout,
        "--output", out, *(ref / "inputs" / f"{i}.rtm" for i in range(int(count))))
    require(out.read_bytes() == target.read_bytes(), "binding changed emitted code")
    run(mirror, "replay-codegen", out)
    print("PASS  identical format 2 code with MIR-bound relational premises")

    selected = tmp / "selected.ll"
    filtered = [mirror, "emit", "--verify-codegen", "--proof-facts", bound_path,
                "--crate", crate, "--target", arch, "--target-triple", triple,
                "--target-datalayout", layout, "--output", selected,
                *(ref / "inputs" / f"{i}.rtm" for i in range(int(count)))]
    run(*filtered, "--verify-codegen-fn", "check", rejects="missing MIR")
    run(*filtered, "--verify-codegen-fn", "gap", "--verify-codegen-fn", crate + "::gap",
        rejects="invalid or duplicate TV export")
    sidecar = tmp / "selected.ll.tvcert.json"
    sidecar.write_text("occupied")
    run(*filtered, "--verify-codegen-fn", "gap", rejects="publishing")
    selected_dir = tmp / "selected.ll.tv"
    require(not selected.exists() and not selected_dir.exists() and sidecar.read_text() == "occupied",
            "failed publication overwrote the LLVM summary")
    sidecar.unlink()
    run(*filtered, "--verify-codegen-fn", "gap")
    report = json.loads(sidecar.read_text())
    item, = report["functions"]
    require(report["scope"] == "mir-to-object" and item["name"] == "gap" and
            item["tvcert_sha256"] == hashlib.sha256((selected_dir / "gap.tvcert").read_bytes()).hexdigest(),
            "LLVM summary does not identify the exact MIR check")
    original_report = sidecar.read_bytes()
    sidecar.write_bytes(original_report + b" ")
    run(mirror, "replay-codegen", selected, rejects="changed LLVM summary")
    sidecar.write_bytes(original_report)
    require([p.stem for p in selected_dir.glob("*.tvcert")] == ["gap"],
            "wrong selection of MIR proofs")
    run(mirror, "replay-codegen", selected)
    selection = selected_dir / "inputs.tv"
    saved_selection = selection.read_text()
    selection.write_text(saved_selection.replace("\ngap\n", "\nchecked_byte\n"))
    run(mirror, "replay-codegen", selected, rejects="TV replay mismatch")
    print("PASS  exact MIR selection through replay, altered export rejected")
    reject_input("stale-mir", bound_text.replace(bindings["gap"],
                 "bind gap mir_sha256 " + "0" * 64 + "\n"), "mir_sha256 mismatch")
    reject_input("unbound-guard", "format 2\n" + bound + "\n", "not bound to a mir_sha256")
    reject_input("unbound-fact", "format 2\nno_overflow gap\n", "not bound to a mir_sha256")
    reject_input("swapped-mir", bound_text.replace(bindings["gap"],
                 bindings["checked_byte"].replace("checked_byte", "gap")), "mir_sha256 mismatch")

    reject_input("one-past-end", facts.replace("arg1 < len0", "arg1 <= len0"),
                 "mir-ir: translation counterexample")
    reject_input("contradiction", facts + "tv_compare checked_byte arg1 >= len0\n",
                 "inconsistent preconditions")
    reject_input("integer-length", facts.replace("len0", "len1"), "invalid projection len1")
    reject_input("slice-address", facts.replace("len0", "arg0"), "invalid projection arg0")
    reject_input("duplicate-comparison", facts + bound + "\n", "repeated TV comparison")
    for value in ["-1", "4294967296", "01"]:
        reject_input(f"out-of-domain-{value}", facts + f"tv_compare gap arg1 != const{value}\n",
                     "invalid TV constant")
    # The solver's proposed witness need not be trusted. Preserve names,
    # sorts and widths but make the slice empty with index zero.
    solver = tmp / "bad-witness"
    solver.write_text(r"""#!/usr/bin/env python3
import os
import re
import subprocess
import sys
query = sys.stdin.read()
result = subprocess.check_output([os.environ["REAL_SOLVER"], *sys.argv[1:]], input=query, text=True)
if "(get-value" in query:
    result = re.sub(r"#x[0-9a-fA-F]{16}", "#x0000000000000000", result)
sys.stdout.write(result)
""")
    solver.chmod(0o700)
    reject_input("false-domain-witness", facts, "AnTT rejected translation evidence",
                 {"DANGER_Z3": str(solver), "REAL_SOLVER": os.getenv("DANGER_Z3", "z3")})

    # The original SAT witness is part of the receipt. Even when another
    # solver proposes a different assignment, replay must validate the
    # recorded words. The domain predicate itself still comes from the MIR
    # signature and proof facts, never from the receipt.
    run(mirror, "replay-codegen", target,
        overrides={"DANGER_Z3": str(solver), "REAL_SOLVER": os.getenv("DANGER_Z3", "z3")})
    receipt = ref / "checked_byte.tvcert"
    original = receipt.read_text()
    sample, = [row for row in original.splitlines() if row.startswith("sample ")]
    require(len(sample.split()) == 4, "incomplete slice sample")
    for row, failure in (("sample 1 0 0", "AnTT rejected translation evidence"),
                         ("sample 1 1", "invalid domain sample"),
                         ("sample 1 1 18446744073709551616", "invalid domain sample")):
        receipt.write_text(original.replace(sample, row))
        run(mirror, "replay-codegen", target, rejects=failure)
    receipt.write_text(original)
    run(mirror, "replay-codegen", target)
    print("PASS  replay checks the recorded domain sample, including arity and width")

    # Keep the genuine AnTT verdict, then damage one staged file. At this
    # point the proofs have already been checked. Publication must consult
    # the hashes of the original buffers, even for new destinations.
    change_after = tmp / "alter-after-check"
    change_after.write_text(r"""#!/usr/bin/env python3
import os
from pathlib import Path
import subprocess
import sys

subprocess.run([os.environ["REAL_ANTT"], *sys.argv[1:]], check=True)
path = Path(sys.argv[-1]).parent / os.environ["TV_CHANGE"]
with path.open("ab") as f:
    f.write(b"\n")
""")
    change_after.chmod(0o700)
    for i, file in enumerate(("code.o", "inputs/0.pfacts", "gap.tvcert", "src/Instances.antt",
                              "queries/gap-1.smt2", "extra")):
        error = "unexpected staged evidence" if file == "extra" else "TV evidence changed during validation"
        reject_input(f"changed-after-verdict-{i}", facts, error, {
            "ANTT": str(change_after), "REAL_ANTT": os.getenv("ANTT", "antt"), "TV_CHANGE": file,
        })

    # Standalone MIR can request atomic lowering. Give the same request to
    # an exclusive byte operation, a shared operation and a SeqCst one.
    # Only the first satisfies the compositional boundary.
    writer = tmp / "write-test-mir"
    run(os.getenv("RUSTC", "rustc"), "--edition", "2024",
        Path(__file__).with_name("write_test_mir.rs"), "-o", writer)
    kernel = int(count) - 1
    run(writer, ref / f"inputs/{kernel}.rtm", tmp)
    # Only this reader test uses a synthetic whole-program envelope.
    # The input to TV is still the exact MIR checked against the digest.
    whole = tmp / "program.mir"
    digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    supplied = tmp / "whole.pfacts"
    supplied.write_text("format 1\nno_overflow identity\n")
    header = ref / f"inputs/{kernel}.rtm.references"
    extract = [mirror, "emit", "--verify-codegen", "--proof-facts", supplied,
               "--target", arch, "--target-triple", triple, "--target-datalayout", layout,
               "--references", header, "--verified"]
    out = tmp / "identity.o"
    run(*extract, whole, "--sha256", digest(whole), "--output", out)
    only = tmp / "identity.o.tv"
    require([p.stem for p in only.glob("*.tvcert")] == ["identity"],
            "unexpected function in verified program selection")
    require((only / "inputs/program.mir").read_bytes() == whole.read_bytes(),
            "failed to pin verdict bytes")
    run(mirror, "replay-codegen", out)
    invalid = tmp / "bad-output.o"
    for file, reason in (("no-entry.mir", "missing verified entry point"),
                         ("bad-entry.mir", "entry point ID"),
                         ("duplicate.mir", "duplicate verified MIR function")):
        run(*extract, tmp / file, "--sha256", digest(tmp / file), "--output", invalid,
            rejects=reason)
    run(*extract, whole, "--sha256", "0" * 64, "--output", invalid, rejects="SHA-256 mismatch")
    run(*extract, whole, "--sha256", digest(whole), "--output", invalid,
        ref / f"inputs/{kernel}.rtm", rejects="no additional MIR")
    saved = (only / "inputs/program.mir").read_bytes()
    corrupt = saved[:-1] + bytes([saved[-1] ^ 1])
    (only / "inputs/program.mir").write_bytes(corrupt)
    run(mirror, "replay-codegen", out, rejects="SHA-256 mismatch")
    (only / "inputs/program.mir").write_bytes(saved)
    whole.write_bytes(corrupt)
    run(*extract, whole, "--sha256", digest(whole), "--output", invalid,
        rejects="checksum differs")
    require(not invalid.exists() and not (tmp / "bad-output.o.tv").exists(),
            "published a failed verdict extraction")
    print("PASS  verdict format, entry point, duplicate bodies, both checksums and isolated replay")

    premise = tmp / "atomics.pfacts"
    premise.write_text("format 1\natomic_order f monotonic\n")
    atomic = [mirror, "--verify-codegen", "--proof-facts", premise, "--crate", "exclusive",
              "--target", arch, "--target-triple", triple, "--target-datalayout", layout,
              *(ref / "inputs" / f"{i}.rtm" for i in range(kernel))]
    run(*atomic, tmp / "exclusive.rtm", "--output", tmp / "atomic.o")
    for file in ("input.ll", "optimized.ll"):
        text = (tmp / "atomic.o.tv" / file).read_text()
        require("load atomic i8" in text and "store atomic i8" in text
                and text.count(" monotonic, align 1") == 2, "expected two monotonic operations")
    run(mirror, "replay-codegen", tmp / "atomic.o")
    for variant, error in [("shared", "separate concurrency proof"),
                           ("seqcst", "unsupported intrinsic")]:
        out = tmp / f"{variant}.o"
        run(*atomic, tmp / f"{variant}.rtm", "--output", out, rejects=error)
        require(not out.exists() and not Path(str(out) + ".tv").exists(),
                f"published {variant} atomic weakening")
    print("PASS  exclusive atomics, rejected shared and SeqCst weakening")

    # Compare memory even when the function returns the original byte.
    # pair() must work both when i == j and when the writes are disjoint.
    writes = tmp / "memory.rs"
    writes.write_text("""#[requires(i < buf.len())]
#[ensures(|r| r <= 255)]
pub fn update(buf: &mut [u8], i: usize, value: u8) -> u32 {
    let old = buf[i];
    buf[i] = value;
    old as u32
}

#[requires(buf.len() >= 2)]
#[ensures(|r| r == r)]
pub fn exchange(buf: &mut [u8]) -> u8 {
    let a = buf[0];
    let b = buf[1];
    buf[0] = b;
    buf[1] = a;
    a
}

#[requires(i < buf.len() && j < buf.len())]
#[ensures(|r| r <= 255)]
pub fn pair(buf: &mut [u8], i: usize, j: usize, v: u8) -> u32 {
    buf[i] = v;
    buf[j] = 0;
    buf[i] as u32
}
""")
    commands = [danger, "build", writes, "--release", "--verify-codegen", "-o"]
    run(*commands, tmp / "memory.o")
    require({p.stem for p in (tmp / "memory.o.tv").glob("*.tvcert")} ==
            {"update", "pair", "exchange"}, "incomplete memory proof")
    for tool, stage in (("opt", "ir-opt"), ("llc", "opt-asm")):
        out = tmp / f"wrong-{tool}-store.o"
        run(*commands, out, rejects=f"{stage}: translation counterexample", overrides={
            "LLVM_BIN": str(tmp / tool), "TV_LLVM": str(llvm),
            "TV_MUTATE_FROM": "store i8 %arg3, ptr", "TV_MUTATE_TO": "store i8 0, ptr",
        })
        require(not out.exists() and not Path(str(out) + ".tv").exists(),
                f"published incorrect {stage} store")
        print("PASS  rejected memory-only change at", stage)

    # A unit result has no register to compare. Only the final byte
    # memory distinguishes the original code from a deleted store.
    unit = tmp / "unit.rs"
    unit.write_text("""#[requires(i < buf.len())]
pub fn put(buf: &mut [u8], i: usize, v: u8) { buf[i] = v; }
""")
    unit_args = [danger, "build", unit, "--release", "--verify-codegen", "-o"]
    run(*unit_args, tmp / "unit.o")
    run(mirror, "replay-codegen", tmp / "unit.o")
    unit_ir = (tmp / "unit.o.tv/optimized.ll").read_text()
    require("void @put(" in unit_ir, "unexpected unit export")
    for tool, stage in (("opt", "ir-opt"), ("llc", "opt-asm")):
        out = tmp / f"unit-{tool}.o"
        run(*unit_args, out, rejects=f"{stage}: translation counterexample", overrides={
            "LLVM_BIN": str(tmp / tool), "TV_LLVM": str(llvm),
            "TV_MUTATE_FROM": "store i8 %arg3, ptr", "TV_MUTATE_TO": "; removed",
        })
        require(not out.exists() and not Path(str(out) + ".tv").exists(),
                f"published deleted {stage} store")
    print("PASS  unit result and deleted store at both stages")

    # LLVM 19 on x86 emits MOV [RDI+1], DH here, without a REX prefix.
    # Recompile with the low byte in both positions. Neither the return
    # value nor the rest of the stores can expose this mutation.
    packed = tmp / "packed.rs"
    packed.write_text("""#[requires(buf.len() >= 8)]
#[ensures(|r| r == 8)]
pub fn encode(buf: &mut [u8], value: u64) -> u32 {
    buf[0] = value as u8;
    buf[1] = (value >> 8) as u8;
    buf[2] = (value >> 16) as u8;
    buf[3] = (value >> 24) as u8;
    buf[4] = (value >> 32) as u8;
    buf[5] = (value >> 40) as u8;
    buf[6] = (value >> 48) as u8;
    buf[7] = (value >> 56) as u8;
    8
}
""")
    commands = [danger, "build", packed, "--release", "--verify-codegen", "-o"]
    run(*commands, tmp / "packed.o")
    out = tmp / "bad-packed.o"
    run(*commands, out, rejects="opt-asm: translation counterexample", overrides={
        "LLVM_BIN": str(tmp / "llc"), "TV_LLVM": str(llvm),
        "TV_MUTATE_FROM": "lshr i64 %arg2, 8", "TV_MUTATE_TO": "lshr i64 %arg2, 0",
    })
    require(not out.exists() and not Path(str(out) + ".tv").exists(),
            "published duplicated low byte")
    print("PASS  packed word stores and a changed second byte")

    words = tmp / "words.rs"
    words.write_text("""#[requires(x > -2147483648)]
#[ensures(|r| r >= 0)]
pub fn magnitude(x: i32) -> i32 { if x < 0 { -x } else { x } }

#[ensures(|r| r >> 24 == (x & 255))]
pub fn reverse_bytes(x: u32) -> u32 {
    ((x & 255) << 24) | ((x & 65280) << 8) | ((x >> 8) & 65280) | (x >> 24)
}

#[ensures(|r| r == (x << 8) | (x >> 24))]
pub fn rotate(x: u32) -> u32 { (x << 8) | (x >> 24) }

#[ensures(|r| r <= x)]
pub fn floor_sub(x: u32, y: u32) -> u32 { if x > y { x - y } else { 0 } }
""")
    compiled = tmp / "words.o"
    commands = [danger, "build", words, "--release", "--verify-codegen", "-o"]
    run(*commands, compiled)
    run(mirror, "replay-codegen", compiled)
    print("PASS  absolute value, byte swap, rotation and saturating subtraction")
    for tool, stage in (("opt", "ir-opt"), ("llc", "opt-asm")):
        out = tmp / f"wrong-{tool}-rotation.o"
        run(*commands, out, rejects=f"{stage}: translation counterexample", overrides={
            "LLVM_BIN": str(tmp / tool), "TV_LLVM": str(llvm),
            "TV_MUTATE_FROM": "@llvm.fshl.i32(i32 %arg0, i32 %arg0, i32 8)",
            "TV_MUTATE_TO": "@llvm.fshl.i32(i32 %arg0, i32 %arg0, i32 9)",
        })
        require(not out.exists() and not Path(str(out) + ".tv").exists(),
                f"published incorrect {stage} rotation")
        print("PASS  rejected changed rotation count at", stage)

    divide = tmp / "division.rs"
    divide.write_text("""#[requires(y != 0)]
#[ensures(|r| r == x / y)]
pub fn quotient(x: u32, y: u32) -> u32 { x / y }

#[requires(y > 0)]
#[ensures(|r| r == x / y)]
pub fn signed_quotient(x: i32, y: i32) -> i32 { x / y }

#[requires(y != 0)]
#[ensures(|r| r == x % y)]
pub fn remainder(x: u64, y: u64) -> u64 { x % y }

#[requires(y > 0)]
#[ensures(|r| r == x % y)]
pub fn signed_remainder(x: i64, y: i64) -> i64 { x % y }
""")
    commands = [danger, "build", divide, "--release", "--verify-codegen", "-o"]
    run(*commands, tmp / "division.o")
    for tool, stage in (("opt", "ir-opt"), ("llc", "opt-asm")):
        out = tmp / f"wrong-{tool}-division.o"
        run(*commands, out, rejects=f"{stage}: translation counterexample", overrides={
            "LLVM_BIN": str(tmp / tool), "TV_LLVM": str(llvm),
            "TV_MUTATE_FROM": "sdiv i32 %arg0, %arg1",
            "TV_MUTATE_TO": "udiv i32 %arg0, %arg1",
        })
        require(not out.exists() and not Path(str(out) + ".tv").exists(),
                f"published incorrect {stage} quotient")
        print("PASS  rejected unsigned substitution for signed division at", stage)

    constants = tmp / "constant_division.rs"
    constants.write_text("""#[ensures(|r| r <= x)]
pub fn hundreds(x: u64) -> u64 { x / 100 }

#[ensures(|r| r <= x)]
pub fn twenty_fifths(x: u64) -> u64 { x / 25 }

#[ensures(|r| r <= x)]
pub fn tenths(x: u32) -> u32 { x / 10 }
""")
    commands = [danger, "build", constants, "--release", "--verify-codegen", "-o"]
    emitted = tmp / "constant_division.o"
    run(*commands, emitted)
    run(mirror, "replay-codegen", emitted)
    for item in ("hundreds", "twenty_fifths", "tenths"):
        receipt = tmp / "constant_division.o.tv" / f"{item}.tvcert"
        text = receipt.read_text()
        require("query asm-unsigned-quotient-1 unsat " in text and
                "query opt-asm unsat " in text and "link opt-asm 3 4" in text,
                f"{item}: a quotient lemma and a result comparison are both required")
    print("PASS  widened products, reciprocal corrections and input shifts")
    out = tmp / "wrong-constant-division.o"
    run(*commands, out, rejects="hundreds: opt-asm: translation counterexample", overrides={
        "LLVM_BIN": str(tmp / "llc"), "TV_LLVM": str(llvm),
        "TV_MUTATE_FROM": "udiv i64 %arg0, 100",
        "TV_MUTATE_TO": "udiv i64 %arg0, 10",
    })
    require(not out.exists() and not Path(str(out) + ".tv").exists(),
            "accepted a valid reciprocal for the wrong divisor")
    print("PASS  rejected a correct machine sequence for a different divisor")

    # Keep negative divisors in the domain. Only 0 and -1 are excluded.
    guards = tmp / "division_guards.rs"
    guards.write_text("""#[requires(y != 0 && y != -1)]
#[ensures(|r| r == x / y)]
pub fn quotient(x: i32, y: i32) -> i32 { x / y }

#[requires(-1 != b && 0 != b)]
#[ensures(|r| r == a % b)]
pub fn remainder(a: i64, b: i64) -> i64 { a % b }

#[requires(x != 11)]
#[ensures(|r| r == 0)]
pub fn excluded(x: u32) -> i32 { if x == 11 { 1 } else { 0 } }
""")
    output = tmp / "division_guards.o"
    run(danger, "build", guards, "--release", "--verify-codegen", "-o", output)
    run(mirror, "replay-codegen", output)
    saved = tmp / "division_guards.o.tv"
    inputs = saved / "inputs"
    clauses = (inputs / "0.pfacts").read_text()
    for premise in ["tv_compare quotient arg1 != const-1",
                    "tv_compare remainder arg1 != const-1", "tv_compare excluded arg0 != const11"]:
        require(clauses.splitlines().count(premise) == 1, "missing " + premise)
    weaker = tmp / "allow-overflow.pfacts"
    weaker.write_text(clauses.replace("tv_compare quotient arg1 != const-1\n", ""))
    _, module, arch, triple, layout, nmirs = (saved / "inputs.tv").read_text().splitlines()[:6]
    rejected = tmp / "allow-overflow.o"
    reason = run(mirror, "--proof-facts", weaker, "--verify-codegen", "--crate", module,
                 "--target", arch, "--target-triple", triple, "--target-datalayout", layout,
                 "--output", rejected, *(inputs / f"{i}.rtm" for i in range(int(nmirs))),
                 rejects="quotient: mir-ir: translation counterexample")
    require("#x80000000" in reason and "#xffffffff" in reason, "wrong division witness")
    require(not rejected.exists() and not Path(str(rejected) + ".tv").exists(),
            "published overflowing signed division")
    print("PASS  removing a signed divisor exclusion exposed MIN / -1")

    alternatives = tmp / "alternatives.rs"
    alternatives.write_text("""#[requires(y != 0 && (x != -2147483648 || y != -1))]
#[ensures(|r| r == x / y)]
pub fn safe_quotient(x: i32, y: i32) -> i32 { x / y }

#[requires(x == 0 || x == 255)]
#[ensures(|r| r == x)]
pub fn edge(x: u8) -> u8 { if x == 0 { 0 } else { 255 } }

#[requires(i < bytes.len() || bytes.len() == 0)]
#[ensures(|r| r <= 255)]
pub fn read(bytes: &[u8], i: usize) -> u32 { if bytes.len() == 0 { 0 } else { bytes[i] as u32 } }
""")
    output = tmp / "alternatives.o"
    commands = [danger, "build", alternatives, "--release", "--verify-codegen", "-o"]
    run(*commands, output)
    run(mirror, "replay-codegen", output)
    saved = tmp / "alternatives.o.tv"
    inputs = saved / "inputs"
    clauses = (inputs / "0.pfacts").read_text()
    premises = {
        "edge": "arg0 == const0 || arg0 == const255",
        "read": "arg1 < len0 || len0 == const0",
        "safe_quotient": "arg0 != const-2147483648 || arg1 != const-1",
    }
    require(sorted(clauses.splitlines()) == sorted([
        "format 1", "param_nonzero safe_quotient 1",
        *(f"tv_compare {name} {terms}" for name, terms in premises.items())
    ]), "a disjunct was dropped or treated as an unconditional premise")
    for name, terms in premises.items():
        receipt = (saved / f"{name}.tvcert").read_text().splitlines()
        require([s for s in receipt if s.startswith("requires ")] == [f"requires {terms}"],
                f"lost a disjunction for {name}")
    print("PASS  exact signed division, two endpoints and optional slice access")

    weaker = tmp / "wrong-divisor.pfacts"
    weaker.write_text(clauses.replace("arg1 != const-1", "arg1 != const-2"))
    _, module, arch, triple, layout, nmirs = (saved / "inputs.tv").read_text().splitlines()[:6]
    rejected = tmp / "wrong-divisor.o"
    reason = run(mirror, "--proof-facts", weaker, "--verify-codegen", "--crate", module,
                 "--target", arch, "--target-triple", triple, "--target-datalayout", layout,
                 "--output", rejected, *(inputs / f"{i}.rtm" for i in range(int(nmirs))),
                 rejects="safe_quotient: mir-ir: translation counterexample")
    require("#x80000000" in reason and "#xffffffff" in reason, "wrong division witness")
    require(not rejected.exists() and not Path(str(rejected) + ".tv").exists(),
            "published overflowing division after changing an alternative")
    print("PASS  rejected a substituted overflow exclusion within a disjunction")

    # Input 0 still returns the correct answer. Input 255 must remain in
    # the quantified domain even when a witness of nonemptiness uses 0.
    ir = (saved / "optimized.ll").read_text()
    body = ir.split("@edge(", 1)[1].split("\n}", 1)[0]
    ret, = (line for line in body.splitlines() if line.strip().startswith("ret i8 "))
    out = tmp / "dropped-edge.o"
    reason = run(*commands, out, rejects="edge: ir-opt: translation counterexample", overrides={
        "LLVM_BIN": str(tmp / "opt"), "TV_LLVM": str(llvm),
        "TV_MUTATE_FROM": body, "TV_MUTATE_TO": body.replace(ret, "  ret i8 0"),
    })
    require("#xff" in reason, "missing second alternative witness")
    require(not out.exists() and not Path(str(out) + ".tv").exists(),
            "published a function correct only on the first alternative")
    print("PASS  rejected a return correct on only one of the two endpoints")

    loop = tmp / "bounded.rs"
    loop.write_text("""#[requires(n <= 4)]
#[ensures(|r| r == n)]
pub fn count(n: u32) -> u32 {
    let mut i: u32 = 0;
    #[invariant(i <= n)]
    while i < n { i = i + 1; }
    i
}

#[ensures(|r| r <= x && r <= y)]
pub fn smaller(x: i32, y: i32) -> i32 { if x < y { x } else { y } }
""")
    run(danger, "build", loop, "--release", "--verify-codegen", "-o", tmp / "loop.o")
    count = (tmp / "loop.o.tv" / "count.tvcert").read_text().splitlines()
    goals = [line.split() for line in count if line.startswith("query ")]
    require(any("coverage" in row[1] and row[2] == "unsat" for row in goals),
            "missing proof of the unrolled loop's residual path")
    require(len(goals) < 12, "small loop was expanded beyond its proved bound")
    run(mirror, "replay-codegen", tmp / "loop.o",
        overrides={"DANGER_TV_JOBS": "1", "DANGER_TV_ANTT_JOBS": "1"})
    for key in ("DANGER_TV_JOBS", "DANGER_TV_ANTT_JOBS"):
        run(*replay, rejects=key, overrides={key: "0"})
    print("PASS  bounded loop, min, worker-independent receipts, invalid job counts")

    bounded = tmp / "bounded_memory.rs"
    bounded.write_text("""#[requires(n <= 4 && n <= data.len())]
#[ensures(|r| r <= n)]
pub fn prefix_len(data: &[u8], n: usize) -> usize {
    let mut i: usize = 0;
    #[invariant(i <= n)]
    while i < n {
        if data[i] == 0 { return i; }
        i = i + 1;
    }
    i
}

#[requires(data.len() <= 4)]
#[ensures(|r| r == r)]
pub fn fold_bytes(data: &[u8]) -> u32 {
    let n: usize = data.len();
    let mut i: usize = 0;
    let mut sum: u32 = 0;
    #[invariant(i <= n)]
    while i < n {
        sum = sum.wrapping_add(data[i] as u32);
        i = i + 1;
    }
    sum
}
""")
    out = tmp / "bounded.o"
    run(danger, "build", bounded, "--release", "--verify-codegen", "-o", out)
    for name in ("prefix_len", "fold_bytes"):
        receipt = (tmp / "bounded.o.tv" / (name + ".tvcert")).read_text()
        require(any("coverage" in q and " unsat " in q
                    for q in receipt.splitlines() if q.startswith("query ")),
                f"missing coverage proof for {name}")
    run(mirror, "replay-codegen", out)
    print("PASS  bounded slice loops with early return and reduction")

    silent = tmp / "silent"
    silent.write_text("#!/bin/sh\nif [ \"$1\" = -smt2 ]; then cat >/dev/null; fi\nexit 0\n")
    silent.chmod(0o700)
    # Reuse the exact verified destination. All prior files are present,
    # so only a fresh response from this invocation can distinguish a no-op.
    run(*args, obj, rejects="missing or inconsistent mir-llvm verification report",
        overrides={"MIR_LLVM": str(silent)})
    run(*args, obj)
    print("PASS  rejected silent mir-llvm with a complete stale bundle")
    for tool, error in (("ANTT", "missing hole-free AnTT verdict"),
                        ("DANGER_Z3", "inconclusive Z3 response")):
        run(*replay, rejects=error, overrides={tool: str(silent)})
        print("PASS  rejected silent", tool)

    for name in ("input.ll", "optimized.ll", "code.o", "code.asm", "mask.tvcert",
                 "queries/mask-1.smt2", "src/Instances.antt", "src/Native0_1.antt",
                 "inputs/0.pfacts", "inputs/7.rtm.contracts.rs", "inputs.tv"):
        path = bundle / name
        saved = path.read_bytes()
        path.write_bytes(saved + b"\n")
        run(*replay, rejects="TV replay mismatch")
        path.write_bytes(saved)
        print("PASS  detected changed", name)
    mir = bundle / "inputs/7.rtm"
    saved = mir.read_bytes()
    mir.write_bytes(saved[:-1])
    run(*replay, rejects="bad MIR checksum")
    mir.unlink()
    copy = tmp / "copy.rtm"
    copy.write_bytes(saved)
    mir.symlink_to(copy)
    run(*replay, rejects="expected a regular file")
    mir.unlink()
    mir.write_bytes(saved)
    extra = bundle / "queries/unexpected.smt2"
    extra.write_bytes(b"")
    run(*replay, rejects="unexpected or missing evidence")
    extra.unlink()
    original = obj.read_bytes()
    obj.write_bytes(original[:-1])
    run(*replay, rejects="installed output differs")
    run(*args, obj, rejects="installed output differs")
    require(obj.read_bytes() == original[:-1], "overwrote an existing output")
    obj.write_bytes(original)
    run(*replay)
    print("PASS  malformed and symlinked MIR, extra evidence, output protection, clean replay")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="danger-tv-check-") as scratch:
        exercise(Path(scratch))
