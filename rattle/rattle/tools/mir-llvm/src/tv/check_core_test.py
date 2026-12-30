#!/usr/bin/env python3
"""Linux integration and negative checks for check_core.py. See README.md."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

from check import require, run
from check_core import HERE, core_report
from check_sqlite import bundle, digest


def malformed_reports():
    key = "translation_" + "a" * 64
    hashes = "b" * 64
    counts = ('"cache": 34 modules checked; not checked: 0 files with statements alone, '
              '0 second files with the same items; not read: 1 other file')
    dep = '-- content hash of "tv.TranslationValidation.Certificate": ' + "c" * 64 + "\n"
    proof = (dep + f'-- content hash of the statement of "tv.Instances.{key}": {hashes}; 0 level parameters\n'
             '-- it rests on 18 other items; items that took an answer from native code: 2; axioms: none\n')
    text = (f"kernel: new\n{counts}\nkernel: proved\n{counts}\nchecked: 789 items\n"
            f"native extensions enabled: nat; items that took an answer from native code: 23\n\n{proof}passed\n")
    names = {key: "inc"}
    result = core_report(text, names, 34)
    item = result["instances"]["inc"]
    require(item == {"instance": key, "statement_hash": hashes,
                     "listing_sha256": hashlib.sha256(proof.encode()).hexdigest()},
            "lost the statement identity")
    changed = core_report(text.replace("c" * 64, "d" * 64), names, 34)["instances"]["inc"]
    require(item["statement_hash"] == changed["statement_hash"]
            and item["listing_sha256"] != changed["listing_sha256"], "lost the definition hashes")
    for old, new in (
        ("kernel: new\n", ""), ("kernel: proved", "kernel: new"), ("34 modules", "33 modules"),
        ("0 files", "1 file"), ("789 items", "0 items"), ("enabled: nat", "enabled: nat, str"),
        (proof, ""), (proof, proof * 2), (key, key[:-1] + "0"), (hashes, "truncated"),
        (dep, ""), (dep, dep * 2), (dep, "-- built in\n"), ("c" * 64, "c" * 63),
        ("passed", "failed\npassed"), ("axioms: none", "axioms: tv.assume"), ("passed", ""), ("passed", "missing: tv\npassed"),
        ("passed", "passed\npassed"),
    ):
        try:
            core_report(text.replace(old, new, 1), names, 34)
        except RuntimeError:
            continue
        raise RuntimeError(f"accepted a changed report field {old!r}")
    print("PASS  both kernels, module counts, exact statements, dependencies and final verdict")


def exercise(tmp):
    source = tmp / "pair.rs"
    source.write_text("""\
#[requires(x < 200)]
#[ensures(|r| r == x + 1)]
pub fn inc(x: u8) -> u8 { x + 1 }

#[ensures(|r| r <= 255)]
pub fn low(x: u32) -> u32 { x & 255 }
""")
    obj = tmp / "pair.o"
    run(os.environ["DANGER"], "build", source, "--release", "--verify-codegen",
        "--backend", "llvm", "--lib", "-o", obj)
    root = bundle(obj)
    command = (sys.executable, "-B", HERE / "check_core.py", obj)
    direct = json.loads(run(*command))
    require(direct["object_sha256"] == digest(obj) and direct["replay"] == "local"
            and set(direct["instances"]) == {"inc", "low"}, "incomplete local recheck")
    pin = run(*command, "--prepare").strip()
    require(pin == direct["bundle_sha256"], "inconsistent replay digests")
    handoff = (*command, "--from-replay", pin)
    no_tools = {"MIR_LLVM": str(tmp / "missing"), "DANGER_Z3": str(tmp / "missing")}
    external = json.loads(run(*handoff, overrides=no_tools))
    require(external == dict(direct, replay="external"), "cross-host proof disagrees")
    print("PASS  both kernels checked both functions with local and external replay")

    run(*command, "--prepare", rejects="inconsistent replay", overrides={"MIR_LLVM": "/bin/true"})
    run(*handoff, rejects="missing AnTT kernel", overrides={"ANTT_CORE": "/bin/true"})
    run(*handoff, rejects="missing hole-free AnTT verdict", overrides={"ANTT": "/bin/true"})
    run(*command, "--from-replay", "", rejects="differs from the replayed evidence")
    print("PASS  silent backend, core checker, elaborator and empty digest refused")

    for f in (obj, root / "code.asm", root / "optimized.ll", root / "inputs/0.pfacts",
              root / "inc.tvcert", root / "queries/low-0.smt2", root / "src/Instances.antt",
              root / "src/Native0_1.antt", root / "src/TranslationValidation.antt"):
        original = f.read_bytes()
        f.write_bytes(original + b"\n")
        run(*handoff, rejects="differs from the replayed evidence")
        f.write_bytes(original)
    extra = root / "src/old"
    extra.mkdir()
    run(*handoff, rejects="unexpected TV bundle directories")
    extra.rmdir()
    copy = tmp / "receipt"
    cert = root / "low.tvcert"
    cert.rename(copy)
    run(*command, "--prepare", rejects="incomplete set of TV instances")
    cert.symlink_to(copy)
    run(*handoff, rejects="symlink")
    cert.unlink()
    copy.rename(cert)
    print("PASS  changed object, code, premises, evidence, missing and symlinked receipts refused")

    relocated = tmp / "other path"
    relocated.mkdir()
    for file in ("check_core.py", "check.py", "check_sqlite.py", "TranslationValidation.antt"):
        shutil.copyfile(HERE / file, relocated / file)
    home = os.environ.get("ANTT_HOME", str((HERE / "../../../../../antt").resolve()))
    check = run(sys.executable, "-B", relocated / "check_core.py", obj, "--from-replay", pin,
                overrides={**no_tools, "ANTT_HOME": home})
    require(json.loads(check) == external, "different result after relocation")
    print("PASS  fresh cache and relocated helper")


if __name__ == "__main__":
    malformed_reports()
    with tempfile.TemporaryDirectory(prefix="tv-core-test-") as folder:
        exercise(Path(folder))
