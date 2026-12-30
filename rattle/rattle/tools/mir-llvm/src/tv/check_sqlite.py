#!/usr/bin/env python3
"""Reproduce the SQLite kernel checks from a fresh, external contracts.rs.

Uses the same environment as check.py, plus llvm-nm in LLVM_BIN. Keeps both
builds and replayable receipts in a new directory. Never runs the linker.
"""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess

from check import require, run


KERNELS = {
    "logest_add_delta", "sqlite_ascii_lower_slice", "sqlite_ascii_tolower_byte",
    "sqlite_ascii_upper_slice", "sqlite_btree_cell_offset", "sqlite_btree_mid_index",
    "sqlite_date_days_of_month", "sqlite_hex_to_int", "sqlite_is_all_zero",
    "sqlite_logest_add", "sqlite_memcmp_slice", "sqlite_pager_cksum_slice",
    "sqlite_utf8_lead_len", "sqlite_varint_len", "sqlite_vdbe_int_serial_type",
    "sqlite_vdbe_one_byte_serial_type_len", "sqlite_vdbe_serial_type_len",
    "sqlite_wal_frame_page", "sqlite_wal_hash", "sqlite_where_range_adjust",
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def bundle(path):
    return Path(str(path) + ".tv")


def bindings(root):
    """Bind the code, inputs and theorem to every indexed proof."""
    fields = {key: digest(root / path) for key, path in (
        ("inputs", "inputs.tv"), ("llvm", "input.ll"), ("opt-O3", "optimized.ll"),
        ("object", "code.o"), ("objdump", "code.asm"), ("composition", "src/TranslationValidation.antt")
    )}
    instances = [line for line in (root / "src/Instances.antt").read_text().splitlines()
                 if line.startswith("pub translation_")]
    return fields, instances


def evidence(root, name, fields, instances, crate="contracts"):
    """Cross-check receipt hashes and proof coverage separately from replay."""
    payload, claimed = (root / (name + ".tvcert")).read_bytes().rsplit(b"instance ", 1)
    key = "translation_" + hashlib.sha256(payload).hexdigest()
    require(claimed == (key + "\n").encode(), f"wrong instance hash for {name}")
    slots = [i for i, line in enumerate(instances) if line.startswith("pub " + key + " : ")]
    require(len(slots) == 1, f"missing or ambiguous proof instance for {name}")
    lines = payload.decode().splitlines()
    require(lines[:2] == ["tvcert 1", f"symbol {crate}::{name}"], f"wrong function {name}")
    for field, sha in fields.items():
        require(lines.count(f"{field} {sha}") == 1, f"wrong {field} binding for {name}")

    # The first obligation establishes a nonempty domain. Every later
    # counterexample query needs a different, numbered refutation module.
    samples = [i for i, line in enumerate(lines) if line.startswith("sample ")]
    require(len(samples) == 1, f"missing domain sample for {name}")
    pairs = lines[samples[0] + 1:-3]
    require(len(pairs) >= 4 and len(pairs) % 2 == 0, f"incomplete evidence for {name}")
    count = len(pairs) // 2
    for i in range(count):
        query, label, status, sha, path = pairs[2*i].split()
        expected = "unsat" if i else "sat"
        require(query == "query" and status == expected and (label == "domain") == (i == 0),
                f"wrong query polarity for {name} obligation {i}")
        require(path == f"queries/{name}-{i}.smt2" and digest(root / path) == sha,
                f"wrong query for {name} obligation {i}")
        module = f"Native{slots[0]}_{i}"
        path = f"src/{module}.antt"
        require(pairs[2*i+1] == f"antt-{expected} {i} {digest(root / path)} {path}",
                f"wrong proof for {name} obligation {i}")

    used = set()
    for line, link in zip(lines[-3:], ("mir-ir", "ir-opt", "opt-asm")):
        marker, stage, *indices = line.split()
        require(marker == "link" and stage == link and indices
                and all(i.isdecimal() and str(int(i)) == i for i in indices)
                and list(map(int, indices)) == sorted(set(map(int, indices))),
                f"invalid {link} proof list for {name}")
        used.update(map(int, indices))
    require(used == set(range(1, count)), f"unbound query or proof in {name}")
    return lines, count


def audit(obj, llvm, kernels=KERNELS, crate="contracts"):
    """Check the actual object, an ordinary LLVM control and each binding."""
    root = bundle(obj)
    triple = (root / "inputs.tv").read_text().splitlines()[3]
    control = obj.with_suffix(".plain")
    control.mkdir()
    shutil.copyfile(root / "input.ll", control / "input.ll")
    for args in (("opt", "-O3", "-S", "input.ll", "-o", "optimized.ll"),
                 ("llc", "-O3", "-filetype=obj", "optimized.ll", "-o", "code.o")):
        subprocess.run([llvm / args[0], *args[1:]], cwd=control, check=True, timeout=300)
    for name in ("optimized.ll", "code.o"):
        require(digest(control / name) == digest(root / name), f"different plain {name}")
    sha = digest(obj)
    require(sha == digest(control / "code.o"), "installed object differs from control")
    symbols = run(llvm / "llvm-nm", "--defined-only", "--extern-only", obj)
    prefix = "_" if "apple" in triple else ""
    for name in kernels:
        require(sum(l.split()[-2:] == ["T", prefix + name] for l in symbols.splitlines()) == 1,
                f"{obj} does not define {name} exactly once")
    require({p.stem for p in root.glob("*.tvcert")} == kernels, "wrong kernel selection")
    fields, instances = bindings(root)
    require(len(instances) == len(kernels), "wrong number of AnTT instances")
    identity, total = {}, 0
    for name in sorted(kernels):
        lines, count = evidence(root, name, fields, instances, crate)
        total += count
        keys = ("item ", "mir ", "abi ", "contract ")
        parts = [line for line in lines if line.startswith(keys)]
        require(len(parts) == len(keys) and all(any(l.startswith(k) for l in parts) for k in keys),
                f"incomplete identity for {name}")
        identity[name] = parts
    print(f"PASS  {obj}  {len(identity)} exports  {total} SMT/AnTT pairs  {sha}")
    return identity


def exercise(args):
    danger, mirror = os.environ["DANGER"], os.environ["MIR_LLVM"]
    llvm = Path(os.environ["LLVM_BIN"]).resolve(strict=True)
    out = args.output.resolve()
    out.mkdir()
    source = args.source.resolve(strict=True)
    checked = out / "verified.rs"
    facts = out / "verified.rs.pfacts"
    driver = out / "driver.o"
    direct = out / "direct.o"
    target = ["--target", args.target] if args.target else []
    check = run(danger, "check", source, "--prove", "--output", checked)
    (out / "contracts.log").write_text(check)
    build = run(danger, "build", source, "--release", "--backend", "llvm",
                "--verify-codegen", "--lib", *target, "-o", driver)
    (out / "driver.log").write_text(build)
    root = bundle(driver)
    version, crate, machine, triple, layout, count, groups = (
        root / "inputs.tv").read_text().splitlines()[:7]
    require((version, crate, groups) == ("tv1", "contracts", "1"), "unexpected build inputs")
    require(not args.target or args.target == machine, "wrong target")
    inputs = root / "inputs"
    last = f"{int(count)-1}.rtm"
    for captured, expected in ((last+".contracts.rs", source), (last+".rs", checked)):
        require(digest(inputs / captured) == digest(expected), f"changed {expected}")
    captured_facts = inputs / "0.pfacts"
    base_facts_text = facts.read_text()
    captured_facts_text = captured_facts.read_text()
    require(captured_facts_text.startswith(base_facts_text), f"changed {facts}")
    extra_lines = [
        line for line in captured_facts_text[len(base_facts_text):].splitlines() if line.strip()
    ]
    for line in extra_lines:
        require(
            line.startswith(("param_range ", "param_nonzero ", "param_pow2 ", "tv_compare ")),
            f"unexpected extra pfacts line: {line}",
        )
    mirs = [inputs / f"{i}.rtm" for i in range(int(count))]
    common = [mirror, "--proof-facts", captured_facts, "--verify-codegen", "--target", machine,
              "--target-triple", triple, "--target-datalayout", layout]
    emitted = run(*common, "--crate", crate, "--output", direct, *mirs)
    (out / "direct.log").write_text(emitted)
    def tree(directory):
        return {p.relative_to(directory): digest(p)
                for p in directory.rglob("*") if p.is_file()}

    require(digest(driver) == digest(direct) and tree(root) == tree(bundle(direct)),
            "driver and standalone validation disagree")
    (out / "replay.log").write_text(run(mirror, "replay-codegen", direct))
    functions = audit(direct, llvm)
    if args.verified:
        verdict = out / "verdict.o"
        refs = [part for path in args.references for part in ("--references", path)]
        text = run(*common, "--verified", args.verified, "--sha256", args.sha256,
                   *refs, "--output", verdict)
        (out / "verdict.log").write_text(text)
        (out / "verdict-replay.log").write_text(run(mirror, "replay-codegen", verdict))
        require(audit(verdict, llvm) == functions, "Rattle verdict and direct MIR disagree")
        print("PASS  matching contracts, function identities, ABI and MIR on both paths")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="sqlite-danger/danger/native/contracts.rs")
    parser.add_argument("output", type=Path, help="new directory for controls and receipts")
    parser.add_argument("--target", choices=["x86_64", "aarch64"])
    parser.add_argument("--verified", type=Path, help="optional Rattle whole-program MIR")
    parser.add_argument("--sha256", help="expected digest from the verdict producer")
    parser.add_argument("--references", type=Path, action="append", default=[])
    options = parser.parse_args()
    if bool(options.verified) != bool(options.sha256) or (options.references and not options.verified):
        parser.error("--verified and --sha256 are required together for a verdict")
    exercise(options)
