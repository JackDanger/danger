#!/usr/bin/env python3
"""Replay one SQLite TV bundle and check its exact kernels in speedtest1.

This integration test takes already linked, unstripped binaries. It knows
the SQLite kernels' relocation forms. Any other form fails the comparison.
It does not extend the per-function theorem to the linker or SQLite itself.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check import require, run
from check_sqlite import KERNELS, bundle, digest


class Image:
    """Read bytes by virtual address using LLVM's section and symbol tables."""

    def __init__(self, path, tools):
        self.bytes = path.read_bytes()
        self.sections = {}
        desc = run(tools / "llvm-readobj", "--sections", path)
        self.format = re.search(r"^Format: (.+)$", desc, re.M)[1]
        self.darwin = self.format == "Mach-O arm64"
        require(self.darwin or self.format in {"elf64-x86-64", "elf64-littleaarch64"},
                f"unsupported image {self.format}")
        self.text = "__text" if self.darwin else ".text"
        for block in re.findall(r"  Section \{(.*?)\n  \}", desc, re.S):
            fields = dict(re.findall(r"^    (\w+): (\S+)", block, re.M))
            name = fields.get("Name")
            if name not in {self.text, "__const", ".rodata", ".rodata.cst16", ".text.unlikely."}:
                continue
            if self.darwin and fields["Segment"] != "__TEXT":
                continue
            require(name not in self.sections, f"ambiguous section {name}")
            self.sections[name] = tuple(int(fields[k], 0) for k in ("Address", "Offset", "Size"))
        self.symbols = {}
        symbols = run(tools / "llvm-nm", "-n", "-S", "--defined-only", path)
        require("rattle_unsupported" not in symbols, f"unsupported stub in {path}")
        for address, size, kind, name in re.findall(
                r"^([\da-f]+) ([\da-f]+) (\w) (\S+)$", symbols, re.M):
            self.symbols.setdefault(name, []).append((int(address, 16), int(size, 16), kind))

    def read(self, section, addr, size):
        base, start, length = self.sections[section]
        off = addr - base
        require(0 <= off and size > 0 and off + size <= length and start + length <= len(self.bytes),
                f"out of bounds in {section}")
        return self.bytes[start + off:start + off + size]

    def symbol(self, name, kinds):
        found = self.symbols.get(name, [])
        require(len(found) == 1 and found[0][2] in kinds, f"missing or ambiguous symbol {name}")
        return found[0][:2]

    def extent(self, name, kinds):
        addr, size = self.symbol(name, kinds)
        if self.darwin:
            # Mach-O nlist has no sizes. The next symbol in the same
            # object section is the boundary. Never infer a length from
            # the candidate executable, which might have truncated code.
            end = min(at for items in self.symbols.values() for at, _, k in items
                      if at > addr and k in kinds)
            size = end - addr
        return addr, size


def relocations(tools, obj, section):
    table = run(tools / "llvm-objdump", "-r", obj)
    rows = table.split(f"RELOCATION RECORDS FOR [{section}]:\n")
    require(len(rows) == 2, "missing text relocations")
    records = {}
    for line in rows[1].split("RELOCATION RECORDS FOR [", 1)[0].splitlines():
        if not line or line.startswith("OFFSET"):
            continue
        off, kind, target = line.split()
        at = int(off, 16)
        require(at not in records, "paired relocation is unsupported")
        records[at] = (kind, target)
    return records


def arm_word(kind, word, pc, dest):
    require(pc % 4 == 0, "misaligned ARM relocation")
    if kind in {"ARM64_RELOC_BRANCH26", "R_AARCH64_CALL26"}:
        jump = dest - pc
        require(word == 0x94000000 and jump % 4 == 0 and -(1 << 27) <= jump < 1 << 27,
                "invalid ARM call")
        return word | ((jump >> 2) & 0x3ffffff)
    if kind in {"ARM64_RELOC_PAGE21", "R_AARCH64_ADR_PREL_PG_HI21"}:
        pages = (dest >> 12) - (pc >> 12)
        require(word & 0xffffffe0 == 0x90000000 and -(1 << 20) <= pages < 1 << 20,
                "invalid ARM page relocation")
        return word | ((pages & 3) << 29) | (((pages >> 2) & 0x7ffff) << 5)
    require(kind in {"ARM64_RELOC_PAGEOFF12", "R_AARCH64_ADD_ABS_LO12_NC"}
            and word & 0xfffffc00 == 0x91000000, "invalid ARM page offset")
    return word | ((dest & 4095) << 10)


def relocated(before, after, cold, pc, word, actual, kind, target):
    if kind == "R_X86_64_PC32":
        # LLD may fold identical vector constants. Verify every referenced
        # lane at the address encoded by the linked RIP-relative load.
        match = re.fullmatch(r"(\.LCPI\d+_\d+)-0x4", target)
        require(match and word == 0, "unexpected x86 constant reference")
        source = before.symbol(match[1], "r")[0]
        dest = pc + 4 + int.from_bytes(actual, "little", signed=True)
        require(before.read(".rodata.cst16", source, 16) == after.read(".rodata", dest, 16),
                "linked vector constant changed")
        return actual
    if target in {cold, ".text.unlikely.", ".text.unlikely.-0x4"}:
        if target != cold:
            require(before.symbol(cold, "t")[0] == 0 and ".text.unlikely." in before.sections,
                    "incorrect cold section")
        dest = after.symbol(cold, "t")[0]
        if kind == "R_X86_64_PLT32":
            require(target == ".text.unlikely.-0x4" and word == 0, "invalid x86 call")
            return (dest - pc - 4).to_bytes(4, "little", signed=True)
        require(kind in {"ARM64_RELOC_BRANCH26", "R_AARCH64_CALL26"}, "invalid cold edge")
    else:
        # Check the data behind the address as well as the instruction.
        if before.darwin:
            require(target.startswith("_static."), "unknown Mach-O data reference")
            section, kinds = "__const", "sS"
        else:
            match = re.fullmatch(r"\.rodata\+0x([0-9a-f]+)", target)
            require(match, "unknown ELF data reference")
            section, kinds = ".rodata", "rR"
            target, = (n for n, rows in before.symbols.items()
                       if n.startswith("static.") and rows[0][0] == int(match[1], 16))
        start, size = before.extent(target, kinds)
        dest = after.symbol(target, kinds)[0]
        require(before.read(section, start, size) == after.read(section, dest, size),
                f"linked data changed for {target}")
        if kind == "R_X86_64_32S":
            require(word == 0, "invalid x86 relocation")
            return dest.to_bytes(4, "little", signed=True)
    return arm_word(kind, word, pc, dest).to_bytes(4, "little")


def compare(before, after, records):
    require(before.format == after.format, "different target formats")
    prefix = "_" if before.darwin else ""
    cold, = (n for n in before.symbols if n.startswith(prefix + "core::slice::out_of_bounds#"))
    results = {}
    for name in sorted(KERNELS):
        symbol = prefix + name
        start, size = before.extent(symbol, "Tt")
        addr, final_size = after.symbol(symbol, "Tt")
        require(before.darwin or size == final_size, f"changed size of {symbol}")
        require(all(addr + size <= int(k["address"], 16)
                    or int(k["address"], 16) + k["bytes"] <= addr for k in results.values()),
                f"overlapping linked symbols at {symbol}")
        expected = bytearray(before.read(before.text, start, size))
        actual = after.read(after.text, addr, size)
        end = 0
        count = 0
        for at, (kind, target) in sorted(records.items()):
            pos = at - start
            if pos >= size or pos + 4 <= 0:
                continue
            require(end <= pos and pos + 4 <= size, f"crossing relocation at {at}")
            end = pos + 4
            word = int.from_bytes(expected[pos:end], "little")
            expected[pos:end] = relocated(before, after, cold, addr + pos, word,
                                           actual[pos:end], kind, target)
            count += 1
        require(actual == expected, f"linked instructions changed in {symbol}")
        results[name] = {"address": hex(addr), "bytes": size, "relocations": count,
                         "sha256": hashlib.sha256(actual).hexdigest()}
    return results


def replay(obj, sha):
    """Check the full set of kernel identities before invoking the backend."""
    root = bundle(obj)
    require({f.stem for f in root.glob("*.tvcert")} == KERNELS, "missing kernel receipts")
    for name in KERNELS:
        lines = (root / f"{name}.tvcert").read_text().splitlines()
        require(f"symbol contracts::{name}" in lines and "object " + sha in lines,
                f"wrong object or symbol binding for {name}")
    require(digest(root / "code.o") == sha, "wrong object in TV bundle")
    text = run(os.environ["MIR_LLVM"], "replay-codegen", obj)
    require(any(line.startswith(f"TV: verified {len(KERNELS)} functions, ")
                and line.endswith("object SHA-256 " + sha) for line in text.splitlines()),
            "missing verification result for SQLite object")
    return text


def linked(tools, obj, exe):
    before, after = Image(obj, tools), Image(exe, tools)
    records = relocations(tools, obj, before.text)
    result = compare(before, after, records)
    # A build that merely retains unused symbols can still match the
    # verification hashes. Require direct references from outside the
    # kernel group. A particular case need not execute every static site.
    targets = {int(row["address"], 16): row for row in result.values()}
    for row in targets.values():
        row["direct_sites"] = 0
    listing = run(tools / "llvm-objdump", "-d", "--no-show-raw-insn", exe)
    for origin, dest in re.findall(
            r"^\s*([a-f0-9]+):\s+(?:callq?|jmpq?|b|bl)\s+0x([a-f0-9]+)\b", listing, re.M):
        site, callee = int(origin, 16), int(dest, 16)
        if callee in targets and not any(pc <= site < pc + r["bytes"] for pc, r in targets.items()):
            targets[callee]["direct_sites"] += 1
    for name, row in result.items():
        require(name == "logest_add_delta" or row["direct_sites"], f"no direct calls to {name}")
    return result


# SQLite 3.56.0 speedtest1 configurations also used by sqlite-danger.
def cases():
    yield "default", ["--verify", "fresh.db"]
    for test in ["main", "cte", "main-big", "main-file", "main-wal", "mix1",
                 "orm", "fp", "json", "parsenumber", "orindex", "star", "app"]:
        group = test.split("-")[0]
        size = {"main": 25, "cte": 100, "mix1": 5}.get(group, 1)
        flags = ["--size", str(size), "--testset", group, "--verify"]
        if test not in ("main", "cte"):
            flags += ["--big-transactions"]
        if test == "main-wal":
            flags += ["--journal", "wal"]
        file = test in ("main-wal", "main-file", "mix1", "app")
        yield test, flags + ["fresh.db" if file else ":memory:"]


def measured(prefix, program, args):
    with tempfile.TemporaryDirectory() as database:
        res = subprocess.run([*prefix, program, *args], cwd=database, capture_output=True,
                             check=True, timeout=1200)
    matches = re.findall(rb"^Verification Hash: (\d+ [0-9a-f]{48})$", res.stdout, re.M)
    require(len(matches) == 1, f"missing or ambiguous verification hash from {program}")
    return matches[0].decode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("object", type=Path, help="Object with adjacent .tv directory")
    parser.add_argument("stock", type=Path, help="Unmodified SQLite speedtest1")
    parser.add_argument("candidate", type=Path, help="speedtest1 linked with the verified object")
    parser.add_argument("report", type=Path, help="New JSON report")
    parser.add_argument("--qemu", type=Path, help="qemu-aarch64 for an AArch64 Linux binary")
    parser.add_argument("--sysroot", type=Path, help="AArch64 runtime root for QEMU")
    opts = parser.parse_args()
    if bool(opts.qemu) != bool(opts.sysroot):
        parser.error("--qemu and --sysroot must be specified together")
    prefix = []
    if opts.qemu:
        prefix = [opts.qemu.resolve(strict=True), "-L", opts.sysroot.resolve(strict=True)]
    obj, stock, candidate = [p.resolve(strict=True) for p in (opts.object, opts.stock, opts.candidate)]
    binaries = {"object": obj, "candidate": candidate, "stock": stock}
    hashes = {key: digest(path) for key, path in binaries.items()}
    require(hashes["candidate"] != hashes["stock"], "candidate is identical to stock SQLite")
    replay(obj, hashes["object"])
    tools = Path(os.environ["LLVM_BIN"])
    kernels = linked(tools, obj, candidate)
    nbytes = sum(row["bytes"] for row in kernels.values())
    print(f"PASS  {len(kernels)} linked kernels, {nbytes} instruction bytes after relocation", flush=True)
    results = {}
    for case, args in cases():
        expected = measured(prefix, stock, args)
        actual = measured(prefix, candidate, args)
        require(actual == expected, f"{case} got {actual}, stock produced {expected}")
        if case not in {"json", "parsenumber", "orindex", "star", "app"}:
            require(not actual.startswith("0 "), f"empty result for {case}")
        results[case] = {"args": args, "stock": expected, "candidate": actual}
        print(f"PASS  {case}  {actual}", flush=True)
    require(all(digest(path) == hashes[k] for k, path in binaries.items()), "input changed during test")
    with opts.report.open("x") as report:
        json.dump({"sha256": hashes, "symbols": kernels, "speedtest1": results}, report, indent=2)
        report.write("\n")


if __name__ == "__main__":
    main()
