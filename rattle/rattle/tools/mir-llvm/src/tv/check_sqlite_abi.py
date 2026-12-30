#!/usr/bin/env python3
"""Link a SQLite TV object twice and call every kernel from independent C code.

Supports Apple silicon, Linux x86-64 and Linux AArch64. The Linux ARM test
uses a static caller so it can also run under qemu-aarch64 without a sysroot.
"""
import argparse
import json
import os
from pathlib import Path

from check import require, run
from check_speedtest import Image, linked, replay
from check_sqlite import KERNELS, bundle, digest


def validate_arm64(obj, exe, relink, symbols, darwin):
    danger = os.environ["DANGER"]
    receipt = exe.parent.parent / "arm64.receipt"
    ir = bundle(obj) / "optimized.ll"
    flags = [] if darwin else ["--require-svc"]
    text = run(danger, "validate-arm64", exe, "--relink", relink, "--mir-expectations",
               ir, "--receipt", receipt, "--json", *flags)
    (receipt.parent / "arm64.json").write_text(text)
    check = json.loads(text)
    require(check["schema"] == "danger-arm64-validate/v1" and check["status"] == "ok"
            and check["wx_ok"] is True and check["violations"] == [], "ARM64 validation failed")
    require(check["relink"]["deterministic"] is True
            and check["relink"]["text_sha256"] == check["text_sha256"], "different ARM64 text")
    expected = {("_" if darwin else "") + k: symbols[k] for k in KERNELS}
    require(sorted(s["symbol"] for s in check["symbols"]) == sorted(expected),
            "wrong set of ARM64 symbols")
    for row in check["symbols"]:
        linked_symbol = expected[row["symbol"]]
        require(row["ok"] is True and row["start"] == linked_symbol["address"]
                and int(row["end"], 16) - int(row["start"], 16) == linked_symbol["bytes"],
                f"incorrect ARM64 validation range for {row['symbol']}")

    proof = json.loads(receipt.read_text())
    require(proof["schema"] == "danger-proof-receipt/v1" and proof["command"] == "validate-arm64"
            and proof["input_sha256"] == digest(exe) and proof["exit_code"] == 0
            and proof["arm64_validate_digest"] == check["verdict_digest"]
            and proof["relink_deterministic"] is True, "wrong ARM64 receipt")
    claims = proof["claims"]
    require(claims["settled"] == len(expected) and claims["open"] == claims["broken"] == 0
            and sorted(i["id"] for i in claims["items"]) == sorted(expected)
            and all(i["kind"] == "arm64-symbol" and i["status"] == "proved"
                    for i in claims["items"]), "wrong ARM64 claims")
    verified = run(danger, "verify-receipt", receipt, exe)
    require("Receipt and input digests match." in verified, "receipt digest check missing")
    return digest(receipt)


def exercise(obj, out, runner):
    out.mkdir()
    tools = Path(os.environ["LLVM_BIN"])
    source = Path(__file__).with_name("sqlite_abi.c")
    hashes = {"source": digest(source), "object": digest(obj)}
    (out / "replay.log").write_text(replay(obj, hashes["object"]))
    image = Image(obj, tools)
    if image.darwin:
        flags = ["-arch", "arm64"]
    elif image.format == "elf64-littleaarch64":
        flags = ["--target=aarch64-unknown-linux-gnu", "-ffreestanding", "-fno-stack-protector",
                 "-fuse-ld=lld", "-nostdlib", "-static", "-Wl,--no-relax"]
    else:
        flags = ["--target=x86_64-unknown-linux-gnu", "-fuse-ld=lld", "-fno-pie", "-no-pie"]
    require(not runner or image.format == "elf64-littleaarch64", "--qemu needs Linux AArch64")
    clang = os.environ.get("CLANG", "/usr/bin/clang" if image.darwin else tools / "clang")
    exe, relink = (out / tag / "caller" for tag in ("first", "relink"))
    for path in (exe, relink):
        path.parent.mkdir()
        run(clang, "-Wall", "-Wextra", "-Werror", "-O3", "-fno-builtin", *flags,
            source, obj, "-o", path)
    hashes["executable"] = digest(exe)
    require(digest(relink) == hashes["executable"], "non-deterministic executable")
    symbols = linked(tools, obj, exe)
    require(set(symbols) == KERNELS and all(s["direct_sites"] for s in symbols.values()),
            "missing direct call to a kernel")
    if image.format != "elf64-x86-64":
        hashes["receipt"] = validate_arm64(obj, exe, relink, symbols, image.darwin)
    result = run(*runner, exe)
    require(result == "6232063 checks\n", f"caller did not finish: {result!r}")
    require(digest(exe) == digest(relink) == hashes["executable"] and digest(source) == hashes["source"]
            and digest(obj) == hashes["object"], "files changed during test")
    with (out / "report.json").open("x") as report:
        json.dump({"format": image.format, "sha256": hashes, "symbols": symbols,
                   "comparisons": int(result.split()[0])}, report, indent=2)
        report.write("\n")
    print(f"PASS  {image.format}  {len(symbols)} kernels  {result.strip()}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("object", type=Path, help="Object with adjacent .tv directory")
    parser.add_argument("output", type=Path, help="New directory for both links and the report")
    parser.add_argument("--qemu", type=Path, help="qemu-aarch64 for an AArch64 Linux binary")
    args = parser.parse_args()
    runner = [args.qemu.resolve(strict=True)] if args.qemu else []
    exercise(args.object.resolve(strict=True), args.output.resolve(), runner)


if __name__ == "__main__":
    main()
