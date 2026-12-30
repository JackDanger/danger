#!/usr/bin/env python3
"""Check the three translation links on actual Rattle overflow methods.

Use an existing Danger build bundle to select the same target, ABI and
standard library. The .pfacts claims below are input to translation
validation. They do not stand for a Danger frontend contract proof.
"""
import argparse
import ctypes
import itertools
import os
from pathlib import Path
import random
import subprocess

from check import require, run
from check_sqlite import audit, bundle, digest


LIBS = ("core", "os", "access", "heap", "global", "alloc", "std")


def cases():
    for width, prefix in itertools.product((8, 16, 32, 64), "ui"):
        ty = prefix + str(width)
        for op in ("add", "sub", "mul"):
            yield width, ty, op


def inputs(out):
    source, facts, names = [], ["format 1"], set()
    for _, ty, op in cases():
        expr = f"a.overflowing_{op}(b)"
        for field, ret, body in (
            ("low", ty, expr + ".0"),
            ("flag", "u32", expr + ".1 as u32"),
            ("both", ty, f"let p = {expr}; if p.1 {{ 0 }} else {{ p.0 }}"),
        ):
            name = f"{field}_{ty}_{op}"
            names.add(name)
            source.append(f"pub fn {name}(a: {ty}, b: {ty}) -> {ret} {{ {body} }}")
            facts.append(f"ret_range {name} 0 1 u" if field == "flag"
                         else f"unreachable_trap {name}")
    (out / "input.rtm.rs").write_text("\n".join(source) + "\n")
    (out / "input.pfacts").write_text("\n".join(facts) + "\n")
    return names


def native(out, obj):
    # Check every byte pair. Use exact Python integers for wide products.
    # ELF definitions are hidden to prevent interposition. Give the
    # dynamic loader separate C entry points, linked against the exact
    # object whose digest the receipts cover. Use the same ABI on Darwin.
    declarations = ["#include <stdint.h>"]
    for width, ty, op in cases():
        cty = ("int" if ty[0] == "i" else "uint") + str(width) + "_t"
        for field in ("low", "flag", "both"):
            ret = "uint32_t" if field == "flag" else cty
            name = f"{field}_{ty}_{op}"
            declarations += [
                f"extern {ret} {name}({cty}, {cty});",
                f"{ret} invoke_{name}({cty} a, {cty} b) {{ return {name}(a, b); }}",
            ]
    wrapper = out / "invoke.c"
    wrapper.write_text("\n".join(declarations) + "\n")
    lib = out / "overflow.so"
    run(os.getenv("CC", "cc"), "-shared", "-fPIC", wrapper, obj, "-o", lib)
    loaded = ctypes.CDLL(str(lib))
    count = 0
    rng = random.Random(702)
    for width, ty, op in cases():
        signed = ty[0] == "i"
        cty = getattr(ctypes, ("c_int" if signed else "c_uint") + str(width))
        functions = [getattr(loaded, f"invoke_{field}_{ty}_{op}") for field in ("low", "flag", "both")]
        for fn, ret in zip(functions, (cty, ctypes.c_uint32, cty)):
            fn.argtypes, fn.restype = [cty, cty], ret
        modulus = 1 << width
        start = -(modulus // 2) if signed else 0
        end = start + modulus
        if width == 8:
            pairs = itertools.product(range(start, end), repeat=2)
        else:
            edges = sorted({start, start + 1, max(start, -1), 0, 1, 2, end - 2, end - 1})
            pairs = itertools.chain(itertools.product(edges, repeat=2),
                                    ((rng.randrange(start, end), rng.randrange(start, end))
                                     for _ in range(4096)))
        for a, b in pairs:
            value = a + b if op == "add" else a - b if op == "sub" else a * b
            overflow = not start <= value < end
            expected = ((value - start) % modulus + start, int(overflow), 0 if overflow else value)
            got = tuple(fn(a, b) for fn in functions)
            if got != expected:
                raise RuntimeError(f"{ty} {op}({a}, {b}) returned {got}, expected {expected}")
            count += len(functions)
    print(f"PASS  {count} native calls, including every signed and unsigned byte pair")


def exercise(args):
    mirror = os.environ["MIR_LLVM"]
    llvm = Path(os.environ["LLVM_BIN"]).resolve(strict=True)
    ref = args.reference.resolve(strict=True)
    out = args.output.resolve()
    out.mkdir()
    version, _, arch, triple, layout, count = (ref / "inputs.tv").read_text().splitlines()[:6]
    require(version == "tv1" and int(count) == len(LIBS) + 1, "expected a Danger build bundle")
    names = inputs(out)
    compiler = [args.rattle.resolve(strict=True), "mir", "--crate-name", "arith",
                "--no-debug-assertions", "arith", "--library-crates", ",".join(LIBS)]
    if arch == "aarch64":
        compiler.extend(("--target", "arm64-macos" if "apple" in triple else "aarch64-linux"))
    else:
        require(arch == "x86_64", "unsupported test target")
    libraries = [ref / "inputs" / f"{i}.rtm" for i in range(len(LIBS))]
    cache = args.cache.resolve(strict=True)
    matches = [p for p in (cache / "tv-release").iterdir()
               if p.is_dir() and all((p / (name + ".rtm")).is_file() and
                  digest(p / (name + ".rtm")) == digest(unit)
                  for name, unit in zip(LIBS, libraries))]
    require(matches, "no matching release library in the specified MIR cache")
    interfaces = cache / "stdlib-built" / sorted(matches)[0].name
    for name in LIBS:
        compiler.extend(("--interface", interfaces / (name + ".rti"),
                         "--codegen-interface", interfaces / (name + ".rtc")))
    subprocess.run([*compiler, "--output", "input.rtm", "input.rtm.rs"],
                   cwd=out, check=True, timeout=300)
    obj = out / "arith.o"
    log = run(mirror, "emit", "--verify-codegen", "--proof-facts", out / "input.pfacts",
              "--lib", "--hosted", "--crate", "arith", "--target", arch,
              "--target-triple", triple, "--target-datalayout", layout,
              "--output", obj, *libraries, out / "input.rtm")
    (out / "build.log").write_text(log)
    require(len(names) == 72 and len(list(bundle(obj).glob("*.tvcert"))) == 72,
            "missing overflow case")
    audit(obj, llvm, names, "arith")
    (out / "replay.log").write_text(run(mirror, "replay-codegen", obj))
    print("PASS  three links and replay for low words, flags and conditional results")
    if args.native:
        native(out, obj)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("reference", type=Path, help="a danger build object.tv directory")
    cli.add_argument("--rattle", type=Path, required=True)
    cli.add_argument("--cache", type=Path, required=True, help="MIR cache used by danger build")
    cli.add_argument("--output", type=Path, required=True, help="new output directory")
    cli.add_argument("--native", action="store_true", help="link and execute on this host")
    exercise(cli.parse_args())
