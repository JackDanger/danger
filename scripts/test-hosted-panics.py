#!/usr/bin/env python3
"""Compares how a program that links C ends in a panic, as Danger's LLVM back end and Cargo build it.

    scripts/test-hosted-panics.py --danger BINARY --work DIR [--panic abort,unwind] [--modes release,dev]
                                  [--cases NAME,..] [--offline]

It builds rattle/rattle/tools/mir-llvm/tests/hosted_panics with each, runs each case, and compares
the exit status, stdout, and stderr. In stderr it writes rustc's "thread 'NAME' (ID) panicked at"
as Danger's "panicked at", and compares each place by its file and line, since the two count some
columns differently. BLURRED lists the texts that Danger writes in its own way.
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

SOURCE = Path(__file__).resolve().parent.parent / "rattle/rattle/tools/mir-llvm/tests/hosted_panics"
PACKAGE = "hosted_panics"
ENDS = ("ok panic literal unwrap expect result index slice utf8 divide add assert refcell exit abort main_drop join "
        "stdout-closed stdout-full stdout-pipe").split()
# These need a program that unwinds.
CAUGHT = ("catch core drop poison hook nested extern map retain entry btree for_each boxed local once lazy waiting extend fmt "
          "task later blocking block_on many").split()
SHELL = {
    "stdout-closed": "{} ok >&-",
    "stdout-full": "{} stdout >/dev/full",
    "stdout-pipe": "{} stdout | head -1; exit ${{PIPESTATUS[0]}}",
}
STOPPED = "fatal runtime error: the panic reached a function that it can't unwind through, aborting"
# What rustc says, and what Danger says for it.
BLURRED = [
    (r"index out of bounds: the len is \d+ but the index is \d+", "index out of bounds"),
    (r"range end index \d+ out of range for slice of length \d+", "range out of bounds, or not on a char boundary"),
    (r"end byte index \d+ is not a char boundary; it is inside .*", "range out of bounds, or not on a char boundary"),
    (r"end byte index \d+ is not a char boundary[^\n]*", "range out of bounds, or not on a char boundary"),
    (r"(?:stack backtrace:\n(?:.*\n)*?)?panicked at .*\npanic in a destructor during cleanup\n(?:.*\n)*", STOPPED + "\n"),
    (r"fatal runtime error: failed to initiate panic, error 3, aborting", STOPPED),
    (r"/rustc/\w+/library/std/src/io/stdio\.rs(:\d+)*", "library/std/src/fmt/printing.rt"),
]


def plain(text, is_rustc):
    if is_rustc:
        text = re.sub(r"\n?thread '[^']*'( \(\d+\))? panicked at ", "panicked at ", text)
        text = re.sub(r"note: run with `RUST_BACKTRACE=1`.*\n", "", text)
        for pattern, shown in BLURRED:
            text = re.sub(pattern, shown, text)
    text = re.sub(rf"\bunits/{PACKAGE}/", "", text)
    text = re.sub(r"(panicked at .*\.rs:\d+):\d+", r"\1", text)
    return re.sub(r".*line \d+:\s+\d+ (Aborted|Illegal instruction).*\n", r"\1\n", text)


def run(program, case, is_rustc):
    command = [str(program), case]
    if case in SHELL:
        command = ["bash", "-c", SHELL[case].format(program)]
    try:
        done = subprocess.run(command, capture_output=True, text=True, timeout=60)
    except subprocess.TimeoutExpired:
        return "timed out", "", ""
    return done.returncode, plain(done.stdout, is_rustc), plain(done.stderr, is_rustc)


def build(options, panic, mode):
    package = options.work / panic / PACKAGE
    shutil.copytree(SOURCE, package, dirs_exist_ok=True)
    manifest = package / "Cargo.toml"
    manifest.write_text(manifest.read_text().replace('panic = "abort"', f'panic = "{panic}"'))
    release = ["--release"] if mode == "release" else []
    offline = ["--offline"] if options.offline else []
    environment = {**os.environ, "CARGO_TARGET_DIR": str(options.work / "target")}
    subprocess.run(["cargo", "build", "--quiet", *offline, *release, "--manifest-path", manifest], check=True, env=environment)
    reference, tested = options.work / f"{panic}-{mode}.rustc", options.work / f"{panic}-{mode}.danger"
    shutil.copy2(options.work / "target" / ("release" if release else "debug") / PACKAGE, reference)
    command = [options.danger, "build", "--backend", "llvm", *release, "-o", tested, package]
    subprocess.run(command, check=True, env=environment, stdout=subprocess.DEVNULL)
    return reference, tested


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--danger", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--panic", default="abort")
    parser.add_argument("--modes", default="release,dev")
    parser.add_argument("--cases", default="")
    parser.add_argument("--offline", action="store_true")
    options = parser.parse_args()
    options.work = options.work.resolve()
    differ = 0
    for panic in options.panic.split(","):
        for mode in options.modes.split(","):
            reference, tested = build(options, panic, mode)
            cases = ENDS + CAUGHT if panic == "unwind" else ENDS
            for case in options.cases.split(",") if options.cases else cases:
                wanted, found = run(reference, case, True), run(tested, case, False)
                if case == "extern" and mode == "dev":
                    # rustc drops the function's locals here before it aborts, and in a release build doesn't.
                    wanted, found = wanted[:1] + ("", ""), found[:1] + ("", "")
                parts = [name for name, a, b in zip(("status", "stdout", "stderr"), wanted, found) if a != b]
                print(f"{panic:7} {mode:8} {case:14} {wanted[0]!s:>5} {found[0]!s:>5}  {'differs: ' + ', '.join(parts) if parts else 'same'}")
                if parts:
                    differ += 1
                    print(f"--- rustc\n{wanted[1]}{wanted[2]}--- danger\n{found[1]}{found[2]}---")
    print(f"{differ} cases differ")
    return 1 if differ else 0


if __name__ == "__main__":
    sys.exit(main())
