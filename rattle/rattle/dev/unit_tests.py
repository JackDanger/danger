#!/usr/bin/env python3
# Copyright 2026 Jack Danger
# SPDX-License-Identifier: Apache-2.0
"""Runs the #[test] functions of one of this checkout's test crates, without Bazel and with no proofs.

It makes a program of the crate under build/unit-tests, compiles that and what it needs with a trusted
COMPILER as dev/fastloop.sh does, and runs each test in a process of its own. A second run compiles
only what an edit reaches.

    dev/unit_tests.py COMPILER compiler/driver/tests           # all of its tests
    dev/unit_tests.py COMPILER compiler/driver/tests locations # those with this in their name
"""

import argparse
import concurrent.futures
import glob
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fastloop  # noqa: E402

TEST = re.compile(r"^#\[test\]\n((?:#\[.*\]\n)*)fn (\w+)\(", re.M)
EXPECTED = re.compile(r'should_panic(?:\(expected = "(.*)"\))?')
SECONDS = 300


def write_if_changed(path: str, text: str) -> None:
    if os.path.exists(path) and open(path, encoding="utf-8").read() == text:
        return
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as out:
        out.write(text)


def make_program(crate: str, folder: str) -> dict[str, str | None]:
    """Gives each test's name, with the text that it has to panic with, if it has to."""
    tests: dict[str, str | None] = {}
    written = {os.path.join(folder, "src", "main.rt")}
    root = ""
    for path in sorted(glob.glob(f"{crate}/src/**/*.rt", recursive=True)):
        inner = os.path.relpath(path, f"{crate}/src")
        module = [] if inner == "lib.rt" else re.sub(r"(/mod)?\.rt$", "", inner).split("/")
        text = open(path, encoding="utf-8").read()
        for found in TEST.finditer(text):
            panics = EXPECTED.search(found.group(1))
            tests["::".join([*module, found.group(2)])] = (panics.group(1) or "") if panics else None
        text = re.sub(r"^#\[should_panic.*\]\n", "", TEST.sub(r"\1pub fn \2(", text), flags=re.M)
        text = re.sub(r"^#\[cfg\(test\)\]\n(?:pub )?mod ", "pub mod ", text, flags=re.M)
        if module:
            written.add(f"{folder}/src/{inner}")
            write_if_changed(f"{folder}/src/{inner}", text)
        else:
            root = text
    for path in glob.glob(f"{folder}/src/**/*.rt", recursive=True):
        if path not in written:
            os.remove(path)

    calls = "".join(f'        "{name}" => crate::{name}(),\n' for name in tests)
    root += (
        "\nfn main() {\n    let words: Vec<String> = std::env::args().collect();\n"
        '    match words.get(1).map_or("", |it| it.as_str()) {\n'
        f'{calls}        other => panic!("there is no test {{other}}"),\n    }}\n}}\n'
    )
    write_if_changed(f"{folder}/src/main.rt", root)

    build = open(f"{crate}/BUILD.bazel", encoding="utf-8").read()
    needs = re.search(r"deps = \[.*?\]", build, re.S)
    name = os.path.basename(folder)
    write_if_changed(
        f"{folder}/BUILD.bazel",
        f'rattle_binary(\n    name = "{name}",\n    {needs.group(0) if needs else "deps = []"},\n)\n',
    )
    return tests


def compile_program(compiler: str, label: str) -> str:
    env = {**os.environ, "LC_ALL": "C"}
    jobs = int(env.get("JOBS") or os.cpu_count() or 1)
    cache = fastloop.StatHashCache(fastloop.STATCACHE_PATH)
    digest = cache.sha256(compiler)
    crates, deps, below = fastloop.build_graph(label)
    fastloop.run_front_dag(crates, deps, compiler, digest, [], jobs, cache, env)
    fastloop.run_objects_parallel(crates, below, compiler, digest, [], jobs, cache, env)
    cache.save()
    objects = [f"{fastloop.OUT_DIR}/{fastloop.crate_name(it)}.object" for it in crates]
    command = fastloop.make_step_cmd([], compiler, label, "link", ["--unproved", *objects], threads=jobs)
    subprocess.run(command, env=env, check=True)
    program = f"{label}/program"
    os.replace(f"{fastloop.OUT_DIR}/{fastloop.crate_name(label)}.link", program)
    os.chmod(program, 0o755)
    return os.path.abspath(program)


def failure_of(program: str, name: str, expected: str | None) -> str | None:
    try:
        ran = subprocess.run([program, name], capture_output=True, text=True, errors="replace", timeout=SECONDS)
    except subprocess.TimeoutExpired:
        return f"it was still running after {SECONDS} seconds"
    if expected is None:
        return None if ran.returncode == 0 else ran.stderr
    if ran.returncode == 0:
        return "it had to panic"
    return None if expected in ran.stderr else ran.stderr


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("compiler")
    parser.add_argument("crate")
    parser.add_argument("filter", nargs="?", default="")
    given = parser.parse_args()
    compiler = os.path.realpath(given.compiler)
    os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

    crate = given.crate.rstrip("/")
    label = "build/unit-tests/" + crate.replace("/", "_")
    tests = {name: it for name, it in make_program(crate, label).items() if given.filter in name}
    if not tests:
        sys.exit(f"{crate} has no such test")
    program = compile_program(compiler, label)

    failed = 0
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        results = pool.map(lambda it: failure_of(program, *it), tests.items())
        for name, failure in zip(tests, results):
            if failure is not None:
                failed += 1
                print(f"FAILED {name}\n    " + failure.strip()[:2000].replace("\n", "\n    "))
    print(f"{len(tests) - failed} of {len(tests)} tests passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
