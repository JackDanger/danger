"""Build every ranked crate of a corpus lock with `danger build --lib`, as Cargo would, here.

Each crate becomes the only dependency of an empty package under --work, pinned to the lock's
version. Cargo resolves the rest, and each dependency that the lock also holds is moved to the
lock's version where Cargo allows it. `danger build --lib` then vendors, runs build scripts and
procedural macros on this host and compiles every crate on the build host. Prints one JSON
object per crate, in the form scripts/corpus/report.py reads.
"""

import argparse
import concurrent.futures
import json
import os
import subprocess
import sys

CARGO_SECONDS = 600
BUILD_SECONDS = 1800
LOG_BYTES = 20000


def read_lock(path):
    crates, versions = [], {}
    for line in open(path):
        if line.startswith("#") or not line.strip():
            continue
        fields = line.rstrip("\n").split("\t")
        name, version, rank = fields[0], fields[1], fields[3]
        versions.setdefault(name, set()).add(version)
        if rank != "-":
            crates.append((int(rank), name, version))
    return sorted(crates), versions


def run(arguments, cwd, seconds, environment=None):
    try:
        done = subprocess.run(arguments, cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=seconds, env=environment)
        return done.returncode == 0, done.stdout.decode(errors="replace")
    except subprocess.TimeoutExpired as expired:
        text = (expired.stdout or b"").decode(errors="replace")
        return False, text + f"\nerror: {arguments[0]} took more than {seconds} seconds\n"


def metadata(folder):
    ok, text = run(["cargo", "metadata", "--format-version", "1", "--filter-platform", "x86_64-unknown-linux-gnu"],
                   folder, CARGO_SECONDS)
    if not ok:
        return None, text
    start = text.find("{")
    return json.loads(text[start:]), ""


def write_package(folder, rank, name, version):
    os.makedirs(os.path.join(folder, "src"), exist_ok=True)
    with open(os.path.join(folder, "Cargo.toml"), "w") as manifest:
        manifest.write(f'[package]\nname = "danger-corpus-{rank}"\nversion = "0.0.0"\nedition = "2021"\npublish = false\n\n'
                       f'[lib]\npath = "src/lib.rs"\n\n[dependencies]\n"{name}" = "={version}"\n\n[workspace]\n')
    open(os.path.join(folder, "src", "lib.rs"), "w").close()
    lockfile = os.path.join(folder, "Cargo.lock")
    if os.path.exists(lockfile):
        os.remove(lockfile)


def pin_to_lock(folder, graph, versions):
    for package in graph["packages"]:
        wanted = versions.get(package["name"], set())
        if package["source"] and wanted and package["version"] not in wanted and len(wanted) == 1:
            run(["cargo", "update", "--quiet", "-p", f"{package['name']}@{package['version']}", "--precise", next(iter(wanted))],
                folder, CARGO_SECONDS)


def build(rank, name, version, arguments, versions):
    result = {"name": name, "version": version, "rank": rank, "dependencies": {}, "mode": "cargo"}
    folder = os.path.join(arguments.work, f"{rank:03}-{name}")
    write_package(folder, rank, name, version)
    graph, log = metadata(folder)
    if graph is None:
        return {**result, "stage": "fetch", "log": log[-LOG_BYTES:]}
    target = next((p for p in graph["packages"] if p["name"] == name and p["version"] == version), None)
    if target is None:
        return {**result, "stage": "fetch", "log": f"error: Cargo resolved no {name} {version}\n"}
    kinds = {kind for t in target["targets"] for kind in t["kind"]}
    if "proc-macro" in kinds:
        return {**result, "stage": "proc-macro crate", "log": ""}
    if not kinds & {"lib", "rlib", "dylib", "staticlib", "cdylib"}:
        return {**result, "stage": "no library", "log": ""}
    pin_to_lock(folder, graph, versions)
    graph, log = metadata(folder)
    if graph is None:
        return {**result, "stage": "fetch", "log": log[-LOG_BYTES:]}
    environment = dict(os.environ)
    if arguments.build_host:
        environment["DANGER_BUILD_HOST"] = arguments.build_host
    ok, log = run([arguments.danger, "build", folder, "--lib", "--backend", "rattle"], folder, BUILD_SECONDS, environment)
    stage = "compiled" if ok else "danger"
    return {**result, "stage": stage, "log": "" if ok else log[-LOG_BYTES:]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lock", required=True)
    parser.add_argument("--danger", required=True, help="the danger executable")
    parser.add_argument("--work", required=True, help="where the generated packages go")
    parser.add_argument("--fast", type=int, default=0, help="only the crates ranked this or higher")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--build-host", default="", help="DANGER_BUILD_HOST for each build")
    arguments = parser.parse_args()
    crates, versions = read_lock(arguments.lock)
    if arguments.fast:
        crates = [c for c in crates if c[0] <= arguments.fast]
    os.makedirs(arguments.work, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, arguments.jobs)) as pool:
        futures = [pool.submit(build, rank, name, version, arguments, versions) for rank, name, version in crates]
        for future in futures:
            result = future.result()
            print(json.dumps(result), flush=True)
            print(f"{result['rank']:4} {result['name']} {result['version']}: {result['stage']}", file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()
