"""Compile every crate of a corpus lock with a Rattle compiler, on the build host.

Each .crate is downloaded once into --cache and checked against the lock's sha256, then extracted
into a fresh folder under --work. Nothing a crate contains is run: no build script, no procedural
macro, no test, no Cargo. Crates compile in the lock's order, each against the interfaces of its
dependencies, as interface, bodies and object steps. Prints one JSON object per crate.
"""

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import time
import tomllib

LIBRARY = ["core", "os", "access", "heap", "global", "alloc", "std"]
LIBRARY_BELOW = {
    "core": [],
    "os": ["core"],
    "access": ["core", "os"],
    "heap": ["core", "access", "os"],
    "global": ["core"],
    "alloc": ["core", "global"],
    "std": ["core", "access", "alloc", "global", "heap", "os"],
}
STEP_SECONDS = 600
OUTPUT = {"interface": "rti", "bodies": "bodies"}
SCANS = {
    "union": r"^\s*(pub(\([^)]*\))?\s+)?union\s+[A-Za-z_]\w*\s*[<{]",
    "repr(packed)": r"#\[repr\([^)\]]*packed",
    "repr(C) enum": r"#\[repr\([^)\]]*\b(C|u8|u16|u32|u64|i8|i16|i32|i64|usize|isize)\b[^)\]]*\)\]\s*(#\[[^\]]*\]\s*)*(pub(\([^)]*\))?\s+)?enum\b",
    "static mut": r"\bstatic\s+mut\b",
    "asm!": r"\b(asm|global_asm|naked_asm)!\s*[({]",
    "core::arch": r"\b(core|std)::arch\b",
    "include_bytes!": r"\binclude_bytes!\s*\(",
    "include!": r"\binclude!\s*\(",
    "catch_unwind": r"\bcatch_unwind\b",
    "extern \"C\"": r"\bextern\s+\"C\"\s*\{",
}


def run(arguments, log):
    try:
        done = subprocess.run(arguments, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=STEP_SECONDS)
        log.append(done.stdout.decode(errors="replace"))
        return done.returncode == 0
    except subprocess.TimeoutExpired as expired:
        log.append((expired.stdout or b"").decode(errors="replace"))
        log.append(f"error: the step took more than {STEP_SECONDS} seconds\n")
        return False


def library_step(compiler, sources, out, name, step, extra):
    options = []
    for below in LIBRARY_BELOW[name]:
        options += ["--interface", f"{out}/{below}.rti", "--codegen-interface", f"{out}/{below}.rtc"]
    return [compiler, step, "--library-crates", ",".join(LIBRARY), "--crate-name", name,
            "--output", f"{out}/{name}.{OUTPUT[step]}", *options, *extra, f"{sources}/library/{name}/src/lib.rt"]


def build_library(compiler, sources, out):
    marker = f"{out}/done"
    if os.path.exists(marker):
        return
    os.makedirs(out, exist_ok=True)
    for name in LIBRARY:
        log = []
        with concurrent.futures.ThreadPoolExecutor(2) as pool:
            bodies = pool.submit(run, library_step(compiler, sources, out, name, "bodies",
                                                   ["--export-output", f"{out}/{name}.rtg"]), log)
            interface = pool.submit(run, library_step(compiler, sources, out, name, "interface",
                                                      ["--codegen-output", f"{out}/{name}.rtc"]), log)
            if not (bodies.result() and interface.result()):
                sys.exit(f"the library crate {name} failed:\n{''.join(log)}")
    open(marker, "w").close()


def download(cache, name, version, sha256):
    path = os.path.join(cache, f"{name}-{version}.crate")
    if os.path.exists(path) and hashlib.sha256(open(path, "rb").read()).hexdigest() == sha256:
        return path
    partial = path + ".part"
    url = f"https://static.crates.io/crates/{name}/{name}-{version}.crate"
    subprocess.run(["curl", "-fsSL", "--max-time", "120", "--max-filesize", "200000000", "-o", partial, url],
                   check=True, timeout=180)
    if hashlib.sha256(open(partial, "rb").read()).hexdigest() != sha256:
        os.unlink(partial)
        raise ValueError(f"{name} {version}: the download's sha256 differs from the lock's")
    os.replace(partial, path)
    return path


def extract(archive, folder):
    os.makedirs(folder)
    with tarfile.open(archive, "r:gz") as tar:
        tar.extractall(folder, filter="data")
    entries = os.listdir(folder)
    if len(entries) != 1:
        raise ValueError("the archive does not hold exactly one folder")
    return os.path.join(folder, entries[0])


def inside(root, path):
    real_root, real = os.path.realpath(root), os.path.realpath(path)
    return real == real_root or real.startswith(real_root + os.sep)


def scan(folder):
    found = set()
    patterns = {feature: re.compile(pattern, re.MULTILINE) for feature, pattern in SCANS.items()}
    for directory, _, files in os.walk(folder):
        for file in files:
            if not file.endswith(".rs"):
                continue
            path = os.path.join(directory, file)
            if os.path.islink(path):
                continue
            relative = os.path.relpath(path, folder)
            if relative.split(os.sep)[0] in ("tests", "benches", "examples"):
                continue
            text = open(path, encoding="utf-8", errors="replace").read()
            for feature, pattern in patterns.items():
                if feature not in found and pattern.search(text):
                    found.add(feature)
    return sorted(found)


def package_env(crate_name, package, version, folder):
    numbers = re.match(r"(\d+)\.(\d+)\.(\d+)(?:-([^+]*))?", version)
    values = {
        "CARGO_PKG_NAME": package.get("name", ""),
        "CARGO_PKG_VERSION": version,
        "CARGO_PKG_VERSION_MAJOR": numbers.group(1),
        "CARGO_PKG_VERSION_MINOR": numbers.group(2),
        "CARGO_PKG_VERSION_PATCH": numbers.group(3),
        "CARGO_PKG_VERSION_PRE": numbers.group(4) or "",
        "CARGO_PKG_AUTHORS": ":".join(package.get("authors", []) if isinstance(package.get("authors"), list) else []),
        "CARGO_PKG_DESCRIPTION": package.get("description", "") if isinstance(package.get("description"), str) else "",
        "CARGO_PKG_HOMEPAGE": package.get("homepage", "") if isinstance(package.get("homepage"), str) else "",
        "CARGO_PKG_REPOSITORY": package.get("repository", "") if isinstance(package.get("repository"), str) else "",
        "CARGO_PKG_LICENSE": package.get("license", "") if isinstance(package.get("license"), str) else "",
        "CARGO_PKG_RUST_VERSION": package.get("rust-version", "") if isinstance(package.get("rust-version"), str) else "",
        "CARGO_CRATE_NAME": crate_name,
        "CARGO_MANIFEST_DIR": folder,
    }
    options = []
    for key, value in values.items():
        if "\n" not in value:
            options += ["--env", f"{crate_name}/{key}={value}"]
    return options


def compile_crate(arguments, entry, built, library_out):
    name, version = entry["name"], entry["version"]
    result = {"name": name, "version": version, "rank": entry["rank"], "dependencies": entry["dependencies"]}
    start = time.monotonic()
    blocked = [target for target in entry["dependencies"].values() if not built.get(target, {}).get("compiled")]
    archive = download(arguments.cache, name, version, entry["sha256"])
    folder = extract(archive, os.path.join(arguments.work, "src", f"{name}-{version}"))
    result["scan"] = scan(folder)
    manifest = tomllib.load(open(os.path.join(folder, "Cargo.toml"), "rb"))
    package = manifest.get("package", {})
    library = manifest.get("lib", {})
    result["build_script"] = bool(package.get("build")) if "build" in package else os.path.exists(os.path.join(folder, "build.rs"))
    result["proc_macro"] = bool(library.get("proc-macro") or library.get("proc_macro"))
    crate_name = str(library.get("name") or package.get("name", name)).replace("-", "_")
    result["crate"] = crate_name
    root = os.path.join(folder, str(library.get("path", "src/lib.rs")))
    if result["proc_macro"]:
        result.update(compiled=False, stage="proc-macro crate", log="")
        return result
    if blocked:
        result.update(compiled=False, stage="dependency", blocked_by=blocked, log="")
        return result
    if not inside(folder, root) or not os.path.isfile(root):
        result.update(compiled=False, stage="no library", log="")
        return result
    out = os.path.join(arguments.work, "out", f"{name}-{version}")
    os.makedirs(out)
    edition = str(package.get("edition", "2015"))
    options = ["--edition", f"{crate_name}/{edition}"]
    for feature in entry["features"]:
        options += ["--feature", f"{crate_name}/{feature}"]
    options += package_env(crate_name, package, version, folder)
    interfaces = []
    for below in ("core", "std"):
        interfaces += ["--interface", f"{library_out}/{below}.rti",
                       "--codegen-interface", f"{library_out}/{below}.rtc"]
    for alias, target in entry["dependencies"].items():
        alias_name = alias.replace("-", "_")
        target_name = built[target]["crate"]
        if alias_name != target_name:
            options += ["--extern", f"{crate_name}/{alias_name}={target_name}"]
        interfaces += ["--interface", built[target]["interface"], "--codegen-interface", built[target]["codegen"]]
    common = ["--library-crates", ",".join(LIBRARY), "--crate-name", crate_name, *options, *interfaces]
    log = []
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        interface = pool.submit(run, [arguments.compiler, "interface", *common, "--output", f"{out}/lib.rti",
                                      "--codegen-output", f"{out}/lib.rtc", root], log)
        bodies = pool.submit(run, [arguments.compiler, "bodies", *common, "--output", f"{out}/lib.bodies",
                                   "--export-output", f"{out}/lib.rtg", root], log)
        front = interface.result() and bodies.result()
    stage = "front" if not front else None
    if front:
        exports = [f"{library_out}/{below}.rtg" for below in LIBRARY]
        exports += [built[target]["export"] for target in entry["below"]]
        if not run([arguments.compiler, "object", *common, "--output", f"{out}/lib.object",
                    f"{out}/lib.bodies", *exports], log):
            stage = "object"
    text = "".join(log)
    result.update(compiled=stage is None, stage=stage or "compiled", seconds=round(time.monotonic() - start, 2),
                  log=text[:6000], interface=f"{out}/lib.rti", codegen=f"{out}/lib.rtc",
                  export=f"{out}/lib.rtg")
    return result


def read_lock(path, fast):
    entries = []
    for line in open(path):
        if line.startswith("#") or not line.strip():
            continue
        name, version, sha256, rank, features, dependencies = line.rstrip("\n").split("\t")
        entries.append({
            "name": name,
            "version": version,
            "sha256": sha256,
            "rank": None if rank == "-" else int(rank),
            "features": [] if features == "-" else features.split(","),
            "dependencies": {} if dependencies == "-" else dict(item.split("=", 1) for item in dependencies.split(",")),
        })
    by_key = {f"{entry['name']}@{entry['version']}": entry for entry in entries}
    for entry in entries:
        below, stack = [], list(entry["dependencies"].values())
        while stack:
            key = stack.pop()
            if key not in below and key in by_key:
                below.append(key)
                stack.extend(by_key[key]["dependencies"].values())
        entry["below"] = below
    if fast:
        wanted = set()
        for entry in entries:
            if entry["rank"] is not None and entry["rank"] <= fast:
                wanted.add(f"{entry['name']}@{entry['version']}")
                wanted.update(entry["below"])
        entries = [entry for entry in entries if f"{entry['name']}@{entry['version']}" in wanted]
        for entry in entries:
            if entry["rank"] is not None and entry["rank"] > fast:
                entry["rank"] = None
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lock", required=True)
    parser.add_argument("--compiler", required=True)
    parser.add_argument("--sources", required=True, help="the fork's rattle/ folder, for the library's sources")
    parser.add_argument("--work", required=True, help="an empty folder for this run")
    parser.add_argument("--cache", required=True, help="where downloaded .crate files are kept")
    parser.add_argument("--fast", type=int, default=0, help="only the crates ranked this high, and their dependencies")
    parser.add_argument("--jobs", type=int, default=4)
    arguments = parser.parse_args()
    if os.path.exists(arguments.work) and os.listdir(arguments.work):
        sys.exit(f"{arguments.work} is not empty")
    os.makedirs(arguments.cache, exist_ok=True)
    os.makedirs(os.path.join(arguments.work, "src"), exist_ok=True)
    compiler_sum = hashlib.sha256(open(arguments.compiler, "rb").read()).hexdigest()[:16]
    library_out = os.path.join(arguments.cache, "library", compiler_sum)
    build_library(arguments.compiler, arguments.sources, library_out)
    entries = read_lock(arguments.lock, arguments.fast)
    built = {}
    pending = {f"{entry['name']}@{entry['version']}": entry for entry in entries}
    running = {}
    with concurrent.futures.ThreadPoolExecutor(arguments.jobs) as pool:
        while pending or running:
            for key, entry in list(pending.items()):
                if len(running) >= arguments.jobs:
                    break
                if all(below in built for below in entry["below"]):
                    running[pool.submit(compile_crate, arguments, entry, built, library_out)] = key
                    del pending[key]
            if not running:
                sys.exit("the lock's dependencies form a cycle")
            done, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
            for future in done:
                key = running.pop(future)
                try:
                    result = future.result()
                except Exception as error:
                    name, version = key.split("@")
                    result = {"name": name, "version": version, "compiled": False, "stage": "fetch", "log": str(error)}
                built[key] = result
                public = {field: value for field, value in result.items() if field not in ("interface", "codegen", "export")}
                print(json.dumps(public), flush=True)


if __name__ == "__main__":
    sys.exit(main())
