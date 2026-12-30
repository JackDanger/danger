#!/usr/bin/env python3
"""Recheck each replayed .tvcert with both AnTT kernels on Linux.

For a different build host, use --prepare there. Authenticate its printed
digest separately, then supply that digest to --from-replay on Linux.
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
from check_sqlite import bindings, bundle, digest, evidence


HERE = Path(__file__).resolve().parent


def files_under(root):
    for p in root.rglob("*"):
        require(not p.is_symlink(), f"symlink in {root}: {p}")
        if not p.is_dir():
            require(p.is_file(), f"not a regular file: {p}")
            yield p


def inventory(root):
    return {p.relative_to(root).as_posix(): digest(p) for p in files_under(root)}


def snapshot(obj, work):
    """Use a private copy throughout, with the same names on either host."""
    src = bundle(obj)
    require(obj.is_file() and not obj.is_symlink(), "expected a regular object")
    require(src.is_dir() and not src.is_symlink(), "expected an adjacent .tv directory")
    require({p.relative_to(src).as_posix() for p in src.rglob("*") if p.is_dir()} ==
            {"inputs", "queries", "src"}, "unexpected TV bundle directories")
    local = work / "module.o"
    local.write_bytes(obj.read_bytes())
    for p in files_under(src):
        dest = bundle(local) / p.relative_to(src)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(p.read_bytes())
    return local


def fingerprint(files):
    # JSON keeps filenames containing spaces and newlines unambiguous.
    manifest = json.dumps(files, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(b"danger-tv-replay-v1\0" + manifest.encode()).hexdigest()


def instances(local):
    root = bundle(local)
    fields, statements = bindings(root)
    require(digest(local) == fields["object"], "object differs from proof bundle")
    require(fields["composition"] == digest(HERE / "TranslationValidation.antt"),
            "different TV theorem")
    manifest = (root / "inputs.tv").read_text().splitlines()
    require(len(manifest) >= 2, "truncated TV manifest")
    names = {}
    count = 0
    for cert in sorted(root.glob("*.tvcert")):
        _, queries = evidence(root, cert.stem, fields, statements, manifest[1])
        key = cert.read_text().splitlines()[-1].removeprefix("instance ")
        require(key not in names, f"duplicate proof instance in {cert.name}")
        names[key] = cert.stem
        count += queries
    require(names and len(names) == len(statements), "incomplete set of TV instances")
    return names, count


def replay(local, names, count, code):
    text = run(os.environ.get("MIR_LLVM", "mir-llvm"), "replay-codegen", local,
               overrides={"DANGER_TV_DRIVER": "1", "DANGER_TV_TRACE": None})
    summary = (f"TV: verified {len(names)} functions, {count} SMT checks, "
               f"{count - len(names)} direct AnTT refutations, all AnTT domain "
               f"witnesses and compositions accepted, object SHA-256 {code}")
    lines = text.splitlines()
    expected = [f"verified-codegen 1 {code}"]
    expected.extend(f"{name} {digest(bundle(local) / (name + '.tvcert'))}"
                    for name in sorted(names.values()))
    require(lines.count(summary) == 1 and [s for s in lines if s != summary] == expected,
            "missing or inconsistent replay result")


def core_report(text, names, modules):
    lines = text.splitlines()
    require(len(lines) >= 7 and lines[0] == "kernel: new" and lines[2] == "kernel: proved",
            "missing AnTT kernel")
    require(lines[1] == lines[3] and re.fullmatch(
        rf'".*cache": {modules} modules checked; not checked: 0 files with statements alone, '
        r'0 second files with the same items; not read: [^\n]+', lines[1]),
        "incomplete core module checks")
    items = re.fullmatch(r"checked: ([1-9]\d*) items", lines[4])
    require(items and lines[-1] == "passed", "missing or contradictory core verdict")
    require(re.fullmatch(r"native extensions enabled: nat; items that took an answer "
                         r"from native code: \d+", lines[5]), "unexpected native extensions")

    # A statement hash references definitions by name. Also bind every
    # definition shown for that statement, including its type and body
    # hashes, built-in markers and the kernel's axiom report.
    result = {}
    seen = {}
    i = 6
    while i < len(lines) - 1:
        require(not lines[i], "unexpected text in core report")
        i += 1
        start = i
        deps = set()
        while i < len(lines) - 1:
            builtin = lines[i] == "-- built in"
            if builtin:
                i += 1
            dep = re.fullmatch(r'-- content hash of "([^"]+)": [0-9a-f]{64}(?: [0-9a-f]{64})?',
                               lines[i])
            if not dep:
                require(not builtin, "missing built-in definition")
                break
            entry = (builtin, lines[i])
            require(dep[1] not in deps and entry == seen.setdefault(dep[1], entry),
                    "inconsistent core definition")
            deps.add(dep[1])
            i += 1
        require("tv.TranslationValidation.Certificate" in deps, "missing core certificate definition")
        if lines[i].startswith("-- also mentioned, and defined by the kernel: "):
            i += 1
        m = re.fullmatch(r'-- content hash of the statement of "tv\.Instances\.'
                         r'(translation_[0-9a-f]{64})": ([0-9a-f]{64}); 0 level parameters', lines[i])
        require(m and m[1] in names and names[m[1]] not in result,
                f"unexpected core statement: {lines[i]}")
        i += 1
        require(re.fullmatch(r"-- it rests on [1-9]\d* other items; items that took an answer "
                             r"from native code: \d+; axioms: none", lines[i]),
                f"incomplete or assumed core proof for {names[m[1]]}")
        i += 1
        listing = "\n".join(lines[start:i]) + "\n"
        result[names[m[1]]] = {
            "instance": m[1], "statement_hash": m[2],
            "listing_sha256": hashlib.sha256(listing.encode()).hexdigest(),
        }
    require(result and len(result) == len(names), "missing core statement")
    return {"kernels": ["new", "proved"], "items": int(items[1]),
            "native_extensions": ["nat"], "axioms": [], "instances": result}


def check_terms(local, names, project):
    home = Path(os.environ.get("ANTT_HOME", HERE / "../../../../../antt")).resolve()
    lib = home / "lib"
    require((lib / "native").is_dir(), "set ANTT_HOME to the AnTT source directory")
    checker = os.environ.get("ANTT", home / "target/release/antt")
    core = os.environ.get("ANTT_CORE", home / "target/release/antt-core")
    jobs = os.environ.get("DANGER_TV_ANTT_JOBS", "2")
    require(jobs.isdecimal() and 1 <= int(jobs) <= 128, "invalid AnTT worker count")

    # Never consume a project, interface or cache supplied with evidence.
    # The elaborator writes whole files to a fresh directory. Each kernel
    # then checks the same finished terms without loading the elaborator.
    src = project / "src"
    cache = project / "cache"
    src.mkdir(parents=True)
    cache.mkdir()
    for p in sorted((bundle(local) / "src").iterdir()):
        require(p.suffix == ".antt" and p.is_file(), "unexpected TV proof source")
        (src / p.name).write_bytes(p.read_bytes())
    files = inventory(src)
    config = {"name": "tv", "native-extensions": ["nat"],
              "mounts": {"std": str(lib), "native": str(lib / "native")}}
    (project / "antt-project.json").write_text(json.dumps(config))
    log = run(checker, "check", "-j", jobs, src, overrides={"ANTT_CACHE_DIR": str(cache)})
    admitted = re.findall(r"/src/(\w+\.antt): (\d+) declaration\(s\) admitted, "
                          r"0 rejected, 0 with holes$", log, re.M)
    require(sorted(n for n, _ in admitted) == sorted(files), "missing hole-free AnTT verdict")
    total = sum(int(n) for _, n in admitted)
    summary = (f"1 library checked together: {len(files)} module(s), "
               f"{total} declaration(s) admitted, 0 not, in ")
    require(total and log.count(summary) == 1 and inventory(src) == files
            and json.loads((project / "antt-project.json").read_text()) == config,
            "incomplete or changed AnTT project")
    terms = inventory(cache)
    for name in files:
        module = "tv" if name == "Lib.antt" else "tv." + Path(name).stem
        require(f"{module}.oantt" in terms, f"missing finished proofs for {name}")
    show = [arg for name in names for arg in ("--show", "tv.Instances." + name)]
    text = run(core, "--kernel", "both", "--allow-native-ext", "nat", "-j", jobs,
               "--hashes", *show, cache)
    require(inventory(cache) == terms, "core inputs changed during recheck")
    modules = sum(p.suffix == ".oantt" and p.parent in (Path("."), Path("long"))
                  for p in map(Path, terms))
    return core_report(text, names, modules)


def verify(obj, work, prepare=False, expected=None):
    data = work / "evidence"
    data.mkdir()
    local = snapshot(obj, data)
    files = inventory(data)
    sha = fingerprint(files)
    if expected is not None:
        require(not prepare and expected == sha, "bundle differs from the replayed evidence")
    names, count = instances(local)
    code = digest(local)
    if expected is None:
        replay(local, names, count, code)
        require(inventory(data) == files, "evidence changed during replay")
    if prepare:
        return sha
    result = check_terms(local, names, work / "project")
    require(inventory(data) == files, "evidence changed during recheck")
    return {"schema": "danger-tv-core/v1", "object_sha256": code, "bundle_sha256": sha,
            "queries": count, "replay": "local" if expected is None else "external", **result}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("object", type=Path, help="verified object beside its .tv directory")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--prepare", action="store_true",
                      help="only replay the translation and print the bundle digest")
    mode.add_argument("--from-replay", metavar="SHA256",
                      help="check core terms using a trusted digest from --prepare")
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix="tv-core-") as tmp:
            result = verify(args.object, Path(tmp), args.prepare, args.from_replay)
    except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired) as err:
        parser.exit(1, f"TV core check failed: {err}\n")
    print(result if args.prepare else json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
