#!/usr/bin/env python3
# Copyright 2026 Jack Danger
# SPDX-License-Identifier: Apache-2.0

"""Fast incremental dev build of Rattle (stage 3 of bootstrap.sh).

Drop-in backend for dev/fastloop.sh. Preserves exact build/fast artifact layout
and cache-key format while eliminating bash/subprocess overhead via:
  1. In-process BUILD.bazel graph parsing and (mtime_ns, size) -> sha256 stat cache.
  2. Gated generate_sources (listings, logic-hashes, and in-process compiler source-hash).
  3. Dynamic DAG scheduling with adaptive --threads scaling and overlapped imports/link.
"""

from __future__ import annotations

import concurrent.futures
import hashlib
import json
import os
import re
import shlex
import stat
import subprocess
import sys
import threading
import time
from pathlib import Path

LIBRARY_CRATES = "core,os,access,heap,global,alloc,std"
MUSL = "x86_64-unknown-linux-musl"
IMAGE_PATH = f"build/cargo/{MUSL}/release/image"
OUT_DIR = "build/fast"
KEYS_DIR = f"{OUT_DIR}/keys"
STATCACHE_PATH = f"{KEYS_DIR}/statcache.json"

LISTINGS_OUT = "build/compiler/backend/abi/tables/listings/src/lib.rt"
LOGIC_HASHES_OUT = "build/compiler/proving/logic-hashes/src/lib.rt"
SOURCE_HASH_OUT = "build/compiler/cli/source-hash/src/lib.rt"

DEP_RE = re.compile(r'^ *(?:deps = \[)?"//([^"]*)')
HASH_NORM_RE = re.compile(r"^(?:bazel-out/[^/]+/bin/|build/)?(?:external/[^/]+/)?")

BUILD_BAZEL_CONTENT = """\
genrule(
    name = "dev",
    srcs = ["rattle"],
    outs = ["dev_rattle"],
    cmd = "cp $< $@",
    executable = True,
    visibility = ["//visibility:public"],
)
"""


class StatHashCache:
    """Thread-safe (mtime_ns, size) -> sha256 cache persisted in statcache.json."""

    def __init__(self, path: str) -> None:
        self._path = path
        self._lock = threading.Lock()
        self._dirty = False
        self._data: dict[str, list] = {}
        try:
            with open(path, "r", encoding="utf-8") as f:
                loaded = json.load(f)
            if isinstance(loaded, dict):
                self._data = loaded
        except (OSError, ValueError):
            pass

    def invalidate(self, *paths: str) -> None:
        with self._lock:
            for p in paths:
                if p in self._data:
                    del self._data[p]
                    self._dirty = True

    def sha256(self, path: str) -> str:
        st = os.stat(path)
        mtime_ns = st.st_mtime_ns
        size = st.st_size
        with self._lock:
            entry = self._data.get(path)
            if entry is not None and entry[0] == mtime_ns and entry[1] == size:
                return entry[2]
        h = hashlib.sha256()
        with open(path, "rb") as f:
            while True:
                chunk = f.read(1 << 20)
                if not chunk:
                    break
                h.update(chunk)
        digest = h.hexdigest()
        with self._lock:
            self._data[path] = [mtime_ns, size, digest]
            self._dirty = True
        return digest

    def save(self) -> None:
        with self._lock:
            if not self._dirty:
                return
            snapshot = dict(self._data)
            self._dirty = False
        tmp = f"{self._path}.tmp.{os.getpid()}"
        try:
            os.makedirs(os.path.dirname(self._path), exist_ok=True)
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(snapshot, f, separators=(",", ":"))
            os.replace(tmp, self._path)
        except OSError:
            try:
                os.unlink(tmp)
            except OSError:
                pass


def crate_name(label: str) -> str:
    return label.rsplit("/", 1)[-1].rsplit(":", 1)[-1]


def crate_pkg(label: str) -> str:
    return label.split(":", 1)[0]


def crate_root(label: str) -> str:
    pkg = crate_pkg(label)
    for candidate in (f"{pkg}/src/lib.rt", f"{pkg}/src/main.rt", f"build/{pkg}/src/lib.rt"):
        if os.path.exists(candidate):
            return candidate
    return ""


def parse_dependencies(label: str) -> list[str]:
    deps = [] if label == "library/core" else ["library/core"]
    build_file = f"{crate_pkg(label)}/BUILD.bazel"
    with open(build_file, "r", encoding="utf-8") as f:
        for line in f:
            m = DEP_RE.match(line)
            if m:
                deps.append(m.group(1))
    return deps


def build_graph(root_label: str) -> tuple[list[str], dict[str, list[str]], dict[str, list[str]]]:
    """Returns (topo_order, direct_deps, transitive_below) matching bootstrap/steps.sh."""
    deps_cache: dict[str, list[str]] = {}

    def get_deps(c: str) -> list[str]:
        ds = deps_cache.get(c)
        if ds is None:
            ds = parse_dependencies(c)
            deps_cache[c] = ds
        return ds

    def dfs_crates(start: str) -> list[str]:
        seen: set[str] = set()
        order: list[str] = []

        def visit(c: str) -> None:
            seen.add(c)
            for d in get_deps(c):
                if d not in seen:
                    visit(d)
            order.append(c)

        visit(start)
        return order

    all_crates = dfs_crates(root_label)
    below: dict[str, list[str]] = {}
    for c in all_crates:
        below[c] = dfs_crates(c)[:-1]
    return all_crates, deps_cache, below


def walk_regular_files(*roots: str, suffix: str | None = None) -> list[str]:
    found: list[str] = []
    for root in roots:
        if not root or not os.path.isdir(root):
            continue
        for dirpath, dirnames, filenames in os.walk(root, followlinks=True):
            dirnames.sort()
            for fn in filenames:
                if suffix is not None and not fn.endswith(suffix):
                    continue
                p = os.path.join(dirpath, fn)
                try:
                    st = os.stat(p)
                except OSError:
                    continue
                if stat.S_ISREG(st.st_mode):
                    found.append(p)
    found.sort()
    return found


def crate_files(label: str) -> list[str]:
    root = crate_root(label)
    src_dir = os.path.dirname(root) if root else ""
    specs_dir = f"{crate_pkg(label)}/specs"
    return walk_regular_files(src_dir, specs_dir)


def dependency_files(label: str, deps: dict[str, list[str]]) -> list[str]:
    files: list[str] = []
    for d in deps[label]:
        n = crate_name(d)
        files.append(f"{OUT_DIR}/{n}.interface")
        files.append(f"{OUT_DIR}/{n}.codegen-interface")
    return files


def compute_key(compiler_hex: str, words: list[str], cache: StatHashCache) -> str:
    """Matches fastloop.sh's sum() byte-for-byte."""
    h = hashlib.sha256()
    h.update(f"{compiler_hex}  -\n".encode())
    for w in words:
        if os.path.isfile(w):
            h.update(f"{cache.sha256(w)}  -\n".encode())
        else:
            h.update(f"{w}\n".encode())
    return h.hexdigest()


def read_key(key_name: str) -> str | None:
    p = f"{KEYS_DIR}/{key_name}"
    try:
        with open(p, "r", encoding="utf-8") as f:
            return f.read().strip()
    except OSError:
        return None


def write_key(key_name: str, value: str) -> None:
    p = f"{KEYS_DIR}/{key_name}"
    with open(p, "w", encoding="utf-8") as f:
        f.write(f"{value}\n")


def remove_key(key_name: str) -> None:
    try:
        os.unlink(f"{KEYS_DIR}/{key_name}")
    except OSError:
        pass


def require_plain_file(path: str) -> None:
    try:
        st = os.lstat(path)
    except OSError:
        sys.exit(f"error: {path} is not a plain file")
    if not stat.S_ISREG(st.st_mode):
        sys.exit(f"error: {path} is not a plain file")


def run_bash_steps(cmd: str, env: dict[str, str]) -> None:
    res = subprocess.run(
        ["/bin/bash", "-c", f"set -euo pipefail; source bootstrap/steps.sh; {cmd}"],
        env=env,
    )
    if res.returncode != 0:
        sys.exit(res.returncode)


def gated_generate_sources(
    all_crates: list[str], cache: StatHashCache, env: dict[str, str]
) -> None:
    for d in (
        "build/compiler/backend/abi/tables/listings/src",
        "build/compiler/proving/logic-hashes/src",
        "build/compiler/cli/source-hash/src",
    ):
        os.makedirs(d, exist_ok=True)

    # 1. Listings (Print.antt) — only rerun antt if any input changed.
    listings_inputs = [
        "compiler/backend/abi/tables/listings/line.rt",
        "build/cargo/release/antt",
    ]
    listings_inputs.extend(
        walk_regular_files("compiler/backend/abi/tables", "logic", "antt", suffix=".antt")
    )
    h = hashlib.sha256()
    for p in listings_inputs:
        if os.path.isfile(p):
            h.update(f"{p}\0{cache.sha256(p)}\n".encode())
    listings_key = h.hexdigest()
    if read_key("gen.listings") != listings_key or not os.path.isfile(LISTINGS_OUT):
        remove_key("gen.listings")
        run_bash_steps(
            "{ cat compiler/backend/abi/tables/listings/line.rt; "
            "antt nf --whole --no-cache compiler/backend/abi/tables/assembly/src/Print.antt text "
            f"| tr -d '\"'; }} > {LISTINGS_OUT}",
            env,
        )
        cache.invalidate(LISTINGS_OUT)
        write_key("gen.listings", listings_key)

    # 2. Logic hashes — only rerun hash_logic if logic inputs or model.lock changed.
    x86_model = env.get("X86_MODEL", "../x86-model")
    logic_inputs = [
        "logic/linux/table/model.lock",
        "bazel/BUILD.bazel",
        "bazel/hash_library.sh",
        "compiler/proving/logic-hashes/quote.sh",
    ]
    if os.path.isfile("logic/linux/table/model.lock"):
        with open("logic/linux/table/model.lock", "r", encoding="utf-8") as f:
            for line in f:
                parts = line.split()
                if len(parts) >= 2:
                    logic_inputs.append(os.path.join(x86_model, parts[1]))
    logic_inputs.extend(walk_regular_files("logic", "antt", suffix=".antt"))
    h = hashlib.sha256()
    for p in logic_inputs:
        if os.path.isfile(p):
            h.update(f"{p}\0{cache.sha256(p)}\n".encode())
    logic_key = h.hexdigest()
    if read_key("gen.logic_hashes") != logic_key or not os.path.isfile(LOGIC_HASHES_OUT):
        remove_key("gen.logic_hashes")
        run_bash_steps(
            f"hash_logic | compiler/proving/logic-hashes/quote.sh > {LOGIC_HASHES_OUT}",
            env,
        )
        cache.invalidate(LOGIC_HASHES_OUT)
        write_key("gen.logic_hashes", logic_key)

    # 3. Compiler source hash — computed directly in Python from cached .rt hashes (<5ms).
    rt_dirs: list[str] = []
    for c in all_crates:
        if "cli/source-hash" in c:
            continue
        r = crate_root(c)
        if r:
            rt_dirs.append(os.path.dirname(r))
    rt_files = walk_regular_files(*rt_dirs, suffix=".rt")
    lines = [
        f"{cache.sha256(p)}  {HASH_NORM_RE.sub('', p)}\n"
        for p in rt_files
    ]
    lines.sort()
    short_hash = hashlib.sha256("".join(lines).encode()).hexdigest()[:16]
    desired = f'#![dialect(Rust)]\npub const HASH: &[u8] = b"{short_hash}";\n'
    current = None
    try:
        with open(SOURCE_HASH_OUT, "r", encoding="utf-8") as f:
            current = f.read()
    except OSError:
        pass
    if current != desired:
        with open(SOURCE_HASH_OUT, "w", encoding="utf-8") as f:
            f.write(desired)
        cache.invalidate(SOURCE_HASH_OUT)


def make_step_cmd(
    run_under: list[str],
    compiler: str,
    crate: str,
    step: str,
    extra: list[str],
    threads: int | None = None,
) -> list[str]:
    name = crate_name(crate)
    cmd = [
        *run_under,
        compiler,
        step,
        "--library-crates",
        LIBRARY_CRATES,
        "--crate-name",
        name,
        "--output",
        f"{OUT_DIR}/{name}.{step}",
    ]
    if threads is not None and threads > 1:
        cmd.extend(["--threads", str(threads)])
    cmd.extend(extra)
    return cmd


def make_source_step_cmd(
    run_under: list[str],
    compiler: str,
    crate: str,
    step: str,
    deps: dict[str, list[str]],
    extra: list[str],
    threads: int | None = None,
) -> list[str]:
    opts = list(extra)
    for d in deps[crate]:
        dn = crate_name(d)
        opts.extend(["--interface", f"{OUT_DIR}/{dn}.interface", "--codegen-interface", f"{OUT_DIR}/{dn}.codegen-interface"])
    if step == "object":
        opts.append("--baseline")
    opts.append(crate_root(crate))
    return make_step_cmd(run_under, compiler, crate, step, opts, threads=threads)


def link_force(src: str, dst: str) -> None:
    tmp = f"{dst}.ln.{os.getpid()}.{threading.get_ident()}"
    try:
        os.link(src, tmp)
        os.replace(tmp, dst)
    except OSError:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise


def run_front_dag(
    all_crates: list[str],
    deps: dict[str, list[str]],
    compiler: str,
    compiler_hex: str,
    run_under: list[str],
    jobs: int,
    cache: StatHashCache,
    env: dict[str, str],
) -> None:
    rdeps: dict[str, list[str]] = {c: [] for c in all_crates}
    remaining: dict[str, int] = {}
    for c in all_crates:
        ds = [d for d in deps[c] if d in rdeps]
        remaining[c] = len(ds)
        for d in ds:
            rdeps[d].append(c)

    ready_dirty: list[str] = []
    in_flight: dict[concurrent.futures.Future, str] = {}
    ready_check = [c for c in all_crates if remaining[c] == 0]
    failed = False

    def is_fresh_front(c: str) -> tuple[bool, str]:
        name = crate_name(c)
        own = f"{OUT_DIR}/{name}"
        key = compute_key(
            compiler_hex,
            ["front", c, *crate_files(c), *dependency_files(c, deps)],
            cache,
        )
        ok = (
            read_key(f"{name}.front") == key
            and os.path.isfile(f"{own}.bodies")
            and os.path.isfile(f"{own}.codegen-interface")
        )
        return ok, key

    def drain_fresh() -> None:
        while ready_check:
            c = ready_check.pop(0)
            ok, key = is_fresh_front(c)
            if ok:
                for dep_of in rdeps[c]:
                    remaining[dep_of] -= 1
                    if remaining[dep_of] == 0:
                        ready_check.append(dep_of)
            else:
                ready_dirty.append((c, key))  # type: ignore[arg-type]

    def run_one_front(c: str, key: str, threads_bodies: int, threads_iface: int) -> None:
        name = crate_name(c)
        own = f"{OUT_DIR}/{name}"
        remove_key(f"{name}.front")
        cmd_bodies = make_source_step_cmd(
            run_under, compiler, c, "bodies", deps, ["--export-output", f"{own}.rtg"], threads=threads_bodies
        )
        cmd_iface = make_source_step_cmd(
            run_under, compiler, c, "interface", deps, ["--codegen-output", f"{own}.rtc"], threads=threads_iface
        )
        p_bodies = subprocess.Popen(cmd_bodies, env=env)
        p_iface = subprocess.Popen(cmd_iface, env=env)
        rc_i = p_iface.wait()
        rc_b = p_bodies.wait()
        if rc_b != 0 or rc_i != 0:
            raise RuntimeError(f"front failed for {name} (bodies={rc_b}, interface={rc_i})")
        link_force(f"{own}.rtc", f"{own}.codegen-interface")
        cache.invalidate(
            f"{own}.bodies",
            f"{own}.rtg",
            f"{own}.interface",
            f"{own}.rtc",
            f"{own}.codegen-interface",
        )
        write_key(f"{name}.front", key)
        print(f"  {name}", flush=True)

    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        drain_fresh()
        while ready_dirty or in_flight:
            while ready_dirty and len(in_flight) < jobs and not failed:
                c, key = ready_dirty.pop(0)  # type: ignore[misc]
                active_crates = len(in_flight) + len(ready_dirty) + 1
                t_bodies = max(1, min(8, jobs // max(1, active_crates)))
                t_iface = max(1, min(4, jobs // max(1, 2 * active_crates)))
                fut = pool.submit(run_one_front, c, key, t_bodies, t_iface)
                in_flight[fut] = c

            if not in_flight:
                break

            done, _ = concurrent.futures.wait(
                in_flight.keys(), return_when=concurrent.futures.FIRST_COMPLETED
            )
            for fut in done:
                c = in_flight.pop(fut)
                try:
                    fut.result()
                except Exception as exc:
                    print(f"error: {exc}", file=sys.stderr)
                    failed = True
                    continue
                for dep_of in rdeps[c]:
                    remaining[dep_of] -= 1
                    if remaining[dep_of] == 0:
                        ready_check.append(dep_of)
            if not failed:
                drain_fresh()

    if failed:
        sys.exit(1)


def run_objects_parallel(
    all_crates: list[str],
    below: dict[str, list[str]],
    compiler: str,
    compiler_hex: str,
    run_under: list[str],
    jobs: int,
    cache: StatHashCache,
    env: dict[str, str],
) -> None:
    dirty: list[tuple[str, str, list[str]]] = []
    for c in all_crates:
        name = crate_name(c)
        own = f"{OUT_DIR}/{name}"
        rtgs = [f"{OUT_DIR}/{crate_name(b)}.rtg" for b in below[c]]
        key = compute_key(compiler_hex, ["back", f"{own}.bodies", *rtgs], cache)
        if read_key(f"{name}.back") == key and os.path.isfile(f"{own}.object"):
            continue
        dirty.append((c, key, rtgs))

    if not dirty:
        return

    per_job_threads = max(1, min(8, jobs // max(1, len(dirty))))

    def run_one_back(item: tuple[str, str, list[str]]) -> None:
        c, key, rtgs = item
        name = crate_name(c)
        own = f"{OUT_DIR}/{name}"
        remove_key(f"{name}.back")
        cmd = make_step_cmd(
            run_under,
            compiler,
            c,
            "object",
            [f"{own}.bodies", *rtgs],
            threads=per_job_threads,
        )
        res = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if res.stdout:
            filtered = [ln for ln in res.stdout.splitlines(True) if "no theorem covers it" not in ln]
            if filtered:
                sys.stderr.write("".join(filtered))
        if res.returncode != 0:
            raise RuntimeError(f"object failed for {name} (rc={res.returncode})")
        cache.invalidate(f"{own}.object")
        write_key(f"{name}.back", key)

    failed = False
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(jobs, len(dirty))) as pool:
        futs = [pool.submit(run_one_back, item) for item in dirty]
        for fut in concurrent.futures.as_completed(futs):
            try:
                fut.result()
            except Exception as exc:
                print(f"error: {exc}", file=sys.stderr)
                failed = True
    if failed:
        sys.exit(1)


def image_sources_newer_than(image_path: str) -> bool:
    if not os.path.isfile(image_path):
        return True
    img_mtime = os.path.getmtime(image_path)
    for root in ("../antt", "bootstrap/image", "compiler/antt-facade"):
        if not os.path.isdir(root):
            continue
        for dirpath, _, filenames in os.walk(root):
            for fn in filenames:
                p = os.path.join(dirpath, fn)
                try:
                    if os.path.getmtime(p) > img_mtime:
                        return True
                except OSError:
                    pass
    return False


def compute_image_key(cache: StatHashCache) -> str:
    h = hashlib.sha256()
    for p in (f"{OUT_DIR}/antt.shims", f"{OUT_DIR}/rattle.imports"):
        with open(p, "rb") as f:
            h.update(f.read())
    return h.hexdigest()


def run_link(
    run_under: list[str],
    compiler: str,
    objects: list[str],
    threads: int,
    env: dict[str, str],
) -> None:
    cmd = make_step_cmd(
        run_under,
        compiler,
        "rattle",
        "link",
        ["--unproved", "--image", IMAGE_PATH, *objects],
        threads=threads,
    )
    res = subprocess.run(cmd, env=env)
    if res.returncode != 0:
        sys.exit(res.returncode)


def main() -> None:
    if len(sys.argv) != 2:
        sys.exit("usage: fastloop.py COMPILER")
    given = os.path.realpath(sys.argv[1])
    os.makedirs(KEYS_DIR, exist_ok=True)

    env = os.environ.copy()
    env["LC_ALL"] = "C"
    env["PATH"] = f"{os.getcwd()}/build/cargo/release:{env.get('PATH', '')}"
    env["CARGO_TARGET_DIR"] = f"{os.getcwd()}/build/cargo"
    for k in ("ANTT", "TIME", "MAX_TYPE_DEPTH", "SEARCH_DEPTH", "MAX_MACRO_DEPTH", "CARGO_ENCODED_RUSTFLAGS"):
        env.pop(k, None)

    jobs = int(env.get("JOBS") or (os.cpu_count() or 1))
    run_under = shlex.split(env["RUN_UNDER"]) if env.get("RUN_UNDER") else []

    if not (os.path.isfile("build/cargo/release/antt") and os.access("build/cargo/release/antt", os.X_OK)):
        run_bash_steps(
            "build_antt --config profile.release.lto=false --config profile.release.codegen-units=16",
            env,
        )
    if not os.path.isdir("build/mounts"):
        subprocess.run(["bootstrap/mounts/generate.sh"], check=True, env=env)

    cache = StatHashCache(STATCACHE_PATH)
    try:
        compiler_hex = cache.sha256(given)
        all_crates, deps, below = build_graph("compiler/cli/rattle")

        gated_generate_sources(all_crates, cache, env)

        start = time.monotonic()
        print("Front", flush=True)
        run_front_dag(all_crates, deps, given, compiler_hex, run_under, jobs, cache, env)

        t_front = time.monotonic()
        print(f"Objects (front took {t_front - start:.2f}s)", flush=True)
        run_objects_parallel(all_crates, below, given, compiler_hex, run_under, jobs, cache, env)

        # antt.shims
        shims_key = compute_key(
            compiler_hex,
            ["shims", *crate_files("compiler/antt"), *dependency_files("compiler/antt", deps)],
            cache,
        )
        shims_changed = False
        if read_key("antt.shims") != shims_key or not os.path.isfile(f"{OUT_DIR}/antt.shims"):
            remove_key("antt.shims")
            cmd = make_source_step_cmd(run_under, given, "compiler/antt", "shims", deps, [], threads=min(4, jobs))
            res = subprocess.run(cmd, env=env)
            if res.returncode != 0:
                sys.exit(res.returncode)
            cache.invalidate(f"{OUT_DIR}/antt.shims")
            write_key("antt.shims", shims_key)
            shims_changed = True

        objects = [f"{OUT_DIR}/{crate_name(c)}.object" for c in all_crates]
        imports_key = compute_key(compiler_hex, ["imports", *objects], cache)
        need_imports = read_key("rattle.imports") != imports_key or not os.path.isfile(f"{OUT_DIR}/rattle.imports")

        t_objects = time.monotonic()
        print(f"Image (objects took {t_objects - t_front:.2f}s)", flush=True)

        link_threads = min(8, jobs)
        imports_threads = min(8, jobs)
        image_exists = os.path.isfile(IMAGE_PATH)
        rust_newer = image_sources_newer_than(IMAGE_PATH) if image_exists else True

        # Check if we can skip link completely (true no-op) or overlap imports + link.
        def current_link_key() -> str:
            return compute_key(compiler_hex, ["link", IMAGE_PATH, *objects], cache)

        overlapped_link_proc: subprocess.Popen | None = None
        overlapped_link_key: str | None = None
        can_overlap = image_exists and not rust_newer and not shims_changed

        if need_imports:
            remove_key("rattle.imports")
            imp_cmd = make_step_cmd(
                run_under, given, "rattle", "imports", objects, threads=imports_threads
            )
            imp_proc = subprocess.Popen(imp_cmd, env=env)

            # Overlap link with imports when image is expected to remain unchanged.
            if can_overlap:
                lk = current_link_key()
                if read_key("rattle.link") != lk or not os.path.isfile(f"{OUT_DIR}/rattle"):
                    remove_key("rattle.link")
                    overlapped_link_key = lk
                    link_cmd = make_step_cmd(
                        run_under,
                        given,
                        "rattle",
                        "link",
                        ["--unproved", "--image", IMAGE_PATH, *objects],
                        threads=link_threads,
                    )
                    overlapped_link_proc = subprocess.Popen(link_cmd, env=env)

            if imp_proc.wait() != 0:
                if overlapped_link_proc is not None:
                    overlapped_link_proc.wait()
                sys.exit(1)
            cache.invalidate(f"{OUT_DIR}/rattle.imports")
            write_key("rattle.imports", imports_key)

        image_key = compute_image_key(cache)
        image_fresh = image_exists and not rust_newer and read_key("image") == image_key
        if image_fresh:
            print("  unchanged", flush=True)
        else:
            if overlapped_link_proc is not None:
                overlapped_link_proc.wait()
                overlapped_link_proc = None
                overlapped_link_key = None
            remove_key("image")
            os.makedirs("build/stage2", exist_ok=True)
            for fname in ("antt.shims", "rattle.imports"):
                src = f"{OUT_DIR}/{fname}"
                dst = f"build/stage2/{fname}"
                if not os.path.isfile(dst) or cache.sha256(src) != cache.sha256(dst):
                    with open(src, "rb") as fs, open(dst, "wb") as fd:
                        fd.write(fs.read())
                    os.chmod(dst, 0o644)
                    cache.invalidate(dst)
            log_path = f"{OUT_DIR}/image.log"
            with open(log_path, "wb") as logf:
                res = subprocess.run(
                    [
                        "/bin/bash",
                        "-c",
                        "set -euo pipefail; source bootstrap/steps.sh; "
                        "build_image --config profile.release.lto=false --config profile.release.codegen-units=16",
                    ],
                    env=env,
                    stdout=logf,
                    stderr=subprocess.STDOUT,
                )
            if res.returncode != 0:
                with open(log_path, "rb") as logf:
                    sys.stderr.buffer.write(logf.read())
                sys.exit(res.returncode)
            cache.invalidate(IMAGE_PATH)
            write_key("image", image_key)

        t_image = time.monotonic()
        print(f"Link (image took {t_image - t_objects:.2f}s)", flush=True)

        if overlapped_link_proc is not None:
            if overlapped_link_proc.wait() != 0:
                sys.exit(1)
            require_plain_file(f"{OUT_DIR}/rattle.link")
            os.replace(f"{OUT_DIR}/rattle.link", f"{OUT_DIR}/rattle")
            os.chmod(f"{OUT_DIR}/rattle", 0o755)
            write_key("rattle.link", overlapped_link_key or current_link_key())
        else:
            lk = current_link_key()
            if read_key("rattle.link") == lk and os.path.isfile(f"{OUT_DIR}/rattle") and os.access(f"{OUT_DIR}/rattle", os.X_OK):
                print("  unchanged", flush=True)
            else:
                remove_key("rattle.link")
                run_link(run_under, given, objects, link_threads, env)
                require_plain_file(f"{OUT_DIR}/rattle.link")
                os.replace(f"{OUT_DIR}/rattle.link", f"{OUT_DIR}/rattle")
                os.chmod(f"{OUT_DIR}/rattle", 0o755)
                write_key("rattle.link", lk)

        bazel_path = f"{OUT_DIR}/BUILD.bazel"
        try:
            with open(bazel_path, "r", encoding="utf-8") as f:
                has_bazel = f.read() == BUILD_BAZEL_CONTENT
        except OSError:
            has_bazel = False
        if not has_bazel:
            with open(bazel_path, "w", encoding="utf-8") as f:
                f.write(BUILD_BAZEL_CONTENT)

        total = time.monotonic() - start
        print(f"build/fast/rattle is a dev compiler that no theorem covers, made in {total:.2f}s.")
    finally:
        cache.save()


if __name__ == "__main__":
    main()
