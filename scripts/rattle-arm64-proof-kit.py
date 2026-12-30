#!/usr/bin/env python3
"""Build a genuine, AnTT-kernel-proved local ARM64 Rattle proof kit (no Bazel required).

Constructs `logic.hashes`, `linux_logic.hashes`, `checked_logic`, `checked_linux_logic`,
and proves all 7 standard library crates (`core`, `os`, `global`, `access`, `alloc`, `heap`, `std`)
using the local Apple Silicon / AArch64 `rattle` compiler with full AnTT kernel verification.
The resulting kit is directly compatible with `scripts/rattle-verdict.sh`.
"""

import hashlib
import os
import pathlib
import shutil
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parents[1]
RATTLE_ROOT = ROOT / "rattle/rattle"
ANTT_ROOT = ROOT / "rattle/antt"
X86_MODEL = ROOT / "rattle/x86-model"
RATTLE_BIN = pathlib.Path(
    os.environ.get(
        "RATTLE",
        str(pathlib.Path.home() / ".danger/toolchain/aarch64-apple-darwin/bin/rattle"),
    )
)
STDLIB_SRC_ROOT = pathlib.Path(
    os.environ.get(
        "RATTLE_STDLIB_SRC",
        str(pathlib.Path.home() / ".danger/toolchain/aarch64-apple-darwin/rattle/library"),
    )
)
if not STDLIB_SRC_ROOT.is_dir():
    STDLIB_SRC_ROOT = RATTLE_ROOT / "library"
KIT_ROOT = pathlib.Path(
    os.environ.get("RATTLE_PROOFS_ROOT", str(pathlib.Path.home() / "danger-fork/proofs"))
)
KIT_NAME = os.environ.get("ARM64_KIT_NAME", "arm64-local")
THREADS = os.environ.get("RATTLE_PROOF_THREADS", "6")

# Standard library crate graph (exact match to rattle/rattle/library/*/BUILD.bazel)
STDLIB_CRATES = [
    (
        "core",
        [],
        [
            "alloc-unproved",
            "any-outline-unproved",
            "arch-aarch64",
            "arch-x86_64",
            "cmp-scalars-unproved",
            "ffi-function",
            "float-erf",
            "mem-unproved",
            "object-unproved",
            "ptr-unproved",
            "simd-elementary",
            "slice-disjoint-unproved",
        ],
    ),
    ("os", ["core"], []),
    ("global", ["core"], []),
    ("access", ["core", "os"], []),
    ("alloc", ["core", "global"], ["alloc-unproved", "object-unproved", "vec-unproved"]),
    ("heap", ["core", "os", "access"], []),
    (
        "std",
        ["core", "os", "global", "access", "alloc", "heap"],
        [
            "alloc-unproved",
            "arch-detect",
            "danger_aux",
            "env-unproved",
            "error-unproved",
            "fs-mapping-unproved",
            "object-unproved",
            "os-linux-unproved",
            "process-command-unproved",
            "rc-object-counts-unproved",
            "signal-unproved",
            "string-unproved",
            "sync-arc-object-counts-unproved",
        ],
    ),
]


def without_license(text: str) -> str:
    if text.startswith("-- Copyright "):
        lines = text.split("\n")
        for i, line in enumerate(lines):
            if line.startswith(("-- SPDX-License-Identifier: ", "-- Modified by ")):
                return "\n".join(lines[i + 1 :])
            if not line.startswith("--"):
                break
    return text


def renamed_call_table(text: str) -> str:
    for theirs in ["X86", "X86User"]:
        parts = text.split(theirs + ".")
        out = [parts[0]]
        for before, after in zip(parts, parts[1:]):
            is_path = after[:1].isupper() and not (
                before[-1:].isalnum() or before.endswith("_")
            )
            out.append(("RattleCallTable" if is_path else theirs) + "." + after)
        text = "".join(out)
    return text


def build_call_table(dest_src: pathlib.Path) -> None:
    lock = RATTLE_ROOT / "logic/linux/table/model.lock"
    children: dict[pathlib.Path, dict[str, None]] = {}
    for line in lock.read_text().splitlines():
        if not line.strip():
            continue
        sha, _, rel = line.partition("  ")
        raw = without_license((X86_MODEL / rel).read_text())
        actual = hashlib.sha256(raw.encode()).hexdigest()
        if actual != sha:
            raise RuntimeError(f"model.lock mismatch for {rel}: {actual} != {sha}")
        mod = rel.split("/", 3)[3]
        dest = dest_src / mod
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(renamed_call_table(raw))
        parent = dest_src
        for part in mod.removesuffix(".antt").split("/"):
            children.setdefault(parent, {})[f"pub mod {part}\n"] = None
            parent = parent / part
    for parent, lines in children.items():
        if not parent.with_suffix(".antt").exists():
            (parent / "Lib.antt").write_text("".join(lines.keys()))


def stage_lib(kit_src: pathlib.Path, name: str, folder: pathlib.Path) -> pathlib.Path:
    dest_root = kit_src / name
    if folder == dest_root:
        return dest_root
    for p in folder.rglob("*.antt"):
        rel = p.relative_to(folder)
        out = dest_root / rel
        out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(p, out)
    return dest_root


def run(cmd: list[str], cwd: pathlib.Path, label: str) -> None:
    t0 = time.monotonic()
    r = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True)
    dt = time.monotonic() - t0
    if r.returncode != 0:
        print(f"[FAIL] {label} ({dt:.1f}s): rc={r.returncode}", file=sys.stderr)
        err_lines = [l for l in r.stderr.splitlines() if l.startswith("error:")]
        if err_lines:
            print(f"Total error lines: {len(err_lines)}", file=sys.stderr)
            for l in err_lines[:40]:
                print(" ", l, file=sys.stderr)
        else:
            print(r.stderr[:4000], file=sys.stderr)
        sys.exit(r.returncode)
    print(f"  [OK] {label} ({dt:.1f}s)", flush=True)


def main() -> None:
    kit = KIT_ROOT / KIT_NAME
    (kit / "bazel").mkdir(parents=True, exist_ok=True)
    (kit / "src").mkdir(parents=True, exist_ok=True)
    (kit / "library").mkdir(parents=True, exist_ok=True)

    # Symlink compiler into kit/rattle
    rattle_link = kit / "rattle"
    if rattle_link.is_symlink() or rattle_link.exists():
        rattle_link.unlink()
    os.symlink(str(RATTLE_BIN), str(rattle_link))

    ct_src = kit / "src/RattleCallTable"
    build_call_table(ct_src)

    raw_libs = [
        ("std", ANTT_ROOT / "lib/src"),
        ("native", ANTT_ROOT / "lib/native/src"),
        ("collections", ANTT_ROOT / "port/collections/src"),
        ("seplogic", ANTT_ROOT / "port/seplogic/src"),
        ("RattleIntegers", RATTLE_ROOT / "logic/semantics/integers/src"),
        ("RattleTrees", RATTLE_ROOT / "logic/semantics/trees/src"),
        ("RattleIeee", RATTLE_ROOT / "logic/semantics/ieee/src"),
        ("RattleLanguage", RATTLE_ROOT / "logic/semantics/language/src"),
        ("RattleTypeCheck", RATTLE_ROOT / "logic/guarantees/typecheck/src"),
        ("RattleMemory", RATTLE_ROOT / "logic/semantics/memory/src"),
        ("RattleDenotation", RATTLE_ROOT / "logic/semantics/denotation/src"),
        ("RattleMachine", RATTLE_ROOT / "logic/semantics/machine/src"),
        ("RattleGuarantees", RATTLE_ROOT / "logic/guarantees/src"),
        ("RattleLinuxInputs", RATTLE_ROOT / "logic/linux/inputs/src"),
        ("RattleAssembly", RATTLE_ROOT / "logic/assembly/src"),
        ("RattleRoutines", RATTLE_ROOT / "logic/routines/src"),
        ("RattleCallTable", ct_src),
        ("RattleLinux", RATTLE_ROOT / "logic/linux/calls/src"),
        ("RattleAssertions", RATTLE_ROOT / "logic/assertions/src"),
        ("RattleTriples", RATTLE_ROOT / "logic/triples/src"),
        ("RattleOwnership", RATTLE_ROOT / "logic/ownership/src"),
        ("RattleSpecs", RATTLE_ROOT / "logic/specs/src"),
        ("RattleLinuxSignatures", RATTLE_ROOT / "logic/linux/signatures/src"),
        ("RattleDescriptions", RATTLE_ROOT / "logic/descriptions/src"),
        ("RattleGenerated", RATTLE_ROOT / "logic/generated/src"),
        ("RattleSep", RATTLE_ROOT / "logic/sep/src"),
        ("RattleTypes", RATTLE_ROOT / "logic/types/src"),
        ("RattleContracts", RATTLE_ROOT / "logic/contracts/src"),
        ("RattleStatements", RATTLE_ROOT / "logic/statements/src"),
        ("RattleCoroutines", RATTLE_ROOT / "logic/coroutines/src"),
        ("RattleTyping", RATTLE_ROOT / "logic/typing/src"),
        ("RattleFutures", RATTLE_ROOT / "logic/futures/src"),
        ("RattleGlue", RATTLE_ROOT / "logic/glue/src"),
        ("reals", ANTT_ROOT / "lib/reals/src"),
        ("RattleFloats", RATTLE_ROOT / "logic/floats/src"),
        ("RattleForeign", RATTLE_ROOT / "logic/foreign/src"),
        ("RattleSwapping", RATTLE_ROOT / "logic/swapping/src"),
        ("text", ANTT_ROOT / "lib/native-text/src"),
        ("RattleChecker", RATTLE_ROOT / "logic/checker/src"),
        ("RattleLinuxDescriptors", RATTLE_ROOT / "logic/linux/descriptors/src"),
        ("RattleReordering", RATTLE_ROOT / "logic/reordering/src"),
    ]
    linux_extra = [("RattleLinuxHost", RATTLE_ROOT / "logic/linux/host/src")]

    libs = [(n, stage_lib(kit / "src", n, f)) for n, f in raw_libs]
    linux_libs = libs + [(n, stage_lib(kit / "src", n, f)) for n, f in linux_extra]

    hash_sh = RATTLE_ROOT / "bazel/hash_library.sh"
    for lib_list, h_out, l_out in [
        (libs, kit / "bazel/logic.hashes", kit / "logic.list"),
        (linux_libs, kit / "bazel/linux_logic.hashes", kit / "linux_logic.list"),
    ]:
        h_lines = []
        l_lines = []
        for name, folder in lib_list:
            files = sorted(str(p.relative_to(folder)) for p in folder.rglob("*.antt"))
            res = subprocess.run(
                ["bash", str(hash_sh), name, str(folder)] + files,
                check=True,
                capture_output=True,
                text=True,
            )
            h_lines.append(res.stdout.strip())
            l_lines.append(f"{name}={name}")
        h_out.write_text("\n".join(h_lines) + "\n")
        l_out.write_text("\n".join(l_lines) + "\n")

    logic_flags = []
    for n, _ in libs:
        logic_flags += ["--logic", f"{n}={n}"]
    linux_logic_flags = []
    for n, _ in linux_libs:
        linux_logic_flags += ["--logic", f"{n}={n}"]

    print("=== Step 1: Checking Rattle AnTT Logic ===", flush=True)
    if not (kit / "bazel/checked_logic").exists():
        run(
            [
                str(RATTLE_BIN),
                "logic",
                "--crate-name",
                "logic",
                "--output",
                str(kit / "bazel/checked_logic"),
                "--threads",
                THREADS,
                "--logic-hashes",
                str(kit / "bazel/logic.hashes"),
            ]
            + logic_flags,
            kit / "src",
            "rattle logic (checked_logic)",
        )
    else:
        print("  [CACHED] rattle logic (checked_logic)", flush=True)
    if not (kit / "bazel/checked_linux_logic").exists():
        run(
            [
                str(RATTLE_BIN),
                "logic",
                "--crate-name",
                "linux_logic",
                "--output",
                str(kit / "bazel/checked_linux_logic"),
                "--threads",
                THREADS,
                "--logic-hashes",
                str(kit / "bazel/linux_logic.hashes"),
            ]
            + linux_logic_flags,
            kit / "src",
            "rattle logic (checked_linux_logic)",
        )
    else:
        print("  [CACHED] rattle logic (checked_linux_logic)", flush=True)

    print("=== Step 2: Proving Standard Library Crates (core..std) ===", flush=True)
    # Stage a writable copy of library/ matching the Rattle compiler revision.
    # If the compiler is the prebuilt v0.1.26 (485470a27) toolchain, extract
    # matching library src + specs + proofs from git rev 485470a27 so interface,
    # contracts, and theorems are 100% in sync with the compiler.
    staged_stdlib = kit / "stdlib_src"
    if not staged_stdlib.is_dir():
        manifest = RATTLE_BIN.parent.parent / "manifest.txt"
        git_rev = None
        if manifest.is_file():
            for line in manifest.read_text().splitlines():
                if line.startswith("git_rev="):
                    git_rev = line.split("=", 1)[1].strip()
        if git_rev:
            staged_stdlib.mkdir(parents=True)
            arch = subprocess.run(
                ["git", "-C", str(ROOT), "archive", git_rev, "rattle/rattle/library"],
                check=True,
                capture_output=True,
            )
            subprocess.run(
                ["tar", "-xf", "-", "--strip-components=3", "-C", str(staged_stdlib)],
                input=arch.stdout,
                check=True,
            )
            # Apply commit 247c909d6 (prover contract fixes for simd/casts.rt & ptr.rt)
            # so the prebuilt v0.1.26 (485470a2) library proves cleanly with zero errors.
            patch = subprocess.run(
                ["git", "-C", str(ROOT), "diff", "247c909d6^..247c909d6", "--", "rattle/rattle/library"],
                capture_output=True,
            )
            if patch.returncode == 0 and patch.stdout:
                subprocess.run(
                    ["patch", "-p4", "-s", "-d", str(staged_stdlib)],
                    input=patch.stdout,
                    check=False,
                )
            print(f"  [INFO] Staged library/ from git rev {git_rev} (matching {RATTLE_BIN})", flush=True)
        else:
            shutil.copytree(RATTLE_ROOT / "library", staged_stdlib)

    lib_names_so_far: list[str] = []
    for crate, deps, unproved_mods in STDLIB_CRATES:
        cdir = kit / "library" / crate
        cdir.mkdir(parents=True, exist_ok=True)
        src_dir = staged_stdlib / crate
        root_rt = staged_stdlib / crate / "src/lib.rt"
        lib_names_so_far.append(crate)
        lib_crates_flag = ["--library-crates", ",".join(lib_names_so_far)]

        iface_flags: list[str] = []
        cg_flags: list[str] = []
        contract_flags: list[str] = []
        for d in deps:
            ddir = kit / "library" / d
            iface_flags += ["--interface", str(ddir / f"{d}.rti")]
            cg_flags += ["--codegen-interface", str(ddir / f"{d}.rtc")]
            contract_flags += ["--contracts", str(ddir / f"{d}.contracts")]

        unproved_flags: list[str] = []
        for m in unproved_mods:
            unproved_flags += ["--unproved-module", m]

        # Collect specs/, lemmas/, proofs/
        spec_flags: list[str] = []
        proof_flags: list[str] = []
        specs_dir = src_dir / "specs"
        lemmas_dir = src_dir / "lemmas"
        proofs_dir = src_dir / "proofs"
        if specs_dir.is_dir():
            for f in sorted(specs_dir.rglob("*.antt")):
                rel = str(f.relative_to(specs_dir))
                spec_flags += ["--antt", f"{rel}={f}"]
        if lemmas_dir.is_dir():
            for f in sorted(lemmas_dir.rglob("*.antt")):
                rel = "Lemmas/" + str(f.relative_to(lemmas_dir))
                spec_flags += ["--antt", f"{rel}={f}"]
        if proofs_dir.is_dir():
            for f in sorted(proofs_dir.rglob("*.antt")):
                rel = str(f.relative_to(proofs_dir))
                proof_flags += ["--antt", f"{rel}={f}"]
                if rel == "Impls.antt" or rel.startswith("Impls/"):
                    spec_flags += ["--antt", f"../proofs/{rel}={f}"]

        # 1. interface
        if not (cdir / f"{crate}.rti").exists():
            run(
                [
                    str(RATTLE_BIN),
                    "interface",
                    "--crate-name",
                    crate,
                    "--output",
                    str(cdir / f"{crate}.rti"),
                ]
                + lib_crates_flag
                + iface_flags
                + [str(root_rt)],
                kit / "src",
                f"{crate}: interface",
            )
        else:
            print(f"  [CACHED] {crate}: interface", flush=True)
        # 2. codegen-interface
        if not (cdir / f"{crate}.rtc").exists():
            run(
                [
                    str(RATTLE_BIN),
                    "codegen-interface",
                    "--crate-name",
                    crate,
                    "--output",
                    str(cdir / f"{crate}.rtc"),
                ]
                + lib_crates_flag
                + iface_flags
                + cg_flags
                + [str(root_rt)],
                kit / "src",
                f"{crate}: codegen-interface",
            )
        else:
            print(f"  [CACHED] {crate}: codegen-interface", flush=True)
        # 3. bodies
        if not (cdir / f"{crate}.rtb").exists():
            run(
                [
                    str(RATTLE_BIN),
                    "bodies",
                    "--crate-name",
                    crate,
                    "--output",
                    str(cdir / f"{crate}.rtb"),
                    "--export-output",
                    str(cdir / f"{crate}.rtg"),
                    "--threads",
                    "1",
                ]
                + lib_crates_flag
                + iface_flags
                + cg_flags
                + [str(root_rt)],
                kit / "src",
                f"{crate}: bodies",
            )
        else:
            print(f"  [CACHED] {crate}: bodies", flush=True)
        # 4. contracts
        (cdir / f"{crate}.contracts.cache").mkdir(exist_ok=True)
        if not (cdir / f"{crate}.contracts").exists():
            run(
                [
                    str(RATTLE_BIN),
                    "contracts",
                    "--crate-name",
                    crate,
                    "--output",
                    str(cdir / f"{crate}.contracts"),
                    "--threads",
                    THREADS,
                    "--logic-hashes",
                    str(kit / "bazel/logic.hashes"),
                    "--checked-logic",
                    str(kit / "bazel/checked_logic"),
                ]
                + logic_flags
                + lib_crates_flag
                + iface_flags
                + cg_flags
                + contract_flags
                + spec_flags
                + unproved_flags
                + ["--untracked", str(root_rt)],
                kit / "src",
                f"{crate}: contracts",
            )
        else:
            print(f"  [CACHED] {crate}: contracts", flush=True)
        # 5. theorem (sliced for stdlib crates, matching BUILD.bazel `sliced = True`)
        (cdir / f"{crate}.theorem.cache").mkdir(exist_ok=True)
        if not (cdir / f"{crate}.theorem").exists():
            run(
                [
                    str(RATTLE_BIN),
                    "theorem",
                    "--crate-name",
                    crate,
                    "--output",
                    str(cdir / f"{crate}.theorem"),
                    "--threads",
                    THREADS,
                    "--logic-hashes",
                    str(kit / "bazel/logic.hashes"),
                    "--checked-logic",
                    str(kit / "bazel/checked_logic"),
                    "--sliced",
                ]
                + logic_flags
                + lib_crates_flag
                + iface_flags
                + cg_flags
                + contract_flags
                + ["--contracts", str(cdir / f"{crate}.contracts")]
                + proof_flags
                + unproved_flags
                + ["--untracked", str(root_rt)],
                kit / "src",
                f"{crate}: theorem",
            )
        else:
            print(f"  [CACHED] {crate}: theorem", flush=True)

    # Link `current` -> arm64-local
    cur_link = KIT_ROOT / "current"
    if cur_link.is_symlink() or cur_link.exists():
        cur_link.unlink()
    os.symlink(str(kit), str(cur_link))
    print(f"\n[DONE] Genuine ARM64 proof kit ready at {kit} (linked at {cur_link})")


if __name__ == "__main__":
    main()
