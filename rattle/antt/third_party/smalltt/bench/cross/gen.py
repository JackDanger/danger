#!/usr/bin/env python3
# Modified by Anthropic, 2026-12-13

"""Generate the per-case benchmark files for the cross-system comparison (bench/cross/README.md).

One case = the shared prelude of a benchmark + exactly one test definition, for each system, so
that (whole-process time of the case file) − (whole-process time of the prelude alone) is the cost
of that one definition in that system, start-up and prelude checking canceled out. This is the
same thing smalltt's tables measure (its author uncommented one line at a time); doing it by file
generation makes the run scriptable and the inputs auditable.

Usage: gen.py SMALLTT_BENCH_DIR OUT_DIR
  SMALLTT_BENCH_DIR  smalltt's bench/ directory (conv_eval.lean and conv_eval.agda are taken
                     from it verbatim up to their first test section, so the Lean and Agda
                     programs are András Kovács's own, not re-typed here)
  OUT_DIR            receives antt/, lean/, agda/, smalltt/ with base.* and one file per case
"""

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

NAT = ["1M", "5M", "10M"]
TREE = [15, 18, 19, 20, 21, 22, 23]


def cases():
    out = []
    for n in NAT:
        out.append(
            (
                f"convn{n}",
                {
                    "antt": f"convn{n} : Eq {{3}} Nat n{n} n{n}b\nconvn{n} = refl {{3}} Nat n{n}\n",
                    "lean": f"def convn{n} : CEq n{n} n{n}b := crefl\n",
                    "agda": f"convn{n} : Eq n{n} n{n}b; convn{n} = refl\n",
                    "smalltt": f"convn{n} : Eq n{n} n{n}b = refl\n",
                },
            )
        )
    for k in TREE:
        out.append(
            (
                f"convt{k}",
                {
                    "antt": f"convt{k} : Eq {{2}} Tree t{k} t{k}b\nconvt{k} = refl {{2}} Tree t{k}\n",
                    "lean": f"def convt{k} : CEq t{k} t{k}b := crefl\n",
                    "agda": f"convt{k} : Eq t{k} t{k}b; convt{k} = refl\n",
                    "smalltt": f"convt{k} : Eq t{k} t{k}b = refl\n",
                },
            )
        )
    for k in TREE:
        # Forcing a complete Church tree by folding conjunction over it, decided by conversion
        # against true. The Agda file routes the Church boolean through a two-constructor data
        # type (toIBool) to make Agda compute it; Lean's forceTree already lands in its Bool; in
        # antt and smalltt converting the Church boolean against true forces the same fold.
        out.append(
            (
                f"forcet{k}",
                {
                    "antt": f"forcet{k} : Eq {{1}} Bool (forceTree t{k}) true\nforcet{k} = refl {{1}} Bool true\n",
                    # Lean: `decide +kernel` has the kernel alone evaluate the boolean (one evaluation, no
                    # elaborator-side defeq); the _rfl variant below is what one writes first and costs an
                    # elaborator-side conversion (Meta.isDefEq) on top of the kernel's re-check.
                    "lean": f"theorem forcet{k} : forceTree t{k} = true := by decide +kernel\n",
                    "agda": f"forcet{k} : Eq (toIBool (forceTree t{k})) itrue; forcet{k} = refl\n",
                    "smalltt": f"forcet{k} : Eq (forceTree t{k}) true = refl\n",
                },
            )
        )
    for k in TREE:
        out.append(
            (
                f"forcet{k}_rfl",
                {
                    "lean": f"theorem forcet{k} : forceTree t{k} = true := rfl\n",
                },
            )
        )
    return out


def prelude(bench_dir, name, marker):
    with open(os.path.join(bench_dir, name), encoding="utf-8") as f:
        src = f.read()
    i = src.index(marker)
    # cut at the start of the comment line holding the marker
    i = src.rfind("\n", 0, i) + 1
    return src[:i]


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    bench_dir, out_dir = sys.argv[1], sys.argv[2]
    preludes = {
        "antt": (
            open(
                os.path.join(HERE, "conv_eval.prelude.core.antt"), encoding="utf-8"
            ).read(),
            ".core.antt",
        ),
        "lean": (prelude(bench_dir, "conv_eval.lean", "-- Nat conversion"), ".lean"),
        "agda": (prelude(bench_dir, "conv_eval.agda", "-- Nat conversion"), ".agda"),
        # smalltt's own file times every case in one load through its [elabtime] annotations;
        # the per-case files are for the subtraction method, same as the others
        "smalltt": (prelude(bench_dir, "conv_eval.stt", "-- Warmup"), ".stt"),
    }
    for sys_name, (pre, ext) in preludes.items():
        d = os.path.join(out_dir, sys_name)
        os.makedirs(d, exist_ok=True)
        with open(os.path.join(d, "base" + ext), "w", encoding="utf-8") as f:
            f.write(pre)
        for cid, bodies in cases():
            if sys_name not in bodies:
                continue
            with open(os.path.join(d, cid + ext), "w", encoding="utf-8") as f:
                f.write(pre + "\n" + bodies[sys_name])
    # and antt's all-in-one file, for antt check --timings (per-item kernel time, no subtraction)
    with open(
        os.path.join(out_dir, "antt", "all.core.antt"), "w", encoding="utf-8"
    ) as f:
        f.write(
            preludes["antt"][0]
            + "\n"
            + "".join(b["antt"] for _, b in cases() if "antt" in b)
        )
    print(" ".join(c for c, _ in cases()))


if __name__ == "__main__":
    main()
