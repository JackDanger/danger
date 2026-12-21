"""Classify a corpus run's failures by first cause and write corpus/report.md.

Reads the JSON lines that run.py printed. A crate's first cause is the first error the compiler
gave for it, matched against CAUSES in order. A crate whose dependency failed is blocked by every
cause below it, so "unlocks" counts the crates that one fix would leave with no known blocker; a
crate may then stop at a cause that its first error hid, so it is an upper bound.
"""

import argparse
import collections
import json
import re
import sys

CAUSES = [
    ("proc macro", "large", r"nothing named `proc_macro` is in scope"),
    ("build script output (`OUT_DIR`)", "large", r"(?s)no macro named `include`.{0,400}OUT_DIR|OUT_DIR"),
    ("`include!`", "small", r"no macro named `include` is in scope"),
    ("`include_bytes!` / `include_str!`", "small", r"no macro named `include_(bytes|str)`"),
    ("C variadic functions (`...`)", "medium", r"`\.\.\.` isn't supported, in a variadic function"),
    ("`union`", "medium", r"unions aren't supported"),
    ("`static mut`", "small", r"`static mut`"),
    ("`repr(packed)`", "medium", r"packed"),
    ("`repr(C)` / `repr(int)` on an enum", "small", r"repr.{0,40}enum|enum.{0,40}repr"),
    ("`asm!`", "small", r"(?s)nothing named `arch` is in scope.{0,300}arch::asm|no macro named `(asm|global_asm|naked_asm)`"),
    ("`core::arch` intrinsics", "small", r"nothing named `arch` is in scope"),
    ("`#[target_feature]`", "small", r"(?s)unknown attribute.{0,300}target_feature"),
    ("unwinding (`catch_unwind`)", "unwinding", r"catch_unwind|resume_unwind|UnwindSafe"),
    ("unsized types (`str`, `[T]`, `dyn` as types)", "large",
     r"has no size|`str`, a slice or a `dyn`|an impl for `str` or a slice|`\?Sized`"),
    ("constants that depend on generic parameters", "large", r"a constant can't depend on a generic parameter"),
    ("const generics wider than 64 bits", "medium", r"const parameters other than"),
    ("std methods Rattle makes `final`", "medium", r"the trait's method is `final`"),
    ("`Drop` and linearity rules", "medium", r"every type is `Drop`|needs an impl of `Drop`"),
    ("trait resolution gaps", "large", r"no bound in scope and no impl shows|needs an impl of|doesn't implement `Any`|these generic arguments don't fit"),
    ("std gap: missing API", "large", r"nothing named `[^`]+` is in scope|has no method `[^`]+`|doesn't implement `[^`]+`|no macro named"),
    ("type checking differences", "large", r"expected `[^`]*`, found"),
    ("module behind a macro or `#[path]`", "medium", r"no file was read for this module|a `#\[path\]`"),
    ("unsupported attribute", "small", r"unknown attribute"),
    ("unsupported syntax", "medium", r"isn't supported yet|not supported yet"),
]
TIER_ORDER = {"small": 0, "medium": 1, "large": 2, "unwinding": 3, "other": 4}


def first_error(log):
    match = re.search(r"^error: .*?(?=^error: |\Z)", log, re.MULTILINE | re.DOTALL)
    return match.group(0) if match else log


def classify(result):
    stage = result["stage"]
    if stage == "compiled":
        return None
    if stage == "proc-macro crate":
        return "proc macro"
    if stage == "fetch":
        return "could not fetch"
    if stage == "no library":
        return "no library target"
    if stage == "dependency":
        return "dependency"
    error = first_error(result.get("log", ""))
    for cause, _, pattern in CAUSES:
        if re.search(pattern, error):
            return cause
    if stage == "object":
        return "back end"
    return "other"


def tier(cause):
    for name, level, _ in CAUSES:
        if name == cause:
            return level
    return "other"


def headline(error):
    match = re.match(r"error: (.*)", error)
    return (match.group(1) if match else error.strip().splitlines()[0] if error.strip() else "")[:110]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results")
    parser.add_argument("--compiler", default="", help="what compiled the run, for the report's header")
    parser.add_argument("--baseline", help="an earlier run's results, to show the change")
    parser.add_argument("--cargo", action="store_true", help="the results are from `danger build --lib` through Cargo")
    arguments = parser.parse_args()
    results = [json.loads(line) for line in open(arguments.results)]
    by_key = {f"{r['name']}@{r['version']}": r for r in results}
    causes = {key: classify(r) for key, r in by_key.items()}

    blockers = {}

    def blocked_by(key):
        if key not in blockers:
            blockers[key] = set()
            own = causes.get(key)
            found = set()
            if own and own != "dependency":
                found.add(own)
            for target in by_key.get(key, {}).get("dependencies", {}).values():
                if target in by_key and causes.get(target):
                    found |= blocked_by(target)
            blockers[key] = found
        return blockers[key]

    for key in by_key:
        blocked_by(key)

    roots = sorted((r for r in results if r.get("rank")), key=lambda r: r["rank"])
    root_keys = [f"{r['name']}@{r['version']}" for r in roots]
    compiled = [key for key in root_keys if causes[key] is None]
    everything = [key for key in by_key if causes[key] is None]

    lines = []
    out = lines.append
    out("# Corpus: the top crates on crates.io, compiled by Danger's Rust dialect")
    out("")
    out("`scripts/corpus.sh` writes this page; do not edit it by hand. Each crate is compiled as a library,")
    if arguments.cargo:
        out("unproved, by `danger build --lib` as the only dependency of an empty package. Cargo resolves its")
        out("dependencies, moved to `corpus/crates.lock`'s versions where Cargo allows, and build scripts and")
        out("procedural macros run on the host as `docs/rust-reach.md` describes.")
    else:
        out("unproved, with its dependencies from `corpus/crates.lock`, its default features and Cargo's")
        out("unified features, and no build script or procedural macro run.")
    if arguments.compiler:
        out(f"Compiler: {arguments.compiler}.")
    out("")
    out(f"**{len(compiled)} of {len(roots)} crates compile ({100 * len(compiled) / len(roots):.1f}%).** Counting the "
        f"{len(results) - len(roots)} versions that are only dependencies: {len(everything)} of {len(results)}.")
    macros = sum(1 for r in roots if r["stage"] == "proc-macro crate")
    out(f"Leaving out the {macros} procedural macro crates, which run at build time and never compile with "
        f"Danger: {len(compiled)} of {len(roots) - macros} ({100 * len(compiled) / (len(roots) - macros):.1f}%). "
        f"A crate's build script never runs, so the `cfg`s it would print are off.")
    if arguments.baseline:
        before = [json.loads(line) for line in open(arguments.baseline)]
        before_roots = [r for r in before if r.get("rank")]
        before_ok = sum(1 for r in before_roots if r["stage"] == "compiled")
        out(f"Before: {before_ok} of {len(before_roots)} ({100 * before_ok / len(before_roots):.1f}%).")
        newly = sorted(r["name"] for r in roots if causes[f"{r['name']}@{r['version']}"] is None
                       and any(b["name"] == r["name"] and b["stage"] != "compiled" for b in before_roots))
        if newly:
            out(f"Newly compiling: {', '.join(newly)}.")
    out("")
    out("## First causes")
    out("")
    out("A crate's first cause is the first error its own compile gave. A crate whose dependency failed")
    out("is counted under \"dependency\" here, and under its dependencies' causes in the next table.")
    out("")
    out("| Cause | Tier | Crates | Examples |")
    out("|---|---|---|---|")
    counts = collections.Counter(causes[key] for key in root_keys if causes[key])
    for cause, count in counts.most_common():
        examples = [r["name"] for r in roots if causes[f"{r['name']}@{r['version']}"] == cause][:5]
        out(f"| {cause} | {tier(cause) if cause != 'dependency' else ''} | {count} | {', '.join(examples)} |")
    out("")
    out("## What would unlock the most crates")
    out("")
    out("A crate's blockers are its own first cause and every first cause of a failed crate below it.")
    out("\"Blocks\" counts the crates that have the cause among their blockers. \"Unlocks alone\" counts those")
    out("for which it is the only blocker, so fixing it leaves them with none known; each may still stop at a")
    out("cause its first error hid. \"Greedy\" fixes causes in the order that unlocks the most crates at each")
    out("step, and gives the running total of crates that compile.")
    out("")
    blocking = collections.Counter()
    alone = collections.Counter()
    for key in root_keys:
        found = blockers[key]
        for cause in found:
            blocking[cause] += 1
        if len(found) == 1:
            alone[next(iter(found))] += 1
    fixed, total, greedy = set(), len(compiled), {}
    remaining = {key: set(blockers[key]) for key in root_keys if blockers[key]}
    while remaining:
        gain = collections.Counter()
        for key, found in remaining.items():
            left = found - fixed
            for cause in left:
                gain[cause] += 1.0 / len(left) if len(left) > 1 else 1
        if not gain:
            break
        best = max(gain, key=lambda cause: (sum(1 for found in remaining.values() if found - fixed == {cause}), gain[cause]))
        fixed.add(best)
        done = [key for key, found in remaining.items() if not (found - fixed)]
        for key in done:
            del remaining[key]
        total += len(done)
        greedy[best] = total
    out("| Cause | Tier | Blocks | Unlocks alone | Greedy total | Greedy % |")
    out("|---|---|---|---|---|---|")
    for cause in sorted(blocking, key=lambda cause: (greedy.get(cause, 10 ** 6), -blocking[cause], cause)):
        total_after = greedy.get(cause)
        out(f"| {cause} | {tier(cause)} | {blocking[cause]} | {alone[cause]} | {total_after or ''} | "
            f"{f'{100 * total_after / len(roots):.1f}%' if total_after else ''} |")
    out("")
    out("## Unsupported features named in the source")
    out("")
    out("A text scan of each crate's `.rs` files outside `tests/`, `benches/` and `examples/`. It counts code")
    out("behind any `cfg`, so it is an upper bound on what a compile would hit.")
    out("")
    out("| Feature | Crates |")
    out("|---|---|")
    scanned = collections.Counter(feature for r in roots for feature in r.get("scan", []))
    for feature, count in scanned.most_common():
        out(f"| {feature} | {count} |")
    out("")
    out("## Every crate")
    out("")
    out("| Rank | Crate | Version | Result | First error |")
    out("|---|---|---|---|---|")
    for r in roots:
        key = f"{r['name']}@{r['version']}"
        cause = causes[key]
        if cause is None:
            result, detail = "compiles", ""
        elif cause == "dependency":
            result = "dependency"
            detail = "needs " + ", ".join(t.split("@")[0] for t in r.get("blocked_by", []))
        else:
            result = cause
            detail = headline(first_error(r.get("log", ""))).replace("|", "\\|")
        out(f"| {r['rank']} | {r['name']} | {r['version']} | {result} | {detail} |")
    print("\n".join(lines))


if __name__ == "__main__":
    sys.exit(main())
