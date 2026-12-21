#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""run.py ANTT OUT [-j N] [--flips SETS] [--twin K/N] [--texts LIST --cache DIR] [PROJECT…]

Reads each text twice with ANTT, a build with tools/cfg/second-reading.toml, and has the kernel hold the two readings together.
README.md beside this file says what the flips and the lines mean. The lines go to OUT/lines.tsv.

  PROJECT      a folder with an antt-project.json: it is checked whole, with no cache, plainly and then under each set of flips
  --flips      sets with ; between, flips with , between; a set may hold flags of antt check, as in --step-limit=100000000
  --twin K/N   each Nth file below the projects' folders, from number K on (the first is 0), is also read with its blanks written out
  --texts LIST single texts, a line each: folder, file, flags, with tabs between. Their imports come from DIR, which is not written.
               A text that is refused or meets a limit before it has a first reading is counted as `not read`

Exit status: 0 nothing moved that a text can read, 1 something did, 2 a control failed or a run gave no report.
"""

import argparse
import collections
import concurrent.futures
import json
import os
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
EVERY = "nodes,share,cases,faces,waits,leave;alone"
WHOLE = ["check", "--no-cache", "--allow-holes", "-j", "1", "."]
# With a tactic's list reversed a text says something else, so these lines must come.
UNDER_LISTS = {
    "type": 2,
    "fell": 2,
    "data": 1,
    "record": 1,
    "body open": 1,
    "body unfoldable": 1,
    "body unfolded": 1,
    "body shut": 1,
    "verdict": 1,
}


def run(antt, words, folder, **variables):
    env = {**os.environ, "ANTT_FLIP": "", **{k: str(v) for k, v in variables.items()}}
    quiet = {"stdout": subprocess.DEVNULL, "stderr": subprocess.DEVNULL}
    try:
        return f"exit status {subprocess.run([antt, *words], cwd=folder, env=env, timeout=3600, **quiet).returncode}"
    except subprocess.TimeoutExpired:
        return "stopped after an hour"


def taken(report, text, flips, ended):
    said = (
        report.read_text(errors="replace").splitlines()
        if report.exists()
        else [f"no report\t{ended}"]
    )
    report.unlink(missing_ok=True)
    # (a project of which nothing was admitted, or a module stopped, has not been read whole)
    if (
        text.endswith(":.")
        and said[-1].startswith("count")
        and ("admitted=0;" in said[-1] or "modules stopped=0;" not in said[-1])
    ):
        said.append("no report\tnothing was admitted, or a module stopped")
    return [[text, flips, *line.split("\t")] for line in said]


def first_reading(antt, first, folder, words, **variables):
    first.unlink(missing_ok=True)
    return run(antt, words, folder, ANTT_READING_OUT=first, **variables)


def second_reading(antt, report, first, folder, words, flips, **variables):
    flags = [
        part
        for word in flips.split(",")
        if word.startswith("-")
        for part in word.split("=")
    ]
    on = ",".join(word for word in flips.split(",") if not word.startswith("-"))
    report.unlink(missing_ok=True)
    ended = run(
        antt,
        [words[0], *flags, *words[1:]],
        folder,
        ANTT_FLIP=on,
        ANTT_READING_IN=first,
        ANTT_READING_REPORT=report,
        **variables,
    )
    return taken(report, f"{folder}:{words[-1]}", flips, ended)


def single(antt, report, folder, file, flags, sets, cache):
    of = json.loads((folder / "antt-project.json").read_text()).get("name")
    variables = {
        "ANTT_CACHE_DIR": cache,
        "ANTT_READING_SHUTS_THE_CACHE": 1,
        "ANTT_READING_OF": f"{of}." if of else "",
    }
    first, words = (
        report.with_suffix(".first"),
        ["report", "--allow-holes", *flags, file],
    )
    ended = first_reading(antt, first, folder, words, **variables)
    if not first.exists():
        return [
            [
                f"{folder}:{file}",
                "",
                "not read"
                if ended in ("exit status 1", "exit status 3")
                else "no report",
                ended,
            ]
        ]
    lines = [
        line
        for flips in sets
        for line in second_reading(
            antt, report, first, folder, words, flips, **variables
        )
    ]
    first.unlink()
    return lines


def twin(antt, scratch, folder, file, cache):
    scratch.unlink(missing_ok=True)
    ended = run(
        antt,
        ["info", file],
        folder,
        ANTT_READING_TWIN=scratch,
        ANTT_CACHE_DIR=cache,
        ANTT_READING_SHUTS_THE_CACHE=1,
    )
    # (status 2: the file is no module of the project)
    if ended == "exit status 2":
        return [[f"{folder}:{file}", "twin", "not read", ended]]
    return taken(scratch, f"{folder}:{file}", "twin", ended)


def project_of(file):
    return next(
        folder for folder in file.parents if (folder / "antt-project.json").exists()
    )


def kind(line):
    return f"{line[2]} {line[5]}" if line[2] in ("body", "undecided") else line[2]


def tally(lines):
    """The kinds of line, but for those that follow from another; and the sums of the counts."""
    kinds, counts = collections.Counter(), collections.Counter()
    for line in lines:
        if line[2] == "count":
            counts.update(
                {k: int(n) for k, n in (part.split("=") for part in line[3].split(";"))}
            )
        elif line[4:5] != ["below"]:
            kinds[kind(line)] += 1
    return kinds, counts


def is_read(line):
    at_a_limit = line[2] in ("verdict", "fell") and "(a limit)" in line[4] + line[5]
    return not (
        line[2] in ("count", "not read")
        or kind(line).endswith(" shut")
        or line[4:5] == ["below"]
        or at_a_limit
        or line[1] == "lists"
    )


def controls(antt, out):
    folder, failed, first = HERE / "controls", [], out / "control.first"
    first_reading(antt, first, folder, WHOLE)
    plain, counts = tally(
        line
        for flips in EVERY.split(";")
        for line in second_reading(antt, out / "control", first, folder, WHOLE, flips)
    )
    failed += [f"with no list reversed, the controls give a line `{k}`" for k in plain]
    failed += [
        "of the controls' declarations all but the one with a hole must be admitted"
    ] * (counts["rows"] != counts["admitted"] + len(EVERY.split(";")))
    # (some flips act in the prelude too, so the counts are held to those of an empty text)
    empty = out / "empty"
    empty.mkdir(exist_ok=True)
    (empty / "antt-project.json").write_text('{"name": "empty", "src": "."}')
    (empty / "Lib.antt").write_text("")
    anyway = tally(
        line
        for flips in EVERY.split(";")
        for line in second_reading(antt, out / "control", first, empty, WHOLE, flips)
    )[1]
    failed += [
        f"the flip `{k.split()[1]}` never acted in the controls"
        for k, n in counts.items()
        if k.startswith("acted") and n <= anyway[k]
    ]
    if (
        lists := tally(
            second_reading(antt, out / "control", first, folder, WHOLE, "lists")
        )[0]
    ) != UNDER_LISTS:
        failed.append(
            f"with the lists reversed the controls give {dict(lists)}, not {UNDER_LISTS}"
        )
    if (
        written := tally(
            twin(antt, out / "control", folder, "Lib.antt", out / "cache")
        )[0]
    ) != {"body open": 1}:
        failed.append(
            f"with their blanks written out the controls give {dict(written)}, not one line `body open` (if the fault this text shows is cured, plant another text)"
        )
    return failed


def main():
    p = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
        usage=argparse.SUPPRESS,
    )
    p.add_argument("antt", type=lambda it: pathlib.Path(it).resolve())
    p.add_argument("out", type=lambda it: pathlib.Path(it).resolve())
    p.add_argument("projects", nargs="*", type=pathlib.Path)
    p.add_argument("-j", type=int, default=8)
    p.add_argument("--flips", default=EVERY + ";lists")
    p.add_argument("--twin")
    p.add_argument("--texts", type=pathlib.Path)
    p.add_argument("--cache", type=lambda it: pathlib.Path(it).resolve())
    a = p.parse_intermixed_args()
    if bool(a.texts) != bool(a.cache):
        p.error("--texts and --cache go together")
    a.out.mkdir(parents=True, exist_ok=True)
    if failed := controls(a.antt, a.out):
        print(
            "\n".join(failed)
            + "\nSECOND-READING: a control failed, so nothing else was run"
        )
        return 2
    if not a.projects and not a.texts:
        print("SECOND-READING: the controls passed")
        return 0
    sets = a.flips.split(";")
    firsts = {folder: a.out / f"first-{k}" for k, folder in enumerate(a.projects)}
    jobs = [
        (second_reading, first, folder, WHOLE, flips)
        for folder, first in firsts.items()
        for flips in sets
    ]
    for line in a.texts.read_text().splitlines() if a.texts else []:
        folder, file, *flags = line.split("\t")
        jobs.append(
            (single, pathlib.Path(folder), file, " ".join(flags).split(), sets, a.cache)
        )
    if a.twin:
        k, n = map(int, a.twin.split("/"))
        for number, folder in enumerate(a.projects):
            cache = a.out / f"cache-{number}"
            files = sorted(
                f for f in folder.rglob("*.antt") if not f.name.endswith(".core.antt")
            )
            for project in sorted({project_of(f) for f in files}):
                run(
                    a.antt,
                    ["check", "--allow-holes", "-j", str(a.j), "."],
                    project,
                    ANTT_CACHE_DIR=cache,
                )
            jobs += [
                (twin, folder, str(f.relative_to(folder)), cache) for f in files[k::n]
            ]
    with concurrent.futures.ThreadPoolExecutor(a.j) as pool:
        list(
            pool.map(
                lambda folder: first_reading(a.antt, firsts[folder], folder, WHOLE),
                firsts,
            )
        )
        done = [
            pool.submit(job, a.antt, a.out / f"run-{k}", *rest)
            for k, (job, *rest) in enumerate(jobs)
        ]
        lines = [line for it in done for line in it.result()]
    for first in firsts.values():
        first.unlink(missing_ok=True)
    (a.out / "lines.tsv").write_text("".join("\t".join(line) + "\n" for line in lines))
    for flips in dict.fromkeys(line[1] for line in lines):
        kinds, counts = tally(line for line in lines if line[1] == flips)
        print(f"{flips}: {dict(kinds) or 'nothing moved'}; {dict(counts)}")
    read = [line for line in lines if is_read(line) and line[2] != "no report"]
    print("".join("\t".join(line)[:400] + "\n" for line in read[:40]), end="")
    if lost := [line for line in lines if line[2] == "no report"]:
        print(
            "".join(
                f"{text}, {f'under {flips}' if flips else 'its first reading'}: {why}\n"
                for text, flips, _, why in lost
            ),
            end="",
        )
        print(
            f"SECOND-READING: {len(lost)} run(s) gave no report, or did not read their project whole"
        )
        return 2
    kinds, counts = tally(line for line in lines if line[1] != "lists")
    if not counts["admitted"]:
        print("SECOND-READING: nothing was admitted in any run")
        return 2
    passed = ", ".join(f"{n} {k}" for k, n in kinds.items()) or "none"
    idle = (
        ", ".join(
            k.split()[1] for k, n in counts.items() if k.startswith("acted") and not n
        )
        or "none"
    )
    told = f"{len(jobs)} job(s), {counts['admitted']} of {counts['rows']} declarations admitted over all runs; lines: {passed}; flips that never acted: {idle}"
    print(
        f"SECOND-READING moved: {len(read)} line(s) on what a text can read, in {a.out / 'lines.tsv'}; {told}"
        if read
        else f"SECOND-READING clean: {told}"
    )
    return int(bool(read))


if __name__ == "__main__":
    sys.exit(main())
