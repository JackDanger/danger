#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Plants faults in a copy of antt's compiler of matches and scores which guard sees each. README.md beside this file says what for.

usage: run.py --tree TREE --work DIR [--jobs N] [--target-dir DIR] [--antt PROGRAM] [--keep-build]
       run.py --self-test [--tree TREE]

TREE is an antt tree (the folder that holds Cargo.toml and crates/). It is only read.
Everything is written under DIR, and under --target-dir if that is given.
--antt PROGRAM skips the copy, the planting and the build, and runs PROGRAM: a program that an earlier run kept.
--self-test builds and runs nothing: it asks whether every edit still fits TREE and whether the table is whole.

Exit status: 0 GREEN, 1 RED, 3 COULD NOT RUN. The last line of standard output says which, in one line.
README.md explains the three words, the line and the files under DIR/out.
"""

import argparse
import concurrent.futures
import json
import os
import shutil
import subprocess
import sys
import traceback

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True  # nothing is written into the tree that holds this tool
try:
    from . import faults
except ImportError:  # run by its path
    import faults

TABLE = os.path.join(HERE, "expected.tsv")
TEXTS = os.path.join(HERE, "texts")
SECONDS_A_RUN = 120

# The guards: a column of the table for each, with the variables that set it.
COLUMNS = [
    ("nobody", {"ANTT_MATCH_NOBODY": "1"}),
    ("check", {}),
]
RIGHT, UNSEEN, BROKE = "right", "unseen", "broke"
NO_FAULT = "-"
PROJECT = '{"name":"scratch","src":"."}\n'


class CouldNotRun(Exception):
    pass


# ---------------------------------------------------------------- what the tool holds: faults, texts, the table


def fault_names():
    return [name for name, _, _, _ in faults.FAULTS]


def leaves_the_function_right(on):
    """Whether no fault of the set (names with commas) makes the compiled function wrong."""
    wrong = {name for name, wrong, _, _ in faults.FAULTS if wrong}
    return not any(f in wrong for f in on.split(","))


class Text:
    """A text under texts/: its short name (the file's name up to the first '-') and the three lists of its header."""

    def __init__(self, stem):
        self.stem, self.short = stem, stem.split("-")[0]
        self.body = open(os.path.join(TEXTS, stem + ".antt"), encoding="utf-8").read()
        self.faults, self.watch, self.true = [], [], []
        for line in self.body.split("\n"):
            for word, into in (
                ("FAULTS", self.faults),
                ("WATCH", self.watch),
                ("TRUE", self.true),
            ):
                if line.startswith("-- %s:" % word):
                    into.extend(line.split(":", 1)[1].split())


def read_texts():
    stems = sorted(f[: -len(".antt")] for f in os.listdir(TEXTS) if f.endswith(".antt"))
    return {t.short: t for t in map(Text, stems)}


def rows_wanted(texts):
    """Every run's name: (set of faults, text). Each text runs with no fault, and with each set that its header names."""
    return [(on, t.short) for t in texts.values() for on in [NO_FAULT] + t.faults]


def read_table(path):
    """expected.tsv: the control in its head, then a row for each set of faults and text, with a cell for each column."""
    control, rows, wrong = None, {}, []
    for n, line in enumerate(open(path, encoding="utf-8").read().split("\n"), 1):
        words = line.split()
        if line.startswith("# control ") and len(words) == 6:
            control = tuple(words[2:6])
        elif line.startswith("#") or not line.strip():
            continue
        else:
            cells = line.split("\t")
            if len(cells) != 2 + len(COLUMNS):
                wrong.append(
                    "line %d has %d cells, not %d" % (n, len(cells), 2 + len(COLUMNS))
                )
            elif (cells[0], cells[1]) in rows:
                wrong.append("line %d: %s@%s comes twice" % (n, cells[0], cells[1]))
            else:
                rows[(cells[0], cells[1])] = cells[2:]
    return control, rows, wrong


def whole(texts, control, rows, wrong):
    """What is amiss with the tool's own files, as a list of sentences."""
    amiss = list(wrong)
    known = set(fault_names())
    for t in texts.values():
        for on in t.faults:
            amiss += [
                "%s names the fault %s, which faults.py does not have" % (t.stem, f)
                for f in on.split(",")
                if f not in known
            ]
        if not (t.faults and t.watch and t.true):
            amiss.append("%s lacks a FAULTS, a WATCH or a TRUE line" % t.stem)
    drawn = {f for t in texts.values() for on in t.faults for f in on.split(",")}
    amiss += ["no text draws the fault %s" % f for f in fault_names() if f not in drawn]
    wanted = set(rows_wanted(texts))
    amiss += ["the table has no row %s@%s" % r for r in sorted(wanted - set(rows))]
    amiss += [
        "the table's row %s@%s is of no text" % r for r in sorted(set(rows) - wanted)
    ]
    if control is None:
        amiss.append("the table's head names no control")
    elif control[:2] not in rows or control[2] not in [c for c, _ in COLUMNS]:
        amiss.append("the control names no row, or no column, of the table")
    return amiss


# ---------------------------------------------------------------- planting and building


def planted(tree):
    """The files that the edits change, as they read afterward: path under the tree -> text. Raises if an edit does not fit."""
    after = {}
    for path, old, new in faults.EDITS:
        text = after.get(path)
        if text is None:
            text = open(os.path.join(tree, path), encoding="utf-8").read()
        if text.count(old) != 1:
            first = old.strip().split("\n")[0].strip()
            raise CouldNotRun(
                "an edit of %s fits %d times, not once: it begins %r"
                % (path, text.count(old), first)
            )
        after[path] = text.replace(old, new)
    helper = (
        after.get(faults.HELPER_FILE)
        or open(os.path.join(tree, faults.HELPER_FILE), encoding="utf-8").read()
    )
    after[faults.HELPER_FILE] = helper + faults.HELPER
    return after


def build(tree, work, target, jobs):
    copy = os.path.join(work, "tree")
    os.makedirs(copy)
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copy(os.path.join(tree, name), copy)
    for name in ("crates", "kernels", "tools"):  # the workspace's members
        shutil.copytree(os.path.join(tree, name), os.path.join(copy, name))
    for path, text in planted(copy).items():
        open(os.path.join(copy, path), "w", encoding="utf-8").write(text)
    env = dict(os.environ, CARGO_TARGET_DIR=target, CARGO_BUILD_JOBS=str(jobs))
    # (the dev profile on purpose: its assertions count among the guards)
    ran = subprocess.run(
        [
            "nice",
            "-n",
            "19",
            "cargo",
            "build",
            "-p",
            "antt",
            "--offline",
            "--color",
            "never",
        ],
        cwd=copy,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    open(os.path.join(work, "out", "build.log"), "w", encoding="utf-8").write(
        ran.stdout
    )
    if ran.returncode != 0:
        raise CouldNotRun("the build of the planted copy failed: DIR/out/build.log")
    program = os.path.join(work, "antt-with-faults")
    shutil.copy(os.path.join(target, "debug", "antt"), program)
    return program


# ---------------------------------------------------------------- running, and reading a report


def how_it_ended(report, text):
    """A cell: 'right', 'unseen', 'broke', or how the first watched declaration that is not admitted was refused (kind, and code if it has one)."""
    ended = {d["name"].split(".")[-1]: d for d in report["declarations"]}
    for name in text.watch + text.true:
        if name not in ended:
            return BROKE
    for name in text.watch:
        d = ended[name]
        if d["status"] != "admitted":
            if not d["errors"]:
                continue  # (refused with its block: the member that has the error says how)
            e = d["errors"][0]
            code = (e.get("matter") or {}).get("code")
            return e["kind"] + (":" + code if code else "")
    if any(ended[name]["status"] != "admitted" for name in text.watch):
        return BROKE
    return (
        RIGHT
        if all(ended[name]["status"] == "admitted" for name in text.true)
        else UNSEEN
    )


def one_run(program, work, prelude, text, on, column, variables):
    folder = os.path.join(
        work, "texts", "%s@%s@%s" % (on.replace(",", "+"), text.short, column)
    )
    os.makedirs(folder)
    open(os.path.join(folder, "Lib.antt"), "w", encoding="utf-8").write(
        prelude + "\n" + text.body
    )
    open(os.path.join(folder, "antt-project.json"), "w", encoding="utf-8").write(
        PROJECT
    )
    env = {k: v for k, v in os.environ.items() if not k.startswith("ANTT_")}
    env.update(variables)
    if on != NO_FAULT:
        env[faults.SWITCH] = on
    try:
        ran = subprocess.run(
            ["nice", "-n", "19", program, "report", "--no-cache", "Lib.antt"],
            cwd=folder,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=SECONDS_A_RUN,
        )
        return how_it_ended(json.loads(ran.stdout), text)
    except (subprocess.TimeoutExpired, ValueError, KeyError):
        return BROKE


def run_all(program, work, texts, jobs):
    prelude = open(os.path.join(TEXTS, "PRELUDE"), encoding="utf-8").read()
    found = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        waiting = {
            (on, short, column): pool.submit(
                one_run, program, work, prelude, texts[short], on, column, variables
            )
            for on, short in rows_wanted(texts)
            for column, variables in COLUMNS
        }
        for (on, short, column), cell in waiting.items():
            found.setdefault((on, short), {})[column] = cell.result()
    return {row: [cells[c] for c, _ in COLUMNS] for row, cells in found.items()}


# ---------------------------------------------------------------- the score


def named(rows):
    return ",".join("%s@%s/%s" % r for r in rows) or "none"


def score(found, rows, control):
    """The words after 'MATCH-FAULTS GREEN|RED: ', and whether it is green."""
    by_column, now_unseen, newly_seen, otherwise, same = [], [], [], [], 0
    for k, (column, _) in enumerate(COLUMNS):
        on = [(r, cells[k]) for r, cells in sorted(found.items()) if r[0] != NO_FAULT]
        wrong = [(r, c) for r, c in on if not leaves_the_function_right(r[0])]
        alarms = sum(1 for r, c in on if leaves_the_function_right(r[0]) and c != RIGHT)
        unseen = sum(1 for _, c in wrong if c == UNSEEN)
        without_effect = sum(1 for _, c in wrong if c == RIGHT)
        by_column.append(
            "%s: seen %d, unseen %d, without effect %d, false alarms %d"
            % (
                column,
                len(wrong) - unseen - without_effect,
                unseen,
                without_effect,
                alarms,
            )
        )
        for r, cells in sorted(found.items()):
            was, now = rows[r][k], cells[k]
            if was == now:
                same += 1
            elif now == UNSEEN:
                now_unseen.append(r + (column,))
            elif was == UNSEEN:
                newly_seen.append(r + (column,))
            else:
                otherwise.append(r + (column,))
    words = (
        "by column: %s; against the table: the same %d, NOW UNSEEN %d (%s), newly seen %d (%s), otherwise different %d (%s)"
        % (
            "; ".join(by_column),
            same,
            len(now_unseen),
            named(now_unseen),
            len(newly_seen),
            named(newly_seen),
            len(otherwise),
            named(otherwise),
        )
    )
    return words, not (now_unseen or newly_seen or otherwise)


def control_bites(found, control):
    """The program has the switches, and makes the checks: the control's fault is seen as the table's head says, and no text fails with no fault on."""
    on, short, column, cell = control
    k = [c for c, _ in COLUMNS].index(column)
    clean = all(
        c == RIGHT for r, cells in found.items() if r[0] == NO_FAULT for c in cells
    )
    return clean and found[(on, short)][k] == cell


def write_found(path, found, control):
    lines = [
        "# What the run found, in the shape of expected.tsv.",
        "# control %s %s %s %s" % control,
        "#",
        "# faults\ttext\t" + "\t".join(c for c, _ in COLUMNS),
    ]
    order = fault_names()
    key = lambda r: (
        r[1],
        [-1] if r[0] == NO_FAULT else [order.index(f) for f in r[0].split(",")],
    )
    lines += ["\t".join(list(r) + found[r]) for r in sorted(found, key=key)]
    open(path, "w", encoding="utf-8").write("\n".join(lines) + "\n")


# ---------------------------------------------------------------- the command


def the_run(args):
    texts = read_texts()
    control, rows, wrong = read_table(TABLE)
    amiss = whole(texts, control, rows, wrong)
    if args.self_test:
        planted(args.tree)
        if amiss:
            return 1, "RED: " + "; ".join(amiss)
        return 0, "GREEN: self-test: %d edits fit; faults %d; texts %d; rows %d" % (
            len(faults.EDITS),
            len(faults.FAULTS),
            len(texts),
            len(rows),
        )
    if amiss:
        raise CouldNotRun("; ".join(amiss))
    work = os.path.abspath(args.work)
    if os.path.commonpath([work, os.path.abspath(args.tree)]) == os.path.abspath(
        args.tree
    ):
        raise CouldNotRun("--work lies inside --tree")
    target = (
        os.path.abspath(args.target_dir)
        if args.target_dir
        else os.path.join(work, "target")
    )
    for name in ("tree", "texts", "out") + (() if args.target_dir else ("target",)):
        shutil.rmtree(os.path.join(work, name), ignore_errors=True)
    os.makedirs(os.path.join(work, "out"))
    if args.antt:
        program, how_many = (
            os.path.abspath(args.antt),
            "planted 0 of %d (--antt gave the program)" % len(faults.FAULTS),
        )
    else:
        program, how_many = (
            build(args.tree, work, target, args.jobs),
            "planted %d of %d" % (len(faults.FAULTS), len(faults.FAULTS)),
        )
    found = run_all(program, work, texts, args.jobs)
    write_found(os.path.join(work, "out", "found.tsv"), found, control)
    if not args.keep_build:
        shutil.rmtree(os.path.join(work, "tree"), ignore_errors=True)
        if not args.target_dir:
            shutil.rmtree(target, ignore_errors=True)
    head = "%s; texts %d; runs %d" % (how_many, len(texts), len(found) * len(COLUMNS))
    if not control_bites(found, control):
        raise CouldNotRun(
            "%s; CONTROL DID NOT BITE: a text fails with no fault on, or %s@%s is not %s under %s"
            % (head, control[0], control[1], control[3], control[2])
        )
    words, green = score(found, rows, control)
    return (0 if green else 1), "%s: %s; %s; control bites" % (
        "GREEN" if green else "RED",
        head,
        words,
    )


def main():
    parser = argparse.ArgumentParser(add_help=True)
    parser.add_argument("--tree", default=os.path.dirname(os.path.dirname(HERE)))
    parser.add_argument("--work")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--target-dir")
    parser.add_argument("--antt")
    parser.add_argument("--keep-build", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    try:
        if not args.self_test and not args.work:
            raise CouldNotRun("--work DIR is wanted")
        status, line = the_run(args)
    except CouldNotRun as why:
        status, line = 3, "COULD NOT RUN; why: %s" % why
    except (
        Exception
    ):  # never a status of 0, and always the line, after a failure of this script's own
        traceback.print_exc()
        status, line = (
            3,
            "COULD NOT RUN; why: this script failed (the trace is on standard error)",
        )
    line = "MATCH-FAULTS " + line
    if args.work and os.path.isdir(os.path.join(args.work, "out")):
        open(os.path.join(args.work, "out", "line.txt"), "w", encoding="utf-8").write(
            line + "\n"
        )
    print(line)
    sys.exit(status)


if __name__ == "__main__":
    main()
