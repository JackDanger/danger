#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Plants faults in a copy of antt's elaborator and scores who sees each. README.md beside this file says what for.

usage: run.py --tree TREE --work DIR [--jobs N] [--target-dir DIR] [--antt PROGRAM] [--keep-build]
       run.py --self-test [--tree TREE]

TREE is an antt tree (the folder that holds Cargo.toml and crates/). It is only read.
Everything is written under DIR, and under --target-dir if that is given.
--antt PROGRAM skips the copy, the planting and the build, and runs PROGRAM: a program that an earlier run kept.
--self-test builds and runs nothing: it asks whether every fault still fits TREE and whether the table is whole.

Exit status: 0 GREEN, 1 RED, 2 LOUD, 3 COULD NOT RUN. The last line of standard output says which, in one line.
README.md explains the four words, the line and the files under DIR/out.
"""

import argparse
import concurrent.futures
import json
import os
import re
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
# Address space, not memory in use: antt reserves large arenas that it never touches.
BYTES_A_RUN = 30_000_000_000

ELABORATOR, QUESTION, ADMISSION = "elaborator", "question", "admission"
NOBODY, AS_CONTROL, ADMITTED, SKIPPED, BROKE = (
    "nobody",
    "as-control",
    "admitted",
    "skipped",
    "broke",
)
WITH_ITS_BLOCK, STOPPED = "with-its-block", "stopped"
SEEN = (ELABORATOR, QUESTION, ADMISSION)
NO_SWITCH = "-"


class CouldNotRun(Exception):
    pass


# ---------------------------------------------------------------- what the tree holds: faults, texts, the table


def fault_names():
    return [name for name, _, _ in faults.FAULTS]


def as_set(names):
    """A set of faults as the table spells it: in the order of faults.py, with commas."""
    order = fault_names()
    return ",".join(sorted(set(names), key=order.index)) or NO_SWITCH


def members(on):
    return [] if on == NO_SWITCH else on.split(",")


class Text:
    """A text under texts/: its short name (the file's name up to the first '-') and the two lists of its header."""

    def __init__(self, stem):
        self.stem, self.short = stem, stem.split("-")[0]
        self.body = open(os.path.join(TEXTS, stem + ".antt"), encoding="utf-8").read()
        self.watch, self.false = [], []
        for line in self.body.split("\n"):
            if line.startswith("-- WATCH:"):
                self.watch = line.split(":", 1)[1].split()
            if line.startswith("-- FALSE:"):
                self.false = line.split(":", 1)[1].split()


def read_texts():
    stems = sorted(f[: -len(".antt")] for f in os.listdir(TEXTS) if f.endswith(".antt"))
    return {t.short: t for t in map(Text, stems)}, len(stems)


class Table:
    """expected.tsv: floors and the control in its head, then a row for each set of faults and text."""

    def __init__(self, path):
        self.floors, self.control, self.rows, self.rest, self.wrong = (
            {},
            None,
            {},
            {},
            [],
        )
        for n, line in enumerate(open(path, encoding="utf-8").read().split("\n"), 1):
            words = line.split()
            if line.startswith("# floor ") and len(words) == 4 and words[3].isdigit():
                self.floors[words[2]] = int(words[3])
            elif line.startswith("# control ") and len(words) == 5:
                self.control = (words[2], words[3], words[4])
            elif line.startswith("#") or not line.strip():
                continue
            else:
                cells = line.split("\t")
                if len(cells) != 6:
                    self.wrong.append("line %d has %d cells, not 6" % (n, len(cells)))
                elif cells[1] == "*":
                    self.rest[cells[0]] = cells[2:]
                elif (cells[0], cells[1]) in self.rows:
                    self.wrong.append(
                        "line %d: a second row for %s@%s" % (n, cells[0], cells[1])
                    )
                else:
                    self.rows[(cells[0], cells[1])] = cells[2:]

    def expanded(self, texts):
        """Every row to run: the rows as written, and for a row whose text is '*' one for each text that the set has no row for."""
        rows = dict(self.rows)
        for short in texts:
            rows.setdefault((NO_SWITCH, short), ["?"] * 4)
        for on, cells in self.rest.items():
            for short in texts:
                rows.setdefault((on, short), cells)
        return rows


FLOOR, UNREADABLE, GAP = "below a floor", "cannot be read", "has a gap"


def whole(table, texts, how_many_files):
    """What is wrong with the faults, the texts and the table, read together: (how bad, what). Nothing is built or run for it.

    Below a floor, nothing is run and the word is RED. A table that cannot be read cannot be run. With a gap, all is run and the word is RED.
    """
    wrong = [(UNREADABLE, w) for w in table.wrong]
    known = fault_names()
    if len(known) != len(set(known)):
        wrong.append((UNREADABLE, "faults.py names a fault twice"))
    if len(texts) != how_many_files:
        wrong.append(
            (
                UNREADABLE,
                "two texts share a short name (the file's name up to the first '-')",
            )
        )
    for what, have in (
        ("faults", len(known)),
        ("texts", len(texts)),
        ("rows", len(table.rows)),
    ):
        if what not in table.floors:
            wrong.append(
                (UNREADABLE, "the table's head has no line '# floor %s N'" % what)
            )
        elif have < table.floors[what]:
            wrong.append(
                (
                    FLOOR,
                    "%d %s, and the table's floor is %d"
                    % (have, what, table.floors[what]),
                )
            )
    for on, short in list(table.rows) + [(on, None) for on in table.rest]:
        unknown = [f for f in members(on) if f not in known]
        for f in unknown:
            wrong.append(
                (
                    UNREADABLE,
                    "the table's set %s names %s, which is no fault of faults.py"
                    % (on, f),
                )
            )
        if not unknown and on != as_set(members(on)):
            wrong.append(
                (
                    UNREADABLE,
                    "the table's set %s is not in the order of faults.py: write %s"
                    % (on, as_set(members(on))),
                )
            )
        if short is not None and short not in texts:
            wrong.append(
                (
                    UNREADABLE,
                    "the table has a row for the text %s, and texts/ has none" % short,
                )
            )
    for short, t in texts.items():
        if not t.watch:
            wrong.append(
                (UNREADABLE, "the text %s has no line '-- WATCH: NAME'" % short)
            )
        if (NO_SWITCH, short) not in table.rows:
            wrong.append(
                (
                    GAP,
                    "the text %s has no row for the run without a switch (set '-')"
                    % short,
                )
            )
        for name in t.false:
            if not any(
                s == short and (name + "=" + ADMISSION) in cells[3].split()
                for (_, s), cells in table.rows.items()
            ):
                wrong.append(
                    (
                        GAP,
                        "in no row does the false statement %s of %s reach the kernel's admission"
                        % (name, short),
                    )
                )
    for f in known:
        if not any(
            f in members(on) and cells[1] != AS_CONTROL
            for (on, _), cells in table.rows.items()
        ):
            wrong.append((GAP, "the fault %s changes nothing in any row" % f))
    if table.control is None:
        wrong.append(
            (UNREADABLE, "the table's head has no line '# control SET TEXT WHO'")
        )
    elif table.control[:2] not in table.rows or table.control[2] not in SEEN:
        wrong.append(
            (UNREADABLE, "the control of the table's head names no row, or no guard")
        )
    elif table.rows[table.control[:2]][1] != table.control[2]:
        wrong.append(
            (
                GAP,
                "the control of the table's head and its row disagree on who sees the fault",
            )
        )
    return wrong


# ---------------------------------------------------------------- plant


def fits(tree):
    """The files of TREE with every fault planted, and the names of the faults of which some edit does not fit exactly once."""
    planted, misfits = {}, []
    for name, _, edits in faults.FAULTS + faults.TRACERS:
        for path, old, new in edits:
            try:
                now = (
                    planted.get(path)
                    or open(os.path.join(tree, path), encoding="utf-8").read()
                )
            except OSError:
                now = ""
            if now.count(old) != 1:
                misfits.append((name, path, now.count(old)))
            else:
                planted[path] = now.replace(old, new)
    try:
        helper = (
            planted.get(faults.HELPER_FILE)
            or open(os.path.join(tree, faults.HELPER_FILE), encoding="utf-8").read()
        )
        planted[faults.HELPER_FILE] = helper + faults.HELPER
    except OSError:
        misfits.append(("(the switch itself)", faults.HELPER_FILE, 0))
    return planted, misfits


def say_misfits(misfits):
    for name, path, times in misfits:
        print(
            "NOT PLANTED: %s: the text that its edit replaces stands %d times in %s, not once (tools/statement-faults/README.md, 'When a fault no longer fits')"
            % (name, times, path)
        )


def copy_plant_build(tree, work, target, jobs, score):
    score.reached = True
    planted, misfits = fits(tree)
    score.not_planted = list(dict.fromkeys(m[0] for m in misfits))
    if misfits:
        say_misfits(misfits)
        raise CouldNotRun("a fault could not be planted")
    copy = os.path.join(work, "tree")
    os.makedirs(copy)
    for f in ("Cargo.toml", "Cargo.lock"):
        shutil.copy(os.path.join(tree, f), copy)
    for d in ("crates", "kernels", "tools"):  # the workspace's members
        shutil.copytree(os.path.join(tree, d), os.path.join(copy, d))
    for path, text in planted.items():
        open(os.path.join(copy, path), "w", encoding="utf-8").write(text)
    env = dict(os.environ, CARGO_TARGET_DIR=target)
    env.pop(
        "CARGO_BUILD_BUILD_DIR", None
    )  # else part of the build would be written outside DIR
    log = os.path.join(work, "out", "build.log")
    with open(log, "wb") as out:
        built = subprocess.run(
            # --offline: the copy lies outside the checkout, whose .cargo/config.toml says where crates may be fetched from
            ["cargo", "build", "--locked", "--offline", "-p", "antt", "-j", str(jobs)],
            cwd=copy,
            env=env,
            stdout=out,
            stderr=subprocess.STDOUT,
        )
    if built.returncode != 0:
        raise CouldNotRun("the build failed (out/build.log)")
    kept = os.path.join(work, "antt-with-faults")
    shutil.copy(os.path.join(target, "debug", "antt"), kept)
    return kept


# ---------------------------------------------------------------- run


class Runs:
    """Runs of 'antt report', each made once and kept: (set, text) -> what the report said of each declaration."""

    def __init__(self, antt, work, texts, jobs):
        self.antt, self.texts, self.jobs, self.got = antt, texts, jobs, {}
        self.dir, self.reports = (
            os.path.join(work, "texts"),
            os.path.join(work, "out", "reports"),
        )
        os.makedirs(self.dir)
        os.makedirs(self.reports)
        prelude = open(os.path.join(TEXTS, "PRELUDE"), encoding="utf-8").read()
        for t in texts.values():
            open(os.path.join(self.dir, t.stem + ".antt"), "w", encoding="utf-8").write(
                prelude + "\n" + t.body
            )
        open(os.path.join(self.dir, "Lib.antt"), "w").write(
            "".join("mod %s\n" % t.stem for t in texts.values())
        )
        open(os.path.join(self.dir, "antt-project.json"), "w").write(
            '{"name": "t", "src": "."}\n'
        )

    def one(self, key):
        on, short = key
        env = dict(
            os.environ,
            ANTT_CACHE_DIR=os.path.join(self.dir, "cache-that-is-never-written"),
        )
        env.pop(faults.SWITCH, None)
        if on != NO_SWITCH:
            env[faults.SWITCH] = on
        try:
            ran = subprocess.run(
                [
                    "sh",
                    "-c",
                    'ulimit -v %d && exec "$@"' % (BYTES_A_RUN // 1024),
                    "sh",
                    self.antt,
                    "report",
                    "--no-cache",
                    self.texts[short].stem + ".antt",
                ],
                cwd=self.dir,
                env=env,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                timeout=SECONDS_A_RUN,
            )
        except subprocess.TimeoutExpired:
            return {"exit": "timeout", "verdict": "no-report", "declarations": {}}
        open(os.path.join(self.reports, "%s@%s.json" % (on, short)), "wb").write(
            ran.stdout
        )
        try:
            report = json.loads(ran.stdout)
            declarations = {
                d["name"]: {
                    "status": d["status"],
                    "term": d.get("kernel"),
                    "errors": len(d["errors"]),
                    "from": d["span"]["bytes"][0],
                    "saw": None,
                }
                for d in report["declarations"]
            }
            # A tracer's line belongs to the last declaration that begins at or before its place or, if that one is not
            # refused, to the first refused one after it. A declaration's first line counts.
            in_order = sorted(declarations.values(), key=lambda d: d["from"])
            for what, place in re.findall(
                faults.SAW + r" (\S+) (\d+)", ran.stderr.decode(errors="replace")
            ):
                at = max(
                    [i for i, d in enumerate(in_order) if d["from"] <= int(place)],
                    default=0,
                )
                for d in in_order[at:]:
                    if refused(d):
                        d["saw"] = d["saw"] or what
                        break
            return {
                "exit": ran.returncode,
                "verdict": report["verdict"],
                "declarations": declarations,
            }
        except (ValueError, KeyError, TypeError):
            return {"exit": ran.returncode, "verdict": "no-report", "declarations": {}}

    def make(self, keys):
        todo = sorted(set(keys) - set(self.got))
        with concurrent.futures.ThreadPoolExecutor(self.jobs) as pool:
            for key, seen in zip(todo, pool.map(self.one, todo), strict=True):
                self.got[key] = seen

    def of(self, on, short):
        if (on, short) not in self.got:
            self.make([(on, short)])
        return self.got[(on, short)]


# ---------------------------------------------------------------- judge


def refused(d):
    return d is not None and d["status"] not in (ADMITTED, SKIPPED)


def who_refused(runs, on, short, name):
    """How the declaration 'name' ended in the run (on, short): its status, or who refused it. README.md, 'How it tells who saw a fault'."""
    d = runs.of(on, short)["declarations"].get(name)
    if d is None:
        return BROKE
    if not refused(d):
        return d["status"]
    if d["status"] == "rejected" and not d["errors"]:
        return WITH_ITS_BLOCK  # a member of a mutual block that another member's error refuses
    if d["saw"]:
        return QUESTION if d["saw"] == "question" else ADMISSION
    return ELABORATOR


def ends(runs, on, text):
    """How each declaration of the text ended in the run: admitted, skipped, or who refused it. In the order of the file."""
    return {
        name: who_refused(runs, on, text.short, name)
        for name in runs.of(on, text.short)["declarations"]
    }


def judged(runs, on, text):
    """A row as the table writes it: the report's verdict, who saw the fault, what changed against the run without a switch, the false statements.

    README.md, 'How it tells who saw a fault', gives the rule in words.
    """
    verdict, here = runs.of(on, text.short)["verdict"], ends(runs, on, text)
    false = " ".join("%s=%s" % (n, here.get(n, BROKE)) for n in text.false) or "-"
    watched = [
        here.get(n, BROKE)
        for n in text.watch
        if here.get(n, BROKE) not in (ADMITTED, SKIPPED, WITH_ITS_BLOCK)
    ]
    if verdict == "no-report":
        return [verdict, BROKE, "-", false]
    if not here:
        watched = [
            STOPPED
        ]  # the file was not read to its end: it does not parse, for one
    if on == NO_SWITCH:
        return [verdict, watched[0] if watched else ADMITTED, "-", false]
    there = ends(runs, NO_SWITCH, text)
    names = list(there) + [n for n in here if n not in there]
    moved = [
        n
        for n in names
        if there.get(n, "absent") != here.get(n, "absent")
        and (n in text.watch or not (there.get(n) in SEEN and here.get(n) in SEEN))
    ]
    if not moved and verdict == runs.of(NO_SWITCH, text.short)["verdict"]:
        # No declaration ended otherwise. A definition that both runs admit, with other kernel hashes, was misread, and nobody said so.
        kept = runs.of(NO_SWITCH, text.short)["declarations"]
        other = [
            n
            for n, d in runs.of(on, text.short)["declarations"].items()
            if n in kept
            and d["status"] == ADMITTED == kept[n]["status"]
            and d["term"] != kept[n]["term"]
        ]
        if other:
            return [verdict, NOBODY, " ".join(n + ":other-term" for n in other), "="]
        return ["=", AS_CONTROL, "-", "="]
    changes = (
        " ".join(
            "%s:%s>%s" % (n, there.get(n, "absent"), here.get(n, "absent"))
            for n in moved
        )
        or "-"
    )
    if any(here.get(n) == ADMITTED for n in moved):
        who = NOBODY
    elif moved:
        who = here.get(moved[0], BROKE) if here.get(moved[0]) in SEEN else BROKE
    else:
        who = watched[0] if watched else BROKE  # only the verdict moved
    return [verdict, who, changes, false]


class Score:
    """What a run found, as far as it got: the last line and the exit status are made from it."""

    def __init__(self):
        self.not_planted, self.texts, self.runs, self.why = [], 0, 0, ""
        self.reached = False  # whether the run came as far as planting
        self.by = {
            w: []
            for w in (
                ELABORATOR,
                QUESTION,
                ADMISSION,
                NOBODY,
                AS_CONTROL,
                BROKE,
                STOPPED,
            )
        }
        self.same, self.now_nobody, self.newly_seen, self.other, self.false_admitted = (
            0,
            [],
            [],
            [],
            [],
        )
        self.given = False  # --antt gave the program, so this run planted nothing
        self.control = "control not run"
        self.not_whole = []  # one word for the line, if the table is below a floor or has a gap

    def word(self):
        if self.false_admitted:
            return "LOUD", 2
        if self.why:
            return "COULD NOT RUN", 3
        if self.not_whole == ["below-a-floor"]:
            return "RED", 1
        if self.control != "control bites":
            return "COULD NOT RUN", 3
        if self.now_nobody or self.newly_seen or self.other or self.not_whole:
            return "RED", 1
        return "GREEN", 0

    def line(self):
        def listed(names):
            return "%d (%s)" % (len(names), " ".join(names) or "none")

        total = len(faults.FAULTS)
        planted = (
            0
            if self.given or not self.reached
            else total - len([n for n in self.not_planted if n in fault_names()])
        )
        not_planted = (
            "all:--antt-gave-the-program"
            if self.given
            else "all:the-run-stopped-before-planting"
            if not self.reached
            else " ".join(self.not_planted) or "none"
        )
        return (
            "STATEMENT-FAULTS %s: planted %d of %d (not planted: %s); texts %d; runs %d; "
            "seen while elaborating %d, by the kernel's question %d, at admission %d, by nobody %s, without effect %d; "
            "against the table: the same %d, NOW SEEN BY NOBODY %s, newly seen %s, otherwise different %s; "
            "admitted what is false: %s, %s%s"
        ) % (
            self.word()[0],
            planted,
            total,
            not_planted,
            self.texts,
            self.runs,
            len(self.by[ELABORATOR]),
            len(self.by[QUESTION]),
            len(self.by[ADMISSION]),
            listed(self.by[NOBODY]),
            len(self.by[AS_CONTROL]),
            self.same,
            listed(self.now_nobody),
            listed(self.newly_seen),
            listed(self.other + self.not_whole),
            listed(self.false_admitted),
            self.control,
            "; why: " + self.why if self.why else "",
        )


def run_and_judge(antt, work, jobs, table, texts, score):
    rows = table.expanded(texts)
    runs = Runs(antt, work, texts, jobs)
    runs.make([(NO_SWITCH, short) for short in texts] + list(rows))
    found = {key: judged(runs, key[0], texts[key[1]]) for key in sorted(rows)}
    score.texts, score.runs = len(texts), len(runs.got)

    with open(os.path.join(work, "out", "rows.tsv"), "w", encoding="utf-8") as out:
        out.write("set\ttext\tverdict\twho\tchanges\tfalse\texit\tagainst the table\n")
        for (on, short), got in found.items():
            want, name = rows[(on, short)], "%s@%s" % (on, short)
            if got == want:
                against = "the same"
                score.same += 1
            else:
                against = "THE TABLE HAS: " + " | ".join(want)
                if got[1] == NOBODY and want[1] in SEEN:
                    score.now_nobody.append(name)
                elif got[1] in SEEN and want[1] == NOBODY:
                    score.newly_seen.append(name)
                else:
                    score.other.append(name)
            if on != NO_SWITCH:
                score.by[got[1]].append(name)
            out.write(
                "\t".join(
                    [on, short] + got + [str(runs.of(on, short)["exit"]), against]
                )
                + "\n"
            )
    # Every run counts for this, also those that who_refused() made beside the table's.
    for (on, short), seen in sorted(runs.got.items()):
        for name in texts[short].false:
            if seen["declarations"].get(name, {}).get("status") == ADMITTED:
                score.false_admitted.append("%s@%s:%s" % (on, short, name))
    # The table as this run would write it: a '*' row stays, and a text that departs from it gets a row of its own.
    with open(
        os.path.join(work, "out", "expected.proposed.tsv"), "w", encoding="utf-8"
    ) as out:
        for (on, short), got in found.items():
            if (on, short) in table.rows or on == NO_SWITCH or got != table.rest[on]:
                out.write("\t".join([on, short] + got) + "\n")
        for on, cells in table.rest.items():
            out.write("\t".join([on, "*"] + cells) + "\n")

    on, short, who = table.control
    clean = all(
        found[key] == want for key, want in table.rows.items() if key[0] == NO_SWITCH
    )
    bites = found[(on, short)][1] == who and found[(NO_SWITCH, short)][1] == ADMITTED
    score.control = "control bites" if clean and bites else "CONTROL DID NOT BITE"
    if not bites:
        print(
            "THE CONTROL: the text %s should be admitted with no switch on, and refused by %s with %s on. It ended as %s, and as %s. Are the switches in this program?"
            % (short, who, on, found[(NO_SWITCH, short)][1], found[(on, short)][1])
        )
    if not clean:
        print(
            "THE CONTROL: with no switch on, some text does not end as the table has it: the rows of the set '-' in out/rows.tsv"
        )


# ---------------------------------------------------------------- the two commands


def self_test(tree):
    texts, files = read_texts()
    table = Table(TABLE)
    wrong = whole(table, texts, files)
    _, misfits = fits(tree)
    say_misfits(misfits)
    for how, w in wrong:
        print("THE TABLE %s: %s" % (how.upper(), w))
    edits = sum(len(e) for _, _, e in faults.FAULTS)
    print(
        "statement-faults --self-test: %s: %d faults in %d edits, %d texts, %d rows"
        % (
            "FAILED" if wrong or misfits else "ok",
            len(faults.FAULTS),
            edits,
            len(texts),
            len(table.rows),
        )
    )
    return 1 if wrong or misfits else 0


def score_a_tree(a, score):
    work = os.path.abspath(a.work)
    for made in ("tree", "texts", "out", "target", "antt-with-faults"):
        path = os.path.join(work, made)
        if os.path.isdir(path):
            shutil.rmtree(path)
        elif os.path.exists(path) and os.path.abspath(a.antt or "") != path:
            os.remove(path)
    os.makedirs(os.path.join(work, "out"))
    texts, files = read_texts()
    table = Table(TABLE)
    wrong = whole(table, texts, files)
    for how, w in wrong:
        print("THE TABLE %s: %s" % (how.upper(), w))
    score.texts = len(texts)
    if any(how == FLOOR for how, _ in wrong):
        score.not_whole = ["below-a-floor"]
        return
    if any(how == UNREADABLE for how, _ in wrong):
        raise CouldNotRun("the table cannot be read")
    score.not_whole = ["the-table-has-a-gap"] if wrong else []
    target = (
        os.path.abspath(a.target_dir) if a.target_dir else os.path.join(work, "target")
    )
    try:
        if a.antt:
            antt, score.given = os.path.abspath(a.antt), True
        else:
            antt = copy_plant_build(
                os.path.abspath(a.tree), work, target, a.jobs, score
            )
        run_and_judge(antt, work, a.jobs, table, texts, score)
    finally:
        if not a.keep_build:
            shutil.rmtree(os.path.join(work, "tree"), ignore_errors=True)
            shutil.rmtree(os.path.join(work, "target"), ignore_errors=True)


class Arguments(argparse.ArgumentParser):
    def error(self, message):
        """argparse would exit with 2, which is LOUD's status here."""
        self.print_usage()
        print("STATEMENT-FAULTS COULD NOT RUN: " + message)
        sys.exit(3)


def main():
    p = Arguments(
        description="Plants faults in a copy of antt's elaborator and scores who sees each (README.md)."
    )
    p.add_argument(
        "--tree",
        default=os.path.dirname(os.path.dirname(HERE)),
        help="the antt tree; default: the one that holds this tool",
    )
    p.add_argument(
        "--work",
        help="the folder that everything is written under, outside TREE; a run first empties DIR/tree, DIR/texts, DIR/out, DIR/target and DIR/antt-with-faults",
    )
    p.add_argument(
        "--jobs",
        type=int,
        default=4,
        help="cargo's jobs, and how many runs of antt at a time",
    )
    p.add_argument(
        "--target-dir",
        help="cargo's target directory; default: DIR/target, removed at the end",
    )
    p.add_argument(
        "--antt", help="run this program, which an earlier run built, and build nothing"
    )
    p.add_argument(
        "--keep-build",
        action="store_true",
        help="leave DIR/tree and DIR/target where they are",
    )
    p.add_argument(
        "--self-test",
        action="store_true",
        help="ask only whether the faults fit TREE and the table is whole",
    )
    a = p.parse_args()
    if a.self_test:
        return self_test(os.path.abspath(a.tree))
    if not a.work:
        p.error("--work DIR is needed")
    real = os.path.realpath(a.work)
    for kept in (os.path.realpath(a.tree), os.path.realpath(HERE)):
        if (
            real == os.sep
            or real == kept
            or kept.startswith(real + os.sep)
            or real.startswith(kept + os.sep)
        ):
            p.error(
                "DIR must lie outside TREE and this tool: a run empties DIR/tree, DIR/texts, DIR/out and DIR/target"
            )
    score = Score()
    try:
        score_a_tree(a, score)
    except CouldNotRun as e:
        score.why = str(e)
    except (
        Exception
    ):  # never a status of 0, and always the line, after a failure of this script's own
        traceback.print_exc(file=sys.stdout)
        score.why = "this script failed (the traceback above)"
    line = score.line()
    print(line, flush=True)
    try:  # written last and whole: whoever reads the file never sees half a line
        out = os.path.join(os.path.abspath(a.work), "out")
        os.makedirs(out, exist_ok=True)
        open(os.path.join(out, "line.txt.part"), "w", encoding="utf-8").write(
            line + "\n"
        )
        os.replace(os.path.join(out, "line.txt.part"), os.path.join(out, "line.txt"))
    except OSError:
        traceback.print_exc(file=sys.stderr)
        return max(score.word()[1], 3) if score.word()[1] != 2 else 2
    return score.word()[1]


if __name__ == "__main__":
    sys.exit(main())
