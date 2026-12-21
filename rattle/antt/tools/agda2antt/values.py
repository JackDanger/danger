#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Check that a converted library COMPUTES what Agda computes.

    tools/agda2antt/values.py --agda2antt BIN --antt BIN --library L.agda-lib --work WORK --project DIR
                              [--at-least N] [--seconds N]

WORK is the work directory of the 'agda2antt port' (or 'dump' and 'emit') run that wrote DIR.
DIR holds antt-project.json and src/.

'agda2antt sample --first-order' applies every first-order function in WORK's dumps to small
arguments and asks Agda for the values. This script asks antt for the values of the translated
terms, over a temporary copy of DIR, and compares the two as trees of constructors.
It exits 0 only if every term has the same value on both sides and there are --at-least N of them.

DIR must be what the converter under test wrote: nothing here ties the two together.
A clean run says little beyond the functions sampled (README.md, "The name table and the value
sampler").
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

PER_MODULE = 40  # terms in one generated antt module
ZERO, SUC = "Agda.Builtin.Nat.zero", "Agda.Builtin.Nat.suc"


def alias_of(module):
    """The name under which the sampler's terms bring a module in (src/emit/mod.rs alias_of)."""
    return module.replace(".", "⋅") if "." in module else module + "⋅"


def constructors(names_tsv, libraries):
    """Every spelling of a constructor to 'Module.c': Agda's 'Module.Type.c' and 'Module.c'; antt's through the module's
    alias, and whole, with the name of its library (one of 'libraries') in front, which is how 'antt nf' prints it."""
    known = {}
    with open(names_tsv, encoding="utf-8") as table:
        for row in table:
            agda_name, module, identifier, kind = row.rstrip("\n").split("\t")[:4]
            if kind == "constructor":
                whole = [f"{library}.{module}.{identifier}" for library in libraries]
                for spelling in (
                    agda_name,
                    f"{module}.{identifier}",
                    f"{alias_of(module)}.{identifier}",
                    *whole,
                ):
                    known[spelling] = f"{module}.{identifier}"
    return known


def parse(text):
    """'f (g 1) x' as nested tuples; a numeral as an int. No recursion: antt prints long suc chains."""

    def close(items):
        if not items:
            raise ValueError("an empty application")
        if len(items) == 1:
            return items[0]
        if isinstance(items[0], int):
            raise ValueError("a numeral is applied")
        return items[0] + tuple(items[1:])

    open_applications = [[]]
    for token in re.findall(r"[()]|[^\s()]+", text):
        if token == "(":
            open_applications.append([])
        elif token == ")":
            if len(open_applications) == 1:
                raise ValueError("a parenthesis is not opened")
            inner = close(open_applications.pop())
            open_applications[-1].append(inner)
        else:
            open_applications[-1].append(int(token) if token.isdecimal() else (token,))
    if len(open_applications) != 1:
        raise ValueError("a parenthesis is not closed")
    return close(open_applications[0])


def canonical(tree, known):
    """The tree with each constructor under one name and each chain of suc as a number."""
    sucs = 0
    while not isinstance(tree, int) and known.get(tree[0]) == SUC and len(tree) == 2:
        sucs += 1
        tree = tree[1]
    if isinstance(tree, int):
        return sucs + tree
    if tree[0] not in known:
        raise ValueError(f"{tree[0]} is not a constructor of the converted library")
    if known[tree[0]] == ZERO and len(tree) == 1:
        return sucs
    if sucs:
        raise ValueError("suc of something that is not a number")
    return (known[tree[0]],) + tuple(
        canonical(argument, known) for argument in tree[1:]
    )


def value(record, known):
    """(tree, None), or (None, why there is no value)."""
    if record is None:
        return None, "no answer"
    if record.get("status") != "ok":
        return None, f"{record.get('status')}: {str(record.get('error'))[:200]}"
    try:
        return canonical(parse(record["value"]), known), None
    except (ValueError, RecursionError) as why:
        return None, f"{why}: {record['value'][:160]}"


def libraries_of(project):
    """(the names that begin a path in the texts of the project in the folder 'project': its own and those of its mounts; its own name)."""
    path = os.path.join(project, "antt-project.json")
    with open(path, encoding="utf-8") as file:
        said = json.load(file)
    if os.path.normpath(said.get("src", "src")) != "src":
        sys.exit(
            f'values: {path} names another source root than "src", which is where the converted modules are looked for'
        )
    return [said["name"], *said.get("mounts", {})], said["name"]


def antt_values(antt, project, library, terms, seconds):
    """antt's normal form of each term, in the shape of the sampler's VALUES.json. 'library' is the name of the library in project/src."""
    environment = dict(os.environ, ANTT_CACHE_DIR=os.path.join(project, ".cache"))

    def run(*arguments):
        try:
            done = subprocess.run(
                [antt, *arguments],
                cwd=project,
                env=environment,
                capture_output=True,
                text=True,
                timeout=seconds,
            )
        except subprocess.TimeoutExpired:
            return None, "", f"no answer within {seconds} s"
        return done.returncode, done.stdout, done.stderr

    # ('_' in a name is an argument place to antt)
    name = {term["id"]: "value" + term["id"].replace("_", "k") for term in terms}

    def write_module(number, batch):
        modules = sorted({module for term in batch for module in term["antt_imports"]})
        imports = [
            f"use {library}.{module} as {alias_of(module)}" for module in modules
        ]
        definitions = [
            f"{name[t['id']]} : {t['antt_type']}\n{name[t['id']]} = {t['antt']}"
            for t in batch
        ]
        with open(
            os.path.join(project, f"src/Values{number}.antt"), "w", encoding="utf-8"
        ) as module:
            module.write("\n".join(imports) + "\n\n" + "\n\n".join(definitions) + "\n")

    def one_module(numbered):
        number, batch = numbered
        path = f"src/Values{number}.antt"
        _, report, errors = run("report", path)
        try:
            status = {d["name"]: d for d in json.loads(report)["declarations"]}
        except (ValueError, KeyError):
            return {
                t["id"]: {"status": "no report", "error": (errors or report)[-300:]}
                for t in batch
            }
        out = {}
        for term in batch:
            declaration = status.get(name[term["id"]], {})
            if declaration.get("status") != "admitted":
                first = (declaration.get("errors") or [{}])[0]
                why = (
                    first.get("message")
                    or f"its module did not load {errors[-300:]}".strip()
                )
                out[term["id"]] = {"status": "not admitted", "error": why}
                continue
            code, printed, complaint = run("nf", path, name[term["id"]])
            if code == 0:
                out[term["id"]] = {"status": "ok", "value": printed.strip()}
            else:
                out[term["id"]] = {
                    "status": "not evaluated",
                    "error": (complaint or printed)[-300:],
                }
        return out

    batches = [terms[k : k + PER_MODULE] for k in range(0, len(terms), PER_MODULE)]
    # a file is a module because a 'mod' line of the library's root says so, and a 'mod' line wants its file: so all
    # the files and all the lines are written before antt is asked anything
    for number, batch in enumerate(batches):
        write_module(number, batch)
    with open(os.path.join(project, "src/Lib.antt"), "a", encoding="utf-8") as root:
        root.write("".join(f"mod Values{number}\n" for number in range(len(batches))))
    values = {}
    with ThreadPoolExecutor(8) as pool:
        for answers in pool.map(one_module, enumerate(batches)):
            values.update(answers)
    return values


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    for flag in ("agda2antt", "antt", "library", "work", "project"):
        parser.add_argument(f"--{flag}", required=True)
    parser.add_argument(
        "--seconds", type=int, default=60, help="allowed for one term, on either side"
    )
    parser.add_argument(
        "--at-least",
        type=int,
        default=1,
        help="fail if fewer terms than this are sampled",
    )
    options = parser.parse_args()
    work = os.path.abspath(options.work)
    names = os.path.join(work, "emit-names.tsv")
    dumps = sorted(
        os.path.join(work, "dumps", f)
        for f in os.listdir(os.path.join(work, "dumps"))
        if f.endswith(".dump")
    )
    # (asked before Agda is run, which takes long)
    libraries, converted = libraries_of(options.project)

    with tempfile.TemporaryDirectory(prefix="agda2antt-values-") as scratch:
        subprocess.run(
            [
                os.path.abspath(options.agda2antt),
                "sample",
                "--first-order",
                "--names",
                names,
            ]
            + [
                "--library",
                os.path.abspath(options.library),
                "--work",
                os.path.join(scratch, "work"),
            ]
            + [
                "--out",
                os.path.join(scratch, "VALUES.json"),
                "--seconds",
                str(options.seconds),
                *dumps,
            ],
            check=True,
        )
        with open(os.path.join(scratch, "TERMS.json"), encoding="utf-8") as file:
            terms = json.load(file)
        with open(os.path.join(scratch, "VALUES.json"), encoding="utf-8") as file:
            agda = json.load(file)
        project = os.path.join(scratch, "project")
        shutil.copytree(options.project, project)
        antt = antt_values(
            os.path.abspath(options.antt), project, converted, terms, options.seconds
        )

    known = constructors(names, libraries)
    equal = 0
    for term in terms:
        (theirs, no_agda), (ours, no_antt) = (
            value(agda.get(term["id"]), known),
            value(antt.get(term["id"]), known),
        )
        if theirs is not None and theirs == ours:
            equal += 1
        elif theirs is not None and ours is not None:
            print(f"DIFFERENT: {term['agda']}: Agda {theirs}, antt {ours}")
        else:
            print(
                f"NO VALUE: {term['agda']}: Agda: {no_agda or theirs}; antt: {no_antt or ours}"
            )
    print(f"values: {equal} of {len(terms)} terms have Agda's value in antt")
    if len(terms) < options.at_least:
        print(f"values: fewer than the {options.at_least} terms asked for")
    sys.exit(0 if len(terms) >= options.at_least and equal == len(terms) else 1)


if __name__ == "__main__":
    main()
