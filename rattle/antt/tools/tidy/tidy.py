#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Tidies antt files without changing what antt's kernel checks.

Drops needless brackets, writes much-used constructors without their type, gives each module one
list of names and runs `antt fmt`. A file whose kernel terms would change is left as it was, and so
is one with a block comment. Only the named files are checked again, so name a module's children with it.
TODO: remove this tool when antt tidies by itself.

Usage: tidy.py --self-test
       tidy.py [--root DIR] [--order NAMES] [--last NAME] [--values MODULE] FILE.antt...
  --root    the folder that holds the projects being tidied (default: the current one)
  --order   libraries, then folders, in the order their imports should come
  --last    a folder whose imports come after the others
  --values  a module whose definitions of its own type are treated as constructors
ANTT names the program. The status is 1 if a file was left as it was.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.dont_write_bytecode = True  # nothing is written into the tree that holds this tool
try:
    from ..antt_lines import turned
except ImportError:  # run by its path
    from antt_lines import turned

options = argparse.ArgumentParser(usage=__doc__)
options.add_argument("--root", type=Path, default=Path())
options.add_argument("--order", default="")
options.add_argument("--last")
options.add_argument("--values", default="")
options.add_argument("--self-test", action="store_true")
options.add_argument("files", nargs="*", type=Path)
OPTIONS = options.parse_args()
PROJECTS = (
    {
        f.parent: json.loads(f.read_text())
        for f in OPTIONS.root.resolve().rglob("antt-project.json")
    }
    if OPTIONS.files
    else {}
)
LIBRARIES = {
    p["name"]: folder / p.get("src", "src")
    for folder, p in PROJECTS.items()
    if "name" in p
}
ORDER = OPTIONS.order.split()
VALUES, VALUE = OPTIONS.values, OPTIONS.values.rpartition(".")[2]
ANTT_DECL = re.compile(
    r"(\s*)((?:instance |unfoldable |abbrev )*)pub (?:(data|record) )?(\S+)"
)
USE = re.compile(
    r"^(?:use|from) (\S+?)"
    r"(?:\.\{([^{}]*)\}| use(?!\S)((?:(?! --).|\n(?= ))*)|( as \S+))?\n(?! )",
    re.M,
)
# a line that brings nothing once its unused names are cut out
EMPTIED = re.compile(
    r"^( *)(?:use (.*\{\s*\})?|from\s(?:(?!--| [:=] ).|\n(?=\1 ))*? use *(?:\n +)*)\n(?!\1 +\S)",
    re.M,
)
NAME = r"[^\s(){}⦃⦄.;,«»]"
# Bare, these would be read as the library's.
LIBRARY = set(
    "none some zero suc true false inl inr yes no refl tt id min max pure".split()
)
MANY = 3


@dataclass
class Decl:
    kind: str
    name: str
    members: list = field(default_factory=list)
    text: str = ""


def antt_decls(file):
    decls, inside = [], None
    for line in re.sub(r"--.*", "", file.read_text()).splitlines():
        indent = len(line) - len(line.lstrip())
        if inside is not None and line.strip() and indent <= inside:
            inside = None
        if decls and not ANTT_DECL.match(line) or inside is not None:
            decls[-1].text += line + "\n"
        if inside is not None:
            f = re.match(r"(?:pub )?([^:(){}→]+?) :(\s|$)", line.strip())
            if f and indent == inside + 2:
                decls[-1].members += f[1].replace("«", "").replace("»", "").split()
            continue
        m = ANTT_DECL.match(line)
        if (
            m
            and m[4] not in ("use", "mod", "pure")
            and not re.match(r"from\s+[^\s:{]", line[m.start(4) :])
            and "instance" not in m[2]
            and "◌" not in m[4]
        ):
            decls.append(Decl(m[3] or "def", m[4].strip("«»"), text=line + "\n"))
            inside = indent if m[3] else None
    return decls


def source(module):
    name, _, rest = module.partition(".")
    library = LIBRARIES.get(name)
    file = library and library / (rest.replace(".", "/") + ".antt")
    return file if file and file.exists() else None


def blank(text):
    """The text with its comments replaced by spaces."""
    return re.sub(r"--.*", lambda m: " " * len(m[0]), text)


def has_a_block_comment(text):
    return "{-" in re.findall(r'"(?:\\.|[^"\\\n])*"|--.*|\{-', text)


def closing(code, at):
    depth = 0
    for i in range(at, len(code)):
        depth += (code[i] == "(") - (code[i] == ")")
        if not depth:
            return i
    return None


def indent(code, at):
    return len(re.match(" *", code[code.rfind("\n", 0, at) + 1 :])[0])


def ends(code, start, end):
    """Whether nothing of the same term follows the bracket from start to end."""
    inner = code[start + 1 : end]
    while inner != (inner := re.sub(r"\([^()]*\)", "", inner)):
        pass
    after = re.match(r"\s*(\S*)", code[end + 1 :])
    depth = indent(code, start)
    outer = re.findall(rf"^ {{0,{depth - 1}}}\S.*", code[:start], re.M) if depth else []
    in_block = not outer or re.search(r"\b(do|where) *$", outer[-1])
    below = indent(code, end + 1 + after.start(1)) < depth + bool(in_block)
    starts = re.fullmatch(r"(?!then$|else$|in$)\w.*|[|\]]|", after[1])
    return "," not in inner and (
        after[0].startswith(")") or "\n" in after[0] and below and starts
    )


def outside_comments(pattern, new, text):
    """Replaces each match in the code that spans no comment, unless `new` gives None."""
    code = blank(text)
    for m in reversed(list(re.finditer(pattern, code))):
        to = new(m, code)
        if to is not None and text[m.start() : m.end()] == m[0]:
            text = text[: m.start()] + to + text[m.end() :]
    return text


def brackets(text):
    text = outside_comments(r"(?<= )\(hlevel\)", lambda m, _: "hlevel", text)
    text = outside_comments(r"(?<=[})])\s+→ (?=[({][^():{}]+ : )", telescope, text)
    sorts = r"\{([^{}:]+) : Type 0\}\s+\{(?=[^{}:]+ : Type 0\})"
    while text != (text := outside_comments(sorts, lambda m, _: f"{{{m[1]} ", text)):
        pass
    code, drop = blank(text), set()
    for m in re.finditer(r"(?<=\s)\((?=do\b|λ )", code):
        end = closing(code, m.start())
        drop |= {m.start(), end} if end and ends(code, m.start(), end) else set()
    return "".join(c for i, c in enumerate(text) if i not in drop)


def telescope(m, code):
    """Drops the arrow between two named arguments."""
    depth, i = 0, m.start()
    while i and (i == m.start() or depth):
        i -= 1
        depth += (code[i] in ")}") - (code[i] in "({")
    named = re.match(r"[({][^():{}]+ : ", code[i:])
    end = closing(code.replace("{", "(").replace("}", ")"), m.end())
    binder = end and re.match(r"\s+[→({]", code[end + 1 :])
    paired = re.search(r"×\s*$", code[:i])
    return " " if named and binder and not paired else None


def word(name):
    return rf"(?<!{NAME})(?<!\.){re.escape(name)}(?!{NAME})"


def constructors(uses):
    """For each type brought in, the path that its constructors are brought from, and their names."""
    out = {}
    for module, items in uses.items():
        for d in antt_decls(source(module)) if source(module) else []:
            if d.kind == "data" and d.name in items:
                out[d.name] = (f"{module}.{d.name}", d.members)
    if (VALUES, "") in uses[""]:
        names = [d.name for d in antt_decls(source(VALUES)) if f": {VALUE}\n" in d.text]
        out[VALUE] = (VALUES, names)
    return out


def unqualify(body, uses, overload):
    """Rewrites `T.c` to `c`, and adds `c` to the names brought in."""
    owners = constructors(uses)
    code = re.sub(
        rf"(?<=[{{;])\s*(?:{NAME}|[.«»])+ =|^ +pub {NAME}+ :",
        "",
        blank(body),
        flags=re.M,
    )
    found = re.findall(rf"(?<!{NAME})(?<!\.)({NAME}+)\.({NAME}+)", code)
    found = [(t, c) for t, c in found if c in owners.get(t, ("", ""))[1]]
    bare = {
        c for path, items in uses.items() if path and not source(path) for c in items
    }
    chosen = set()
    for t, (home, members) in owners.items():
        known = set(uses.get(home, [])) & set(members)
        used = {c for owner, c in found if owner == t}
        taken = {c for c in used - known if re.search(word(c), code)}
        free = used - LIBRARY - (taken - bare if overload and t != VALUE else taken)
        most = free == used or len(free) >= max(6, 0.75 * len(used))
        if known or most and MANY <= sum(x == t for x, _ in found):
            chosen |= {(t, c) for c in free}
    for t, c in sorted(chosen):
        shared = {x for x, y in chosen if y == c} - {t, VALUE}
        if shared and (not overload or t == VALUE):
            continue
        body = re.sub(rf"(--.*)|{word(f'{t}.{c}')}", lambda m, c=c: m[1] or c, body)
        home, members = owners[t]
        items = dict.fromkeys(uses.get(home, []) + [c])
        uses[home] = sorted(
            items, key=lambda c, order=members: order.index(c) if c in order else -1
        )
    return body


def place(path):
    parts = path.split(".")
    ours = parts[0] in LIBRARIES
    folder = ORDER.index(parts[1]) if parts[1:] and parts[1] in ORDER else len(ORDER)
    return (
        (ours, parts[0] not in ORDER, OPTIONS.last in parts, folder, parts)
        if ours
        else (ours,)
    )


def read_uses(text):
    """The names brought from each path, and under "" the modules."""
    uses = {"": []}
    for path, braced, listed, alias in USE.findall(text):
        items = re.sub(r"(?<![^\s,])\*(?![^\s,])", "«*»", braced) + listed
        if listed.split()[:1] == ["*"]:
            path, items, alias = path + ".*", "", listed.strip()[1:]
        names = filter(None, map(str.strip, items.split(",")))
        uses.setdefault(path * (items != ""), []).extend(
            names if items else [(path, alias)]
        )
    return uses


def needed(path, item, code):
    """antt does not report an unused type if a module has its name or its constructors are used."""
    if not source(path) or not item[0].isupper() or " as " in item:
        return True
    members = [m for d in antt_decls(source(path)) if d.name == item for m in d.members]
    module = r"(?!\.)" * (path.split(".")[-1] == item)
    return re.search(word(item) + module, code) or any(
        re.search(word(f"{item}.{m}"), code) for m in members
    )


def takers(file):
    """The code of the files below a module that name it other than on the way to a file below."""
    folder = file.parent if file.stem == "Lib" else file.with_suffix("")
    below = [f for f in folder.rglob("*.antt") if f != file]
    name = next((n for n, f in LIBRARIES.items() if f == folder), folder.name)
    inner = "|".join(
        {re.escape(f.relative_to(folder).with_suffix("").parts[0]) for f in below}
    )
    names = rf"(?<!{NAME}){re.escape(name)}(?!{NAME})(?!\.({inner})(?!{NAME}))"
    return [code for f in below if re.search(names, code := blank(f.read_text()))]


def written(path, items):
    return f"from {path} use {', '.join(items)}\n"


def tidied(text, overload, below=()):
    start = USE.search(text)
    if not start:
        return brackets(text)
    uses = read_uses(text)
    body = unqualify(brackets(USE.sub("", text[start.start() :])), uses, overload)
    lines = [
        (path, written(path[:-2], ["*" + alias]))
        if path.endswith(".*")
        else (path, f"use {path}{alias}\n")
        for path, alias in uses.pop("")
    ]
    for path, items in uses.items():
        items = [
            i
            for i in items
            if needed(path, i, blank(body))
            or any(i in re.findall(NAME + "+", code) for code in below)
        ]
        lines += [(path, written(path, items))] * bool(items)
    lines.sort(key=lambda line: place(line[0]))
    return text[: start.start()] + "".join(line for _, line in lines) + body


def antt(command, file):
    program = os.environ.get("ANTT", "antt")
    return subprocess.run(
        [program, command, file.name], capture_output=True, text=True, cwd=file.parent
    )


def reports(files):
    for folder in LIBRARIES.values():
        if sum(f.is_relative_to(folder) for f in files) > 1:
            antt("check", folder)  # fills the cache
    with ThreadPoolExecutor(8) as pool:
        return list(pool.map(lambda f: json.loads(antt("report", f).stdout), files))


def kernels(files):
    return {
        file: {d["name"]: d["kernel"] for d in report["declarations"]}
        | {"the verdict": report["verdict"]}
        for file, report in zip(files, reports(files), strict=True)
    }


def prune(file, report):
    text = file.read_bytes()
    for start, end in sorted((u["bytes"] for u in report["unused_use"]), reverse=True):
        text = text[:start] + text[end:].removeprefix(b",")
    file.write_text(EMPTIED.sub("", text.decode()))


def tidy(files, old, overload):
    """The files that are put back, each with the declarations that would have changed."""
    before = {f: f.read_text() for f in files}
    changed = dict.fromkeys(files)
    try:
        for file in files:
            antt("fmt", file)
            file.write_text(tidied(file.read_text(), overload, takers(file)))
        for file, report in zip(files, reports(files), strict=True):
            prune(file, report)
            antt("fmt", file)
        changed = {
            file: [n for n in old[file] if old[file][n] != new.get(n)]
            for file, new in kernels(files).items()
            if new != old[file]
        }
    finally:
        for file in changed:
            file.write_text(before[file])
    return changed


def run(files):
    """Whether every file was tidied."""
    old = kernels(files)
    for file in files:
        if not old[file]["the verdict"].startswith("accepted"):
            print(f"{file} is left as it was: antt does not accept it")
            del old[file]
        elif has_a_block_comment(file.read_text()):
            print(f"{file} is left as it was: write its {{- -}} comments with --")
            del old[file]
    done = len(old) == len(files)
    before = {f: f.read_text() for f in old}
    agree = False
    try:
        for file in tidy(list(old), old, True):  # a file it uses may be the cause
            if tidy([file], old, True):
                for names in tidy([file], old, False).values():
                    print(f"{file} is left as it was: tidying would change", *names)
                    done = False
        agree = kernels(list(old)) == old
    finally:
        if not agree:
            print("All files are left as they were: together they would change")
            for file, text in before.items():
                file.write_text(text)
    return done and agree


COLORS = "pub from M use a\npub data Color : Type 0 where\n  red green : Color\n"
EXAMPLES = [
    ("a = f x (λ y. g y)\n\nb = 0\n", "a = f x λ y. g y\n\nb = 0\n"),
    ("a = f (λ y. g y) x\n", "a = f (λ y. g y) x\n"),
    ("f : (a : A) → (b : B) → C\n", "f : (a : A) (b : B) → C\n"),
    ("f : {A : Type 0} {B : Type 0} → A\n", "f : {A B : Type 0} → A\n"),
    ("-- (a : A) → (b : B) → (\nx = 0\n", "-- (a : A) → (b : B) → (\nx = 0\n"),
    ("use L.A.{Color}\nx = 0\n", "x = 0\n"),
    ("use L.A.{Color, Shade}\nmod B\n", "use L.A.{Color}\nmod B\n"),
    ("use M.{a}\nuse M.{b}\nc = a b\n", "use M.{a, b}\nc = a b\n"),
    (
        "use L.A.{Color}\nx : Color\nx = f Color.green Color.red Color.red\n",
        "use L.A.{Color}\nuse L.A.Color.{red, green}\nx : Color\nx = f green red red\n",
    ),
    ("use L.A.{Color}\nx = Color.red\n", "use L.A.{Color}\nx = Color.red\n"),
    (
        "use L.A.{Color}\nx : Color\nx = record r { red.a = Color.red; b = Color.red; c = Color.red }\n",
        "use L.A.{Color}\nuse L.A.Color.{red}\nx : Color\nx = record r { red.a = red; b = red; c = red }\n",
    ),
    ("use L.A.{Color as C}\nx : C\n", "use L.A.{Color as C}\nx : C\n"),
    ("use M.{\n  a,\n  b,\n}\nuse N.*\nc = a\n", "use N.*\nuse M.{a, b}\nc = a\n"),
    ("use M.{a}  -- why\nuse (N t).{b}\n", "use M.{a}  -- why\nuse (N t).{b}\n"),
    ("use M.{* as s, a}\nc = s a\n", "from M use «*» as s, a\nc = s a\n"),
]
# what is left of lines whose unused names are cut out, and what stays of it
CUT = "use \nuse M.{\n}\nfrom M use \nfrom M t use\n    \nfrom N use\n    a\nfrom O use b\nuse \nfrom x = y  -- what we use\n"
STAYS = "from N use\n    a\nfrom O use b\nfrom x = y  -- what we use\n"


def self_test():
    with tempfile.TemporaryDirectory() as folder:
        LIBRARIES["L"] = Path(folder)
        Path(folder, "A.antt").write_text(COLORS)
        Path(folder, "P").mkdir()
        Path(folder, "P/B.antt").write_text("use L.P.{Color}\n")
        Path(folder, "P/C.antt").write_text("use L.P.B.{Shade}\n")
        below = takers(Path(folder, "P.antt"))
        results = [
            (a, b, tidied(a, True, below * ("mod" in a)))
            for old, b in EXAMPLES
            for a in (old, turned(old))
        ]
        names = " ".join(d.name for d in antt_decls(Path(folder, "A.antt")))
    results += [(CUT, STAYS, EMPTIED.sub("", CUT)), (COLORS, "Color", names)]
    blocks = ("{- use M -}", "{--\n--}", 'a = "--" {- b -}', "-- {-", 'a = "{-"')
    seen = "".join(str(int(has_a_block_comment(it))) for it in blocks)
    results += [(blocks, "11100", seen)]
    wrong = [(a, got) for a, b, got in results if turned(got) != turned(b)]
    for before, after in wrong:
        print(f"Unexpected result for:\n{before}It became:\n{after}")
    sys.exit(bool(wrong))


if __name__ == "__main__":
    if OPTIONS.self_test:
        self_test()
    sys.exit(
        not run(list(dict.fromkeys(f.parent.resolve() / f.name for f in OPTIONS.files)))
    )
