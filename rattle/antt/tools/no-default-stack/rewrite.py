#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Rewrites Rust sources from the makers that took no stack budget, which are gone, to those that take one.

`Limits::DEFAULT`, `Globals::new()`, `CheckOptions::default()`, `check_file(src)` and antt-text's `Session::new()` meant
"no stack check": a caller who forgot the budget got a process that aborts on deep input. Their successors take a
`StackBudget`, and "none" has to be written out. This program makes the mechanical part of the move, on whatever files it
is given:

    tools/no-default-stack/rewrite.py [--check] FILE.rs|DIR ...     then: cargo fmt
    tools/no-default-stack/rewrite.py --cases                       its own cases alone (every run begins with them)

    Limits::DEFAULT.with_stack(s)                    Limits::on(s)
    Limits::DEFAULT.max_bytes, .max_steps            Limits::DEFAULT_MAX_BYTES, Limits::DEFAULT_MAX_STEPS
    Limits::DEFAULT, Limits::default()               Limits::on(StackBudget::UNLIMITED)
    Globals::new()                                   Globals::on(StackBudget::UNLIMITED)
    Session::new()                                   Session::on_stack(StackBudget::UNLIMITED)
    CheckOptions::default()                          CheckOptions::on(StackBudget::UNLIMITED)
    check_file(src)                                  check_file(src, StackBudget::UNLIMITED)
    CheckOptions { limits: l, x, ..Default::default() }      CheckOptions { x, ..CheckOptions::under(l) }
    CheckOptions { x, ..Default::default() }                 CheckOptions { x, ..CheckOptions::on(StackBudget::UNLIMITED) }

Where nothing was said it writes `StackBudget::UNLIMITED`, which keeps what the code did. In code that is not a test,
put the thread's real budget there by hand.

It rewrites the names in `//` comments too, for the sake of doc tests: read those changes. It takes every
`Session::new()` for antt-text's. It takes out a `use …::store::Limits;` that is left with no use. A `limits:` value
moves into `..under(…)`, which Rust evaluates after the other fields, and takes the comment before it along.

It leaves alone: strings and `/* */` comments; a `CheckOptions { … }` in a comment; one with `//` in the value of its
`limits` (it says where) or a comment after its `..Default::default()`; a `check_file(src)` in a comment; a method call `x.check_file(src)`;
`Globals::default()`, `Session::default()` and `<T as Default>::default()`; a `Default::default()` that is one of these
types by inference.

It is idempotent. --check writes nothing and exits 1 if it would. A file that it cannot read as Rust is named and left
as it is, and the exit status is 1.
"""

import os
import re
import sys

WITH_STACK = re.compile(r"(?<!\w)Limits::DEFAULT\s*\.with_stack\(")
FIELD = re.compile(r"(?<!\w)Limits::DEFAULT\s*\.(max_bytes|max_steps)\b")
DEFAULT = re.compile(r"(?<!\w)Limits::(?:DEFAULT\b(?!_)|default\(\))")
NEW = re.compile(r"(?<!\w)Globals::new\(\)")
NEW_AS_A_VALUE = re.compile(r"(?<!\w)((?:\w+::)*)Globals::new\b(?!\s*\()")
SESSION = re.compile(r"(?<!\w)Session::new\(\)")
OPTIONS = re.compile(r"(?<!\w)CheckOptions::default\(\)")
LITERAL = re.compile(r"(?<!\w)((?:\w+::)*)CheckOptions\s*\{")
LIMITS = re.compile(r"(\s*(?://[^\n]*\n\s*)*)limits\s*(?::(.*))?\Z", re.S)
REST = re.compile(
    r"\.\.\s*(?:Default::default\(\)|(?:\w+::)*CheckOptions::on\([\w:]*StackBudget::UNLIMITED\))(?=\s*$)"
)
IDLE = re.compile(r"^[ \t]*use (?:antt_terms|crate)::store::Limits;\n", re.M)
CHECK_FILE = re.compile(r"(?<![\w`.])(?<!fn )check_file\(")
UNDER_ON = re.compile(r"(?<!\w)CheckOptions::under\((?:\w+::)*Limits::on\(([^()]*)\)\)")
OPEN, CLOSE = "([{", ")]}"
STRING = re.compile(r'"(?:[^"\\]|\\.)*"', re.S)
RAW = re.compile(r'[bc]?r(#*)"')
CHAR = re.compile(r"'(?:\\.|[^\\'])'")
BLOCK = re.compile(r"/\*|\*/")
ANY = re.compile(r"Limits::|Globals::new|Session::new|CheckOptions|check_file")


def code(text, i=0, comments=False):
    """the places and characters of 'text' from 'i' on that stand in no string, character or /* */ comment, nor (unless 'comments') in a // comment"""
    while i < len(text):
        c = text[i]
        raw = (
            RAW.match(text, i)
            if c in "bcr" and not (i and (text[i - 1].isalnum() or text[i - 1] == "_"))
            else None
        )
        if raw:
            end = text.find('"' + raw.group(1), raw.end())
            if end < 0:
                raise ValueError("a raw string is not closed")
            i = end + 1 + len(raw.group(1))
        elif c == '"':
            string = STRING.match(text, i)
            if not string:
                raise ValueError("a string is not closed")
            i = string.end()
        elif c == "'" and CHAR.match(text, i):
            i = CHAR.match(text, i).end()
        elif text.startswith("//", i):
            end = text.find("\n", i) if "\n" in text[i:] else len(text)
            if comments:
                yield from ((j, text[j]) for j in range(i, end))
            i = end
        elif text.startswith("/*", i):
            depth, i = 1, i + 2
            while depth:
                mark = BLOCK.search(text, i)
                if not mark:
                    raise ValueError("a /* */ comment is not closed")
                depth += 1 if mark.group() == "/*" else -1
                i = mark.end()
        else:
            yield i, c
            i += 1


def outside_strings(text, change):
    """'text' with 'change' made to each stretch of it that stands in no string, character or /* */ comment"""
    out, start, to = [], 0, 0
    for i, _ in code(text, comments=True):
        if i != to:
            out += [change(text[start:to]), text[to:i]]
            start = i
        to = i + 1
    return "".join(out) + change(text[start:to]) + text[to:]


def fields(body):
    """the pieces of a struct literal's body, or of a call's arguments, between the commas that stand outside every bracket"""
    out, depth, start = [], 0, 0
    for i, c in code(body):
        depth += (c in OPEN) - (c in CLOSE)
        if c == "," and depth == 0:
            out.append(body[start:i])
            start = i + 1
    return out + [body[start:]]


def closes(text, i):
    """where the bracket closes that was opened just before 'i'"""
    depth = 1
    for j, c in code(text, i):
        depth += (c in OPEN) - (c in CLOSE)
        if depth == 0:
            return j
    raise ValueError("a bracket is not closed")


def options_literals(text, none, left):
    """'text' with each `CheckOptions { … }` that ends in a default rewritten; the line of each that is left alone goes to 'left'"""
    if not LITERAL.search(text):
        return text
    in_code = {i for i, _ in code(text)}
    out, at = [], 0
    for m in LITERAL.finditer(text):
        if m.start() < at or m.start() not in in_code:
            continue
        i = closes(text, m.end())
        parts = fields(text[m.end() : i])
        if not REST.search(parts[-1]):
            continue
        rest = f"{m.group(1)}CheckOptions::on({none})"
        given = [(k, f) for k, f in enumerate(map(LIMITS.match, parts[:-1])) if f]
        if given:
            k, f = given[0]
            if "//" in (f.group(2) or ""):
                left.append(text.count("\n", 0, m.start()) + 1)
                continue
            # (a comment before the field goes with its value)
            comment = f.group(1) if f.group(1).strip() else ""
            rest = f"{m.group(1)}CheckOptions::under({comment}{(f.group(2) or 'limits').strip()})"
            del parts[k]
        if not "".join(parts[:-1]).strip():
            # (nothing is left but the rest: it is the value)
            out.append(text[at : m.start()] + rest)
            at = i + 1
            continue
        parts[-1] = REST.sub(lambda _, rest=rest: ".." + rest, parts[-1])
        out.append(text[at : m.end()] + ",".join(parts))
        at = i
    return "".join(out) + text[at:]


def check_file_calls(text, none):
    """'text' with 'none' for the second argument of each call of `check_file` that has one argument"""
    if not CHECK_FILE.search(text):
        return text
    in_code = {i for i, _ in code(text)}
    out, at = [], 0
    for m in CHECK_FILE.finditer(text):
        if m.start() < at or m.start() not in in_code:
            continue
        i = closes(text, m.end())
        args = [a for a in fields(text[m.end() : i]) if a.strip()]
        if len(args) == 1:
            out.append(text[at : m.end()] + args[0].rstrip() + ", " + none)
            at = i
    return "".join(out) + text[at:]


def names(text, in_kernel, default):
    """'text', which holds no string, with each old name replaced by its successor"""
    text = WITH_STACK.sub("Limits::on(", text)
    out = []
    for line in text.split("\n"):
        # (a doc test is a crate of its own)
        doc = line.lstrip().startswith(("///", "//!"))
        none = (
            "crate" if in_kernel and not doc else "antt_terms"
        ) + "::StackBudget::UNLIMITED"
        line = FIELD.sub(lambda m: "Limits::DEFAULT_" + m.group(1).upper(), line)
        line = default.sub(f"Limits::on({none})", line)
        line = NEW.sub(f"Globals::on({none})", line)
        before, slashes, comment = line.partition("//")
        before = NEW_AS_A_VALUE.sub(
            lambda m, none=none: f"|| {m.group(1)}Globals::on({none})", before
        )
        line = SESSION.sub(f"Session::on_stack({none})", before + slashes + comment)
        line = OPTIONS.sub(f"CheckOptions::on({none})", line)
        out.append(line)
    return "\n".join(out)


def rewrite(path, text, left):
    if not ANY.search(text):
        return text
    in_kernel = "/antt-terms/src/" in os.path.abspath(path).replace(os.sep, "/")
    text = outside_strings(text, lambda stretch: names(stretch, in_kernel, DEFAULT))
    text = options_literals(text, "antt_terms::StackBudget::UNLIMITED", left)
    text = check_file_calls(text, "antt_terms::StackBudget::UNLIMITED")
    text = outside_strings(
        text, lambda stretch: UNDER_ON.sub(r"CheckOptions::on(\1)", stretch)
    )
    # (an import of `Limits` that nothing in the file uses any more)
    return IDLE.sub("", text) if len(re.findall(r"\bLimits\b", text)) == 1 else text


NONE = "antt_terms::StackBudget::UNLIMITED"
# A path, made-up Rust, and what it becomes (None: it stays as it is; 'unreadable': it is refused).
CASES = [
    (
        "/x/tests/a.rs",
        "let l = Limits::DEFAULT\n    .with_stack(s);",
        "let l = Limits::on(s);",
    ),
    (
        "/x/tests/a.rs",
        "f(Limits::DEFAULT.max_bytes, store::Limits::default())",
        f"f(Limits::DEFAULT_MAX_BYTES, store::Limits::on({NONE}))",
    ),
    (
        "/x/tests/a.rs",
        "f(Globals::new(), o.unwrap_or_else(k::Globals::new))",
        f"f(Globals::on({NONE}), o.unwrap_or_else(|| k::Globals::on({NONE})))",
    ),
    (
        "/x/tests/a.rs",
        "f(Session::new(), CheckOptions::default())",
        f"f(Session::on_stack({NONE}), CheckOptions::on({NONE}))",
    ),
    (
        "/x/antt-terms/src/a.rs",
        "/// let g = Globals::new();\nlet g = Globals::new(); // not Globals::new",
        f"/// let g = Globals::on({NONE});\nlet g = Globals::on(crate::StackBudget::UNLIMITED); // not Globals::new",
    ),
    (
        "/x/tests/a.rs",
        "f(StepLimits::DEFAULT, MyGlobals::new(), MyGlobals::new, ACheckOptions::default(), ASession::new())",
        None,
    ),
    (
        "/x/tests/a.rs",
        "f(Globals::default(), Session::default(), <Limits as Default>::default(), Default::default())",
        None,
    ),
    (
        "/x/tests/a.rs",
        "f(check_file(src), s::check_file(&g(a, b),\n), check_file(tree, rel))",
        f"f(check_file(src, {NONE}), s::check_file(&g(a, b), {NONE}), check_file(tree, rel))",
    ),
    (
        "/x/tests/a.rs",
        'pub fn check_file(src: &str) {} // check_file(src)\nf("check_file(src)", x.check_file(src))',
        None,
    ),
    (
        "/x/tests/a.rs",
        "CheckOptions { limits: l, x, ..Default::default() }",
        "CheckOptions { x, ..CheckOptions::under(l) }",
    ),
    (
        "/x/tests/a.rs",
        "s::CheckOptions { x, limits, ..Default::default() }",
        "s::CheckOptions { x, ..s::CheckOptions::under(limits) }",
    ),
    (
        "/x/tests/a.rs",
        "CheckOptions { x, ..CheckOptions::default() }",
        f"CheckOptions {{ x, ..CheckOptions::on({NONE}) }}",
    ),
    (
        "/x/tests/a.rs",
        "CheckOptions { limits, ..CheckOptions::default() }",
        "CheckOptions::under(limits)",
    ),
    (
        "/x/tests/a.rs",
        "CheckOptions {\n    limits: Limits::DEFAULT.with_stack(s),\n    ..Default::default()\n}",
        "CheckOptions::on(s)",
    ),
    ("/x/tests/a.rs", "CheckOptions { limits_of: l, ..other }", None),
    (
        "/x/tests/a.rs",
        "use antt_terms::store::Limits;\nf(CheckOptions { limits: Limits::DEFAULT.with_stack(s), ..Default::default() })",
        "f(CheckOptions::on(s))",
    ),
    (
        "/x/tests/a.rs",
        "use antt_terms::store::Limits;\nf(Limits::DEFAULT.with_stack(s))",
        "use antt_terms::store::Limits;\nf(Limits::on(s))",
    ),
    # (strings and comments)
    (
        "/x/tests/a.rs",
        'x.expect("by Globals::new, not \\" Limits::DEFAULT"); let c = \'"\'; f(r#"a " Session::new()"#, br"\\", "Globals::new()")',
        None,
    ),
    (
        "/x/tests/a.rs",
        'f("CheckOptions { x, ..Default::default() }", r"CheckOptions { y", "CheckOptions::under(Limits::on(s))")',
        None,
    ),
    (
        "/x/tests/a.rs",
        "// CheckOptions { limits, ..Default::default() } is no code\n/// CheckOptions {\n///     x,\nfn f() {}",
        None,
    ),
    (
        "/x/tests/a.rs",
        "/* don't say \"hi /* Globals::new() */ */ Globals::new()",
        f"/* don't say \"hi /* Globals::new() */ */ Globals::on({NONE})",
    ),
    (
        "/x/tests/a.rs",
        "CheckOptions {\n    // the budget: the thread's\n    limits: Limits::DEFAULT.with_stack(s),\n    ..Default::default()\n}",
        "CheckOptions::under(\n    // the budget: the thread's\n    Limits::on(s))",
    ),
    (
        "/x/tests/a.rs",
        "CheckOptions {\n    // keep: this\n    limits,\n    x,\n    ..Default::default()\n}",
        "CheckOptions {\n    x,\n    ..CheckOptions::under(\n    // keep: this\n    limits)\n}",
    ),
    (
        "/x/tests/a.rs",
        'CheckOptions { limits: of("http://x"), ..Default::default() }',
        None,
    ),
    ("/x/tests/a.rs", "CheckOptions { x, ..Default::default() // all else\n}", None),
    ("/x/tests/a.rs", 'f(Globals::new(), "never closed)', "unreadable"),
    ("/x/tests/a.rs", "f(CheckOptions { x, ..Default::default()", "unreadable"),
]


def cases():
    """how many of the program's own cases fail, each said"""
    bad = 0
    for path, src, want in CASES:
        want = src if want is None else want
        try:
            got = rewrite(path, src, [])
            again = rewrite(path, got, [])
        except ValueError:
            got = again = "unreadable"
        if (got, again) != (want, want):
            bad += 1
            print(
                f"no-default-stack: its own case fails, so the tool is wrong, not your files: {src!r} became {got!r}, and that {again!r}; expected {want!r}."
            )
    return bad


def main():
    args = sys.argv[1:]
    if cases():
        sys.exit(2)
    if args == ["--cases"]:
        return
    check = "--check" in args
    paths = [a for a in args if a != "--check"]
    if not paths:
        sys.exit(__doc__)
    files = []
    for p in paths:
        if os.path.isdir(p):
            files += [
                os.path.join(r, f)
                for r, ds, fs in os.walk(p)
                for f in fs
                if f.endswith(".rs") and "/target/" not in r + "/"
            ]
        else:
            files.append(p)
    changed = unread = 0
    for f in sorted(files):
        with open(f, encoding="utf-8") as h:
            old = h.read()
        left = []
        try:
            new = rewrite(f, old, left)
        except ValueError as e:
            unread += 1
            print(f"{f}: not rewritten: it does not read as Rust ({e})")
            continue
        for line in left:
            print(
                f"{f}:{line}: this CheckOptions is left alone, for the // in the value of its limits: move that value into ..CheckOptions::under(…) by hand"
            )
        if new != old:
            changed += 1
            if check:
                print(f)
            else:
                with open(f, "w", encoding="utf-8") as h:
                    h.write(new)
    print(
        f"no-default-stack: {changed} of {len(files)} files "
        + ("would change" if check else "rewritten")
        + (f"; {unread} not read" if unread else "")
    )
    sys.exit(1 if unread or (check and changed) else 0)


if __name__ == "__main__":
    main()
