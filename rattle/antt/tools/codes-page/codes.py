#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""The catalog of the codes of antt's findings: the pages under docs/elaborator/codes/, made from the sources.

A finding is a variant of an enum that the macro `shaped!` declares (crates/antt-elab/src/matter.rs;
docs/elaborator/messages-as-data.md). Each has a code, a doc comment and typed fields. This reads those
declarations as text, so it needs no build, and writes a page for each enum of findings (five for the largest: SPLIT),
a page for each file's types of fields, which the same macro declares, and README.md, which lists the pages.

    python3 tools/codes-page/codes.py --write    make the pages anew
    python3 tools/codes-page/codes.py --check    fail if the pages are not what --write would make (devloop.sh)
    python3 tools/codes-page/codes.py --cases    this tool's own small tests
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "crates/antt-elab/src"
PAGES = ROOT / "docs/elaborator/codes"
# The kinds with the most findings get a page for each span of the code's first letter, so that no page passes 20,000 characters.
# They are named, and no count chooses them: two changes could pass a count together, merge cleanly, and leave the pages stale.
SPLIT = ("Scope", "TypeMismatch")
SPANS = [("a", "c"), ("d", "l"), ("m", "n"), ("o", "s"), ("t", "z")]

# `pub enum Finding in Kind {`, or `pub enum Finding of a tactic {`
HEAD = re.compile(r"^pub enum (\w+) (?:in (\w+)|of a tactic) \{$")
# `Variant = "its-code"`, then `of KernelsKind` or `in Kind, Class`, then `{`, `{ fields },` or `,`
VARIANT = re.compile(
    r'^    (\w+) = "([a-z0-9-]+)"(?: of (\w+)| in (\w+), (\w+))?\s*(.*)$'
)


# `pub enum Name {`, `pub struct Name {` or `pub struct Name(pub Type);`: a type of fields
TYPE = re.compile(r"^pub (?:(enum|struct) (\w+) \{|struct (\w+)\(pub (.+)\);)$")
# a call of the macro, at column 0
CALL = re.compile(r"^(?:\w+::)*shaped! ?[{(]")
# `Form`, then `{`, `{ fields },` or `,`
FORM = re.compile(r"^    (\w+)\s*(.*)$")
# `impl Datum for Name {` in matter.rs: what a field's type may name beside the types that `shaped!` declares
BASIC = re.compile(r"^impl(?:<T: Datum>)? Datum for (?:\w+::)*(\w+)(?:<T>)? \{$", re.M)


def split_fields(text):
    """`a: T, b: Vec<(U, V)>` at its commas outside brackets."""
    out, depth, part = [], 0, ""
    for c in text:
        depth += c in "<(["
        depth -= c in ">)]"
        if c == "," and depth == 0:
            out.append(part)
            part = ""
        else:
            part += c
    out.append(part)
    return [p.strip() for p in out if p.strip()]


FIELD = re.compile(r"^(\w+): (\S.*)$")


def field(text, about, where):
    """`name: Type` as (name, type, doc). It stops at anything else: a comment, or a type that goes on in the next line."""
    f = FIELD.match(text)
    balanced = f and all(
        f.group(2).count(a) == f.group(2).count(b) for a, b in ("<>", "()", "[]")
    )
    if not balanced or any(sign in text for sign in ("//", "/*", "{", "}")):
        raise SystemExit(
            f"codes.py: {where}: I cannot read this as a field, `name: Type` on one line: {text!r}"
        )
    return (f.group(1), f.group(2), about)


def fields_after(lines, i, rest, file, name):
    """The fields of the variant `name`, whose line is `lines[i]` and ends in `rest`; and the line at which the variant ends."""
    fields = []
    if rest.startswith("{") and rest.rstrip(",").endswith("}"):
        inside = rest.rstrip(",")[1:-1]
        fields = [field(f, "", f"{file}:{i + 1}") for f in split_fields(inside)]
    elif rest == "{":
        i, about = i + 1, []
        while i == len(lines) or lines[i].strip() not in ("},", "}"):
            if i + 1 >= len(lines):
                raise SystemExit(
                    f"codes.py: {file}: the file ends among the fields of {name}"
                )
            f = lines[i].strip()
            if f.startswith("///") and not f.startswith("////"):
                about.append(f[3:].strip())
            # (an attribute alone on its line; one with a field after it goes on to `field`, which stops at it)
            elif (f.startswith("#[") and f.endswith("]")) or f.startswith("//"):
                pass
            else:
                # (a doc comment is of the field that follows it, and of no other in that line)
                for one in split_fields(f):
                    fields.append(
                        field(
                            one.removeprefix("pub "), " ".join(about), f"{file}:{i + 1}"
                        )
                    )
                    about = []
            i += 1
    elif rest not in (",", ""):
        raise SystemExit(
            f"codes.py: {file}:{i + 1}: I cannot read the end of this line: nothing may follow the variant's comma or brace: {lines[i]!r}"
        )
    return fields, i


def findings(text, file="(text)"):
    """The enums of findings that `text` declares: (enum's name, kind or None, its doc, variants); a variant is
    (code, name, kind, class, doc, fields), a field (name, type, doc). A variant's kind is the error's kind for a tactic's
    finding, the kernel's own kind in the home `KernelRejected`, and else None: the enum's kind holds."""
    enums, lines, i = [], text.split("\n"), 0
    while i < len(lines):
        head = HEAD.match(lines[i])
        if not head:
            if re.search(r"\benum \w+ (in \w+|of a tactic)\b", lines[i]) and not lines[
                i
            ].lstrip().startswith("//"):
                raise SystemExit(
                    f"codes.py: {file}:{i + 1}: this looks like the head of an enum of findings, and I cannot read it. A head is "
                    f"`pub enum Name in Kind {{` or `pub enum Name of a tactic {{`, alone on its line, at column 0: {lines[i]!r}"
                )
            i += 1
            continue
        doc, _ = docs_over(lines, i)
        variants, said, i = [], [], i + 1
        while i < len(lines) and lines[i] != "}":
            line = lines[i]
            # (a doc comment however far it is indented: rustfmt does not reach into the macro's call)
            if line.strip().startswith("///") and not line.strip().startswith("////"):
                said.append(line.strip()[3:].strip())
                i += 1
                continue
            # (a plain comment or an empty line between variants is skipped)
            if not line.strip() or line.strip().startswith("//"):
                i += 1
                continue
            v = VARIANT.match(line)
            if not v:
                raise SystemExit(
                    f"codes.py: {file}:{i + 1}: I cannot read this line of an enum of findings. A variant is four spaces and "
                    f'Name = "its-code", then one of: {{ fields }}, {{ at the end of the line, or a comma. Nothing may follow it: {line!r}'
                )
            name, code, kernels, kind, klass, rest = v.groups()
            if not "".join(said):
                raise SystemExit(
                    f"codes.py: {file}:{i + 1}: I find no doc comment over this variant, and its row is made of one: {line!r}"
                )
            fields, i = fields_after(lines, i, rest, file, name)
            variants.append(
                (code, name, kind or kernels, klass, " ".join(said), fields)
            )
            said, i = [], i + 1
        enums.append((head.group(1), head.group(2), doc, variants))
    return enums


def docs_over(lines, i):
    """The doc comment that stands over `lines[i]`, and the line before it."""
    j, doc = i - 1, []
    while j >= 0 and lines[j].startswith("///"):
        doc.insert(0, lines[j][3:].strip())
        j -= 1
    return " ".join(doc), (lines[j] if j >= 0 else "")


def hyphened(name):
    """`DoNotUnfold` as `do-not-unfold`: as `hyphened` in crates/antt-elab/src/report.rs, which writes a form's name so. (ASCII's capitals alone, as there.)"""
    return re.sub(
        r"[A-Z]", lambda c: c.group().lower(), re.sub(r"(?<!^)([A-Z])", r"-\1", name)
    )


def types(text, file="(text)"):
    """The types of fields that `text` declares by `shaped!`: (name, its doc, what it is). What it is: ("enum", forms), a form being
    (its name in the report, the variant's name, doc, fields); ("struct", fields); or ("newtype", the type that it holds)."""
    out, lines, i = [], text.split("\n"), 0
    while i < len(lines):
        if not CALL.match(lines[i]):
            i += 1
            continue
        i += 1
        while i < len(lines) and lines[i].startswith("///"):
            i += 1
        head = TYPE.match(lines[i]) if i < len(lines) else None
        doc, _ = docs_over(lines, i)
        if i < len(lines) and HEAD.match(lines[i]) and doc:
            continue
        if not head or not doc:
            raise SystemExit(
                f"codes.py: {file}:{i + 1}: I cannot read what this call of `shaped!` declares. After the line `shaped! {{` come a doc comment at column 0 and then, "
                f"alone on its line, `pub enum Name {{`, `pub struct Name {{`, `pub struct Name(pub Type);` or the head of an enum of findings: {(lines[i] if i < len(lines) else '')!r}"
            )
        sort, name, newtype, holds = head.groups()
        if newtype:
            out.append((newtype, doc, ("newtype", holds)))
        elif sort == "struct":
            fields, i = fields_after(lines, i, "{", file, name)
            out.append((name, doc, ("struct", fields)))
        else:
            forms, said, i = [], [], i + 1
            while i < len(lines) and lines[i] != "}":
                line = lines[i]
                if line.strip().startswith("///") and not line.strip().startswith(
                    "////"
                ):
                    said.append(line.strip()[3:].strip())
                elif line.strip() and not line.strip().startswith("//"):
                    form = FORM.match(line)
                    if not form or not "".join(said):
                        raise SystemExit(
                            f"codes.py: {file}:{i + 1}: I cannot read this line of the enum {name}. A form is a doc comment, then four spaces and "
                            f"its name, then one of: {{ fields }}, {{ at the end of the line, or a comma. Nothing may follow it: {line!r}"
                        )
                    fields, i = fields_after(
                        lines, i, form.group(2), file, form.group(1)
                    )
                    forms.append(
                        (hyphened(form.group(1)), form.group(1), " ".join(said), fields)
                    )
                    said = []
                i += 1
            out.append((name, doc, ("enum", forms)))
        i += 1
    return out


def not_told_of(type_text, known):
    """The first name in a field's type that is not among `known`, if there is one. (A path counts by its last name.)"""
    return next(
        (
            n
            for n in re.findall(r"[A-Za-z_]\w*", re.sub(r"\w+::", "", type_text))
            if n not in known
        ),
        None,
    )


def prose(text):
    """A doc comment as a paragraph: rustdoc's link brackets go."""
    return re.sub(r"\[(`[^`]*`)\]", r"\1", text)


def cell(text):
    """A doc comment as a cell of a table: as a paragraph, with each bar escaped."""
    return prose(text).replace("|", "\\|")


def named(where):
    """What a file's pages are named after: the file, or the folder of a tactic whose findings stand in its `told.rs`."""
    path = Path(where)
    return (path.parent.name if path.name == "told.rs" else path.stem).replace("_", "-")


def pages():
    """The pages, by their file names."""
    files = (
        [SRC / "matter.rs"]
        + sorted((SRC / "matter").glob("*.rs"))
        + sorted((SRC / "elab/forms").rglob("*.rs"))
    )
    # (No count stands on a page, for the reason at SPLIT.)
    homes, tactics, of_fields = [], [], []
    for path in files:
        if path.name == "tests.rs":
            continue
        where = path.relative_to(ROOT / "crates/antt-elab").as_posix()
        text = path.read_text(encoding="utf-8")
        for name, kind, doc, variants in findings(text, "crates/antt-elab/" + where):
            (homes if kind else tactics).append((kind, where, name, doc, variants))
        declared = types(text, "crates/antt-elab/" + where)
        if declared:
            of_fields.append((where, declared))
    made = "*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*"

    basic = sorted(set(BASIC.findall((SRC / "matter.rs").read_text(encoding="utf-8"))))
    known = set(basic) | {name for _, declared in of_fields for name, _, _ in declared}

    def all_told_of(type_texts, of, where):
        """It stops at a type that names what no page would tell of."""
        for t in type_texts:
            named = not_told_of(t, known)
            if named:
                raise SystemExit(
                    f"codes.py: crates/antt-elab/{where}: `{t}`, in {of}, names `{named}`, and I find no declaration of it. Declare it by `shaped!` in matter.rs, "
                    "matter/ or elab/forms/; or, if it is a basic datum, add `impl Datum for` it to matter.rs"
                )

    def held(fields, of, where):
        """The cell of a variant's fields."""
        all_told_of((t for _, t, _ in fields), of, where)
        return "; ".join(f"`{n}: {cell(t)}`" for n, t, _ in fields) or "none"

    def of_the_fields(fields):
        return "".join(
            f" `{n}`: {cell(d)}" + ("" if d.endswith((".", ".)")) else ".")
            for n, _, d in fields
            if d
        )

    def table(variants, of_a_tactic, where):
        head = (
            "| Code | Variant | "
            + ("Kind, class | " if of_a_tactic else "")
            + "What was found | Fields |"
        )
        rows = [head, "|---|---|" + ("---|" if of_a_tactic else "") + "---|---|"]
        for code, name, kind, klass, doc, fields in sorted(variants):
            mid = f"`{kind}`, `{klass}` | " if of_a_tactic else ""
            kernels = (
                "the kind that it holds"
                if kind == "ItsOwn"
                else f"the kernel's `{kind}`"
            )
            said = cell(doc) + (f" ({kernels})" if kind and not of_a_tactic else "")
            rows.append(
                f"| `{code}` | `{name}` | {mid}{said}{of_the_fields(fields)} | {held(fields, name, where)} |"
            )
        return rows

    out, by_kind, of_tactics = {}, [], []

    def put(page, where, text):
        if page in out:
            raise SystemExit(
                f"codes.py: crates/antt-elab/{where}: what it declares would be written over another file's page, {page}. A page of findings is named after their kind, "
                "or after the tactic's file; a page of types after the file: so one enum of findings for each kind, and no two files of one name"
            )
        out[page] = text

    for kind, where, name, doc, variants in sorted(homes):
        # (by the first letter of the code, so that a new row moves no other row to another page)
        spans = SPANS if kind in SPLIT else [("a", "z")]
        for first, last in spans:
            rows = [
                v
                for v in variants
                if first <= v[0][0] <= last or (first == "a" and v[0][0] < "a")
            ]
            if not rows:
                continue
            stem, codes = (
                (kind, "")
                if len(spans) == 1
                else (f"{kind}-{first}-{last}", f", codes from `{first}` to `{last}`")
            )
            head = [
                f"# The findings of the kind `{kind}`{codes}",
                "",
                made,
                "",
                f"Declared in `crates/antt-elab/{where}`. What the columns are: `README.md`.",
                "",
            ]
            put(f"{stem}.md", where, "\n".join(head + table(rows, False, where)) + "\n")
            by_kind.append(f"- [`{kind}`{codes}]({stem}.md)")
    for _, where, name, doc, variants in sorted(tactics, key=lambda t: t[1]):
        stem = "tactic-" + named(where)
        put(
            f"{stem}.md",
            where,
            "\n".join(
                [
                    f"# The findings of `crates/antt-elab/{where}`",
                    "",
                    made,
                    "",
                    prose(doc),
                    "What the columns are: `README.md`.",
                    "",
                ]
                + table(variants, True, where)
            )
            + "\n",
        )
        of_tactics.append(f"- [`{where}`]({stem}.md)")
    of_types = []
    for where, declared in sorted(of_fields):
        stem = "types-" + named(where)
        page = [
            f"# The types of fields that `crates/antt-elab/{where}` declares",
            "",
            made,
            "",
            "How to read them: `README.md`.",
        ]
        for name, doc, (sort, what) in sorted(declared):
            page += ["", f"## `{name}`", "", prose(doc), ""]
            if sort == "enum":
                page += [
                    "| Form | Variant | What it says | Fields |",
                    "|---|---|---|---|",
                ]
                page += [
                    f"| `{form}` | `{variant}` | {cell(said)}{of_the_fields(fields)} | {held(fields, name, where)} |"
                    for form, variant, said, fields in sorted(what)
                ]
            elif sort == "struct":
                all_told_of((t for _, t, _ in what), name, where)
                page += ["| Field | Type | What it is |", "|---|---|---|"]
                page += [f"| `{n}` | `{cell(t)}` | {cell(d)} |" for n, t, d in what]
            else:
                all_told_of([what], name, where)
                page += [f"It holds `{what}`, and the report writes it as that."]
        put(f"{stem}.md", where, "\n".join(page) + "\n")
        of_types.append(f"- [`{where}`]({stem}.md)")
    if "Added" not in known:
        raise SystemExit(
            "codes.py: README.md tells of the type `Added`, and no file declares it any more: mend that sentence in tools/codes-page/codes.py"
        )
    out["README.md"] = (
        "\n".join(
            [
                "# The codes of antt's findings",
                "",
                made,
                "",
                "An error from antt can carry a *finding*: a typed value that says what antt found. A finding is a variant of a Rust enum, with typed fields (`../messages-as-data.md`).",
                'A Rust caller has it from `Message::matter()`; `antt report` writes it under `"matter"` (`../s7-report-and-formatter.md`, 7.2).',
                "Each of antt's own findings has a **code**, which is unique and is never renamed.",
                "A plug-in's findings have codes of their own, and are not listed here.",
                "A refusal that is still made of words alone has no finding, and so no code.",
                "",
                "Each kind of error that has findings has a page, and the two largest have five, by the code's first letter. A page has a row for each finding: its code, the variant's name, what it means, and the fields that it holds.",
                'A field\'s type is as the source writes it; what the types are is told below, under "The types of the fields".',
                "To find a code, search this folder for it with its backticks: its row begins with it.",
                "",
                "## By the kind of the error",
                "",
            ]
            + by_kind
            + [
                "",
                "## Of tactics",
                "",
                "A tactic declares the enum of what its own code finds; `crates/antt-elab/src/matter/any_tactic.rs` has what antt finds of a call of any tactic.",
                "Each variant names the error's kind and a class, which a caller can go by without knowing the tactic.",
                'In the report such a finding\'s fields stand under `"found"`.',
                "",
            ]
            + of_tactics
            + [
                "",
                "## The types of the fields",
                "",
                "A field holds one of antt's basic data, or a value of a type that is declared by the same macro as the findings. `Box` changes nothing in the report, an `Option` that is empty is `null`, and a `Vec` is a list.",
                "The basic data: "
                + ", ".join(
                    f"`{b}`" for b in basic if b not in ("Box", "Option", "Vec")
                )
                + ". What each is: `../messages-as-data.md`, section 3; how the report writes it: `../s7-report-and-formatter.md`, 7.2.",
                "",
                "A declared type is an enum of *forms*, a struct, or a new name for another type.",
                "The report writes an enum's value as an object with `\"form\"`, the form's name, beside the form's fields; a struct's as an object of its fields.",
                "A form's name may still change, with a notice: it is not promised as a code is.",
                'What the report writes under `"added"`, beside a finding\'s fields, is a list of `Added`.',
                "",
                "A value does not name its type, and several enums have forms of one name. So to read a value, start from its finding's row, which names the field's type, and look that type up.",
                "To find a type, search this folder for `## ` and then its name in backticks: its section begins so.",
                "Where two types have one name, a field means the one that its own file declares.",
                "(This page lists no type by its name, so that two changes that each add a type can be merged.)",
                "",
                "Each file that declares types has a page:",
                "",
            ]
            + of_types
        )
        + "\n"
    )
    return out


def cases():
    text = """shaped! {
/// What is found.
pub enum Finding in Scope {
    /// One thing.
    /// And more of it.
    One = "one-thing" { a: Vec<(U, V)>, b: bool },
    /// Another.
    Two = "another" {
        /// about c
        c: Option<Box<T>>,
    },
    /// A third.
    Three = "a-third",
}
}
"""
    [(name, kind, doc, variants)] = findings(text)
    assert (name, kind, doc) == ("Finding", "Scope", "What is found."), (
        name,
        kind,
        doc,
    )
    assert variants[0] == (
        "one-thing",
        "One",
        None,
        None,
        "One thing. And more of it.",
        [("a", "Vec<(U, V)>", ""), ("b", "bool", "")],
    ), variants[0]
    assert variants[1][5] == [("c", "Option<Box<T>>", "about c")], variants[1]
    assert variants[2][5] == [], variants[2]
    tactic = 'pub enum Finding of a tactic {\n    /// It.\n    It = "t-it" in TacticRefused, NothingFound { goal: ShownTerm },\n}\n'
    [(_, kind, _, [v])] = findings(tactic)
    assert kind is None and v[2:4] == ("TacticRefused", "NothingFound"), v
    kernels = 'pub enum Finding in KernelRejected {\n    /// It.\n    It = "k-it" of LevelTooLarge,\n}\n'
    [(_, _, _, [v])] = findings(kernels)
    assert v[2] == "LevelTooLarge", v
    commented = 'pub enum Finding in Scope {\n    /// It.\n    It = "it" {\n        // a plain comment\n        a: T,\n    },\n}\n'
    [(_, _, _, [v])] = findings(commented)
    assert v[5] == [("a", "T", "")], v
    indented = 'pub enum Finding in Scope {\n  /// It,\n        /// however its doc is indented.\n    It = "it",\n}\n'
    [(_, _, _, [v])] = findings(indented)
    assert v[4] == "It, however its doc is indented.", v
    two = 'pub enum Finding in Scope {\n    /// It.\n    It = "it" {\n        /// of a alone\n        a: T, b: U,\n    },\n}\n'
    [(_, _, _, [v])] = findings(two)
    assert v[5] == [("a", "T", "of a alone"), ("b", "U", "")], v
    try:
        findings('pub enum Finding in Scope {\n    It = "it",\n}\n')
    except SystemExit as stop:
        assert "I find no doc comment" in str(stop), stop
    else:
        raise AssertionError("read a variant with no doc comment without a word")
    for text, stops in (
        ("pub enum Finding in Scope { // why\n}\n", "looks like the head"),
        (
            'pub enum Finding in Scope {\n    /// It.\n    It = "it" {\n        a: T,',
            "the file ends among the fields",
        ),
    ):
        try:
            findings(text)
        except SystemExit as stop:
            assert stops in str(stop), stop
        else:
            raise AssertionError(f"read without a word: {text!r}")
    for bad in (
        "a: T, // boxed",
        "a: T /* x */,",
        "a:",
        "a: Box<",
        "note",
        "a: T },",
        "#[allow(dead_code)] a: T,",
    ):
        try:
            findings(
                'pub enum Finding in Scope {\n    /// It.\n    It = "it" {\n        '
                + bad
                + "\n    },\n}\n"
            )
        except SystemExit as stop:
            assert "I cannot read this as a field" in str(stop), stop
        else:
            raise AssertionError(f"read without a word: {bad!r}")
    declared = """antt_elab::shaped! {
/// Why.
pub enum Why {
    /// One way.
    OneWay { a: Box<T> },
    /// Another.
    AnotherOfThem,
}
}

shaped! {
/// Where.
pub struct Where {
    /// the line
    pub line: usize,
    pub of: Why,
}
}

shaped! {
/// A name.
pub struct Name(pub NamedItem);
}

/// Not the macro's.
pub enum Other {
    It,
}
"""
    [why, where, name] = types(declared)
    assert why == (
        "Why",
        "Why.",
        (
            "enum",
            [
                ("one-way", "OneWay", "One way.", [("a", "Box<T>", "")]),
                ("another-of-them", "AnotherOfThem", "Another.", []),
            ],
        ),
    ), why
    assert where == (
        "Where",
        "Where.",
        ("struct", [("line", "usize", "the line"), ("of", "Why", "")]),
    ), where
    assert name == ("Name", "A name.", ("newtype", "NamedItem")), name
    try:
        types("shaped! {\n/// Why.\npub enum Why {\n    OneWay,\n}\n}\n")
    except SystemExit as stop:
        assert "I cannot read this line of the enum Why" in str(stop), stop
    else:
        raise AssertionError("read a form with no doc comment without a word")
    for text, stops in (
        (
            "shaped! {\n/// Why.\npub enum Why { // why\n    /// One.\n    One,\n}\n}\n",
            "what this call of `shaped!` declares",
        ),
        (
            "shaped! {\npub struct Name(pub NamedItem);\n}\n",
            "what this call of `shaped!` declares",
        ),
        ("shaped! {\n/// Where.\npub struct Where {", "the file ends among the fields"),
    ):
        try:
            types(text)
        except SystemExit as stop:
            assert stops in str(stop), stop
        else:
            raise AssertionError(f"read without a word: {text!r}")
    assert (
        types("shaped! {\n/// What is found.\npub enum Finding in Scope {\n}\n}\n")
        == []
    )
    assert (
        hyphened("ATrialBoreTheHintOut") == "a-trial-bore-the-hint-out"
        and hyphened("ÉA") == "É-a"
    )
    assert (
        not_told_of(
            "Option<Box<crate::matter::parse::Note>>", {"Option", "Box", "Note"}
        )
        is None
    )
    assert not_told_of("Vec<(Why, Whence)>", {"Vec", "Why"}) == "Whence"
    assert BASIC.findall(
        "impl Datum for crate::token::Rw {\nimpl<T: Datum> Datum for Vec<T> {\n"
    ) == ["Rw", "Vec"]
    # (README.md grows a line only with a new page: a list there that grew with every type made two changes collide)
    made = pages()
    listed = [line for line in made["README.md"].splitlines() if line.startswith("- ")]
    linked = [re.fullmatch(r"- \[.*\]\(([\w-]+\.md)\)", line) for line in listed]
    assert all(linked) and sorted(link.group(1) for link in linked) == sorted(
        set(made) - {"README.md"}
    ), listed
    print("codes.py: 29 cases pass")


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) == 2 else ""
    if mode == "--write":
        PAGES.mkdir(exist_ok=True)
        wanted = pages()
        for old in PAGES.glob("*.md"):
            if old.name not in wanted:
                old.unlink()
        for name, text in wanted.items():
            (PAGES / name).write_text(text, encoding="utf-8")
    elif mode == "--check":
        wanted = pages()
        found = (
            {p.name: p.read_text(encoding="utf-8") for p in PAGES.glob("*.md")}
            if PAGES.is_dir()
            else {}
        )
        stale = sorted(
            n for n in wanted.keys() | found.keys() if wanted.get(n) != found.get(n)
        )
        if stale:
            raise SystemExit(
                "docs/elaborator/codes/ is not what the sources declare ("
                + ", ".join(stale)
                + "). Make it anew: python3 tools/codes-page/codes.py --write"
            )
        print("codes.py: docs/elaborator/codes/ is what the sources declare")
    elif mode == "--cases":
        cases()
    else:
        raise SystemExit(__doc__)
