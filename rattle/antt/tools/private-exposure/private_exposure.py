#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Private names in public signatures — an audit of antt's hand-written surface sources (lib/src, port/seplogic/src,
port/collections/src; port/cubical/src is generated).

A declaration that is not marked `pub` is private: it cannot be named outside its module and the modules below it. But
nothing stops a PUBLIC declaration's
signature from mentioning one: the exported type then prints the private name module-qualified, unwritable by a
user (port/seplogic/README.md "How Lean is rendered", the Names bullet's sentence on file-private aliases), and when
the private name is an alias for an application of a shared definition (`P ∗ Q = Bi.sep ◌·◌ 𝓟 P Q`) or a law record
passed by hand (`𝓤 : IsUra M M-op ε`), a type that carries it makes the checker compare under the alias and then unfold
it.  This tool lists that exposure so it can be weighed; it changes
nothing and, unless --strict, never fails on what it finds.

For each .antt file under the given roots it finds the private names of the file (signatures without `pub`; a
`data` without it together with its constructors; a `record` without it together with its fields; a field without it of any
record) and every `pub` declaration of the
same file whose SIGNATURE mentions one — the `name : …` line and its more-indented continuation lines up to the
defining clause, never the body; also the telescopes of `mod _ (…)` section headers (which prefix every declaration in
the section: a header counts as public if some declaration of its section is) and of public `data`/`record` headers.  A binding occurrence `(x : A)` in a
signature is itself not a use (later uses of that x in the same signature still count), and a later section whose header
re-binds a private's spelling as a parameter shadows it for the section.  Uses that precede the private declaration are not counted (scope runs forward; such a
use names an earlier section's parameter of the same spelling).  Declarations inside `where` blocks are local and
skipped on both sides.  The other marks (`unfoldable`, `abbrev`) are read past.  Each mention is classified, positionally:
  applied  the private name heads an application (`Fr' p R P Q`) or is the operator of an infix/mixfix use (`P ∗ Q`);
  passed   it is an argument of something else (`le ◌·ᵒ◌ x y`, `IsUra M M-op M-one`), is projected from
           (`𝔅.base`), or is an operator's underscore form used as a value;
  alone    it stands by itself as a type or an index (`SProp`, `… → M`).
("Applied" is decided from the neighboring tokens — after an opener or one of the file's operator parts, and
followed by an operand — so it is a guess where an unknown operator is involved.)  A private name is "typed by a law
record" when its own type's result, after the last top-level arrow, is headed by Is… (other than the h-level
predicates IsProp / IsSet / IsContr / IsOfHLevel), …Laws, BiBase, BiClass, BiUpdate or Fintype: the instances the README's rendering notes
are about.  Line-based and heuristic (antt has no reusable parser for this): good for ranking and for watching the
trend, not a proof of absence.

usage: private_exposure.py ROOT… [--all] [--top N] [--tsv FILE] [--strict] [--quiet]
       private_exposure.py --self-test
  (default)   one row per module with a law-record-typed private name in a public signature, then the total
  --all       one row per module with any exposure
  --top N     also print the N private names mentioned by the most public signatures
  --tsv FILE  write one row per exposed private name
  --strict    exit 1 if any law-record-typed private name is exposed (default: exit 0 whatever is found)
  --quiet     print the total line only (no table, no --top list)
"""

import collections
import itertools
import os
import re
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
# (importing antt_words must leave no __pycache__ in the source tree)
sys.dont_write_bytecode = True
try:
    from ..antt_words import ANY_MARKS, LINE_COMMENT, RESERVED, SECTION
except ImportError:  # run by its path
    from antt_words import ANY_MARKS, LINE_COMMENT, RESERVED, SECTION

MARKS = "(" + ANY_MARKS + ")"  # what may stand in front of a declaration, `pub` last
DECL_RE = re.compile(
    r"^(\s*)"
    + MARKS
    + r"([^\s(){}:=]+(?:\s+[^\s(){}:=]+)*)(\s+\{[^}]*\})?\s*:(?:\s+(.*?))?\s*$"
)  # `a b : T` declares both
DATA_RE = re.compile(r"^(\s*)" + MARKS + r"(data|record)\s+([^\s(){}:=]+)")


def unmarked(marks):
    """Is `pub` missing among the marks that a declaration's line begins with?"""
    return "pub" not in marks.split()


RECORD_HEAD_RE = re.compile(r"^Is[A-Z]|Laws$|^BiBase$|^BiClass$|^BiUpdate$|^Fintype$")
HLEVEL_HEADS = {
    "IsProp",
    "IsSet",
    "IsContr",
    "IsOfHLevel",
}  # the prelude's h-level predicates match Is… but are not law records
OPENERS = {"(", "{", "[", "→", ":", ",", "×", "⊎", "≡", ".", "↔"}
CLOSERS = {")", "}", "]", "[", "→", ",", ":", "×", "⊎", "≡", "↔"}


def tokens(s):
    """A dotted word is its first name and the rest: '𝔅.base.sep' is '𝔅' and '.base.sep'."""
    return re.findall(
        r"[(){}\[\],]|[^\s(){}\[\],.]+(?=\.[^\s(){}\[\],.])|[^\s(){}\[\],]+", s
    )


def name_parts(name):
    """The tokens under which a (possibly mixfix) name appears when USED: '◌·ᵃ◌' -> ['·ᵃ'], '⟦◌⸴◌⟧◌' -> ['⟦', '⸴', '⟧']."""
    if "◌" in name:
        parts = [p for p in name.split("◌") if p]
        return parts or [name]
    return [name]


def uncomment(s):
    return LINE_COMMENT.sub(
        "", s
    ).rstrip()  # {- -} blocks and quoted texts are not handled


def op_shape(name):
    """'infix' (an operand precedes the first part: ◌+◌, ◌⁻¹), 'prefix' (nothing does: ⊖◌, ⟨upd⟩◌) or 'closed' (｛◌｝: parts at both ends, so no neighbor is checked)."""
    if name.startswith("◌"):
        return "infix"
    return "prefix" if name.endswith("◌") else "closed"


def collect_ops(text, ops):
    """Operator names on a line: the operators in play in the file."""
    for op in re.findall(r"[^\s(){}\[\],:]*◌[^\s(){}\[\],:]*", text):
        if op.strip("◌"):
            ops.add(op)


def parse_file(path):
    """Declarations and operator names of one file.

    Returns (decls, ops).  decls: (name, is_private, signature_text, line_no, kind, indent) for every non-local
    declaration — kind 'decl' for a signature, 'data'/'record' for a type declaration's header (its telescope as the
    signature), 'member' for a constructor (private when its data type is) or a field (private when its record is, or
    when it is not itself marked `pub`), 'module' for a section
    header's telescope (name '_'; private when every declaration of the section is).  ops: every operator name that
    appears outside where blocks, from which operator parts and their roles are derived.
    """
    lines = open(path, encoding="utf-8", errors="replace").read().split("\n")
    decls, ops = [], set()
    where_stack = []  # indents of open 'where' lines; anything indented past the top is a local item
    member_of = None  # (indent, is_private, 'data' or 'record') while inside a data/record declaration's block
    i = 0
    while i < len(lines):
        line = lines[i]
        text = uncomment(line)
        stripped = text.strip()
        if not stripped:
            i += 1
            continue
        indent = len(line) - len(line.lstrip())
        while where_stack and indent < where_stack[-1]:
            where_stack.pop()
        if member_of and indent <= member_of[0]:
            member_of = None
        if stripped == "where":
            where_stack.append(indent)
            i += 1
            continue
        if where_stack and indent > where_stack[-1]:
            i += 1
            continue
        if re.match(
            r"((unfoldable|abbrev)\s+)*mutual\s*$", stripped
        ):  # (`pub` stands on each member, never on the block)
            i += 1
            continue
        collect_ops(stripped, ops)
        if re.match(
            r"infix[lr]?\s+\d", stripped
        ):  # a fixity line (its names were collected above)
            i += 1
            continue
        if head := re.match(
            SECTION, stripped
        ):  # a section header: its telescope, up to 'where', is a signature
            tele, j = stripped, i
            while not re.search(r"\bwhere\s*$", tele) and j + 1 < len(lines):
                nxt = uncomment(lines[j + 1]).strip()
                j += 1
                if not nxt:
                    continue  # a comment-only or blank line inside the telescope
                if DECL_RE.match(nxt) or DATA_RE.match(nxt):
                    raise SystemExit(
                        f"private_exposure.py: {path}:{i + 1}: a '{head[0]}' header with no 'where' before the next declaration"
                    )
                collect_ops(nxt, ops)
                tele += " " + nxt
            tele = re.sub(r"\bwhere\s*$", "", tele[head.end() :].lstrip())
            decls.append(
                ("_", True, tele, i + 1, "module", indent)
            )  # (whether it is private is settled at the end)
            i = j + 1
            continue
        m = DATA_RE.match(text)
        if m:
            tele, j = text[m.end() :], i
            while not re.search(r"\bwhere\s*$", tele) and j + 1 < len(
                lines
            ):  # the header may run over several lines, 'where' last
                nxt = uncomment(lines[j + 1]).strip()
                if nxt and (
                    len(lines[j + 1]) - len(lines[j + 1].lstrip()) <= indent
                    or (DECL_RE.match(nxt) and nxt != "where")
                ):
                    break  # no 'where': an abstract header (or a layout this tool does not know)
                j += 1
                if nxt:
                    collect_ops(nxt, ops)
                    tele += " " + nxt
            tele = re.sub(r"\bwhere\s*$", "", tele)
            decls.append(
                (m.group(4), unmarked(m.group(2)), tele, i + 1, m.group(3), indent)
            )
            member_of = (indent, unmarked(m.group(2)), m.group(3))
            i = j + 1
            continue
        m = DECL_RE.match(text)
        if m and not (set(m.group(3).split()) & RESERVED):
            names, private, sig = (
                m.group(3).split(),
                unmarked(m.group(2)),
                (m.group(5) or ""),
            )
            name = names[0]
            kind = "decl"
            if member_of and indent > member_of[0]:
                kind, private = (
                    "member",
                    member_of[1] or (member_of[2] == "record" and private),
                )
            first_part = name_parts(name)[0]
            j = i + 1
            while j < len(lines):  # continuation lines of the signature
                nxt = lines[j]
                if not nxt.strip():
                    break
                if len(nxt) - len(nxt.lstrip()) <= indent:
                    break
                ns = uncomment(nxt).strip()
                if not ns:
                    j += 1
                    continue
                if DECL_RE.match(ns) or DATA_RE.match(ns):
                    break
                head = ns.split()[0]
                if "=" in ns and (
                    head == name or head == first_part or ns.startswith(name)
                ):
                    break  # the defining clause
                collect_ops(ns, ops)
                sig += " " + ns
                j += 1
            for name in names:
                decls.append((name, private, sig, i + 1, kind, indent))
            i = j
            continue
        if re.search(
            r"\bwhere\s*$", stripped
        ):  # a clause ending in `where`: its block's members (indented past it) are local
            where_stack.append(indent + 1)
        i += 1
    for n in range(
        len(decls) - 1, -1, -1
    ):  # (from the last, so that a section inside a section is settled first)
        name, _, sig, line_no, kind, indent = decls[n]
        if kind == "module":
            inside = itertools.takewhile(
                lambda d, indent=indent: d[5] > indent, decls[n + 1 :]
            )
            decls[n] = (name, all(d[1] for d in inside), sig, line_no, kind, indent)
    return decls, ops


class Ops:
    """Operator parts of a file: which tokens are parts, which close an operator (so an operand ends there), and the
    families of names sharing a first part (｛◌｝ / ｛◌،◌｝), so a use is credited to the name whose parts it spells."""

    def __init__(self, names):
        self.parts, self.closing, self.families = (
            set(),
            set(),
            collections.defaultdict(list),
        )
        for n in names:
            ps = name_parts(n)
            self.parts.update(ps)
            if not n.endswith("◌"):
                self.closing.add(
                    ps[-1]
                )  # last part of a postfix or closed operator: an operand ends with it
            self.families[ps[0]].append((n, ps))
        self.starts = {
            ps[0]
            for f in self.families.values()
            for n, ps in f
            if not n.startswith("◌")
        }  # first parts of prefix/closed operators: an operand may start with one

    def operand(self, tok):
        """Can an operand END with this token?"""
        if tok is None or tok in OPENERS or tok.endswith("."):
            return False
        return tok not in self.parts or tok in self.closing

    def opener(self, tok):
        """Does a new operand START after this token?"""
        return (
            tok is None
            or tok in OPENERS
            or tok.endswith(".")
            or (tok in self.parts and tok not in self.closing)
        )


def binder(toks, k):
    """Is toks[k] a binding occurrence — a name inside '(x y : A)' / '{x : A}' before the colon?"""
    j = k
    while j > 0 and toks[j - 1] not in "({":
        if toks[j - 1] in OPENERS or toks[j - 1] in ")}]":
            return False
        j -= 1
    if j == 0:
        return False
    n = k + 1
    while n < len(toks) and toks[n] not in OPENERS and toks[n] not in "()[]{}":
        n += 1
    return n < len(toks) and toks[n] == ":"


def mentions(toks, k, pname, parts, ops):
    """Does toks[k] begin a USE of the private name pname (parts = its operator parts)?"""
    tok = toks[k]
    if tok == pname:
        return not binder(toks, k)
    if "◌" not in pname or tok != parts[0]:
        return False
    prev = toks[k - 1] if k > 0 else None
    shape = op_shape(pname)
    if shape == "infix" and not ops.operand(prev):
        return False
    if shape == "prefix" and not ops.opener(prev):
        return False
    if len(parts) == 1:
        return True
    # multi-part: the parts that follow, up to this name's closing part at the same nesting of family parts, must
    # spell exactly this name (so ｛ a ، b ｝ is ｛◌،◌｝'s, not ｛◌｝'s)
    family = ops.families.get(parts[0], [(pname, parts)])
    fam_parts = {p for _, ps in family for p in ps[1:]}
    fam_closers = {ps[-1] for _, ps in family if len(ps) > 1}
    seq, depth = [], 0
    for t in toks[k + 1 :]:
        if t == parts[0]:
            depth += 1
        elif t in fam_parts:
            if depth and t in fam_closers:
                depth -= 1
                continue
            if not depth:
                seq.append(t)
                if t == parts[-1] and seq == parts[1:]:
                    return True
                if len(seq) >= len(parts) - 1:
                    return False
    return False


def classify(toks, k, pname, ops):
    tok = toks[k]
    if "◌" in pname:
        return "arg" if tok == pname else "head"
    prev = toks[k - 1] if k > 0 else None
    nxt = toks[k + 1] if k + 1 < len(toks) else None
    if nxt is not None and nxt.startswith("."):
        return "arg"  # projected from: 𝔅.base.sep P Q
    if ops.opener(prev):
        if (
            nxt is not None
            and nxt not in CLOSERS
            and (nxt not in ops.parts or nxt in ops.starts)
        ):
            return "head"
        return "atom"
    return "arg"


def result_head(sig, fallback):
    """Head symbol of a signature's result type: the first name after the last TOP-LEVEL arrow."""
    depth, last, ts = 0, -1, tokens(sig)
    for n, t in enumerate(ts):
        if t in "({[":
            depth += 1
        elif t in ")}]":
            depth -= 1
        elif t == "→" and depth == 0:
            last = n
    rest = [t for t in ts[last + 1 :] if t not in "(){}[],"]
    return rest[0].split(".")[-1] if rest else fallback


def is_record_typed(head):
    return bool(RECORD_HEAD_RE.search(head)) and head not in HLEVEL_HEADS


def shadowed_ranges(pname, publics):
    """Line ranges of later sections whose header re-binds pname as a parameter: inside them, pname is the parameter."""
    ranges = []
    for n, (qname, _, qsig, qline, qkind, qind) in enumerate(publics):
        if qkind != "module":
            continue
        toks = tokens(qsig)
        if any(t == pname and binder(toks, k) for k, t in enumerate(toks)):
            end = next((d[3] for d in publics[n + 1 :] if d[5] <= qind), 10**9)
            ranges.append((qline, end))
    return ranges


def audit_file(path):
    """Counts of private names, of public signatures and of public signatures naming a private, then the rows, for one file."""
    decls, names = parse_file(path)
    ops = Ops(names)
    privates = {
        d[0]: d for d in decls if d[1] and d[4] != "module"
    }  # one scope per file: a name is declared once (docs/elaborator/s3-scope-and-resolution.md)
    publics = [d for d in decls if not d[1]]
    rows, affected = [], set()
    for pname, (_, _, psig, pline, pkind, _) in privates.items():
        parts = name_parts(pname)
        shadows = shadowed_ranges(pname, publics)
        sigs, counts = set(), collections.Counter()
        for qname, _, qsig, qline, qkind, _ in publics:
            if qline < pline or any(a <= qline < b for a, b in shadows):
                continue  # scope runs forward; a re-binding section's parameter is not this name
            toks = tokens(qsig)
            hit = False
            for k in range(len(toks)):
                if mentions(toks, k, pname, parts, ops):
                    counts[classify(toks, k, pname, ops)] += 1
                    hit = True
            if hit:
                sigs.add(
                    (qline, qname if qkind != "module" else "mod _ :" + str(qline))
                )
        if sigs:
            affected |= sigs
            head = result_head(psig, pkind) if pkind == "decl" else pkind
            rows.append(
                {
                    "private": pname,
                    "line": pline,
                    "own_type_head": head,
                    "record_typed": is_record_typed(head),
                    "public_sigs": [q for _, q in sorted(sigs)],
                    "head": counts["head"],
                    "arg": counts["arg"],
                    "atom": counts["atom"],
                }
            )
    return len(privates), len(publics), len(affected), rows


LEGEND = (
    "per module: its private names · those named in some public signature · of which typed by a law record "
    "(Is…, …Laws, Bi…) · public signatures naming one / all · mentions applied · passed · alone"
)


def audit(roots, top=0, tsv=None, quiet=False, show_all=False):
    per_module, offenders = [], []
    for root in roots:
        for dirpath, _, files in os.walk(root):
            for f in sorted(files):
                if not f.endswith(".antt"):
                    continue
                path = os.path.join(dirpath, f)
                n_priv, n_pub, n_aff, rows = audit_file(path)
                rel = os.path.relpath(path)
                per_module.append((rel, n_priv, n_pub, n_aff, rows))
                offenders += [(rel, r) for r in rows]
    exposed = [m for m in per_module if m[4]]
    shown = (
        exposed
        if show_all
        else [m for m in exposed if any(r["record_typed"] for r in m[4])]
    )
    if not quiet and shown:
        w = max(len(m[0]) for m in shown)
        print(
            LEGEND
            + (
                ""
                if show_all
                else " — modules with a law-record-typed one only (--all: every module with any exposure)"
            )
        )
        print(
            f"{'module':{w}} {'private':>7} {'exposed':>7} {'law-rec':>7} {'signatures':>11} {'applied':>7} {'passed':>6} {'alone':>5}"
        )
        for rel, n_priv, n_pub, n_aff, rows in shown:
            rec = sum(r["record_typed"] for r in rows)
            print(
                f"{rel:{w}} {n_priv:>7} {len(rows):>7} {rec:>7} {str(n_aff) + '/' + str(n_pub):>11} "
                f"{sum(r['head'] for r in rows):>7} {sum(r['arg'] for r in rows):>6} {sum(r['atom'] for r in rows):>5}"
            )
    n_exposed = sum(len(m[4]) for m in per_module)
    n_rec = sum(r["record_typed"] for m in per_module for r in m[4])
    print(
        f"private-exposure: {len(per_module)} modules scanned, {len(exposed)} with exposure; "
        f"{n_exposed} private names appear in public signatures, {n_rec} of them typed by a law record (Is…, …Laws, Bi…); "
        f"mentions: applied {sum(r['head'] for _, r in offenders)}, passed {sum(r['arg'] for _, r in offenders)}, alone {sum(r['atom'] for _, r in offenders)}"
    )
    if top and not quiet:
        print(f"top {top} by public signatures:")
        for rel, r in sorted(offenders, key=lambda o: -len(o[1]["public_sigs"]))[:top]:
            flag = (
                " [law record: " + r["own_type_head"] + "]" if r["record_typed"] else ""
            )
            print(
                f"  {len(r['public_sigs']):>4}  {rel}:{r['line']}  {r['private']}{flag}"
            )
    if tsv:
        with open(tsv, "w", encoding="utf-8") as fh:
            fh.write(
                "module\tline\tprivate\town_type_head\tlaw_record_typed\tpublic_signatures\tapplied\tpassed\talone\tpublic_names\n"
            )
            for rel, r in offenders:
                fh.write(
                    f"{rel}\t{r['line']}\t{r['private']}\t{r['own_type_head']}\t{r['record_typed']}\t{len(r['public_sigs'])}\t"
                    f"{r['head']}\t{r['arg']}\t{r['atom']}\t{' '.join(r['public_sigs'])}\n"
                )
    return n_rec


def self_test():
    here = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fixtures")
    found = audit_file(os.path.join(here, "Exposing.antt"))
    _, n_pub, n_aff, exposing = found
    _, _, _, clean = audit_file(os.path.join(here, "Clean.antt"))
    text = open(os.path.join(here, "Exposing.antt"), encoding="utf-8").read()
    for word in ("mod _", "module _"):
        with tempfile.NamedTemporaryFile("w", encoding="utf-8") as respelled:
            respelled.write(re.sub(SECTION, word, text))
            respelled.flush()
            assert audit_file(respelled.name) == found, (
                f"fixtures/Exposing.antt: with its sections written '{word}' the findings differ"
            )
    got = {
        r["private"]: (
            r["head"],
            r["arg"],
            r["atom"],
            r["record_typed"],
            len(r["public_sigs"]),
        )
        for r in exposing
    }
    want = {
        "◌⊙◌": (1, 1, 0, False, 2),
        "𝓟": (0, 1, 0, True, 1),
        "Car": (0, 0, 5, False, 4),
        "pinned": (2, 0, 0, False, 2),
        "pinned-prop": (0, 2, 0, False, 1),
        "◌⊖◌": (2, 0, 0, False, 2),
        "two": (1, 0, 0, False, 1),
        "Tag": (0, 1, 1, False, 1),
        "tagged": (2, 0, 0, False, 1),
        "｛◌｝": (1, 0, 0, False, 1),
        "｛◌،◌｝": (1, 0, 0, False, 1),
        "⟪◌⟫◌": (1, 0, 0, False, 1),
    }
    assert got == want, f"fixtures/Exposing.antt:\n expected {want}\n got      {got}"
    assert (n_aff, n_pub) == (16, 25), (
        f"fixtures/Exposing.antt: expected 16 of 25 public signatures affected, got {n_aff} of {n_pub}"
    )
    assert clean == [], f"fixtures/Clean.antt: expected no exposure, got {clean}"
    print("private-exposure self-test: ok")


if __name__ == "__main__":
    args = sys.argv[1:]
    if "--self-test" in args:
        self_test()
        sys.exit(0)
    top, tsv, strict, quiet, show_all, roots = 0, None, False, False, False, []
    k = 0
    try:
        while k < len(args):
            a = args[k]
            if a == "--top":
                top = int(args[k + 1])
                k += 2
            elif a == "--tsv":
                tsv = args[k + 1]
                k += 2
            elif a == "--strict":
                strict = True
                k += 1
            elif a == "--quiet":
                quiet = True
                k += 1
            elif a == "--all":
                show_all = True
                k += 1
            else:
                roots.append(a)
                k += 1
    except (IndexError, ValueError):
        print(
            f"private_exposure.py: {a} needs a value ({'a number' if a == '--top' else 'a file'})",
            file=sys.stderr,
        )
        sys.exit(2)
    missing = [r for r in roots if not os.path.isdir(r)]
    if not roots or missing:
        print(
            __doc__
            if not roots
            else f"private_exposure.py: not a directory: {', '.join(missing)}",
            file=sys.stderr,
        )
        sys.exit(2)
    n_rec = audit(roots, top, tsv, quiet, show_all)
    sys.exit(1 if strict and n_rec else 0)
