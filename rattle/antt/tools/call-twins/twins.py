#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""twins.py OUT DIR...
twins.py --cases

Twins, made by program, of right antt texts that have a recursive call in a one-line clause (fixtures/calls/README.md).
A twin says what its source says, so antt should judge it as it judges the source. What it changes is WHEN antt learns something:
a blank of a recursive call has its value at the call, so the fixtures as written do not open one.

  U   'let zz00 : ZZ0 = unfold zzdd in zz0c in' at the head of every clause that has a recursive call. (Nothing is carried anywhere:
      docs/elaborator/matches/ §11.2, §11.8. The twin stays as one more text that says what its source says.)
  S   U, and ONE argument ARG of ONE recursive call becomes '(zzidw zzm ARG)'. That IS ARG, but it does not compute until the blank zzm
      is decided, by text that stands after the right-hand side.
  B   U, and ONE argument becomes a blank by itself, bound by 'let zzb : T = _ in' and decided after the right-hand side by
      'zzsame zzb ARG'. Only where the signature, on one line, gives that position a closed name T for its type.
  H   ONE argument becomes a hole '?': a sketch. HU: the same with U.
  V   U, and ONE FIELD P inside an argument that is a constructor's form is VARIED and decided late: a blank 'zzb' stands for it, and the
      NEXT ARGUMENT L of the same call decides it as '(c P)': '(zzsame zzb (c P) L zzjr)'. Only where the constructor's line gives the field
      a closed type T that has a constructor 'c : T → T'. VA: the same, decided after the right-hand side. VW: '(c P)' written outright.
      These three say something else than their source, and the varied program need not be a right one. So they are for holding one antt
      against another, twin by twin; VW shows what is said of the varied program with nothing left blank.

A twin is not always a right text. Which hypothesis a call means is read from the call's TEXT, so S, B, H and HU at the argument on
which the call descends are no recursive calls at all; a dimension cannot be wrapped. So the test to make of a change
is "as before, or better", twin by twin, and not "admitted".

OUT gets the twins and MANIFEST.tsv: twin, source, mode, line, the argument.
Environment: ANY=1 takes every text, not only those whose first line says 'expect: accept'. MAX=n takes at most n arguments a file,
spread evenly over its calls. MODES=U,S takes those modes alone."""

import os
import re
import resource
import sys
from collections import Counter

Z = (
    "data ZZ0 : Type 0 where\n  zz0c : ZZ0\n  zz1c : ZZ0\n\ndata ZZI (a : ZZ0) : ZZ0 → Type 0 where\n  zzrf : ZZI a a\n\nzzdd : ZZ0 → ZZ0\nzzdd x = x\n\n"
    "abbrev zzidw {ℓ} : {A : Type ℓ} → ZZ0 → A → A\nzzidw zz0c x = x\nzzidw zz1c x = x\n\nabbrev zzsq {ℓ} : {A : Type ℓ} → {b : ZZ0} → A → ZZI b zz0c → A\nzzsq x p = x\n\n"
    "data ZZJ {ℓ} {A : Type ℓ} (a : A) : A → Type ℓ where\n  zzjr : ZZJ a a\n\nabbrev zzsame {ℓ κ} : {A : Type ℓ} {B : Type κ} → (b x : B) → A → ZZJ b x → A\nzzsame b x r p = r\n\n"
)
STOP = {
    "in",
    "where",
    "=",
    "↦",
    "→",
    "of",
    "λ",
    "let",
    "elim",
    ":",
    "×",
    "≡",
    "then",
    "else",
}
HEAD = "let zz00 : ZZ0 = unfold zzdd in zz0c in "
MODES = set(os.environ.get("MODES", "").split(",")) - {""}
# (not the blocks 'mod _' and 'module _', and not the signature of a name 'from')
HEADER_LINE = re.compile(
    r"((unfoldable|pub) )*(use|from(?! [:{])|mod|module) (?!_([ ({]|$))"
)


def args(s, i):
    res = []
    while i < len(s):
        while i < len(s) and s[i] == " ":
            i += 1
        if i >= len(s):
            break
        c = s[i]
        if c in "({⦃":
            cl = {"(": ")", "{": "}", "⦃": "⦄"}[c]
            d = 0
            j = i
            while j < len(s):
                if s[j] == c:
                    d += 1
                elif s[j] == cl:
                    d -= 1
                    if d == 0:
                        break
                j += 1
            if j >= len(s):
                break
            j += len(
                re.match(r"(?:\.[^\s(){}\[\],|;.]+)*", s[j + 1 :]).group(0)
            )  # (g x).f is one argument
            res.append((i, j + 1))
            i = j + 1
            continue
        m = re.match(r"[^\s(){}⦃⦄\[\],|;]+", s[i:])
        if not m or m.group(0) in STOP:
            break
        res.append((i, i + len(m.group(0))))
        i += len(m.group(0))
    return res


def after_the_header(lines):
    """the line before which a declaration may be put: after the leading comments and the header's last line, with the lines over which that goes on"""
    h = 0
    while h < len(lines) and (lines[h].startswith("--") or not lines[h].strip()):
        h += 1
    i = h
    while i < len(lines):
        ln = lines[i]
        if HEADER_LINE.match(ln) and top_eq(ln) < 0:
            d = opened(ln)
            while i + 1 < len(lines) and (d > 0 or lines[i + 1].startswith(" ")):
                i += 1
                d += opened(lines[i])
            h = i + 1
        elif ln.strip() and not ln.startswith("--"):
            break
        i += 1
    return h


def opened(ln):
    return sum(ln.count(c) for c in "({") - sum(ln.count(c) for c in ")}")


def project_for(text):
    """the project file of a library whose Lib.antt is the text: a line 'mod M … where' names the library"""
    lines = text.split("\n")
    header = "\n".join(l.split(" --")[0] for l in lines[: after_the_header(lines)])
    own = re.search(r"^mod «?([^\s({»]+)(?:.|\n[ )}])*\swhere *$", header, re.M)
    return '{"name": "%s", "src": "."}\n' % (own[1] if own else "scratch")


def top_eq(ln):
    """where the clause's own ' = ' stands: outside every bracket"""
    d = 0
    for i, c in enumerate(ln):
        if c in "({⦃[":
            d += 1
        elif c in ")}⦄]":
            d -= 1
        elif d == 0 and ln.startswith(" = ", i):
            return i
    return -1


def simple_domains(sig):
    """the explicit argument types of a one-line signature, in order: the type's text where it is one closed name, else None"""
    parts, d, cur = [], 0, ""
    for tok in re.split(r"(\s→\s)", sig):
        if tok.strip() == "→" and d == 0:
            parts.append(cur.strip())
            cur = ""
            continue
        d += sum(tok.count(c) for c in "({⦃[") - sum(tok.count(c) for c in ")}⦄]")
        cur += tok
    res, bound = [], set()
    for p in parts:
        if p.startswith(("{", "⦃")):
            bound.update(re.findall(r"[^\s{}⦃⦄:]+", p.split(":")[0]))
            continue
        m = re.match(r"^\(([^:()]+):\s*([^\s()]+)\)$", p)
        if m:
            names = m.group(1).split()
            res += [m.group(2) if m.group(2) not in bound else None] * len(names)
            bound.update(names)
            continue
        res.append(p if re.match(r"^[^\s(){}]+$", p) and p not in bound else None)
    return res


def calls(ln):
    """[(a, b)]: the spans of the explicit arguments of the recursive calls in a one-line clause"""
    m = re.match(r"^([^\s=:(){}]+)\s(.*?)\s=\s(.*)$", ln)
    eq = top_eq(ln)
    if not m or eq < 0:
        return None
    name = m.group(1)
    res = []
    found = False
    for mm in re.finditer(
        r"(?:^|(?<=[\s(]))" + re.escape(name) + r"(?=\s)", ln[eq + 3 :]
    ):
        found = True
        k = 0
        for a, b in args(ln, eq + 3 + mm.end()):
            t = ln[a:b]
            if t.startswith(("{", "⦃")):
                continue
            k += 1
            if t in ("_", "?"):
                continue
            res.append((a, b, name, k - 1))
    return res if found else None


def cases():
    rest = "\n\n-- c\nf : A\n"
    headers = [
        "use a.B.{\n  c,\n}\nunfoldable pub use a.D.*\nmodule {ℓ}\n    (x : A)\nuse (a.E x) as F",
        "from a.B use\n    c\nunfoldable pub from a.D use *\nmod M {ℓ}\n    (x : A) where\nuse a.E x as F",
        "mod C\n\nfrom a.B {x = y} use c",
    ]
    wrong = [
        h
        for h in headers
        if after_the_header((h + rest).split("\n")) != h.count("\n") + 1
    ]
    firsts = ("module _ (x : A) where", "mod _ (x : A) where", "mod _", "from : A")
    wrong += [
        first
        for first in (*firsts, "from {ℓ} : A", "from x = x")
        if after_the_header(["use a.B", first, "  f : A"]) != 1
    ]
    names = [re.search(r': "(.*?)"', project_for(h + rest))[1] for h in headers]
    if names != ["scratch", "M", "scratch"]:
        wrong.append(str(names))
    sys.exit("\n".join(wrong) or print("twins.py: its own cases pass"))


def main():
    if sys.argv[1:] == ["--cases"]:
        cases()
    resource.setrlimit(resource.RLIMIT_AS, (2_000_000_000, 2_000_000_000))
    out, roots = sys.argv[1], sys.argv[2:]
    os.makedirs(out, exist_ok=True)
    files = sorted(
        os.path.join(d, f)
        for r in roots
        for d, _, fs in os.walk(r)
        for f in fs
        if f.endswith(".antt")
    )
    man = []
    used = 0
    for p in files:
        try:
            t = open(p, encoding="utf8").read()
        except Exception:
            continue
        if len(t) > 12000 or (
            "expect: accept" not in t[:40] and not os.environ.get("ANY")
        ):
            continue
        if (
            "?" in "".join(l for l in t.split("\n") if not l.lstrip().startswith("--"))
            or "{!" in t
            or "ZZ0" in t
        ):
            continue
        lines = t.split("\n")
        rec = {}
        sigs = {}
        cons = {}
        unary = {}
        for ln in lines:
            m = re.match(
                r"^(?:abbrev |pub |unfoldable )*([^\s=:(){}]+)(?: \{[^}]*\})? : (.*)$",
                ln,
            )
            if m:
                sigs[m.group(1)] = simple_domains(m.group(2))
            # (a constructor's line in a data declaration; 'unary': for a closed type T, a constructor 'c : T → T')
            m = re.match(r"^  ([^\s=:(){}|]+) : (.*)$", ln)
            if m:
                cons[m.group(1)] = simple_domains(m.group(2))
                target = m.group(2).split(" → ")[-1].strip()
                if cons[m.group(1)] == [target]:
                    unary.setdefault(target, m.group(1))
        for i, ln in enumerate(lines):
            if ln.startswith("--") or ln.startswith(" ") or not ln.strip():
                continue
            if i + 1 < len(lines) and lines[i + 1].startswith(" "):
                continue
            c = calls(ln)
            if c is not None:
                rec[i] = c
        if not rec:
            continue
        used += 1
        h = after_the_header(lines)
        base = (
            os.path.relpath(
                p,
                os.path.commonpath([os.path.abspath(r) for r in roots])
                if len(roots) > 1
                else roots[0],
            )
            .replace("/", "__")
            .replace(".antt", "")[-90:]
        )

        def emit(mode, k, ls, i, arg, h=h, base=base, p=p):
            if MODES and mode not in MODES:
                return
            ls = list(ls)
            ls.insert(h, Z)
            n = "%s--%s%s.antt" % (base, mode, "" if k is None else "-%03d" % k)
            open(os.path.join(out, n), "w", encoding="utf8").write("\n".join(ls))
            man.append((n, p, mode, str(i + 1), arg))

        def headed(ln, pre="", post=""):
            e = top_eq(ln)
            return ln[: e + 3] + HEAD + pre + ln[e + 3 :] + post

        u = list(lines)
        for i in rec:
            u[i] = headed(lines[i])
        emit("U", None, u, min(rec), "")
        k = 0
        kv = 0
        total = sum(len(s) for s in rec.values())
        cap = int(os.environ.get("MAX", "0"))
        seen_args = -1
        for i, spans in rec.items():
            ln = lines[i]
            e = top_eq(ln)
            for a, b, name, pos in spans:
                arg = ln[a:b]
                seen_args += 1
                # (MAX=n: at most n arguments a file, spread evenly over its calls)
                if (
                    cap
                    and total > cap
                    and (seen_args * cap) // total == ((seen_args - 1) * cap) // total
                    and seen_args > 0
                ):
                    continue
                s = list(u)
                x = ln[:a] + "(zzidw zzm " + arg + ")" + ln[b:]
                s[i] = (
                    x[: e + 3]
                    + HEAD
                    + "let zzm : ZZ0 = _ in zzsq {b = zzm} ("
                    + x[e + 3 :]
                    + ") zzrf"
                )
                emit("S", k, s, i, arg)
                doms = sigs.get(name, [])
                if pos < len(doms) and doms[pos]:
                    s = list(u)
                    x = ln[:a] + "zzb" + ln[b:]
                    s[i] = (
                        x[: e + 3]
                        + HEAD
                        + "let zzb : "
                        + doms[pos]
                        + " = _ in zzsame zzb "
                        + arg
                        + " ("
                        + x[e + 3 :]
                        + ") zzjr"
                    )
                    emit("B", k, s, i, arg)
                s = list(lines)
                s[i] = ln[:a] + "?" + ln[b:]
                emit("H", k, s, i, arg)
                s = list(u)
                x = ln[:a] + "?" + ln[b:]
                s[i] = x[: e + 3] + HEAD + x[e + 3 :]
                emit("HU", k, s, i, arg)
                k += 1
            # V, VA, VW: a FIELD inside an argument that is a constructor's form
            outer = set(re.findall(r"[^\s(){},.]+", ln[:e])) | set(sigs) | set(cons)
            for n_, (a, b, name, pos) in enumerate(spans):
                arg = ln[a:b]
                if not arg.startswith("("):
                    continue
                parts = args(arg, 1)
                if len(parts) < 2 or arg[parts[0][0] : parts[0][1]] not in cons:
                    continue
                doms = cons[arg[parts[0][0] : parts[0][1]]]
                # (the next argument of the same call, if it has one)
                later = (
                    spans[n_ + 1]
                    if n_ + 1 < len(spans)
                    and spans[n_ + 1][3] > pos
                    and spans[n_ + 1][2] == name
                    else None
                )
                explicit = [
                    q for q in parts[1:] if not arg[q[0] : q[1]].startswith(("{", "⦃"))
                ]
                for f_, (x0, y0) in enumerate(explicit):
                    ty = doms[f_] if f_ < len(doms) else None
                    if not ty or ty not in unary:
                        continue
                    part = arg[x0:y0]
                    varied = "(" + unary[ty] + " " + part + ")"
                    # (the blank's value is stated at the head of the right-hand side: so the field may name nothing that is bound inside it)
                    if any(w_ not in outer for w_ in re.findall(r"[^\s(){},.]+", part)):
                        continue
                    put = (
                        lambda what, ln=ln, a=a, x0=x0, y0=y0: ln[: a + x0]
                        + what
                        + ln[a + y0 :]
                    )
                    s = list(u)
                    x = put(varied)
                    s[i] = x[: e + 3] + HEAD + x[e + 3 :]
                    emit("VW", kv, s, i, part)
                    s = list(u)
                    x = put("zzb")
                    s[i] = (
                        x[: e + 3]
                        + HEAD
                        + "let zzb : "
                        + ty
                        + " = _ in zzsame zzb "
                        + varied
                        + " ("
                        + x[e + 3 :]
                        + ") zzjr"
                    )
                    emit("VA", kv, s, i, part)
                    if later:
                        la, lb = later[0], later[1]
                        x = (
                            ln[: a + x0]
                            + "zzb"
                            + ln[a + y0 : la]
                            + "(zzsame zzb "
                            + varied
                            + " "
                            + ln[la:lb]
                            + " zzjr)"
                            + ln[lb:]
                        )
                        s = list(u)
                        s[i] = (
                            x[: e + 3]
                            + HEAD
                            + "let zzb : "
                            + ty
                            + " = _ in "
                            + x[e + 3 :]
                        )
                        emit("V", kv, s, i, part)
                    kv += 1
    open(os.path.join(out, "MANIFEST.tsv"), "w", encoding="utf8").write(
        "".join("\t".join(r) + "\n" for r in man)
    )
    print(
        "files",
        len(files),
        "with a recursive call in a one-line clause",
        used,
        "twins",
        len(man),
        sorted(Counter(r[2] for r in man).items()),
    )


if __name__ == "__main__":
    main()
