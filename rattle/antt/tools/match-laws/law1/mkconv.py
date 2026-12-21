#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""mkconv.py ROOT LABEL [SET ...]: writes, from a set and a label's verdicts, a sister set SET.conv.LABEL.

Each folder of the sister set is the set's text, unchanged, and after it, for each group with two or more members admitted
under LABEL, the questions of Law 1's second half. Compare each admitted member with the first admitted one (n-1 pairs):

  lawe<N>: under the binders of both members, LawId T (f1 args) (fk args) by lawrefl, 'unfolding f1 fk'   the question
  laws<N>: the question's type, as a function from itself to itself                                       is the question well typed?
  lawq<N>: fk, unapplied, at the whole type of the first                                                 do the types convert as they stand?
  lawc<M>: for each member, LawId against a renamed copy of its own text (lawh<M>)                        can the question be put at all?

A mutual block's functions are not spellings of one another, whatever their names: a member is compared with the first member at its own place in
its block, so partners never meet. law-index.json says of each pair whether the two texts are the same up to the names of variables ('text') and
whether they were read with the same definitions unfolded ('regime').

'unfolding' asks for the clauses of an abstract definition in the question alone, so no member's text is touched. (The earlier
reviewer marked both sides 'abbrev'. 'abbrev' works on a recursive function but is refused in a 'mutual' block; 'unfolding'
works in both.) law-index.json holds every pair, its lines, the kind of match, and the pairs NOT ASKED with their reasons.
Prints one line a set: folders, groups with two admitted, pairs written, pairs not asked.
"""

import collections
import json
import os
import re
import shutil
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
try:
    from .sets import SETS
    from .verdicts import groups, load
except ImportError:  # run by its path
    from sets import SETS
    from verdicts import groups, load

PRELUDE = """
data LawId {ℓ} (A : Type ℓ) (a : A) : A → Type ℓ where
  lawrefl : LawId A a a
"""
SIG = re.compile(
    r"^((?:(?:abbrev|unfoldable|pub)\s+)*)(\S+)(\s*\{[^}]*\})?\s*:(?=\s|$)"
)
OPEN = {"(": ")", "{": "}", "[": "]"}


class Def:
    pass


def indent(l):
    return len(l) - len(l.lstrip(" "))


def close_of(s, i):
    """The index of the bracket that closes the one at s[i], or -1."""
    st = []
    for j in range(i, len(s)):
        c = s[j]
        if c in OPEN:
            st.append(OPEN[c])
        elif st and c == st[-1]:
            st.pop()
            if not st:
                return j
    return -1


def split_colon(inner):
    """'n z : ℕ' gives (['n', 'z'], 'ℕ'); None if no colon stands at depth 0 or the left side is not names."""
    d = 0
    for j, c in enumerate(inner):
        if c in OPEN:
            d += 1
        elif c in ")}]":
            d -= 1
        elif (
            c == ":"
            and d == 0
            and (j == 0 or inner[j - 1] == " ")
            and (j + 1 == len(inner) or inner[j + 1] == " ")
        ):
            names = inner[:j].split()
            if not names or any(re.search(r"[()\[\]{}]", n) for n in names):
                return None
            return names, inner[j + 1 :].strip()
    return None


def binders(s):
    """Leading named binders of a type: ([(name, type, implicit)], tail). Stops before a Σ, a line type, or '_'."""
    out, i = [], 0
    while True:
        while i < len(s) and s[i] == " ":
            i += 1
        if i >= len(s) or s[i] not in "({":
            break
        j = close_of(s, i)
        if j < 0:
            break
        sc = split_colon(s[i + 1 : j])
        if sc is None:
            break
        names, ty = sc
        rest = s[j + 1 :].lstrip(" ")
        if not (rest.startswith("→") or rest.startswith("(") or rest.startswith("{")):
            break
        if "_" in names or any(n in [b[0] for b in out] for n in names):
            break
        if ty == "𝕀" and rest.startswith("→") and re.search(r"\[[^\]]*\]\s*$", rest):
            break
        out += [(n, ty, s[i] == "{") for n in names]
        i = j + 1
        k = i
        while k < len(s) and s[k] == " ":
            k += 1
        if s[k : k + 1] == "→":
            i = k + 1
    tail = s[i:].strip()
    if tail.startswith("→"):
        tail = tail[1:].strip()
    return out, tail


def read_items(lines, a, b, ind, mods, mut, defs):
    i = a
    while i < b:
        l = lines[i]
        if not l.strip() or indent(l) != ind:
            i += 1
            continue
        j = i + 1
        while j < b and (not lines[j].strip() or indent(lines[j]) > ind):
            j += 1
        head = l[ind:]
        if head.startswith("mutual"):
            c = next((indent(x) for x in lines[i + 1 : j] if x.strip()), ind + 2)
            read_items(lines, i + 1, j, c, mods, (i, j), defs)
        elif head.startswith(("module ", "mod _")):
            c = next((indent(x) for x in lines[i + 1 : j] if x.strip()), ind + 2)
            read_items(lines, i + 1, j, c, mods + [l], mut, defs)
        else:
            m = SIG.match(head)
            if m:
                d = Def()
                d.name = m.group(2)
                d.levels = (m.group(3) or "").strip().strip("{}").split()
                d.sig = " ".join(
                    x.strip() for x in [head[m.end() :]] + lines[i + 1 : j]
                ).strip()
                d.unf = []
                d.ind = ind
                d.mods = mods
                d.mut = mut
                d.first = i
                k = j
                # the clauses of a definition stand at its own indentation under its signature
                while k < b:
                    n = k
                    while n < b and not lines[n].strip():
                        n += 1
                    if n >= b or indent(lines[n]) != ind:
                        break
                    w = lines[n].split()
                    if w[0] == "unfolding":
                        d.unf += w[1:]
                    elif w[0] != d.name:
                        break
                    k = n + 1
                    while k < b and (not lines[k].strip() or indent(lines[k]) > ind):
                        k += 1
                d.last = k
                while not lines[d.last - 1].strip():
                    d.last -= 1
                j = k
                defs.setdefault(d.name, d)
        i = j


def read_defs(text):
    lines = text.split("\n")
    defs = {}
    read_items(lines, 0, len(lines), 0, [], None, defs)
    return lines, defs


TOK = r"(?<![^\s()\[\]{},;.])%s(?![^\s()\[\]{},;.])"


def word(w, s):
    return re.search(TOK % re.escape(w), s) is not None


def tokens(s):
    return set(re.split(r"[\s()\[\]{},;.]+", s))


def shape(d):
    """A member's shape: pre (unfold names), ctx [(name, type, implicit)], tail, levels; None and a reason if it cannot be asked."""
    s = d.sig
    pre = []
    m = re.match(r"unfold\s+(.*?)\s+in\s+", s)
    while m:
        pre += m.group(1).split()
        s = s[m.end() :]
        m = re.match(r"unfold\s+(.*?)\s+in\s+", s)
    ctx = []
    for h in d.mods:
        t = h.strip()
        t = t[t.index(" _") + 2 :] if " _" in t else None
        if t is None or t[-5:] != "where":
            return None, "a named module"
        t = t[:-5].strip()
        if t.startswith("{") and split_colon(t[1 : close_of(t, 0)]) is None:
            return None, "a module with level parameters"
        bs, tail = binders(t + " → X")
        if tail != "X":
            return None, "a module header not read"
        ctx += bs
    bs, tail = binders(s)
    own = set(b[0] for b in ctx)
    if own & set(b[0] for b in bs):
        return None, "a binder hides a module parameter"
    whole = (
        "".join(("{%s : %s} → " if i else "(%s : %s) → ") % (n, t) for n, t, i in ctx)
        + s
    )
    return (
        pre,
        ctx + bs,
        tail,
        whole,
        len(ctx),
    ), None  # the fifth: how many of the binders are module parameters (Γ)


def app(d, sh, name=None, rename=None):
    rename = rename or {}
    parts = [name or d.name]
    parts += ["{%s}" % l for l in d.levels]
    for n, t, imp in sh[1]:
        a = rename.get(n, n)
        parts.append("{%s = %s}" % (n, a) if imp else a)
    return " ".join(parts)


def same_binders(sh1, shk):
    """The same number of binders, implicit at the same places: without this lawq proves nothing, since an implicit binder is filled in by itself."""
    return [b[2] for b in sh1[1]] == [b[2] for b in shk[1]]


def aligned(sh1, shk):
    """Two members whose binders differ in name alone ('(f : ℕ)' and '(g : ℕ)') mean the same variables: {k's name: first's name}, or None."""
    b1, bk = sh1[1], shk[1]
    if len(b1) != len(bk) or [b[0] for b in b1] == [b[0] for b in bk]:
        return None
    ren = {k[0]: f[0] for f, k in zip(b1, bk, strict=False)}
    for f, k in zip(b1, bk, strict=False):
        t = k[1]
        for o, n in ren.items():
            t = re.sub(TOK % re.escape(o), "\0" + n, t)
        if t.replace("\0", "") != f[1] or f[2] != k[2]:
            return None
    return ren


def signature(name, levels, pre, ctx, body):
    lv = " {%s}" % " ".join(levels) if levels else ""
    p = "unfold %s in " % " ".join(pre) if pre else ""
    c = " ".join("(%s : %s)" % (n, t) for n, t in ctx)
    return "%s%s : %s%s%s" % (name, lv, p, c + " → " if c else "", body)


def lhs(name, ctx):
    return " ".join([name] + [n for n, t in ctx])


def question(name, levels, pre, ctx, unf, ty, rhs):
    out = [signature(name, levels, pre, ctx, ty)]
    if unf:
        out.append("unfolding " + " ".join(dict.fromkeys(unf)))
    out.append(lhs(name, ctx) + " = " + rhs)
    return "\n".join(out)


def copy_text(lines, d, new):
    """The text of a copy of d, named new[...] (a mutual block is copied whole): headers of its modules, then its lines."""
    a, b = d.mut if d.mut else (d.first, d.last)
    body = "\n".join(lines[a:b]).rstrip()
    for old, nw in new.items():
        body = re.sub(TOK % re.escape(old), nw, body)
    return "\n".join(d.mods + [body])


def known_names(text):
    k = set(
        re.findall(
            r"^\s*(?:(?:abbrev|unfoldable|pub)\s+)*(\S+)(?:\s*\{[^}]*\})?\s*:(?=\s|$)",
            text,
            re.M,
        )
    )
    return k | set(re.findall(r"^\s*(?:data|record)\s+(\S+)", text, re.M))


def norm(d, sh, lines, known, partners, keep=False):
    """A member's clauses with its own name, its partners, its binders and the names of its variables taken out: two members with the same result have one text.
    keep: a binder's name is taken out of a clause's HEAD alone and stays in its body, so that 'g n m = n' and 'g n m = m' are two texts: asked of pairs with the same binders."""
    out, num = [], {}
    ctx = set(b[0] for b in sh[1])
    left = False
    for l in lines[d.first + 1 : d.last]:
        if not l.strip() or l.strip().startswith("unfolding"):
            continue
        if indent(l) == d.ind and l.split()[0] == d.name:
            left = True
            l = l.replace(" = ", " \0 ", 1)
        for t in re.findall(r"[()\[\]{},;.]|[^\s()\[\]{},;.]+", l):
            if t == "\0":
                left = False
                out.append("=")
            elif t == d.name:
                out.append("SELF")
            elif t in partners:
                out.append("P%d" % partners.index(t))
            elif t in ctx:
                if keep and not left:
                    out.append("B:" + t)
            elif t in known or not re.match(r"[^\W\d]", t):
                out.append(t)
            else:
                out.append(num.setdefault(t, "v%d" % len(num)))
    return " ".join(out)


def kind(d, lines):
    body = "\n".join(lines[d.first + 1 : d.last])
    head = (
        "mutual"
        if d.mut
        else "tail elim"
        if re.search(r"= *elim \[", body)
        else "local elim"
        if re.search(r"(= *|\b)elim \S", body)
        else "clauses"
    )
    clauses = [l.split("=", 1)[1] for l in lines[d.first + 1 : d.last] if "=" in l]
    rec = (
        any(word(d.name, c) for c in clauses)
        or re.search(r"\(\S+ → \S+\)", body) is not None
    )
    return head + (" rec" if rec else "")


def one_folder(src, dst, names, res, stat):
    """src text to dst with the questions. names: the folder's groups {g: [member, ...]}, all admitted in order."""
    text = open(os.path.join(src, "Lib.antt"), encoding="utf8").read()
    lines, defs = read_defs(text)
    known = known_names(text)
    pairs, notasked, out, members = [], [], [PRELUDE.strip("\n")], {}
    ids = collections.Counter()

    def prep(name):
        """name's copy and control, once; returns its Def, shape, or None and a reason."""
        if name in members:
            return members[name]
        d = defs.get(name)
        if d is None:
            members[name] = (None, None, "no such signature in the text", None)
            return members[name]
        sh, why = shape(d)
        if sh is None:
            members[name] = (d, None, why, None)
            return members[name]
        ids["m"] += 1
        m = ids["m"]
        cn, hn = "lawc%d" % m, "lawh%d" % m
        new = {name: hn}
        partners, copies = [], []
        if d.mut:
            for o in defs.values():
                if o.mut == d.mut and o.name != name:
                    new[o.name] = "%sp%d" % (hn, len(new))
                    partners.append(o.name)
                    copies.append(new[o.name])
        out.append(copy_text(lines, d, new))
        own = [(n, t) for n, t, i in sh[1]]
        unf = [name, hn] + d.unf + partners + copies
        a, b = app(d, sh), app(d, sh, hn)
        pre = list(dict.fromkeys(sh[0] + d.unf))
        out.append(
            question(
                cn,
                d.levels,
                pre,
                own,
                unf,
                "LawId (%s) (%s) (%s)" % (sh[2], a, b),
                "lawrefl",
            )
        )
        members[name] = (
            d,
            sh,
            None,
            {
                "c": cn,
                "h": hn,
                "partners": partners,
                "norm": norm(d, sh, lines, known, partners),
                "normb": norm(d, sh, lines, known, partners, True),
            },
        )
        return members[name]

    def places(ms):
        """The members at each place of their mutual blocks: a member that stands in no block has place 0."""
        seen, out = collections.Counter(), collections.defaultdict(list)
        for m in ms:
            d = defs.get(m)
            key = d.mut if d is not None else None
            out[seen[key] if key else 0].append(m)
            if key:
                seen[key] += 1
        return [v for k, v in sorted(out.items())]

    todo = []
    for g, ms in names.items():
        stat["ge2"] += 1
        todo += [(g, p) for p in places(ms) if len(p) >= 2]
    plan = []
    for g, ms in todo:
        # Members are first put into CLASSES OF THE SAME BINDERS (names, and which are implicit), in order of appearance. Each member meets the first
        # OF ITS CLASS (such a pair can be to the letter of the law); then each class's first meets the group's first (their binders differ: OPEN). Still n-1 pairs a group. Before, every member met the
        # group's first alone, so where that was a lean spelling the pairs among the others, true LETTER pairs, were never asked.
        cls = collections.OrderedDict()
        for m in ms:
            sh = prep(m)[1]
            cls.setdefault(
                (sh[4], tuple((n, i) for n, t, i in sh[1])) if sh else ("?", m), []
            ).append(m)  # a module parameter is Γ's, an own binder is not: two classes
        for v in cls.values():
            plan += [(g, v[0], mk) for mk in v[1:]]
        heads = [v[0] for v in cls.values()]
        plan += [(g, heads[0], h) for h in heads[1:]]
    for g, m1, mk in plan:
        ms = [m1]
        d1, sh1, why1, x1 = prep(m1)
        if True:
            dk, shk, whyk, xk = prep(mk)
            why = why1 or whyk
            ren = {}
            if why is None:
                # the binders of both; the first's stand first and win a name both have
                ren = aligned(sh1, shk) or {}
                seen = {n: t for n, t, i in sh1[1]}
                ctx = [(n, t) for n, t, i in sh1[1]]
                ctx += [(n, t) for n, t, i in shk[1] if n not in seen and n not in ren]
                names1 = set(seen)
                namesk = set(n for n, t, i in shk[1])
                t1 = tokens(sh1[2]) | set(w for n, t, i in sh1[1] for w in tokens(t))
                tk = set(
                    w
                    for n, t, i in shk[1]
                    if n not in seen and n not in ren
                    for w in tokens(t)
                )
                hid = [
                    n
                    for n, t in ctx
                    if (n not in names1 and n in t1) or (n not in namesk and n in tk)
                ]
                if hid:
                    why = "a binder hides a name of the other member"
            if why:
                notasked.append({"g": g, "first": ms[0], "k": mk, "why": why})
                stat["notasked"] += 1
                continue
            ids["p"] += 1
            p = ids["p"]
            en, sn, qn = "lawe%d" % p, "laws%d" % p, "lawq%d" % p
            lv = list(dict.fromkeys(d1.levels + dk.levels))
            pre = list(dict.fromkeys(sh1[0] + shk[0] + d1.unf + dk.unf))
            unf = [ms[0], mk] + d1.unf + dk.unf + x1["partners"] + xk["partners"]
            a, b = app(d1, sh1), app(dk, shk, None, ren)
            # fk's arguments are the binders that it has, by name, so they stand in ctx
            ty = "LawId (%s) (%s) (%s)" % (sh1[2], a, b)
            out.append(question(en, lv, pre, ctx, unf, ty, "lawrefl"))
            e = " ".join("(%s : %s)" % x for x in ctx) + " → " + ty if ctx else ty
            out.append(question(sn, lv, pre, [], pre, "(%s) → (%s)" % (e, e), "λ x. x"))
            out.append(
                question(
                    qn,
                    lv,
                    pre,
                    [],
                    unf,
                    sh1[3],
                    " ".join([mk] + ["{%s}" % l for l in dk.levels]),
                )
            )
            pairs.append(
                {
                    "g": g,
                    "first": ms[0],
                    "k": mk,
                    "e": en,
                    "s": sn,
                    "q": qn,
                    "sameb": same_binders(sh1, shk) and sh1[4] == shk[4],
                    "ownsame": [(n, i) for n, t, i in sh1[1][sh1[4] :]]
                    == [(n, i) for n, t, i in shk[1][shk[4] :]],
                    "text": x1["norm"] == xk["norm"],
                    "textb": x1["normb"] == xk["normb"] or bool(ren),
                    "regime": sorted(set(sh1[0] + d1.unf))
                    == sorted(set(shk[0] + dk.unf)),
                    "c1": x1["c"],
                    "ck": xk["c"],
                    "h1": x1["h"],
                    "hk": xk["h"],
                    "kind": kind(d1, lines),
                    "size": sum(len(l) for l in lines[d1.first : d1.last])
                    + sum(len(l) for l in lines[dk.first : dk.last]),
                }
            )
            stat["pairs"] += 1
    os.makedirs(dst, exist_ok=True)
    with open(os.path.join(dst, "Lib.antt"), "w", encoding="utf8") as o:
        o.write(text.rstrip("\n") + "\n\n" + "\n\n".join(out) + "\n")
    shutil.copy(os.path.join(src, "antt-project.json"), dst)
    json.dump(
        {"pairs": pairs, "notasked": notasked},
        open(os.path.join(dst, "law-index.json"), "w"),
        ensure_ascii=False,
    )


def main():
    root, label = sys.argv[1:3]
    for s in sys.argv[3:] or SETS:
        res, bad = load(root, s, label)
        G = groups(res)
        by = collections.defaultdict(dict)
        for g, ks in sorted(G.items()):
            adm = [k.split("/")[-1] for k in ks if res[k][0] == "admitted"]
            if len(adm) >= 2:
                by[g.split("/")[0]][g] = adm
        O = os.path.join(root, "%s.conv.%s" % (s, label))
        shutil.rmtree(O, ignore_errors=True)
        stat = collections.Counter()
        for folder, names in sorted(by.items()):
            one_folder(
                os.path.join(root, s, folder), os.path.join(O, folder), names, res, stat
            )
        os.makedirs(O, exist_ok=True)
        print(
            "%-6s folders %3d groups with two admitted %5d pairs written %6d not asked %5d"
            % (s, len(by), stat["ge2"], stat["pairs"], stat["notasked"])
        )


if __name__ == "__main__":
    main()
