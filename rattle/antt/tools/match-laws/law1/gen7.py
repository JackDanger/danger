#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# gen7.py OUTDIR: groups of spellings over mixed index places, dependent one-element indices, parameters, goals naming the index, mutual pairs.
import os
import random
import sys

OUT = sys.argv[1]
PRE = r"""data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record ⊤ : Type 0 where

data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)

data Sm (A : Type 0) (a : A) : A → Type 0 where
  sm : Sm A a a

data Q : ℕ → Type 0 where
  qq : (n : ℕ) → Q n

record RR : Type 0 where
  a : ⊤
  b : ⊤

record Rn (n : ℕ) : Type 0 where

record CR : Type 0 where
  c : ⊤

kdU : ℕ → ⊤
kdU n = record {}

abbrev kbU : ℕ → ⊤
kbU n = record {}

kdX : ℕ → ⊤ × ⊤
kdX n = (record {} , record {})

abbrev kbX : ℕ → ⊤ × ⊤
kbX n = (record {} , record {})

kdF : ℕ → ℕ → ⊤
kdF n x = record {}

abbrev kbF : ℕ → ℕ → ⊤
kbF n x = record {}

kdR : ℕ → RR
kdR n = record { a = record {} ; b = record {} }

abbrev kbR : ℕ → RR
kbR n = record { a = record {} ; b = record {} }

kdD : (n : ℕ) → ℕ → Rn n
kdD n m = record {}

abbrev kbD : (n : ℕ) → ℕ → Rn n
kbD n m = record {}

kdG : (n : ℕ) → ℕ → Fin n → ⊤
kdG n m x = record {}

abbrev kbG : (n : ℕ) → ℕ → Fin n → ⊤
kbG n m x = record {}

"""


# place kinds. 'N' ordinary. others one element. prev = the term of the nearest earlier N place, for D and G.
def ty(k, prev):
    return {
        "U": "⊤",
        "X": "⊤ × ⊤",
        "F": "ℕ → ⊤",
        "R": "RR",
        "D": "Rn %s" % prev,
        "G": "Fin %s → ⊤" % prev,
    }[k]


def canon(k):
    return {
        "U": "record {}",
        "X": "(record {} , record {})",
        "F": "λ _. record {}",
        "R": "record { a = record {} ; b = record {} }",
        "D": "record {}",
        "G": "λ _. record {}",
    }[k]


def spelled(k, s, prev, i, w):
    # s: C canonical, V variable, A application of a variable, K definition, B abbreviation, E eta-expansion of a variable, H a half
    if s == "C":
        return canon(k), None
    if s == "V":
        return "v%d" % i, ("v%d" % i, ty(k, prev))
    if s == "A":
        if k in "DG":
            return "a%d %s %s" % (i, prev, w), (
                "a%d" % i,
                "(m : ℕ) → ℕ → %s" % ty(k, "m"),
            )
        return "a%d %s" % (i, w), ("a%d" % i, "ℕ → (%s)" % ty(k, prev))
    if s in "KB":
        h = "kd" if s == "K" else "kb"
        if k == "U":
            return "%sU %s" % (h, w), None
        if k == "X":
            return "%sX %s" % (h, w), None
        if k == "F":
            return "%sF %s" % (h, w), None
        if k == "R":
            return "%sR %s" % (h, w), None
        if k == "D":
            return "%sD %s %s" % (h, prev, w), None
        if k == "G":
            return "%sG %s %s" % (h, prev, w), None
    if s == "E":
        if k == "X":
            return "(v%d.0 , v%d.1)" % (i, i), ("v%d" % i, ty(k, prev))
        if k == "F" or k == "G":
            return "λ x. v%d x" % i, ("v%d" % i, ty(k, prev))
        if k == "R":
            return "record { a = v%d.a ; b = v%d.b }" % (i, i), (
                "v%d" % i,
                ty(k, prev),
            )
    raise KeyError


SP = {
    "U": "CVAKB",
    "X": "CVAKBE",
    "F": "CVAKBE",
    "R": "CVAKBE",
    "D": "CVAKB",
    "G": "CVAKBE",
}
PT = {"p": "⊤", "q": "ℕ × ⊤", "r": "ℕ"}


def family(fid, places, target, param=None):
    """data declaration. target: g generic index, c canonical own index at one-element places of c0"""
    n = len(places)
    # telescope with names
    names = ["i%d" % j for j in range(n)]
    prevs = []
    p = None
    for j, k in enumerate(places):
        prevs.append(p)
        if k in "NSZ":
            p = names[j]
    tele = " → ".join(
        "(%s : %s)" % (names[j], "ℕ" if k in "NSZ" else ty(k, prevs[j]))
        for j, k in enumerate(places)
    )

    def impl(suffix=""):
        return " ".join(
            "{%s%s : %s}"
            % (
                names[j],
                suffix,
                "ℕ" if k in "NSZ" else ty(k, (prevs[j] + suffix) if prevs[j] else None),
            )
            for j, k in enumerate(places)
        )

    args = " ".join(names)
    F = "F" + fid
    pd = " (pp : %s)" % PT[param] if param else ""
    F0 = F
    if param:
        F = F + " pp"
    s = "data %s%s : %s → Type 0 where\n" % (F0, pd, tele)
    if target in "gi":
        s += "  c0%s : %s → %s %s\n" % (fid, impl(), F, args)
    else:
        ns = [nm for nm, k in zip(names, places, strict=False) if k in "NSZ"]
        b = " ".join("{%s : ℕ}" % x for x in ns)
        a = " ".join(
            nm if k in "NSZ" else "(%s)" % canon(k)
            for nm, k in zip(names, places, strict=False)
        )
        s += "  c0%s : %s%s%s %s\n" % (fid, b, " → " if b else "", F, a)
    # recursive: N places shift by suc; one-element places of dependent type re-bound
    # c1 : {fields at j} → F j.. → F (suc j..) ...
    fields = []
    for j, k in enumerate(places):
        if k in "NSZ":
            fields.append("{%s : ℕ}" % names[j])
        elif k in "UXFR":
            fields.append("{%s : %s}" % (names[j], ty(k, None)))
    # dependent places: the field's own is at prev, target's is at suc prev: use the canonical at target
    inner = " ".join(
        names[j] if k in "NSZUXFR" else "(%s)" % canon(k) for j, k in enumerate(places)
    )
    outer = " ".join(
        ("(suc %s)" % names[j])
        if (k in "NS" and target != "i")
        else (names[j] if k in "NSZUXFR" else "(%s)" % canon(k))
        for j, k in enumerate(places)
    )
    s += "  c1%s : %s%s%s %s → %s %s\n" % (
        fid,
        " ".join(fields),
        " → " if fields else "",
        F,
        inner,
        F,
        outer,
    )
    return s


def sigargs(places, sp, fid, param=None):
    """for one spelling assignment: binders (in order), the index terms, prev bookkeeping. Every N place is a variable nJ."""
    binders = [("w", "ℕ")]
    terms = []
    prev = None
    for j, k in enumerate(places):
        if k == "N":
            binders.append(("n%d" % j, "ℕ"))
            terms.append("n%d" % j)
            prev = "n%d" % j
        elif k == "S":
            binders.append(("n%d" % j, "ℕ"))
            terms.append("(suc n%d)" % j)
            prev = "(suc n%d)" % j
        elif k == "Z":
            terms.append("zero")
            prev = "zero"
        else:
            t, b = spelled(k, sp[j], prev, j, prev or "w")
            if b:
                binders.append(b)
            terms.append("(%s)" % t if " " in t else t)
    if param:
        last = prev or "w"
        L = next((x for x in sp if x != "-"), "C")
        if param == "p":
            if L == "C":
                pt = "record {}"
            else:
                binders.append(("ap", "ℕ → ⊤"))
                pt = "ap %s" % last
        elif param == "q":
            if L == "C":
                pt = "w , record {}"
            else:
                binders.append(("ap", "ℕ → ⊤"))
                pt = "w , ap %s" % last
        elif param == "r":
            binders.append(("gp", "⊤ → ℕ"))
            if L == "C":
                pt = "gp (record {})"
            else:
                binders.append(("ap", "ℕ → ⊤"))
                pt = "gp (ap %s)" % last
        terms = ["(%s)" % pt] + terms
    return binders, terms


def sig(name, binders, extra, res):
    bs = " ".join("(%s : %s)" % b for b in binders)
    return "%s : %s → %s%s\n" % (name, bs, extra, res)


DEP = {}


def gen_group(fid, places, kind, goal, sp, gname, F, param=None):
    binders, terms = sigargs(places, sp, fid, param)
    ty_ = F + " " + " ".join(terms)
    lhs = " ".join(b[0] for b in binders)
    c0 = "c0" + fid
    c1 = "c1" + fid
    if goal == "n":
        res = "ℕ"
        b0 = "zero"
        b1 = lambda rec: "suc (%s)" % rec if rec else "suc zero"
    elif goal == "q":
        res = "H" + fid + " " + " ".join(terms[1:] if param else terms)
        b0 = "h" + fid
        b1 = lambda rec: "h" + fid
    elif goal == "v":
        res = "Sm (%s) v v" % ty_
        b0 = "sm"
        b1 = lambda rec: "sm"
    name = gname
    depv = {"v%d" % j for j, k in enumerate(places) if k in "DG"}
    rec_args = " ".join(
        "_" if (b[0].startswith("n") or b[0] in depv) else b[0] for b in binders
    )
    if kind == "c":
        if goal != "n":
            return None
        s = sig(name, binders, "", "(%s) → ℕ" % ty_ if False else "")
        s = (
            name
            + " : "
            + " ".join("(%s : %s)" % b for b in binders)
            + " → "
            + ty_
            + " → ℕ\n"
        )
        s += "%s %s %s = zero\n" % (name, lhs, c0)
        s += "%s %s (%s r) = suc (%s %s r)\n" % (name, lhs, c1, name, rec_args)
        return s
    if kind == "w":
        if goal != "n":
            return None
        s = (
            "abbrev "
            + name
            + " : "
            + " ".join("(%s : %s)" % b for b in binders)
            + " → "
            + ty_
            + " → ℕ\n"
        )
        s += "%s %s %s = zero\n" % (name, lhs, c0)
        s += "%s %s (%s r) = suc (%s %s r)\n" % (name, lhs, c1, name, rec_args)
        two = "(suc (suc zero))"
        one = "(suc zero)"
        vals = []
        for b in binders:
            if b[0] == "w":
                vals.append("zero")
            elif b[0].startswith("n"):
                j = int(b[0][1:])
                vals.append(one if places[j] == "S" else two)
            elif b[0].startswith("v"):
                j = int(b[0][1:])
                vals.append("(%s)" % canon(places[j]))
            elif b[0].startswith("a"):
                if b[0] == "ap":
                    vals.append("(λ _. record {})")
                else:
                    j = int(b[0][1:])
                    vals.append(
                        "(λ _ _. %s)" % canon(places[j])
                        if places[j] in "DG"
                        else "(λ _. %s)" % canon(places[j])
                    )
            elif b[0] == "gp":
                vals.append("(λ _. zero)")
        s += (
            "\nzt"
            + name
            + " : Sm ℕ (%s %s (%s (%s %s))) (suc (suc zero))\nzt%s = sm\n"
            % (name, " ".join(vals), c1, c1, c0, name)
        )
        return s
    if kind == "x":
        if goal != "n" or "S" in places:
            return None
        pats = " ".join(
            "{i%d = p%d}" % (j, j) for j, k in enumerate(places) if k == "N"
        )
        wr = []
        for b in binders:
            if b[0].startswith("n"):
                wr.append("p" + b[0][1:])
            elif b[0] in depv or b[0].startswith("v"):
                j = int(b[0][1:])
                wr.append("(%s)" % canon(places[j]))
            else:
                wr.append(b[0])
        s = (
            "abbrev "
            + name
            + " : "
            + " ".join("(%s : %s)" % b for b in binders)
            + " → "
            + ty_
            + " → ℕ\n"
        )
        s += "%s %s %s = zero\n" % (name, lhs, c0)
        s += "%s %s (%s %s r) = suc (%s %s r)\n" % (
            name,
            lhs,
            c1,
            pats,
            name,
            " ".join(wr),
        )
        two = "(suc (suc zero))"
        vals = []
        for b in binders:
            if b[0] == "w":
                vals.append("zero")
            elif b[0].startswith("n"):
                vals.append(two)
            elif b[0].startswith("v"):
                j = int(b[0][1:])
                vals.append("(%s)" % canon(places[j]))
            elif b[0].startswith("a"):
                if b[0] == "ap":
                    vals.append("(λ _. record {})")
                else:
                    j = int(b[0][1:])
                    vals.append(
                        "(λ _ _. %s)" % canon(places[j])
                        if places[j] in "DG"
                        else "(λ _. %s)" % canon(places[j])
                    )
            elif b[0] == "gp":
                vals.append("(λ _. zero)")
        s += (
            "\nzt"
            + name
            + " : Sm ℕ (%s %s (%s (%s %s))) (suc (suc zero))\nzt%s = sm\n"
            % (name, " ".join(vals), c1, c1, c0, name)
        )
        return s
    if kind == "l":
        s = (
            name
            + " : "
            + " ".join("(%s : %s)" % b for b in binders)
            + " (v : "
            + ty_
            + ") → "
            + res
            + "\n"
        )
        s += "%s %s = elim [ %s ↦ %s | %s r ↦ %s ]\n" % (
            name,
            lhs,
            c0,
            b0,
            c1,
            b1(None),
        )
        return s
    if kind == "k":
        if goal != "n":
            return None
        s = (
            name
            + " : "
            + " ".join("(%s : %s)" % b for b in binders)
            + " → "
            + ty_
            + " → ℕ\n"
        )
        s += "%s %s = elim [ %s ↦ zero | %s (r → h) ↦ suc h ]\n" % (name, lhs, c0, c1)
        return s
    if kind == "h":
        # a hypothesis of the context at the last ordinary index, used in the cases
        last = [
            t
            for t, k in zip(terms[1:] if param else terms, places, strict=False)
            if k in "NS"
        ]
        if not last:
            return None
        q = last[-1]
        s = (
            name
            + " : "
            + " ".join("(%s : %s)" % b for b in binders)
            + " (hy : Q %s) (v : " % q
            + ty_
            + ") → Q %s\n" % q
        )
        s += "%s %s hy v = elim v [ %s ↦ hy | %s r ↦ hy ]\n" % (name, lhs, c0, c1)
        return s
    if kind == "i":
        last = [
            t
            for t, k in zip(terms[1:] if param else terms, places, strict=False)
            if k in "NS"
        ]
        if not last:
            return None
        q = last[-1]
        s = (
            name
            + " : "
            + " ".join("(%s : %s)" % b for b in binders)
            + " (v : "
            + ty_
            + ") (hy : Q %s) → Q %s\n" % (q, q)
        )
        s += "%s %s v hy = elim v [ %s ↦ hy | %s r ↦ hy ]\n" % (name, lhs, c0, c1)
        return s
    if kind == "j":
        last = [
            t
            for t, k in zip(terms[1:] if param else terms, places, strict=False)
            if k in "NS"
        ]
        if not last:
            return None
        q = last[-1]
        s = (
            name
            + " : "
            + " ".join("(%s : %s)" % b for b in binders)
            + " (hy : Q %s) (v : " % q
            + ty_
            + ") → Q %s\n" % q
        )
        s += "%s %s hy %s = hy\n" % (name, lhs, c0)
        s += "%s %s hy (%s r) = hy\n" % (name, lhs, c1)
        return s
    if kind == "d":
        s = (
            name
            + " : "
            + " ".join("(%s : %s)" % b for b in binders)
            + " (v : "
            + ty_
            + ") → "
            + res
            + "\n"
        )
        s += "%s %s %s = %s\n" % (name, lhs, c0, b0)
        s += "%s %s (%s r) = %s\n" % (name, lhs, c1, b1(None))
        return s
    if kind == "e":
        if goal != "n":
            return None
        s = (
            name
            + " : "
            + " ".join("(%s : %s)" % b for b in binders)
            + " → "
            + ty_
            + " → ℕ\n"
        )
        s += "%s %s v = elim v [ %s ↦ zero | %s (r → h) ↦ suc h ]\n" % (
            name,
            lhs,
            c0,
            c1,
        )
        return s
    if kind == "f":
        s = (
            name
            + " : "
            + " ".join("(%s : %s)" % b for b in binders)
            + " (v : "
            + ty_
            + ") → "
            + res
            + "\n"
        )
        s += "%s %s v = elim v [ %s ↦ %s | %s r ↦ %s ]\n" % (
            name,
            lhs,
            c0,
            b0,
            c1,
            b1(None),
        )
        return s
    if kind == "m":
        if goal != "n":
            return None
        nb = name + "x"
        s = "mutual\n"
        for a, b in ((name, nb), (nb, name)):
            s += (
                "  "
                + a
                + " : "
                + " ".join("(%s : %s)" % x for x in binders)
                + " → "
                + ty_
                + " → ℕ\n"
            )
            s += "  %s %s %s = zero\n" % (a, lhs, c0)
            s += "  %s %s (%s r) = suc (%s %s r)\n" % (a, lhs, c1, b, rec_args)
            s += "\n"
        return s


FAMS = [
    "UN",
    "NU",
    "NUN",
    "UUN",
    "UNU",
    "NNU",
    "UNUN",
    "U",
    "UU",
    "XN",
    "NX",
    "FN",
    "NF",
    "RN",
    "NR",
    "ND",
    "NDN",
    "NDU",
    "NG",
    "NGN",
    "UNG",
    "NNG",
    "NNDU",
    "XNF",
    "US",
    "SU",
    "USU",
    "SUS",
    "SD",
    "SG",
    "SDS",
    "pN",
    "pUN",
    "pNU",
    "pS",
    "pND",
    "pNG",
    "qN",
    "qUN",
    "qNU",
    "rN",
    "rUN",
    "rNU",
    "rS",
    "qNG",
    "rND",
    "pU",
    "qU",
    "rU",
    "pSU",
    "ZU",
    "UZ",
    "ZZU",
    "ZUZ",
    "UZZ",
    "ZUN",
    "NUZ",
    "ZD",
    "ZG",
    "ZDN",
    "pZU",
    "qZU",
    "rZU",
    "ZX",
    "ZF",
    "ZR",
    "ZNU",
    "UNZ",
    "ZDU",
    "ZGU",
]
KINDS = [
    ("l", "n"),
    ("l", "q"),
    ("l", "v"),
    ("k", "n"),
    ("h", "n"),
    ("i", "n"),
    ("j", "n"),
    ("c", "n"),
    ("w", "n"),
    ("x", "n"),
    ("e", "n"),
    ("m", "n"),
    ("d", "n"),
    ("f", "n"),
    ("d", "q"),
    ("f", "q"),
    ("d", "v"),
    ("f", "v"),
]
random.seed(719)
count = 0
for fam in FAMS:
    for target in "gci":
        fid = fam + target
        param = fam[0] if fam[0] in "pqr" else None
        places = list(fam[1:] if param else fam)
        d = PRE
        d += family(fid, places, target, param)
        # H: same telescope, a family of goals
        names = ["i%d" % j for j in range(len(places))]
        prevs = []
        p = None
        for j, k in enumerate(places):
            prevs.append(p)
            if k in "NSZ":
                p = names[j]
        tele = " → ".join(
            "(%s : %s)" % (names[j], "ℕ" if k in "NSZ" else ty(k, prevs[j]))
            for j, k in enumerate(places)
        )
        d += "\ndata H%s : %s → Type 0 where\n  h%s : %s → H%s %s\n\n" % (
            fid,
            tele,
            fid,
            " ".join(
                "{%s : %s}" % (names[j], "ℕ" if k in "NSZ" else ty(k, prevs[j]))
                for j, k in enumerate(places)
            ),
            fid,
            " ".join(names),
        )
        oe = [j for j, k in enumerate(places) if k not in "NSZ"]
        # spellings: the same letter at every one-element place, and for two places a sample of mixtures
        assigns = []
        letters = set(SP[places[oe[0]]]) if oe else set("CA")
        for j in oe:
            letters &= set(SP[places[j]])
        for L in sorted(letters):
            assigns.append(({j: L for j in oe}, L * 1))
        if len(oe) >= 2:
            for a, b in [
                ("C", "V"),
                ("V", "C"),
                ("A", "C"),
                ("C", "A"),
                ("V", "A"),
                ("K", "V"),
            ]:
                m = {j: (a if q % 2 == 0 else b) for q, j in enumerate(oe)}
                assigns.append((m, a + b))
        for kind, goal in KINDS:
            gid = "g%s%s%s" % (fid, kind, goal)
            for m, lab in assigns:
                sp = [m.get(j, "-") for j in range(len(places))]
                if not oe:
                    sp = [lab] + ["-"] * (len(places) - 1) if False else sp + [lab]
                t = gen_group(
                    fid, places, kind, goal, sp, "%s-%s" % (gid, lab), "F" + fid, param
                )
                if t:
                    d += t + "\n"
                    count += 1
        fo = os.path.join(OUT, fid)
        os.makedirs(fo, exist_ok=True)
        open(os.path.join(fo, "Lib.antt"), "w").write(d)
        open(os.path.join(fo, "antt-project.json"), "w").write(
            '{"name":"scratch","src":"."}'
        )


# ---- three more folders: blanks of recursive calls (11.2a), equations between constructors of an indexed family (7.3), calls that keep a place (11.3) ----
MORE = """data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record ⊤ : Type 0 where

record Pr : Type 0 where
  fa : ℕ
  fb : ℕ

data Sm (A : Type 0) (a : A) : A → Type 0 where
  sm : Sm A a a

data W (A : Type 0) : ℕ → Type 0 where
  w1 : (m : ℕ) → A → W A m → W A (suc m)
  w2 : (m : ℕ) → A → W A (suc m)

data Vw (A : Type 0) : A → ℕ → Type 0 where
  v : (a : A) (m : ℕ) → Vw A a m

abbrev idn : ℕ → ℕ
idn n = n

abbrev pd : ℕ → ℕ
pd zero = zero
pd (suc n) = n

abbrev first : (A : Type 0) → A → ℕ → A
first A a n = a

abbrev N : ℕ → Type 0
N n = ℕ

shut : ℕ → ℕ
shut n = n

abbrev Up : Type 0
Up = (a : ℕ) (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ suc a ]

"""
# a number, and a term of each type, at several spellings
NUMBER = {
    "a": "%s",
    "b": "(idn %s)",
    "c": "(pd (suc %s))",
    "d": "(first ℕ %s (shut zero))",
}
ETA = {
    "ℕ": "(pd (suc %s))",
    "⊤": "(record {})%.0s",
    "Pr": "(record { fa = (%s).fa; fb = (%s).fb })",
    "(ℕ → ℕ)": "(λ z. %s z)",
}


def more(name, groups):
    fo = os.path.join(OUT, name)
    os.makedirs(fo, exist_ok=True)
    open(os.path.join(fo, "Lib.antt"), "w").write(MORE + "\n".join(groups))
    open(os.path.join(fo, "antt-project.json"), "w").write(
        '{"name":"scratch","src":"."}'
    )
    return len(groups)


blanks, heads = [], []
for t, (A, eta) in enumerate(ETA.items()):
    for L, number in NUMBER.items():
        x = "x" if L in "ab" else eta % (("x",) * eta.count("%"))
        nat = "ℕ" if L in "ac" else "(N zero)"
        rest = f"Vw {A} {x} {number % 'k'} → ((b : {A}) (a : ℕ) → Vw {A} b {number % 'a'}) → ℕ"
        for q, i in enumerate(["k", "(suc k)", "zero", "m", "(pd k)", "(shut k)"]):
            for u, y in enumerate("xy"):
                g = f"gb2{t}{q}{u}-{L}"
                blanks.append(
                    f"{g} : (x y : {A}) (k n : {nat}) → {rest}\n{g} x y k zero t g = k\n{g} x y k (suc m) t g = suc ({g} _ y _ m (g {y} {i}) g)\n"
                )
        for q, i in enumerate(["j", "(suc j)", "zero", "(shut j)"]):
            g = f"gb1{t}{q}-{L}"
            blanks.append(
                f"{g} : (x : {A}) (k : {nat}) → {rest}\n{g} x zero t g = zero\n{g} x (suc zero) t g = zero\n{g} x (suc (suc j)) t g = suc ({g} _ _ (g x {i}) g)\n"
            )
        m = number % "m"
        sides = {"1": f"(w1 {m} %s %s)", "2": f"(w2 {m} %s)%.0s"}
        for c, e in ("11", "22", "12"):
            g = f"gh{t}{c}{e}-{L}"
            over = f"{g} : (m : ℕ) (x y : {A}) (t r : W {A} m) → Sm (W {A} (suc {m})) {sides[c] % (x, 't')} {sides[e] % ('y', 'r')} → Sm {A} x y\n"
            heads.append(
                over
                + (
                    f"{g} m x y t r sm = sm\n"
                    if c == e
                    else f"{g} m x y t r q = elim q [ ]\n"
                )
            )
# a call under a face that an argument's type spells in several ways: it is read once in each branch, in the order of the spelling
BOTH_ENDS = {
    "a": "i = 0 ∨ i = 1",
    "b": "i = 1 ∨ i = 0",
    "c": "(i = 0 ∧ j = 0) ∨ i = 1 ∨ i = 0",
    "d": "(j = 1 ∧ i = 1) ∨ (i = 0 ∧ i = 0) ∨ i = 1",
}
for L, face in BOTH_ENDS.items():
    over = f"(h : (i j : 𝕀) → ([ {face} ] → ℕ) → ℕ) (k n : ℕ) → W ℕ k → ((a : ℕ) → W ℕ a) → Up → (i j : 𝕀) → ℕ [ ]"
    for q, i in enumerate(["m", "(suc m)", "(p m i)", "(p m j)", "(pd (p m i))"]):
        for u, ends in enumerate([["zero n"], ["zero n", "(suc m) zero"]]):
            g, n = f"gbf{q}{u}-{L}", ["n", "(suc n)"][u]
            blanks.append(
                f"{g} : {over}\n"
                + "".join(f"{g} h {end} t g p = λ i j. zero\n" for end in ends)
                + f"{g} h (suc m) {n} t g p = λ i j. h i j ({g} h _ n (g {i}) g p i j)\n"
            )
keeps = []
for t, A in enumerate(ETA):
    for L, number in NUMBER.items():
        nat = "ℕ" if L in "ac" else "(N zero)"
        for q, k in enumerate(["k", "(suc k)", "(shut k)"]):
            g = f"gk{t}{q}-{L}"
            keeps.append(
                f"{g} : (n k : {nat}) (x : {A}) → W ℕ {number % 'n'} → {nat}\n{g} n k x (w1 m zero t) = {g} m k x t\n{g} n k x (w1 m (suc a) t) = suc ({g} (suc m) {k} x (w1 m a t))\n{g} n k x (w2 m a) = k\n"
            )
# a cofibration among the function's own arguments, which a later argument's type spells in several ways
owns = []
for L, face in zip("abcd", ["φ", "φ ∧ φ", "φ ∨ φ", "φ ∧ (φ ∨ φ)"], strict=True):
    nat, number = "ℕ" if L in "ac" else "(N zero)", NUMBER[L]
    s = f"(s : ℕ [ {face} ↦ zero ])"
    for q, order in enumerate(["φ s n", "φ n s", "n φ s"]):
        binders = {"φ": "(φ : 𝔽)", "s": s, "n": f"(n : {nat})"}
        over = " ".join(binders[x] for x in order.split())
        g, w = f"go{q}-{L}", f"gw{q}-{L}"
        at = lambda n, order=order: order.replace("n", n)
        owns.append(
            f"{g} : {over} → ℕ\n{g} {at('zero')} = s\n{g} {at('(suc m)')} = suc ({g} {at('m')})\n"
        )
        owns.append(
            f"{w} : {over} → W ℕ {number % 'n'} → ℕ\n{w} {order} (w1 m a t) = s\n{w} {order} (w2 m a) = m\n"
        )
count += more("blanks", blanks) + more("heads", heads) + more("keeps", keeps)
count += more("owns", owns)
print("folders", len(FAMS) * 2 + 4, "declarations", count)
