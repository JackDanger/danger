#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# gens.py OUT SEED LIMIT PERFILE: families for the claim "what is admitted stays admitted under a substitution for the variables bound OUTSIDE a declaration".
# Run by itself it writes the first grid; gensw.py imports it for the other sets.
# A family: one base text (a declaration in a 'mod _ (..) where' block, or a 'where' helper) and its instances.
import json
import os
import random
import re
import sys

TOK = re.compile(r"(\s+|[(){}.;,])")


def toks(s):
    return [t for t in TOK.split(s) if t != ""]


def words(s):
    return [t for t in toks(s) if not t.isspace()]


def rep_of(term):
    return term if len(words(term)) == 1 else "(" + term + ")"


def subst(text, name, term):
    r = rep_of(term)
    return "".join(r if t == name else t for t in toks(text))


def is_instance(base, inst, name, term):
    # an independent walk over the two finished texts: equal token for token, but that each NAME stands as the term
    b, i, r, j = toks(base), toks(inst), toks(rep_of(term)), 0
    for t in b:
        if t == name:
            if i[j : j + len(r)] != r:
                return False
            j += len(r)
        else:
            if j >= len(i) or i[j] != t:
                return False
            j += 1
    return j == len(i)


TAU = {"N": "ℕ", "P": "ℕ × ℕ", "U": "⊤", "V": "oA", "S": "S1"}


def pre_sort(s):
    PV = " (A : Type 0)" if s == "V" else ""
    ta = " A" if s == "V" else ""
    t = "A" if s == "V" else TAU[s]
    tp = t if len(words(t)) == 1 else "(" + t + ")"
    return f"""
data H{s}{PV} : {tp} → Type 0 where
  h{s} : (m : {t}) → H{s}{ta} m

data A{s}{PV} : {tp} → Type 0 where
  a{s}0 : (m : {t}) → ℕ → A{s}{ta} m
  a{s}1 : (m : {t}) → A{s}{ta} m → A{s}{ta} m

data B{s}{PV} : {tp} → {tp} → Type 0 where
  b{s}0 : (m k : {t}) → ℕ → B{s}{ta} m k
  b{s}1 : (m k : {t}) → B{s}{ta} m k → B{s}{ta} m k

data Bd{s}{PV} : {tp} → {tp} → Type 0 where
  bd{s}0 : (m k : {t}) → ℕ → Bd{s}{ta} m k
  bd{s}1 : (m : {t}) → Bd{s}{ta} m m

data C{s}{PV} (p : {t}) : {tp} → Type 0 where
  c{s}0 : (m : {t}) → ℕ → C{s}{ta} p m
  c{s}1 : (m : {t}) → C{s}{ta} p m → C{s}{ta} p m

data Cd{s}{PV} (p : {t}) : {tp} → Type 0 where
  cd{s}0 : (m : {t}) → ℕ → Cd{s}{ta} p m
  cd{s}1 : H{s}{ta} p → Cd{s}{ta} p p

data D{s}{PV} (p : {t}) : Type 0 where
  d{s}0 : H{s}{ta} p → D{s}{ta} p
  d{s}1 : A{s}{ta} p → D{s}{ta} p → D{s}{ta} p

data E{s}{PV} (p : {t}) : Type 0 where
  e{s}0 : {tp} → E{s}{ta} p
  e{s}1 : (t : {t}) (i : 𝕀) → E{s}{ta} p [ i = 0 ↦ e{s}0 t | i = 1 ↦ e{s}0 p ]
"""


PRE = (
    """data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record ⊤ : Type 0 where

data ⊥ : Type 0 where

record R (n : ℕ) : Type 0 where

kI : 𝕀 → ℕ
kI i = zero

kF : 𝔽 → ℕ
kF φ = zero

data S1 : Type 0 where
  base : S1
  loop : (i : 𝕀) → S1 [ i = 0 ↦ base | i = 1 ↦ base ]
"""
    + "".join(pre_sort(s) for s in "NPUVS")
    + """
data FN : ℕ → Type 0 where
  fN0 : FN zero
  fN1 : (m : ℕ) → ℕ → FN m → FN (suc m)

data GN : ℕ → ℕ → Type 0 where
  gN0 : (m : ℕ) → GN m zero
  gN1 : (m : ℕ) → GN m m → GN m (suc m)

data ZN : ℕ → Type 0 where
  zN0 : ZN zero

data TN : ℕ → ℕ → ℕ → Type 0 where
  tN0 : (m k j : ℕ) → TN (suc m) (suc k) (suc j)
  tN1 : (m k : ℕ) → TN m k zero

data LN (p : ℕ) : Type 0 where
  lN0 : FN p → LN p

data RN : (n : ℕ) → R n → Type 0 where
  rN0 : (m : ℕ) (r : R m) → ℕ → RN m r
  rN1 : (m : ℕ) (r : R m) → RN m r → RN m r

data SN : (n : ℕ) → R n → Type 0 where
  sN0 : (m : ℕ) → ℕ → SN m (record {})

data FP : (ℕ × ℕ) → Type 0 where
  fP0 : (a b : ℕ) → ℕ → FP (a , b)
  fP1 : (a b : ℕ) → FP (a , b) → FP (a , b)

data GP : (ℕ × ℕ) → Type 0 where
  gP0 : (a : ℕ) → GP (a , a)

data FU : ⊤ → Type 0 where
  fU0 : ℕ → FU (record {})
  fU1 : (m : ⊤) → FU m → FU (record {})
"""
)


# a constructor: (name, fields, indices). A field: (variable, kind, indices of a recursive field). Kinds: x an index-sorted variable, n ℕ, r recursive,
# a a field at A p, h a field at H p, f a field at FN p, w a field at R m, i a dimension. P0 is the first parameter as the match's type has it.
def fams(s):
    F = {
        "A": (
            0,
            1,
            [
                (f"a{s}0", [("m", "x"), ("j", "n")], ["m"]),
                (f"a{s}1", [("m", "x"), ("x", "r", ["m"])], ["m"]),
            ],
        ),
        "B": (
            0,
            2,
            [
                (f"b{s}0", [("m", "x"), ("k", "x"), ("j", "n")], ["m", "k"]),
                (
                    f"b{s}1",
                    [("m", "x"), ("k", "x"), ("x", "r", ["m", "k"])],
                    ["m", "k"],
                ),
            ],
        ),
        "Bd": (
            0,
            2,
            [
                (f"bd{s}0", [("m", "x"), ("k", "x"), ("j", "n")], ["m", "k"]),
                (f"bd{s}1", [("m", "x")], ["m", "m"]),
            ],
        ),
        "C": (
            1,
            1,
            [
                (f"c{s}0", [("m", "x"), ("j", "n")], ["m"]),
                (f"c{s}1", [("m", "x"), ("x", "r", ["m"])], ["m"]),
            ],
        ),
        "Cd": (
            1,
            1,
            [
                (f"cd{s}0", [("m", "x"), ("j", "n")], ["m"]),
                (f"cd{s}1", [("g", "h")], ["P0"]),
            ],
        ),
        "D": (
            1,
            0,
            [
                (f"d{s}0", [("g", "h")], []),
                (f"d{s}1", [("y", "a"), ("x", "r", [])], []),
            ],
        ),
        "E": (
            1,
            0,
            [(f"e{s}0", [("t", "x")], []), (f"e{s}1", [("t", "x"), ("i", "i")], [])],
        ),
    }
    if s == "N":
        F.update(
            {
                "F": (
                    0,
                    1,
                    [
                        ("fN0", [], ["zero"]),
                        ("fN1", [("m", "x"), ("j", "n"), ("x", "r", ["m"])], ["suc m"]),
                    ],
                ),
                "G": (
                    0,
                    2,
                    [
                        ("gN0", [("m", "x")], ["m", "zero"]),
                        ("gN1", [("m", "x"), ("x", "r", ["m", "m"])], ["m", "suc m"]),
                    ],
                ),
                "Z": (0, 1, [("zN0", [], ["zero"])]),
                "T": (
                    0,
                    3,
                    [
                        (
                            "tN0",
                            [("m", "x"), ("k", "x"), ("j", "x")],
                            ["suc m", "suc k", "suc j"],
                        ),
                        ("tN1", [("m", "x"), ("k", "x")], ["m", "k", "zero"]),
                    ],
                ),
                "L": (1, 0, [("lN0", [("y", "f")], [])]),
                "R": (
                    0,
                    2,
                    [
                        ("rN0", [("m", "x"), ("r", "w"), ("j", "n")], ["m", "r"]),
                        (
                            "rN1",
                            [("m", "x"), ("r", "w"), ("x", "r", ["m", "r"])],
                            ["m", "r"],
                        ),
                    ],
                ),
                "S": (0, 2, [("sN0", [("m", "x"), ("j", "n")], ["m", "record {}"])]),
            }
        )
    if s == "P":
        F.update(
            {
                "F": (
                    0,
                    1,
                    [
                        ("fP0", [("a", "n"), ("b", "n"), ("j", "n")], ["(a , b)"]),
                        (
                            "fP1",
                            [("a", "n"), ("b", "n"), ("x", "r", ["(a , b)"])],
                            ["(a , b)"],
                        ),
                    ],
                ),
                "G": (0, 1, [("gP0", [("a", "n")], ["(a , a)"])]),
            }
        )
    if s == "U":
        F.update(
            {
                "F": (
                    0,
                    1,
                    [
                        ("fU0", [("j", "n")], ["record {}"]),
                        ("fU1", [("m", "x"), ("x", "r", ["m"])], ["record {}"]),
                    ],
                ),
            }
        )
    return F


FILLS = {
    "A": ["X", "n", "K", "Q", "J", "M", "L"],
    "B": ["Xn", "nX", "XY", "XX", "nk", "XK", "XJ"],
    "Bd": ["Xn", "nX", "XY", "XX", "nk"],
    "C": ["Xn", "nX", "XX", "XY", "XK", "Kn", "XJ", "XM", "XL", "Jn", "Mn", "Ln"],
    "Cd": ["Xn", "nX", "XX", "XY"],
    "D": ["X", "K", "Q", "J", "M", "L"],
    "E": ["X", "K", "Q", "J", "M", "L"],
    "F": ["X", "n", "K", "Q"],
    "G": ["Xn", "nX", "XY", "X", "Q", "K"],
    "Z": ["K", "X"],
    "T": ["XYZ", "XnZ", "nXZ", "XXZ", "KYZ"],
    "L": ["X", "K"],
    "R": ["XW", "nw", "XE", "KE"],
    "S": ["XW", "nw", "XE"],
}

KFORM = {"N": "suc ox", "P": "(ox.1 , ox.0)", "S": "loop oi"}


def fill_term(s, c, place0):
    if c == "X":
        return "ox"
    if c == "Y":
        return "oy"
    if c == "n":
        return "n"
    if c == "k":
        return "n2"
    if c == "K":
        return KFORM.get(s)
    if c == "Q":
        return "(oa , ob)" if s == "P" else None  # a pair of two outer variables at ℕ
    if c == "Z":
        return "zero"
    if c == "W":
        return "ow"
    if c == "w":
        return "r0"
    if c == "E":
        return "record {}"
    if c == "J":
        return "coe 0 oi (_. ℕ) ox" if s == "N" else None
    if c == "M":
        return "hcom 0 1 ox [ oφ ↦ _. ox ]" if s == "N" else None
    if c == "L":
        return "hcom 0 1 ox [ oi = 0 ↦ _. ox ]" if s == "N" else None
    # three letters of the widening; no fill of the old grid has them
    if c == "H":
        return (
            "hh oa n" if s == "N" else None
        )  # a known function at an outer variable and an own binder
    if c == "O":
        return "of n" if s == "N" else None  # an outer function at an own binder
    if c == "P":
        return (
            "hs nn ox" if s == "S" else None
        )  # an outer point of the circle beneath a function that is stuck on an own binder at 'loop'


def par(t):
    return (
        t
        if len(words(t)) == 1 or (t.startswith("(") and t.endswith(")"))
        else "(" + t + ")"
    )


def head(t):
    w = [x for x in words(t) if x != "("]
    return w[0] if w and w[0] in ("zero", "suc") else None


FLAGS = {}
GOALS = ["c", "o", "q", "i", "b", "e", "f", "g", "h"]
FORMS = ["cl", "cr", "cn", "cm", "le", "lh", "ln", "lm", "te", "th", "tn", "tm"]


def mk_decl(s, fam, fill, goal, form):  # noqa: C901 (a branch for each goal and form)
    F = fams(s)
    if fam not in F:
        return None
    np_, ni, ctors = F[fam]
    if len(fill) != np_ + ni:
        return None
    ta = " oA" if s == "V" else ""
    terms = []
    for c in fill:
        t = fill_term(s, c, terms[0] if terms else None)
        if t is None:
            return None
        terms.append(t)
    P0 = terms[0] if np_ else None
    idx = terms[np_:]
    tau = TAU[s]
    own = []
    for c, t in zip(fill, terms, strict=False):
        if c in "nk" and (t, tau) not in own:
            own.append((t, tau))
        if c == "w":
            own.append((t, "R " + par(terms[0])))
        if c in "HO" and ("n", tau) not in own:
            own.append(("n", tau))
        if c == "P" and ("nn", "ℕ") not in own:
            own.append(("nn", "ℕ"))
    outer_terms = [t for c, t in zip(fill, terms, strict=False) if c in "XYKQJMLHOP"]
    ot = outer_terms[0] if outer_terms else "ox"
    H = f"H{s}{ta}"
    h = f"h{s}"
    if goal == "c":
        G = "ℕ"
    elif goal in "oq":
        G = f"{H} {par(ot)}"
    elif goal == "e":
        G = "(j3 : 𝕀) → S1 [ j3 = 0 ↦ loop oi ]"
    elif goal == "f":
        G = "[ oφ ] → ℕ"
    elif goal == "g":
        G = "HN (hcom 0 1 o0 [ oφ ↦ _. o0 ])"
    elif goal == "h":
        G = "HN (hcom 0 1 o0 [ oi = 0 ↦ _. o0 ])"
    else:
        if not ni:
            return None
        G = f"{H} {par(idx[0])}"
    if goal == "q":
        own.append(("q", G))
    if not any(c in "XYKQWJMLHOP" for c in fill) and goal not in "oqefgh":
        return None
    ST = f"{fam}{s}{ta} " + " ".join(par(t) for t in terms)

    def inst(t):
        return t.replace("P0", P0) if P0 else t

    def possible(c):
        return not any(
            head(inst(a)) and head(b) and head(inst(a)) != head(b)
            for a, b in zip(c[2], idx, strict=False)
        )

    mode = form[1]
    live = [c for c in ctors if possible(c)]
    # does a case's index equation bear on a bare outer variable otherwise than by giving it to a variable of the constructor's? (by shape, not by antt)
    flag = set()
    fidx = fill[np_:]
    for c in live:
        fv = [x[0] for x in c[1]]
        for pl, (a, fc) in enumerate(zip(c[2], fidx, strict=False)):
            if fc not in "XYW":
                continue
            if a == "P0":
                flag.add("same" if P0 == idx[pl] else "param")
            elif a not in fv:
                flag.add("con")
            else:
                for p2, a2 in enumerate(c[2]):
                    if p2 != pl and a2 == a:
                        if fidx[p2] in "nkw":
                            pass
                        elif idx[p2] == idx[pl]:
                            flag.add("same")
                        elif fidx[p2] in "XYW":
                            flag.add("rep")
                        else:
                            flag.add("con")
    if (
        mode == "m"
        and np_
        and fill[0] in "XY"
        and any(x[1] == "f" for c in live for x in c[1])
    ):
        flag.add("con")
    FLAGS[(s, fam, fill, form)] = sorted(flag)

    def pat(c, repl=None, hyp=False):
        ps = []
        for f in c[1]:
            if repl and f[0] == repl[0]:
                ps.append(repl[1])
            elif hyp and f[1] == "r":
                ps.append(f"({f[0]} → ih)")
            else:
                ps.append(f[0])
        return " ".join([c[0]] + ps)

    def body(c, hyp=None, call=None):
        rec = hyp or call
        if goal == "c":
            return (f"suc {hyp}" if hyp else f"suc ({call})") if rec else "zero"
        if goal == "o":
            return rec or f"{h} {par(ot)}"
        if goal == "q":
            return rec or "q"
        if goal == "e":
            return rec or "λ j3. loop oi"
        if goal == "f":
            return rec or "[ oφ ↦ zero ]"
        if goal == "g":
            return rec or "hN (hcom 0 1 o0 [ oφ ↦ _. o0 ])"
        if goal == "h":
            return rec or "hN (hcom 0 1 o0 [ oi = 0 ↦ _. o0 ])"
        rf = [f for f in c[1] if f[1] == "r"]
        if rec and rf and rf[0][2][:1] == c[2][:1]:
            return rec
        if goal == "b":
            return f"{h} _"
        return f"{h} {par(inst(c[2][0]))}"

    def fresh(c):
        return (c[0], [(f[0] + "2",) + tuple(f[1:]) for f in c[1]], c[2])

    cases = []
    used = False
    for c in live:
        rf = [f for f in c[1] if f[1] == "r"]
        if mode == "h" and rf:
            used = True
            cases.append((pat(c, hyp=True), body(c, hyp="ih")))
        elif mode == "r" and rf:
            used = True
            args = []
            for ((nm, _),) in zip(own, strict=False):
                if nm == "q":
                    args.append("q")
                    continue
                if nm not in terms:
                    args.append(nm)
                    continue  # an own binder that stands only inside a fill's term
                pl = terms.index(nm)
                args.append(nm if pl < np_ else par(rf[0][2][pl - np_]))
            cases.append((pat(c), body(c, call=" ".join(["@"] + args + [rf[0][0]]))))
        elif mode == "n" and not used and any(f[1] == "n" for f in c[1]):
            used = True
            f = [f for f in c[1] if f[1] == "n"][-1]
            cases.append((pat(c, (f[0], "zero")), body(c)))
            cases.append((pat(c, (f[0], "(suc j2)")), body(c)))
        elif mode == "m" and not used and any(f[1] in "rahf" for f in c[1]):
            used = True
            f = [f for f in c[1] if f[1] in "rahf"][0]
            if f[1] == "r":
                alts = ctors
            elif f[1] == "a":
                alts = F["A"][2]
            elif f[1] == "f":
                alts = F["F"][2]
            else:
                alts = [(h, [("m", "x")], ["m"])]
            for a in alts:
                a2 = fresh(a)
                cases.append((pat(c, (f[0], par(pat(a2)))), body(c)))
        else:
            cases.append((pat(c), body(c)))
    if mode in "hrnm" and not used:
        return None
    names = " ".join(n for n, _ in own)
    bs = "".join(f"({n} : {t}) " for n, t in own)
    sig = f"@ : {bs}{'→ ' if own else ''}{ST} → {G}"
    sp = (" " + names) if names else ""
    if form[0] == "c":
        if not cases:
            return None
        lines = [f"@{sp} {par(p)} = {b}" for p, b in cases]
    else:
        arms = " | ".join(f"{p} ↦ {b}" for p, b in cases)
        br = f"[ {arms} ]" if cases else "[ ]"
        lines = [f"@{sp} v = elim v {br}" if form[0] == "l" else f"@{sp} = elim {br}"]
    return "\n".join([sig] + lines)


OUTER = {"o0", "oA", "ox", "oy", "oa", "ob", "ow", "oi", "oj", "oφ"}
NEW = {"ny", "nz", "ng", "np", "ngp", "ngu", "ngv", "ngw", "ngs", "ni"}
LOCAL0 = [
    "m",
    "k",
    "j",
    "x",
    "y",
    "g",
    "t",
    "i",
    "a",
    "b",
    "r",
    "n",
    "n2",
    "r0",
    "q",
    "v",
    "ih",
    "j3",
    "s",
]
LOCAL = set(LOCAL0) | {l + "2" for l in LOCAL0}
SYMS = set(
    ": → ( ) = ↦ | [ ] elim λ . , _ Type 0 1 𝕀 𝔽 × record { } ; @ coe hcom".split()
)


def globals_of(pre):
    g = set()
    for l in pre.split("\n"):
        m = re.match(r"^(?:data|record|abbrev)?\s*(\S+)(?: \(.*\))? :", l)
        if m:
            g.add(m.group(1))
    return g


def tele_of(s, text):
    tab = [
        ("oA", "Type 0", "T"),
        ("ox", TAU[s], s),
        ("oy", TAU[s], s),
        ("oa", "ℕ", "N"),
        ("ob", "ℕ", "N"),
        ("ow", "R ox", "W"),
        ("oi", "𝕀", "I"),
        ("oj", "𝕀", "I"),
        ("oφ", "𝔽", "C"),
    ]
    need = set(words(text)) & OUTER
    for _ in range(3):
        for n, t, _k in tab:
            if n in need:
                need |= set(words(t)) & OUTER
    return [e for e in tab if e[0] in need]


INST = {
    "N": [
        ("c1", "zero", []),
        ("c2", "suc zero", []),
        ("k1", "suc ny", [("ny", "ℕ")]),
        ("n1", "ng ny", [("ng", "ℕ → ℕ"), ("ny", "ℕ")]),
        ("n2", "np.0", [("np", "ℕ × ℕ")]),
    ],
    "P": [
        ("c1", "zero , suc zero", []),
        ("k1", "ny , nz", [("ny", "ℕ"), ("nz", "ℕ")]),
        ("k2", "suc ny , zero", [("ny", "ℕ")]),
        ("n1", "ngp ny", [("ngp", "ℕ → ℕ × ℕ"), ("ny", "ℕ")]),
    ],
    "U": [("c1", "record {}", []), ("n1", "ngu ny", [("ngu", "ℕ → ⊤"), ("ny", "ℕ")])],
    "V": [("n1", "ngv ny", [("ngv", "ℕ → oA"), ("ny", "ℕ")])],
    "S": [
        ("c1", "base", []),
        ("k1", "loop ni", [("ni", "𝕀")]),
        ("n1", "ngs ny", [("ngs", "ℕ → S1"), ("ny", "ℕ")]),
    ],
    "W": [
        ("c1", "record {}", []),
        ("n1", "ngw ny", [("ngw", "ℕ → R ox"), ("ny", "ℕ")]),
    ],
    "T": [
        ("t1", "⊤", []),
        ("t2", "ℕ × ℕ", []),
        ("t3", "ℕ → ⊤", []),
        ("t4", "ℕ", []),
        ("t5", "R o0", []),
    ],
    "I": [("d0", "0", []), ("d1", "1", [])],
    "C": [
        ("f1", "0 = 0", []),
        ("f2", "ni = ni", [("ni", "𝕀")]),
        ("e1", "0 = 1", []),
        ("n1", "ni = 0", [("ni", "𝕀")]),
    ],
}
SAME = {"oy": "ox", "ob": "oa", "oj": "oi"}


def instances(tele, decl):
    names = [e[0] for e in tele]
    out = []
    for n, t, k in tele:
        L = list(INST[k])
        if n in SAME and SAME[n] in names:
            L.append(("v1", SAME[n], []))
        for lab, term, new in L:
            if k == "I" and re.search(r"(?<!\S)" + n + " = " + term + r"(?!\S)", decl):
                lab = "f" + lab  # a face of the text is made true
            out.append((n, lab, term, new))
    return out


def new_tele(tele, n, term, new):
    out = []
    seen = False
    for e in tele:
        if e[0] == n:
            seen = True
            out += [(a, b, "") for a, b in new]
        else:
            out.append((e[0], subst(e[1], n, term) if seen else e[1], e[2]))
    return out


def check_scope(tele, decl, extra=()):
    sc = {"o0"}
    for n, t, _ in tele:
        assert (set(words(t)) & (OUTER | NEW)) <= sc, ("telescope", tele)
        sc.add(n)
    assert (set(words(decl)) & (OUTER | NEW)) <= sc | set(extra), ("scope", tele, decl)


def render(fid, lab, carrier, tele, blocks, above=""):
    return above + render0(fid, lab, carrier, tele, blocks)


def render0(fid, lab, carrier, tele, blocks):
    tl = "(o0 : ℕ)" + "".join(f" ({n} : {t})" for n, t, _ in tele)
    body = "\n".join(blocks)
    if carrier == "M":
        return (
            f"mod _ {tl} where\n" + "\n".join("  " + l for l in body.split("\n")) + "\n"
        )
    nm = " ".join(["o0"] + [n for n, _, _ in tele])
    return (
        f"W{fid}-{lab} : {tl} → ℕ\nW{fid}-{lab} {nm} = zero\n  where\n"
        + "\n".join("    " + l for l in body.split("\n"))
        + "\n"
    )


def witness(name, ty, kind, term):
    if kind == "I":
        return f"{name} : ℕ\n{name} = kI {rep_of(term)}"
    if kind == "C":
        return f"{name} : ℕ\n{name} = kF {rep_of(term)}"
    return f"{name} : {ty}\n{name} = {rep_of(term)}"


def family(fid, s, carrier, decl, G):
    for w in words(decl):
        assert w in LOCAL or w in OUTER or w in G or w in SYMS, (
            "unclassified token",
            w,
            decl,
        )
    assert not (set(words(decl)) & NEW)
    tele = tele_of(s, decl)
    check_scope(tele, decl)
    assert any(e[0] in words(decl) for e in tele)
    out = [
        ("b", render(fid, "b", carrier, tele, [decl.replace("@", f"g{fid}-b")]), None)
    ]
    for n, lab, term, new in instances(tele, decl):
        if n not in words(decl) and not any(n in words(e[1]) for e in tele):
            continue
        ty, kind = [(e[1], e[2]) for e in tele if e[0] == n][0]
        nt = new_tele(tele, n, term, new)
        v = n[1:]
        # by text
        d = subst(decl, n, term)
        assert is_instance(decl, d, n, term)
        check_scope(nt, d)
        L = f"{v}{lab}t"
        if carrier == "M":
            out.append(
                (
                    L,
                    render(
                        fid,
                        L,
                        carrier,
                        nt,
                        [
                            witness(f"w{fid}-{L}", ty, kind, term),
                            d.replace("@", f"g{fid}-{L}"),
                        ],
                    ),
                    (n, lab, term, "t"),
                )
            )
        else:
            # antt reports a 'where' helper under its enclosing function's name, so the witness stands in a block of its own above
            wt = (
                render(fid, L, "M", nt, [witness(f"w{fid}-{L}", ty, kind, term)]) + "\n"
            )
            out.append(
                (
                    L,
                    render(
                        fid, L, carrier, nt, [d.replace("@", f"g{fid}-{L}")], above=wt
                    ),
                    (n, lab, term, "t"),
                )
            )
        if kind in "IC":
            continue  # 'a signature must be a type, not 𝕀, 𝔽 or [φ]' (run): no definition can stand for a dimension or a face
        # by definition
        L = f"{v}{lab}d"
        dn = f"x{fid}-{L}"
        d = subst(decl, n, dn)
        assert is_instance(decl, d, n, dn)
        check_scope(nt, d, [dn])
        later = any(n in words(e[1]) for e in tele)
        if carrier == "M" and not later:
            df = f"abbrev {dn} : {ty}\n{dn} = {rep_of(term)}"
            out.append(
                (
                    L,
                    render(fid, L, carrier, nt, [df, d.replace("@", f"g{fid}-{L}")]),
                    (n, lab, term, "d"),
                )
            )
        else:
            # a 'where' block takes no 'abbrev', and a later parameter's type may name the variable: the definition stands above the block,
            # as a function of the parameters before it and of the new ones, and the text has its call
            use = (set(words(ty)) | set(words(term))) & OUTER
            for e in reversed(tele):
                if e[0] in use:
                    use |= set(words(e[1])) & OUTER
            pre = (
                ([("o0", "ℕ", "")] if "o0" in use else [])
                + [e for e in tele[: [e[0] for e in tele].index(n)] if e[0] in use]
                + [(a, b, "") for a, b in new]
            )
            if kind in "IC" and pre:
                continue  # the grammar of a dimension or a face has no call: this instance cannot be made by definition
            bs = "".join(f"({a} : {b}) " for a, b, _ in pre)
            call = " ".join([dn] + [a for a, _, _ in pre])
            df = f"abbrev {dn} : {bs}{'→ ' if pre else ''}{ty}\n{call} = {rep_of(term)}\n\n"
            d = subst(decl, n, call)
            assert is_instance(decl, d, n, call)
            nt3 = new_tele(tele, n, call, new)
            check_scope(
                [(a, " ".join(w for w in words(b) if w != dn), c) for a, b, c in nt3],
                d,
                [dn],
            )
            out.append(
                (
                    L,
                    render(
                        fid, L, carrier, nt3, [d.replace("@", f"g{fid}-{L}")], above=df
                    ),
                    (n, lab, term, "D"),
                )
            )
    return out


def main():
    out, seed, limit, per = (
        sys.argv[1],
        int(sys.argv[2]),
        int(sys.argv[3]),
        int(sys.argv[4]),
    )
    want = {}
    for a in sys.argv[5:]:
        x, y = a.split(":")
        want.setdefault(int(x), set()).add(y)
    G = globals_of(PRE)
    assert not (G & (OUTER | NEW | LOCAL)), G & (OUTER | NEW | LOCAL)
    assert not (LOCAL & (OUTER | NEW)) and not (OUTER & NEW)
    shapes = []
    seen = set()
    for s in "NPUVS":
        for fam in fams(s):
            for fill in FILLS[fam]:
                for goal in GOALS:
                    for form in FORMS:
                        d = mk_decl(s, fam, fill, goal, form)
                        if d is None or (s, d) in seen:
                            continue
                        seen.add((s, d))
                        for carrier in "MW":
                            shapes.append((s, fam, fill, goal, form, carrier, d))
    total = len(shapes)
    random.Random(seed).shuffle(shapes)
    if limit:
        shapes = shapes[:limit]
    cub = lambda sh: sh[0] == "S" or bool(set(words(sh[6])) & {"oi", "oj", "oφ"})
    shapes.sort(
        key=lambda sh: (cub(sh),)
    )  # a stable sort: the cubical families in files of their own
    meta = []
    files = {}
    cnt = {False: 0, True: 0}
    for fid, sh in enumerate(shapes):
        s, fam, fill, goal, form, carrier, d = sh
        c = cub(sh)
        folder = ("q" if c else "p") + "%04d" % (cnt[c] // per)
        cnt[c] += 1
        if want and fid not in want:
            continue
        parts = family(fid, s, carrier, d, G)
        files.setdefault(folder, []).append("\n".join(p[1] for p in parts))
        meta.append(
            dict(
                fid=fid,
                folder=folder,
                s=s,
                fam=fam,
                fill=fill,
                goal=goal,
                form=form,
                carrier=carrier,
                decl=d,
                flag=FLAGS[(s, fam, fill, form)],
                parts=[dict(label=p[0], n=len(p[1]), sub=p[2]) for p in parts],
            )
        )
        if fid in want:
            for p in parts:
                if p[0] == "b" or p[0] in want[fid]:
                    print(p[1])
    if want:
        return
    for folder, L in files.items():
        p = os.path.join(out, folder)
        os.makedirs(p, exist_ok=True)
        open(os.path.join(p, "Lib.antt"), "w").write(PRE + "\n" + "\n".join(L))
        open(os.path.join(p, "antt-project.json"), "w").write(
            '{"name":"scratch","src":"."}'
        )
    json.dump(meta, open(out.rstrip("/") + ".meta.json", "w"), ensure_ascii=False)
    print(
        "shapes in the grid",
        total,
        "families written",
        len(meta),
        "files",
        len(files),
        "instances",
        sum(len(m["parts"]) - 1 for m in meta),
    )


if __name__ == "__main__":
    main()
