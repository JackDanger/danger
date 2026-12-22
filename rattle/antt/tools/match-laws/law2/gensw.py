#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# gensw.py OUT PERFILE WHAT : families for LAW 2 (substitution for the variables bound outside a declaration), as texts for antt.
#   WHAT = old   the first grid of 28,030 families (gens.py's, the same numbering at seed 1), module blocks only
#          wide  THE WIDENING, with hard shapes as seeds
#          dim   outer dimensions and cofibrations
#          own   wide's and dim's single functions, with a cofibration among their own arguments: the first, or the last
# It writes TWO sister sets: OUT/v/<folder>/Lib.antt   THE VERDICTS: each family's base and its instances, as gens.py writes them;
#                            OUT/e/<folder>/Lib.antt   THE TERMS: the same declarations marked 'abbrev', each with a renamed copy, and for each instance L three lines by 'rfl0':
#                                 eFID-L : the instance's function ≡ the base's at σ (the law's second half) ; cFID-L : the base at σ ≡ its copy at σ ; qFID-L : the instance ≡ its copy  (two controls)
# and OUT/meta.json: for each family its gap, shape, text and tags; for each instance the variable, the term, the way (t by text, d or D by a definition) and ITS TAGS, by which sort.py sorts a failure:
#   x14: 'face' | 'call' | 'later' | 'plain'   σ gives an equation's type one element or makes it a record: THE EXCEPTION of section 1.4, and which of its three places the family was built for ('plain': none of them)
#   nolaw: 'false-face'                         section 1.5: σ makes a face of Γ false
#   k3: true                                    (no family today) beneath a formal hcom, box, cap, V, vin, vproj that spells a variable which a step removes: not claimed until the witness has arms for them (1.3, K3)
#   blank: true                                 a body holds '_': it goes through the metavariable unifier, which is outside both laws (1.5)
import collections
import json
import os
import random
import re
import sys

try:
    from . import gens as G
except ImportError:  # run by its path
    import gens as G

words, par = G.words, G.par

EXTRA = """
data IdR (A : Type 0) (a : A) : A → Type 0 where
  rfl0 : IdR A a a

data KL : Type 0 where
  kl0 : KL
  kl1 : ℕ → KL → KL
data KV : ℕ → Type 0 where
  kv0 : KV zero
  kv1 : (m : ℕ) → ℕ → KV m → KV (suc m)
data WI (A : Type 0) : ℕ → Type 0 where
  wi0 : WI A zero
  wi1 : (m : ℕ) → A → WI A m → WI A (suc m)
  wi2 : (m : ℕ) → A → WI A (suc m)
  wi3 : (m : ℕ) → WI A (suc m)

data WJ (A : Type 0) : (n : ℕ) → WI A n → Type 0 where
  wj1 : (m : ℕ) (x : A) (t : WI A m) → WJ A (suc m) (wi1 m x t)
  wj2 : (m : ℕ) (x : A) → WJ A (suc m) (wi2 m x)

data LA (A : Type 0) : Type 0 where
  lnl : LA A
  lcn : A → LA A → LA A
data AL (A : Type 0) : LA A → Type 0 where
  al : (l : LA A) → AL A l
data TA (A : Type 0) : Type 0 where
  tlf : A → TA A
  ttp : TA A
  tnd : TA A → TA A → TA A
data AT (A : Type 0) : TA A → Type 0 where
  atr : (t : TA A) → AT A t

data SG : Type 0 where
  spt : SG
  snx : SG → SG
  slp : (i : 𝕀) → SG [ i = 0 ↦ spt | i = 1 ↦ spt ]

abbrev idA : (A : Type 0) → A → A
idA A a = a

abbrev tlA : (A : Type 0) → LA A → LA A
tlA A lnl = lnl
tlA A (lcn a l) = l

abbrev kA : (A : Type 0) → A → A → A
kA A a b = a

abbrev hh : ℕ → ℕ → ℕ
hh x y = (elim x as (λ _. ℕ → ℕ) [ zero ↦ λ n. n | suc _ ↦ λ n. suc n ]) y

abbrev idf : ℕ → ℕ
idf a = a

abbrev sucf : ℕ → ℕ
sucf a = suc a

abbrev kzf : ℕ → ℕ
kzf a = zero

abbrev pdf : ℕ → ℕ
pdf x = elim x as (λ _. ℕ) [ zero ↦ zero | suc n ↦ n ]

abbrev hs : ℕ → S1 → S1
hs n x = (elim x as (λ _. ℕ → S1) [ base ↦ λ _. base | loop i ↦ λ n′. (elim n′ as (λ _. (k : 𝕀) → S1 [ k = 0 ↦ base | k = 1 ↦ base ]) [ zero ↦ λ _. base | suc _ ↦ λ k. loop k ]) i ]) n

abbrev sndf : ℕ → S1 → S1
sndf n x = x

abbrev kbf : ℕ → S1 → S1
kbf n x = base

data EE (T : Type 0) (t : T) : T → Type 0 where
  ce : EE T t t

data E2 (T : Type 0) : T → T → ℕ → Type 0 where
  c2 : (t : T) (k : ℕ) → E2 T t t (suc k)

data XX (F : Type 0) (G : ℕ → ℕ → F) : F → ℕ → ℕ → ℕ → Type 0 where
  cx : (f f3 m : ℕ) → XX F G (G f f3) (suc f3) m m

data WW (F : Type 0) : F → Type 0 where
  w0 : (t : F) → WW F t
  w1 : (t : F) → WW F t → WW F t

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)

data EF (F : ℕ → Type 0) : (y : ℕ) → F y → F y → Type 0 where
  ef : (f : ℕ) (m : F (suc f)) → EF F (suc f) m m

data EG (F : ℕ → Type 0) : (y : ℕ) → F y → Type 0 where
  eg0 : (f : ℕ) (m : F f) → EG F f m
  eg1 : (f : ℕ) (m : F f) → EG F f m → EG F f m

abbrev Fc : ℕ → Type 0
Fc _ = ℕ

abbrev Ft : ℕ → Type 0
Ft _ = ⊤

abbrev Fr : ℕ → Type 0
Fr n = R n

abbrev Fp : ℕ → Type 0
Fp _ = ℕ × ℕ

abbrev Fu : ℕ → Type 0
Fu _ = ℕ → ⊤

abbrev Fz : ℕ → Type 0
Fz n = elim n as (λ _. Type 0) [ zero ↦ ⊤ | suc _ ↦ ℕ ]

abbrev Kc : S1 → Type 0
Kc _ = ℕ

abbrev Kt : S1 → Type 0
Kt _ = ⊤

abbrev Kn : S1 → Type 0
Kn x = elim x as (λ _. Type 0) [ base ↦ ℕ | loop i ↦ ℕ ]

abbrev Ku : S1 → Type 0
Ku x = elim x as (λ _. Type 0) [ base ↦ ⊤ | loop i ↦ ⊤ ]

abbrev KP : ((i : 𝕀) → Type 0 [ i = 0 ↦ ⊤ | i = 1 ↦ ⊤ ]) → S1 → Type 0
KP p x = elim x as (λ _. Type 0) [ base ↦ ⊤ | loop i ↦ p i ]

data D2 (s : S1) : Type 0 where
  d0 : D2 s
  d1 : D2 s

data IS : S1 → Type 0 where
  is0 : (s : S1) → ℕ → IS s

data T2 : Type 0 where
  pt : T2
  lp : (i : 𝕀) → T2 [ i = 0 ↦ pt | i = 1 ↦ pt ]
  lq : (i : 𝕀) → T2 [ i = 0 ↦ pt | i = 1 ↦ pt ]
  surf : (i j : 𝕀) → T2 [ i = 0 ↦ lq j | i = 1 ↦ lq j | j = 0 ↦ lp i | j = 1 ↦ lp i ]

abbrev hq : ℕ → T2 → S1
hq n x = elim x as (λ _. S1) [ pt ↦ base | lp i ↦ hs n (loop i) | lq i ↦ base | surf i j ↦ hs n (loop i) ]

abbrev kq : ℕ → T2 → S1
kq n x = base

data SU : Type 0 where
  north : SU
  south : SU
  merid : (a : ℕ) (i : 𝕀) → SU [ i = 0 ↦ north | i = 1 ↦ south ]

abbrev hm : ℕ → SU → S1
hm n x = elim x as (λ _. S1) [ north ↦ base | south ↦ base | merid a i ↦ hs n (loop i) ]

abbrev km : ℕ → SU → S1
km n x = base

data DK : ℕ → Type 0 where
  dk : (k : ℕ) → DK k

data E7 (g : ℕ → ℕ) : ℕ → ℕ → ℕ → Type 0 where
  c7 : (k f : ℕ) → E7 g f (g f) k

data E3 (g : ℕ → ℕ) : ℕ → ℕ → ℕ → Type 0 where
  c3 : (f2 f : ℕ) → E3 g (suc f2) f (g f)

abbrev hp : ℕ → ℕ × ℕ → ℕ × ℕ
hp x z = (elim x as (λ _. ℕ × ℕ → ℕ × ℕ) [ zero ↦ λ w. w | suc _ ↦ λ w. (w.1 , w.0) ]) z

data WP : ℕ × ℕ → Type 0 where
  cw : (w : ℕ × ℕ) → WP w

data Fz0 : ℕ → Type 0 where
  fz : Fz0 zero

abbrev hb : ℕ → ⊥ → ⊥
hb x v = (elim x as (λ _. ⊥ → ⊥) [ zero ↦ λ w. w | suc _ ↦ λ w. w ]) v

abbrev fst2 : ℕ → ℕ → ℕ
fst2 a b = a

abbrev snd2 : ℕ → ℕ → ℕ
snd2 a b = b

abbrev pd2 : ℕ → ℕ → ℕ
pd2 a b = pdf a

abbrev kz2 : ℕ → ℕ → ℕ
kz2 a b = zero
"""
G.OUTER |= {"of", "oh", "og", "oF", "oG", "oK", "os", "og1", "og2", "om"}
G.NEW |= {"ngm", "ngf", "ngh", "ngq", "nF", "nK", "nP", "nj"}
G.LOCAL |= {
    "nn",
    "u",
    "w",
    "w2",
    "f",
    "f3",
    "z",
    "e",
    "c",
    "d",
    "l",
    "x0",
    "x1",
    "f0",
    "f1",
    "p",
    "acc",
    "n0",
    "f2",
}
G.SYMS |= {"∨", "as"}
PRE = G.PRE + EXTRA
GL = G.globals_of(PRE)
assert not (GL & (G.OUTER | G.NEW | G.LOCAL)), GL & (G.OUTER | G.NEW | G.LOCAL)
assert not (G.LOCAL & (G.OUTER | G.NEW)) and not (G.OUTER & G.NEW)

# ---- the render is overheard, so that the sister set is made from the very pieces of the first ----
CAP = []
_render = G.render


def cap(fid, lab, carrier, tele, blocks, above=""):
    CAP.append((lab, carrier, tele, blocks, above))
    return _render(fid, lab, carrier, tele, blocks, above)


G.render = cap
_tab_tele = G.tele_of


def tele_w(s, text):
    t = _tab_tele(s, text)
    if "of" in words(text):
        t = t + [("of", "ℕ → ℕ", "G")]
    return t


G.INST["G"] = [
    ("g1", "idf", []),
    ("g2", "sucf", []),
    ("g3", "kzf", []),
    ("g4", "pdf", []),
    ("g5", "hh ny", [("ny", "ℕ")]),
    ("n1", "ngf ny", [("ngf", "ℕ → ℕ → ℕ"), ("ny", "ℕ")]),
]
ONE = {
    "⊤",
    "ℕ × ℕ",
    "ℕ → ⊤",
    "R o0",
}  # what gives a type one element, or makes it a record (a pair type has η)


def eq_text(fid, parts):
    # parts: G.family's; CAP: what it rendered, in the same order (module blocks only)
    caps = [c for c in CAP if c[1] == "M"]
    assert len(caps) == len(parts), (len(caps), len(parts))
    ind = lambda t: "\n".join("  " + l for l in t.split("\n"))
    ab = lambda d: "abbrev " + d
    tl = lambda tele: "(o0 : ℕ)" + "".join(f" ({n} : {t})" for n, t, _ in tele)
    _, _, tb, bb, _ = caps[0]
    gb, hb = f"g{fid}-b", f"h{fid}-b"
    out = [
        f"mod _ {tl(tb)} where\n"
        + ind(ab(bb[-1]))
        + "\n"
        + ind(ab(bb[-1].replace(gb, hb)))
        + "\n"
    ]
    for (L, _, sub), (lab, _, nt, bl, above) in zip(parts[1:], caps[1:], strict=False):
        assert L == lab
        n, _, term, way = sub
        act = (
            term
            if way == "t"
            else f"x{fid}-{L}"
            if way == "d"
            else above.split("\n")[1].split(" = ")[0]
        )
        args = " ".join(["o0"] + [G.rep_of(act) if e[0] == n else e[0] for e in tb])
        d = bl[-1]
        gi, ii = f"g{fid}-{L}", f"i{fid}-{L}"
        ty = d.split("\n")[1 if d.startswith("mutual\n") else 0].split(" : ", 1)[
            1
        ]  # (a block of functions: the question is asked of its first member)
        px = ""
        m = re.match(
            r"^(\[ [^\]]* \] → )(.*)$", ty
        )  # a match under a face: '[ φ ] → T' is no type of Type 0, so the question is asked under the face: '[ φ ] → IdR (T) …' (a proof is never written)
        if m:
            px, ty = m.group(1), m.group(2)
        ls = list(bl[:-1]) + [ab(d), ab(d.replace(gi, ii))]
        for k, a, b in (
            ("e", gi, f"({gb} {args})"),
            ("c", f"({gb} {args})", f"({hb} {args})"),
            ("q", gi, ii),
        ):
            if POINTWISE[0]:
                pre_, res = ty.rsplit(" → ", 1)
                nm_ = " ".join(
                    n_
                    for grp in re.findall(r"\(([^:()]+) : ", pre_)
                    for n_ in grp.split()
                )
                ls += [
                    f"{k}{fid}-{L} : {px}{pre_} → IdR ({res}) ({a} {nm_}) ({b} {nm_})",
                    f"{k}{fid}-{L} {nm_} = rfl0",
                ]
                continue
            if OWN in ty:
                over, names, res = named_binders(ty)
                ls += [
                    f"{k}{fid}-{L} : {over} → IdR ({res}) ({a} {names}) ({b} {names})",
                    f"{k}{fid}-{L} {names} = rfl0",
                ]
                continue
            ls += [f"{k}{fid}-{L} : {px}IdR ({ty}) {a} {b}", f"{k}{fid}-{L} = rfl0"]
        out.append(above + f"mod _ {tl(nt)} where\n" + ind("\n".join(ls)) + "\n")
    return "\n".join(out)


POINTWISE = [
    False
]  # set by dim() for a family with a binder at a pretype: the term question is then asked at open arguments, one by one
FAMS = []  # (meta, verdict text, term text)
OWN = "(sφ : 𝔽) → "
WITH_OWN = [False]  # set by own()


def at_the_top(text, sep):
    parts, depth, start = [], 0, 0
    for i, c in enumerate(text):
        depth += (c in "([{") - (c in ")]}")
        if depth == 0 and i >= start and text.startswith(sep, i):
            parts.append(text[start:i])
            start = i + len(sep)
    return parts + [text[start:]]


def named_binders(ty):
    # The binders of ty up to the cofibration, each with a name; those names; and the type after them.
    parts = at_the_top(ty, " → ")
    upto = parts.index(OWN.removesuffix(" → ")) + 1
    over, names = [], []
    for n, part in enumerate(parts[:upto]):
        tops = [re.match(r"\(([^:()]+) : ", g) for g in at_the_top(part, " ")]
        if all(tops):
            names += [x for m in tops for x in m.group(1).split()]
            over.append(part)
        else:
            names.append(f"a{n}")
            over.append(f"(a{n} : {part})")
    return " → ".join(over), " ".join(names), " → ".join(parts[upto:])


def with_own(decl, last):
    # None: a block, or a function under a face. The cofibration goes last only where no clause calls the function or leaves an argument to its body.
    head, rest = decl.split("\n", 1)
    if not head.startswith("@ : ") or head.startswith("@ : ["):
        return None
    before, result = head.rsplit(" → ", 1) if " → " in head else (None, None)
    clauses = [c.split(" = ", 1) for c in rest.split("\n")]
    if last and before and "→ [" not in head and all(len(c) == 2 for c in clauses):
        moved = f"{before} → {OWN}{result}"
        if OWN.removesuffix(" → ") in at_the_top(moved[4:], " → "):
            many = len(named_binders(moved[4:])[1].split())
            whole = lambda c: len(at_the_top(c[0], " ")) == many and "@" not in words(
                c[1]
            )
            if all(map(whole, clauses)):
                rest = "\n".join(f"{left} sφ = {right}" for left, right in clauses)
                return f"{moved}\n{rest}"
    return head.replace("@ : ", "@ : " + OWN) + "\n" + rest.replace("@", "@ sφ")


def add(gap, s, decl, shape, tagf, tele=None, insts=None, above=""):
    fid = len(FAMS)
    if WITH_OWN[0]:
        decl = with_own(decl, fid % 2)
        if decl is None:
            return
    CAP.clear()
    G.tele_of = (lambda s_, t_: tele) if tele is not None else tele_w
    keep = G.instances
    if insts is not None:
        G.instances = lambda t_, d_: [i[:4] for i in insts]
    try:
        parts = G.family(fid, s, "M", decl, GL)
    finally:
        G.instances = keep
    P = [dict(label="b")]
    mpx = re.match(r"^@ : \[ ([^\]]*) \] → ", decl)
    for L, _, sub in parts[1:]:
        t = dict(tagf(sub))
        t.pop("nolaw", None)
        # 1.5: σ makes a face OF Γ false: the face that the declaration stands under, evaluated at σ (a cofibration variable that stands only in a system is no face of Γ)
        if mpx and all(
            a.strip(" ()") in ("0 = 1", "1 = 0")
            for a in G.subst(mpx.group(1), sub[0], sub[2]).split("∨")
        ):
            t["nolaw"] = "false-face"
        P.append(dict(label=L, sub=sub, tag=t))
    # 'hcom': a FORMAL hcom in the MATCHED type (fills M and L). It spells only Γ, so no witness is wanted and the law is owed: a mark for the tables, NO excuse. A family whose hcom spells a variable that a step removes would tag its instances k3.
    k3 = any(c in "ML" for c in shape.get("fill", ""))
    blank = any(
        " _" in l.split(" = ", 1)[-1].replace("_.", "") for l in decl.split("\n")[1:]
    )
    FAMS.append(
        (
            dict(
                fid=fid,
                gap=gap,
                s=s,
                decl=decl,
                k3=k3,
                blank=blank,
                cub=bool(
                    set(words(decl))
                    & {"oi", "oj", "oφ", "loop", "S1", "T2", "oK", "os", "𝕀"}
                ),
                parts=P,
                **shape,
            ),
            above + "\n".join(p[1] for p in parts),
            above + eq_text(fid, parts),
        )
    )


def tag_grid(s):
    def f(sub):
        n, lab, term, way = sub
        t = {}
        if n == "oA" and term in ONE:
            t["x14"] = "plain"
        if lab.startswith("e"):
            t["nolaw"] = "false-face"
        return t

    return f


def old():
    shapes = []
    seen = set()
    for s in "NPUVS":
        for fam in G.fams(s):
            for fill in G.FILLS[fam]:
                for goal in G.GOALS:
                    for form in G.FORMS:
                        d = G.mk_decl(s, fam, fill, goal, form)
                        if d is None or (s, d) in seen:
                            continue
                        seen.add((s, d))
                        for carrier in "MW":
                            shapes.append((s, fam, fill, goal, form, carrier, d))
    random.Random(1).shuffle(shapes)
    cub = lambda sh: sh[0] == "S" or bool(set(words(sh[6])) & {"oi", "oj", "oφ"})
    shapes.sort(key=lambda sh: (cub(sh),))
    for ofid, (s, fam, fill, goal, form, carrier, d) in enumerate(shapes):
        if carrier == "M":
            add(
                "old",
                s,
                d,
                dict(
                    fam=fam,
                    fill=fill,
                    goal=goal,
                    form=form,
                    oldfid=ofid,
                    flag=G.FLAGS[(s, fam, fill, form)],
                ),
                tag_grid(s),
            )


WF = {
    "A": ["H", "O"],
    "B": ["Hn", "nH", "On", "nO", "HX", "XH", "HH", "OO"],
    "Bd": ["Hn", "nH", "On", "nO", "HX", "XH", "OX"],
    "C": ["XH", "Hn", "nH", "XO", "On"],
    "Cd": ["Hn", "nH", "On", "nO", "HX", "XH", "HH"],
    "D": ["H", "O"],
    "E": ["H", "O"],
    "F": ["H", "O"],
    "G": ["Hn", "nH", "On", "nO", "HX", "XH"],
    "Z": ["H", "O"],
    "T": ["HnZ", "nHZ", "OnZ", "HXZ"],
    "L": ["H", "O"],
}
WS = {
    "A": ["P"],
    "B": ["PX", "XP", "PP"],
    "Bd": ["PX", "XP", "PP"],
    "C": ["XP", "PX"],
    "Cd": ["PX", "XP", "PP"],
    "D": ["P"],
    "E": ["P"],
}
PREFIX = [
    ("φ", "[ oφ ] → "),
    ("i", "[ oi = 0 ] → "),
    ("v", "[ (oi = 0) ∨ (oj = 0) ] → "),
    ("w", "[ (oi = 0) ∨ oφ ] → "),
]


def wide():  # noqa: C901 (a list of grids of texts)
    seen = set()

    def grid(gap, s, fills, goals, pre=None):
        for fam, FL in fills.items():
            for fill in FL:
                for goal in goals:
                    for form in G.FORMS:
                        d = G.mk_decl(s, fam, fill, goal, form)
                        if d is None:
                            continue
                        for pk, px in pre or [("", "")]:
                            d2 = d.replace("@ : ", "@ : " + px, 1)
                            if (s, d2) in seen:
                                continue
                            seen.add((s, d2))
                            add(
                                gap,
                                s,
                                d2,
                                dict(
                                    fam=fam, fill=fill, goal=goal, form=form, prefix=pk
                                ),
                                tag_grid(s),
                            )

    # GAP 1: an outer function, or a known function at an outer variable, applied to one of the declaration's own binders
    grid("fun", "N", WF, ["c", "o", "i", "b"])
    # GAP 3a: an outer point of the circle beneath a function that is stuck on an own binder
    grid("point", "S", WS, ["c", "o", "i"])
    # GAP 3c: a match under a cofibration variable, a face, a disjunction
    grid(
        "under",
        "N",
        {
            "A": ["X", "n", "K", "M", "L"],
            "B": ["Xn", "XY", "XX"],
            "Bd": ["Xn", "nX", "XY", "XX"],
            "C": ["Xn", "XX", "XM", "XL", "Mn", "Ln"],
            "Cd": ["Xn", "nX", "XX", "XY"],
            "F": ["n", "K"],
            "G": ["nX", "Xn"],
            "D": ["X", "M", "L"],
        },
        ["c", "i"],
        PREFIX,
    )
    grid(
        "under",
        "S",
        {
            "A": ["X", "K", "P"],
            "Bd": ["XX", "XY", "PX"],
            "Cd": ["XX", "XY", "PX"],
            "D": ["X", "K", "P"],
        },
        ["c"],
        PREFIX,
    )
    # GAP 7.3: an equation between constructors of an indexed family, its index and its fields own or outer
    for s in "NPUV":
        A = f"({G.TAU[s]})"
        for n in ("m", "oa", "(of m)", "(suc oa)"):
            side = lambda c, x, t, n=n: {
                "1": f"(wi1 {n} {x} {t})",
                "2": f"(wi2 {n} {x})",
                "3": f"(wi3 {n})",
            }[c]
            over = f"@ : (m : ℕ) (x y : {A}) (t r : WI {A} {n}) → "
            own = "@ m x y t r"
            for c, d in ("11", "22", "33", "12", "23", "31"):
                for a, b in (
                    ("x", "y"),
                    ("x", "ox"),
                    ("ox", "y"),
                    ("ox", "oy"),
                    ("x", "x"),
                ):
                    eq = f"IdR (WI {A} (suc {n})) {side(c, a, 't')} {side(d, b, 'r')}"
                    for goal, body in (("ℕ", "oa"), (f"IdR {A} {a} {b}", "rfl0")):
                        clause = (
                            f"{own} rfl0 = {body}"
                            if c == d
                            else f"{own} q = elim q [ ]"
                        )
                        decl = f"{over}{eq} → {goal}\n{clause}"
                        if set(words(decl)) & G.OUTER and decl not in seen:
                            seen.add(decl)
                            add(
                                "heads",
                                s,
                                decl,
                                dict(name="heads-" + s, form="c"),
                                tag_grid(s),
                            )
            for x in ("x", "ox"):
                for c, case in (("1", "wj1 k v s"), ("2", "wj2 k v")):
                    ty = f"{over}WJ {A} (suc {n}) {side(c, x, 't')} → IdR {A} {x} {x} → {A}"
                    for text in (
                        f"{own} ({case}) q = v",
                        f"{own} j q = elim j [ {case} ↦ v ]",
                    ):
                        if set(words(ty)) & G.OUTER:
                            add(
                                "heads",
                                s,
                                f"{ty}\n{text}",
                                dict(name="heads-" + s, form="c"),
                                tag_grid(s),
                            )
    # GAP 11.2a: a recursive call has a blank for an argument, which its other arguments force
    blank = lambda s, d: add(
        "blank", s, d, dict(name="blank-" + s, form="c"), tag_grid(s)
    )
    for s in "NPUV":
        A = f"({G.TAU[s]})"
        more = f"WI {A} k → ((a : ℕ) → WI {A} a) → {A}"
        one, two = f"@ : (k : ℕ) → {more}\n", f"@ : (k n : ℕ) → {more}\n"
        outer = ["zero", "oa", "(suc oa)", "(of oa)", "(pdf oa)"]
        over = lambda v: [v, f"(suc {v})", f"(of {v})", f"(suc (of {v}))", f"(pdf {v})"]
        for i in outer + over("k") + over("m"):
            blank(s, f"{two}@ k zero t g = ox\n@ k (suc m) t g = @ _ m (g {i}) g")
        for i in outer + over("j") + ["(suc (suc j))"]:
            blank(s, f"{one}@ zero t g = ox\n@ (suc j) t g = @ _ (g {i}) g")
            blank(
                s,
                f"{two}@ zero n t g = ox\n@ (suc j) zero t g = ox\n@ (suc j) (suc m) t g = @ _ m (g {i}) g",
            )
            blank(
                s,
                f"{one}@ zero t g = ox\n@ (suc zero) t g = ox\n@ (suc (suc j)) t g = @ _ (g {i}) g",
            )
        both = f"@ : (r k n : ℕ) → WI {A} r → {more}\n"
        for i in outer + over("j"):
            for q in ("r", "(suc r)", "(of r)"):
                blank(
                    s,
                    f"{both}@ r zero n v t g = ox\n@ r (suc j) zero v t g = ox\n@ r (suc j) (suc m) v t g = @ _ _ m (g {q}) (g {i}) g",
                )
        for v in ("x", "y", "ox", "oy"):
            blank(
                s,
                f"@ : (x : {A}) (n : ℕ) → IdR {A} x x → (y : {A}) → ((v : {A}) → IdR {A} v v) → {A}\n@ x zero q y g = ox\n@ x (suc m) q y g = @ _ m (g {v}) y g",
            )
    # GAP 11.2a, in a section over a type: the blank's type names the outer type. No instance is excused, not even one that gives that type one element
    tele = [
        ("oA", "Type 0", "T"),
        ("ox", "oA", "X"),
        ("om", "LA oA", "X"),
        ("og1", "LA oA → LA oA", "X"),
        ("og2", "oA → oA", "X"),
    ]
    insts = [("oA", lab, ty, [], {}) for lab, ty, _ in G.INST["T"]] + [
        ("oA", "t6", "LA ℕ", [], {}),
        ("om", "c1", "lnl", [], {}),
        ("om", "k1", "lcn ox lnl", [], {}),
        ("og1", "g1", "idA (LA oA)", [], {}),
        ("og1", "g2", "tlA oA", [], {}),
        ("og1", "g3", "kA (LA oA) om", [], {}),
        ("og2", "g1", "idA oA", [], {}),
        ("og2", "g2", "kA oA ox", [], {}),
    ]
    section = lambda d: add(
        "section", "V", d, dict(name="section", form="c"), lambda sub: {}, tele, insts
    )
    heads = lambda names: names + ["ox"] + [f"(og2 {x})" for x in names]
    tails = lambda names: names + ["lnl", "om"] + [f"(og1 {t})" for t in names]
    lists = lambda xs, ts: (
        tails(ts) + [f"(lcn {x} {t})" for x in heads(xs) for t in tails(ts)]
    )
    L1, L2 = "(l : LA oA)", "AL oA l → ℕ"
    for v in lists(["a"], ["t"]):
        section(f"@ : {L1} → {L2}\n@ lnl w = zero\n@ (lcn a t) w = suc (@ _ (al {v}))")
        section(
            f"@ : {L1} (n : ℕ) → {L2}\n@ lnl n w = zero\n@ (lcn a t) zero w = zero\n@ (lcn a t) (suc n) w = suc (@ _ n (al {v}))"
        )
        section(
            f"@ : {L1} (n : ℕ) → {L2}\n@ lnl n w = zero\n@ (lcn a lnl) zero w = zero\n@ (lcn a t) n w = suc (@ _ n (al {v}))"
        )
    for v in lists(["a", "b"], ["t"]) + ["(lcn a (lcn b t))", "(lcn b (lcn a t))"]:
        deep = "@ lnl {0}w = zero\n@ (lcn a lnl) {0}w = zero\n"
        section(
            f"@ : {L1} → {L2}\n{deep.format('')}@ (lcn a (lcn b t)) w = suc (@ _ (al {v}))"
        )
        section(
            f"@ : {L1} (n : ℕ) → {L2}\n{deep.format('n ')}@ (lcn a (lcn b t)) zero w = zero\n@ (lcn a (lcn b t)) (suc n) w = suc (@ _ n (al {v}))"
        )
        # (SG has no course-of-values recursion, so its node stands beneath the split of l; another call varies the tail alone)
        for other in ("zero", "@ (lcn a (lcn a lnl)) s (al _)"):
            section(
                f"@ : {L1} (s : SG) → {L2}\n@ lnl s w = zero\n@ (lcn a t) spt w = zero\n@ (lcn a t) (slp i) w = zero\n@ (lcn a lnl) (snx s) w = {other}\n@ (lcn a (lcn b t)) (snx s) w = suc (@ _ s (al {v}))"
            )
    for v in lists(["a"], ["l", "t"]):
        section(
            f"@ : (l u : LA oA) → {L2}\n@ l lnl w = zero\n@ l (lcn a t) w = suc (@ _ t (al {v}))"
        )
    parts = ["(tlf a)", "(tlf b)", "(tlf ox)", "(tlf (og2 a))", "ttp", "t", "(tnd t t)"]
    for left, right in [
        ("(tlf a)", "(tlf b)"),
        ("(tnd (tlf a) t)", "(tlf b)"),
        ("(tlf a)", "(tnd t (tlf b))"),
        ("(tnd ttp t)", "(tnd (tlf a) (tlf b))"),
    ]:
        for v in parts + [left, right]:
            if "t" in words(v) and "t" not in words(left + " " + right):
                continue
            section(
                f"@ : (u : TA oA) → AT oA u → ℕ\n@ (tlf c) w = zero\n@ ttp w = zero\n@ (tnd {left} {right}) w = suc (@ _ (atr {v}))\n@ (tnd l r) w = zero"
            )
    # GAP 11.3: a call keeps the recursive fields of the matched constructor, and descends in another field
    keeps = lambda s, d: add(
        "keeps", s, d, dict(name="keeps-" + s, form="c"), tag_grid(s)
    )
    for s in "NPUV":
        A = f"({G.TAU[s]})"
        for k in ("k", "(suc k)", "(of k)", "oa"):
            for x in ("x", "ox"):
                for goal, end in ((A, "ox"), ("ℕ", "oa")):
                    keeps(
                        s,
                        f"@ : (k : ℕ) (x : {A}) → KL → {goal}\n@ k x kl0 = {end}\n@ k x (kl1 zero t) = @ k x t\n@ k x (kl1 (suc a) t) = @ {k} {x} (kl1 a t)",
                    )
                    keeps(
                        s,
                        f"@ : KL → (k : ℕ) (x : {A}) → {goal}\n@ kl0 k x = {end}\n@ (kl1 zero kl0) k x = {end}\n@ (kl1 zero (kl1 b t)) k x = @ t k x\n@ (kl1 (suc a) t) k x = @ (kl1 a t) {k} {x}",
                    )
                    keeps(
                        s,
                        f"@ : (n : ℕ) (x : {A}) → KV n → (k : ℕ) → {goal}\n@ n x kv0 k = {end}\n@ n x (kv1 m zero t) k = @ m x t k\n@ n x (kv1 m (suc a) t) k = @ (suc m) {x} (kv1 m a t) {k}",
                    )
    # ---- written templates: (gap, name, telescope, text, instances (variable, label, term, new variables, tags)) ----
    N5 = lambda v: [(v, l, t, n, {}) for l, t, n in G.INST["N"]]
    TY = lambda v, place: [
        (v, "t1", "⊤", [], {"x14": place}),
        (v, "t2", "ℕ × ℕ", [], {"x14": place}),
        (v, "t3", "ℕ → ⊤", [], {"x14": place}),
        (v, "t4", "ℕ", [], {}),
        (v, "t5", "R o0", [], {"x14": place}),
    ]
    FY = lambda v, place: [
        (v, "t1", "Ft", [], {"x14": place}),
        (v, "t2", "Fp", [], {"x14": place}),
        (v, "t3", "Fu", [], {"x14": place}),
        (v, "t4", "Fc", [], {}),
        (v, "t5", "Fr", [], {"x14": place}),
        (v, "t6", "Fz", [], {}),
        (v, "n1", "nF ny", [("nF", "ℕ → ℕ → Type 0"), ("ny", "ℕ")], {}),
    ]
    # at a match on the circle: Kt and Ku give ⊤ at both visits (one step each: 'plain'); KP nP gives ⊤ at base and a stuck type on the loop: the exception's first place. At an OUTER point ('pt') Ku ox and KP nP ox are stuck: no excuse.
    KY = lambda v, pt=False: [
        (v, "t1", "Kt", [], {"x14": "plain"}),
        (v, "t2", "Ku", [], {} if pt else {"x14": "plain"}),
        (
            v,
            "t3",
            "KP nP",
            [("nP", "(i : 𝕀) → Type 0 [ i = 0 ↦ ⊤ | i = 1 ↦ ⊤ ]")],
            {} if pt else {"x14": "face"},
        ),
        (v, "t4", "Kc", [], {}),
        (v, "t5", "Kn", [], {}),
        (v, "n1", "nK ny", [("nK", "ℕ → S1 → Type 0"), ("ny", "ℕ")], {}),
    ]
    HY = lambda v: [
        (v, "g1", "hs", [], {}),
        (v, "g2", "sndf", [], {}),
        (v, "g3", "kbf", [], {}),
        (v, "n1", "ngh ny", [("ngh", "ℕ → ℕ → S1 → S1"), ("ny", "ℕ")], {}),
    ]
    CF = lambda v: [
        (v, l, t, n, {"nolaw": "false-face"} if l.startswith("e") else {})
        for l, t, n in G.INST["C"]
    ] + [
        (v, "f3", "(ni = 0) ∨ (ni = 1)", [("ni", "𝕀")], {}),
        (v, "f4", "(ni = 0) ∨ (nj = 0)", [("ni", "𝕀"), ("nj", "𝕀")], {}),
    ]

    def three(sig, names, v, cases):
        # one match on the last argument v, as clauses, as a local 'elim', as a tail 'elim'
        yield (
            "c",
            "\n".join(
                [sig]
                + [f"@ {names} {par(p)} = {b}".replace("  ", " ") for p, b in cases]
            ),
        )
        arms = " | ".join(f"{p} ↦ {b}" for p, b in cases)
        yield "l", f"{sig}\n@ {names} {v} = elim {v} [ {arms} ]".replace("  ", " ")
        yield "t", f"{sig}\n@ {names} = elim [ {arms} ]".replace("@  =", "@ =")

    T = []
    oA, oF, oK = (
        ("oA", "Type 0", "T"),
        ("oF", "ℕ → Type 0", "T"),
        ("oK", "S1 → Type 0", "T"),
    )
    # GAP 2: outer types that get one element, or become a record
    for nm, bs, names, ty in [
        ("uwb", "(u w : oA) (b : ℕ)", "u w b", "EE oA u w"),
        ("buw", "(b : ℕ) (u w : oA)", "b u w", "EE oA u w"),
        ("wub", "(w u : oA) (b : ℕ)", "w u b", "EE oA u w"),
        ("xw", "(w : oA) (b : ℕ)", "w b", "EE oA ox w"),
        ("wx", "(w : oA) (b : ℕ)", "w b", "EE oA w ox"),
        ("xy", "(b : ℕ)", "b", "EE oA ox oy"),
    ]:
        tele = [oA] + [(x, "oA", "V") for x in ("ox", "oy") if x in words(ty)]
        for fk, d in three(f"@ : {bs} → {ty} → ℕ", names, "e", [("ce", "b")]):
            T.append(("type", f"EE-{nm}-{fk}", tele, d, TY("oA", "plain")))
    for nm, bs, names, ty in [
        ("uwn", "(u w : oA) (n : ℕ)", "u w n", "E2 oA u w n"),
        ("nuw", "(n : ℕ) (u w : oA)", "n u w", "E2 oA u w n"),
        ("unw", "(u : oA) (n : ℕ) (w : oA)", "u n w", "E2 oA u w n"),
        ("xwn", "(w : oA) (n : ℕ)", "w n", "E2 oA ox w n"),
        ("uws", "(u w : oA) (n : ℕ)", "u w n", "E2 oA u w (suc n)"),
    ]:
        tele = [oA] + [(x, "oA", "V") for x in ("ox",) if x in words(ty)]
        for fk, d in three(f"@ : {bs} → {ty} → ℕ", names, "e", [("c2 t k", "k")]):
            T.append(("type", f"E2-{nm}-{fk}", tele, d, TY("oA", "plain")))
    for nm, bs, names, ty in [
        ("nwu", "(n : ℕ) (w u : oF n)", "n w u", "EF oF n w u"),
        ("A1", "(n : ℕ) (w : oF n)", "n w", "EF oF n w w"),
        ("sn", "(n : ℕ) (w u : oF (suc n))", "n w u", "EF oF (suc n) w u"),
    ]:
        for fk, d in three(f"@ : {bs} → {ty} → ℕ", names, "e", [("ef f m", "f")]):
            T.append(("type", f"EF-{nm}-{fk}", [oF], d, FY("oF", "plain")))
    for fk, d in three(
        "@ : (n : ℕ) (w : oF n) → EG oF n w → ℕ",
        "n w",
        "e",
        [("eg0 f m", "f"), ("eg1 f m x", "suc f")],
    ):
        T.append(("type", f"EG-{fk}", [oF], d, FY("oF", "plain")))
    T.append(
        (
            "type",
            "EG-rec",
            [oF],
            "@ : (n : ℕ) (w : oF n) → EG oF n w → ℕ\n@ n w (eg0 f m) = f\n@ n w (eg1 f m x) = suc (@ n w x)",
            FY("oF", "plain"),
        )
    )
    T.append(
        (
            "type",
            "EG-rec-blank",
            [oF],
            "@ : (n : ℕ) (w : oF n) → EG oF n w → ℕ\n@ n w (eg0 f m) = f\n@ n w (eg1 f m x) = suc (@ _ _ x)",
            FY("oF", "call"),
        )
    )
    # a KNOWN family that a POINT makes ⊤: Fz zero is ⊤, Fz (suc _) is ℕ
    for nm, bs, names in [
        ("uwb", "(u w : Fz ox) (b : ℕ)", "u w b"),
        ("buw", "(b : ℕ) (u w : Fz ox)", "b u w"),
    ]:
        for fk, d in three(f"@ : {bs} → EE (Fz ox) u w → ℕ", names, "e", [("ce", "b")]):
            T.append(
                (
                    "type",
                    f"EE-Fz-{nm}-{fk}",
                    [("ox", "ℕ", "N")],
                    d,
                    [
                        ("ox", l, t, n, {"x14": "plain"} if t == "zero" else {})
                        for l, t, n in G.INST["N"]
                    ],
                )
            )
    # the three places of 1.4, as the attacks wrote them
    T.append(
        (
            "type",
            "T3-later",
            [("oF", "Type 0", "T"), ("oG", "ℕ → ℕ → oF", "V")],
            "@ : (w : oF) (w2 n : ℕ) → XX oF oG w n (suc n) w2 → ℕ\n@ w w2 n (cx f f3 m) = f3",
            TY("oF", "later"),
        )
    )
    T.append(
        (
            "type",
            "T3-later-order",
            [("oF", "Type 0", "T"), ("oG", "ℕ → ℕ → oF", "V")],
            "@ : (w2 n : ℕ) (w : oF) → XX oF oG w n (suc n) w2 → ℕ\n@ w2 n w (cx f f3 m) = f3",
            TY("oF", "plain"),
        )
    )  # 1.4's remedy taken: no verdict may fall
    for nm, call in [("blank", "@ x _ r u"), ("written", "@ x m r u")]:
        T.append(
            (
                "type",
                "C30-call-" + nm,
                [("oF", "Type 0", "T")],
                f"@ : (x : oF) (z : ℕ) (y : WW oF x) (v : Vec ℕ z) → ℕ\n@ x z (w0 t) v = zero\n@ x z (w1 t r) nil = zero\n@ x z (w1 t r) (cons m a u) = {call}",
                TY("oF", "call" if nm == "blank" else "plain"),
            )
        )
    # GAP 3b: K : S¹ → Type 0, and a match on the circle before an equation at K x
    for nm, bs, names in [
        ("xuwb", "(x : S1) (u w : oK x) (b : ℕ)", "u w b"),
        ("xbuw", "(x : S1) (b : ℕ) (u w : oK x)", "b u w"),
        ("xuw", "(x : S1) (u w : oK x)", "u w"),
    ]:
        T.append(
            (
                "K",
                f"L4-{nm}",
                [oK],
                f"@ : {bs} → EE (oK x) u w → ℕ\n@ base {names} ce = zero\n@ (loop i) {names} ce = zero",
                KY("oK"),
            )
        )
    T.append(
        (
            "K",
            "K-outer-point",
            [oK, ("ox", "S1", "S")],
            "@ : (u w : oK ox) (b : ℕ) → EE (oK ox) u w → ℕ\n@ u w b ce = b",
            KY("oK", True) + [("ox", l, t, n, {}) for l, t, n in G.INST["S"]],
        )
    )
    # GAP 3d: a match on a higher inductive type, then on a later argument whose type hangs on an outer function of both (the summary's example)
    # three higher inductive types (one cube; two cubes; a field and a cube) x four later arguments x two orders x (in the open, under a cofibration variable, under a disjunction)
    HITS = [
        ("S1", ["base", "(loop i)"], ("oh", "ℕ → S1 → S1", "G"), HY("oh")),
        (
            "T2",
            ["pt", "(lp i)", "(lq i)", "(surf i j)"],
            ("og", "ℕ → T2 → S1", "G"),
            [
                ("og", "g1", "hq", [], {}),
                ("og", "g2", "kq", [], {}),
                ("og", "n1", "ngq ny", [("ngq", "ℕ → ℕ → T2 → S1"), ("ny", "ℕ")], {}),
            ],
        ),
        (
            "SU",
            ["north", "south", "(merid a i)"],
            ("om", "ℕ → SU → S1", "G"),
            [
                ("om", "g1", "hm", [], {}),
                ("om", "g2", "km", [], {}),
                ("om", "n1", "ngm ny", [("ngm", "ℕ → ℕ → SU → S1"), ("ny", "ℕ")], {}),
            ],
        ),
    ]
    LATER = [
        ("D2", "D2 (@t)", [("d0", "zero"), ("d1", "suc zero")]),
        ("IS", "IS (@t)", [("(is0 s k)", "k")]),
        ("AS", "AS (@t)", [("(aS0 m k)", "k"), ("(aS1 m y)", "zero")]),
        ("Cd", "CdS (@t) (@t)", [("(cdS0 m k)", "k"), ("(cdS1 g)", "zero")]),
    ]
    for hn, pats, ov, oi_ in HITS:
        for ln, lt, cases in LATER:
            for od in ("xn", "nx"):
                for pk, px in [("", "")] + [PREFIX[0], PREFIX[2]]:
                    bs = f"(x : {hn}) (n : ℕ)" if od == "xn" else f"(n : ℕ) (x : {hn})"
                    d = (
                        f"@ : {px}{bs} → "
                        + lt.replace("@t", f"{ov[0]} n x")
                        + " → ℕ\n"
                        + "\n".join(
                            f"@ {p} n {q} = {b}" if od == "xn" else f"@ n {p} {q} = {b}"
                            for p in pats
                            for q, b in cases
                        )
                    )
                    tl_ = [ov] + (
                        [("oφ", "𝔽", "C")]
                        if pk == "φ"
                        else [("oi", "𝕀", "I"), ("oj", "𝕀", "I")]
                        if pk == "v"
                        else []
                    )
                    ii_ = oi_ + (
                        CF("oφ")
                        if pk == "φ"
                        else [
                            (v_, l, t, n, {})
                            for v_ in ("oi", "oj")
                            for l, t, n in G.INST["I"]
                        ]
                        if pk == "v"
                        else []
                    )
                    T.append(("cube", f"{hn}-{ln}-{od}{pk}", tl_, d, ii_))
    for nm, bs, names in [
        ("xuwn", "(x : S1) (u w : oK x) (n : ℕ)", "u w n"),
        ("xnuw", "(x : S1) (n : ℕ) (u w : oK x)", "n u w"),
    ]:
        T.append(
            (
                "K",
                f"K-E2-{nm}",
                [oK],
                f"@ : {bs} → E2 (oK x) u w n → ℕ\n@ base {names} (c2 t k) = k\n@ (loop i) {names} (c2 t k) = k",
                KY("oK"),
            )
        )
    T.append(
        (
            "K",
            "K-EE-local",
            [oK],
            "@ : (x : S1) (u w : oK x) (b : ℕ) → EE (oK x) u w → ℕ\n@ base u w b e = elim e [ ce ↦ zero ]\n@ (loop i) u w b e = elim e [ ce ↦ zero ]",
            KY("oK"),
        )
    )
    # more seeds: TR22, TR27 (the specification's own run texts), F1, L2, L3
    T.append(
        (
            "fun",
            "TR22",
            [("oa", "ℕ", "N")],
            "@ : (acc n : ℕ) → DK (hh oa acc) → ℕ\n@ acc zero (dk k) = k\n@ acc (suc n) (dk k) = @ (suc acc) n (dk (hh oa (suc acc)))",
            N5("oa"),
        )
    )
    T.append(
        (
            "fun",
            "TR27",
            [("of", "ℕ → ℕ", "G")],
            "@ : (c b : ℕ) → E7 of (suc c) b b → ℕ\n@ c b (c7 k f) = k",
            [("of", l, t, n, {}) for l, t, n in G.INST["G"]],
        )
    )
    T.append(
        (
            "fun",
            "F1",
            [("oa", "ℕ", "N")],
            "@ : (n n0 : ℕ) → E3 kzf n0 (hh oa (pdf n0)) n → ℕ\n@ n n0 (c3 f2 f) = f2",
            N5("oa"),
        )
    )
    T.append(
        (
            "fun",
            "L2",
            [("oa", "ℕ", "N")],
            "@ : (n : ℕ) (z : ℕ × ℕ) → WP (hp oa z) → Fz0 n → ℕ\n@ n z (cw (p , r)) fz = p",
            N5("oa"),
        )
    )
    T.append(
        (
            "fun",
            "L3",
            [("oa", "ℕ", "N")],
            "@ : (v y : ⊥) → EE ⊥ (hb oa v) y → ℕ → ℕ\n@ v y ce b = elim y [ ]",
            N5("oa"),
        )
    )
    # a point that is 'base' on a cofibration variable (st-faces' E4), under that face and outside it
    for nm, px in [("under", "[ oφ ] → "), ("outside", "")]:
        for fk, d in three(
            f"@ : {px}(n : ℕ) → D2 (hs n os) → ℕ",
            "n",
            "d",
            [("d0", "zero"), ("d1", "suc zero")],
        ):
            T.append(
                (
                    "under",
                    f"E4-{nm}-{fk}",
                    [("oφ", "𝔽", "C"), ("os", "S1 [ oφ ↦ base ]", "X")],
                    d,
                    CF("oφ"),
                )
            )
    # the seeds: A1, B1 (a solution that spells a variable without depending on it)
    T.append(
        (
            "fun",
            "A1",
            [("oa", "ℕ", "N")],
            "@ : (w n : ℕ) → EF Fc n w (hh oa (pdf n)) → ℕ\n@ w n (ef f m) = f",
            N5("oa"),
        )
    )
    T.append(
        (
            "fun",
            "B1",
            [("oa", "ℕ", "N")],
            "@ : (y n : ℕ) → EF Fc n (hh oa (pdf n)) y → ℕ\n@ y n (ef f m) = f",
            N5("oa"),
        )
    )
    for gap, name, tele, d, insts in T:
        tags = {(i[0], i[1]): i[4] for i in insts}
        add(
            gap,
            "N",
            d,
            dict(
                name=name,
                form=name.rsplit("-", 1)[-1]
                if name.rsplit("-", 1)[-1] in "clt"
                else "c",
            ),
            lambda sub, tags=tags: tags[
                (sub[0], sub[1].lstrip("f") if (sub[0], sub[1]) not in tags else sub[1])
            ],
            tele=tele,
            insts=insts,
        )


# ---- 'sys': the equation systems of the attack's first-order model of section 7, as antt TEXTS ----
# Two own binders x0 x1, one constructor with two fields f0 f1, three indices. Each index of the constructor is one of 9 terms over the fields (the outer og1, og2 among them, which the family takes as parameters),
# each index of the matched type one of 9 terms over the binders (the outer oh and the known pdf among them); f1's type is ℕ, or 'Fc f0' (which is ℕ, and depends on f0): 1,062,882 systems.
# sysb N SEED: a draw of N, BASES ONLY. sys N SEED DIR LABEL: the same draw, and of it the families whose base the way LABEL admitted in DIR (a 'sysb' set that was run), with their instances.
def systems(n, seed):
    PL = [
        "f0",
        "f1",
        "suc f0",
        "suc f1",
        "G1 f0",
        "G1 f1",
        "G2 f0 f1",
        "G2 f1 f0",
        "zero",
    ]
    SP = [
        t.replace("x", x)
        for x in ("x0", "x1")
        for t in ("x", "suc x", "oh x", "oh (pdf x)")
    ] + ["zero"]
    r = random.Random(seed)
    seen = set()
    while len(seen) < n:
        k = (
            tuple(r.randrange(9) for _ in range(3)),
            tuple(r.randrange(9) for _ in range(3)),
            r.randrange(2),
        )
        if k in seen:
            continue
        seen.add(k)
        yield k, [PL[i] for i in k[0]], [SP[i] for i in k[1]], k[2]


def sysgen_top(n, seed, only=None):
    # the model's mode 'top': the first index stands at an outer TYPE oF (the constructor's side 'GF f f' over an outer GF, the matched side an own binder w, in three places among the binders); oF := ⊤ … is the exception's third place (T3)
    PF = ["GF f0 f1", "GF f1 f0", "GF f0 f0", "GF f1 f1"]
    PL = [
        "f0",
        "f1",
        "suc f0",
        "suc f1",
        "G1 f0",
        "G1 f1",
        "G2 f0 f1",
        "G2 f1 f0",
        "zero",
    ]
    SP = [
        t.replace("x", x)
        for x in ("x0", "x1")
        for t in ("x", "suc x", "oh x", "oh (pdf x)")
    ] + ["zero"]
    BS = [
        ("(w : oF) (x0 x1 : ℕ)", "w x0 x1"),
        ("(x0 : ℕ) (w : oF) (x1 : ℕ)", "x0 w x1"),
        ("(x0 x1 : ℕ) (w : oF)", "x0 x1 w"),
    ]
    I = [
        ("oF", "t1", "⊤", [], {"x14": "later"}),
        ("oF", "t2", "ℕ × ℕ", [], {"x14": "later"}),
        ("oF", "t3", "ℕ → ⊤", [], {"x14": "later"}),
        ("oF", "t4", "ℕ", [], {}),
        ("oF", "t5", "R o0", [], {"x14": "later"}),
        ("oh", "g1", "idf", [], {}),
        ("oh", "g2", "sucf", [], {}),
        ("og1", "g1", "idf", [], {}),
        ("og1", "g4", "pdf", [], {}),
        ("og2", "h1", "fst2", [], {}),
        ("og2", "h2", "snd2", [], {}),
    ]
    tags = {(i[0], i[1]): i[4] for i in I}
    plain = {
        k_: ({"x14": "plain"} if v_ else {}) for k_, v_ in tags.items()
    }  # w stands last: the remedy of 1.4's third place is taken
    tele = [
        ("oF", "Type 0", "T"),
        ("oG", "ℕ → ℕ → oF", "V"),
        ("oh", "ℕ → ℕ", "G"),
        ("og1", "ℕ → ℕ", "G"),
        ("og2", "ℕ → ℕ → ℕ", "G"),
    ]
    r = random.Random(seed)
    seen = set()
    j = -1
    while len(seen) < n:
        k = (
            r.randrange(4),
            r.randrange(9),
            r.randrange(9),
            r.randrange(9),
            r.randrange(9),
            r.randrange(3),
        )
        if k in seen:
            continue
        seen.add(k)
        j += 1
        if only is not None and j not in only:
            continue
        Q, q = f"Q{j}", f"q{j}"
        GL.add(Q)
        GL.add(q)
        data = f"data {Q} (F : Type 0) (GF : ℕ → ℕ → F) (G1 : ℕ → ℕ) (G2 : ℕ → ℕ → ℕ) : F → ℕ → ℕ → Type 0 where\n  {q} : (f0 f1 : ℕ) → {Q} F GF G1 G2 ({PF[k[0]]}) {par(PL[k[1]])} {par(PL[k[2]])}\n\n"
        d = f"@ : {BS[k[5]][0]} → {Q} oF oG og1 og2 w {par(SP[k[3]])} {par(SP[k[4]])} → ℕ\n@ {BS[k[5]][1]} ({q} f0 f1) = f0"
        add(
            "systop",
            "N",
            d,
            dict(name="systop:" + "".join(map(str, k)), form="c", draw=j),
            (lambda sub, tg=(plain if k[5] == 2 else tags): tg[(sub[0], sub[1])]),
            tele=tele,
            insts=([] if only is None else I),
            above=data,
        )


def sysgen(n, seed, only=None):
    I = [
        ("oh", "g1", "idf", [], {}),
        ("oh", "g2", "sucf", [], {}),
        ("oh", "g3", "kzf", [], {}),
        ("og1", "g1", "idf", [], {}),
        ("og1", "g4", "pdf", [], {}),
        ("og1", "g3", "kzf", [], {}),
        ("og2", "h1", "fst2", [], {}),
        ("og2", "h2", "snd2", [], {}),
        ("og2", "h3", "pd2", [], {}),
        ("og2", "h4", "kz2", [], {}),
    ]
    tele = [("oh", "ℕ → ℕ", "G"), ("og1", "ℕ → ℕ", "G"), ("og2", "ℕ → ℕ → ℕ", "G")]
    for j, (k, pl, sp, dep) in enumerate(systems(n, seed)):
        if only is not None and j not in only:
            continue
        Q, q = f"Q{j}", f"q{j}"
        GL.add(Q)
        GL.add(q)
        data = (
            f"data {Q} (G1 : ℕ → ℕ) (G2 : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → Type 0 where\n  {q} : (f0 : ℕ) (f1 : {'Fc f0' if dep else 'ℕ'}) → {Q} G1 G2 "
            + " ".join(par(t) for t in pl)
            + "\n\n"
        )
        d = (
            f"@ : (x0 x1 : ℕ) → {Q} og1 og2 "
            + " ".join(par(t) for t in sp)
            + f" → ℕ\n@ x0 x1 ({q} f0 f1) = f0"
        )
        add(
            "sys",
            "N",
            d,
            dict(
                name="sys:%s:%s:%d"
                % ("".join(map(str, k[0])), "".join(map(str, k[1])), dep),
                form="c",
                draw=j,
            ),
            (lambda sub: {}),
            tele=tele,
            insts=([] if only is None else I),
            above=data,
        )


# ---- 'dim': OUTER DIMENSIONS AND COFIBRATIONS. The shapes: a line or a loop OF Δ applied to a dimension OF Γ, inside a matched type, an index, a parameter, a recursion variable's type, a body;
# a path constructor at an outer dimension in a call; an entry at a cubical subtype whose face is Γ's; V at an outer dimension; each in the open and under a face. σ := 0, 1, another dimension, two identified,
# ⊤, ⊥, a face, a disjunction. NO instance is excused but by 1.5 (σ makes false a face that the declaration stands under) and, where a type gets one element or becomes a record, by 1.4.
EXTRA_D = """
data Bool : Type 0 where
  true : Bool
  false : Bool

data LL : Type 0 where
  lnil : LL
  lcons : ℕ → LL → LL

data Tr : Type 0 where
  lf : Tr
  nd : Tr → Tr → Tr

abbrev Lp : Type 0
Lp = (i : 𝕀) → S1 [ i = 0 ↦ base | i = 1 ↦ base ]

abbrev Qn : Type 0
Qn = (i : 𝕀) → ℕ [ i = 0 ↦ zero ]

abbrev Qt : Type 0
Qt = (i : 𝕀) → Tr [ i = 0 ↦ lf ]

abbrev Qp : Type 0
Qp = (i : 𝕀) → (ℕ × ℕ) [ i = 0 ↦ (zero , zero) ]

abbrev TB : S1 → Type 0
TB x = elim x as (λ _. Type 0) [ base ↦ Bool | loop i ↦ Bool ]

abbrev TP : S1 → Type 0
TP x = elim x as (λ _. Type 0) [ base ↦ ℕ × ℕ | loop i ↦ ℕ × ℕ ]

abbrev TL : S1 → Type 0
TL x = elim x as (λ _. Type 0) [ base ↦ LL | loop i ↦ LL ]

abbrev TZ : S1 → ℕ → Type 0
TZ x n = elim x as (λ _. Type 0) [ base ↦ ZN (kzf n) | loop i ↦ ZN (kzf n) ]

abbrev NB : ℕ → Type 0
NB n = elim n as (λ _. Type 0) [ zero ↦ Bool | suc _ ↦ ⊤ ]

abbrev NL : ℕ → Type 0
NL n = elim n as (λ _. Type 0) [ zero ↦ LL | suc _ ↦ ⊤ ]

data DL : Lp → Type 0 where
  mkL : DL (λ j. base)

data DLn : Lp → ℕ → Type 0 where
  mkLn : DLn (λ j. base) zero

data DQ : Qn → Type 0 where
  mkQ : DQ (λ j. zero)

data EH : ℕ → Type 0 where
  mkH : (m : ℕ) → EH (suc m)

data WS (s : S1) : Type 0 where
  ws0 : WS s
  ws1 : WS s → WS s

data WI : S1 → Type 0 where
  wi0 : (s : S1) → WI s
  wi1 : (s : S1) → WI s → WI s

data RS : Type 0 where
  rpt : RS
  seg : (a b : ℕ) (j : 𝕀) → RS [ j = 0 ↦ rpt | j = 1 ↦ rpt ]

data RD : Type 0 where
  dpt : RD
  dg : (a b : ℕ) (k l : 𝕀) → RD [ k = l ↦ dpt ]

abbrev Up : Type 0
Up = (a : ℕ) (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ suc a ]
"""


BLANK_FACES = [
    "0 = 0",
    "i = 0",
    "i = j",
    "i = 0 ∨ i = 1",
    "i = 1 ∨ i = 0",
    "oi = 0",
    "i = oi",
    "i = 0 ∧ oi = 0",
    "i = 0 ∨ oi = 0",
    "oi = 0 ∨ i = 0",
    "(i = 0 ∧ oi = 0) ∨ i = 1 ∨ i = 0",
    "(i = 0 ∧ oi = 0) ∨ (i = 1 ∧ j = 0)",
]


def dim():
    global PRE, GL
    G.OUTER |= {"oe"}
    G.NEW |= {"nj"}
    G.LOCAL |= {"h"}
    G.SYMS |= {"V", "Equiv", "mutual", "@m", "∧"}
    PRE = PRE + EXTRA_D
    GL = G.globals_of(PRE)
    assert not (GL & (G.OUTER | G.NEW | G.LOCAL)), GL & (G.OUTER | G.NEW | G.LOCAL)
    oi, oj, of_ = ("oi", "𝕀", "I"), ("oj", "𝕀", "I"), ("oφ", "𝔽", "C")
    DI = lambda v, x14=None: [
        (v, "d0", "0", [], ({"x14": x14} if x14 else {})),
        (v, "d1", "1", [], {}),
        (v, "n1", "ni", [("ni", "𝕀")], {}),
    ]
    D2_ = lambda: DI("oi") + DI("oj") + [("oj", "v1", "oi", [], {})]
    CFd = lambda v: [
        (v, "f1", "0 = 0", [], {}),
        (v, "f2", "ni = ni", [("ni", "𝕀")], {}),
        (v, "e1", "0 = 1", [], {}),
        (v, "n1", "ni = 0", [("ni", "𝕀")], {}),
        (v, "f3", "(ni = 0) ∨ (ni = 1)", [("ni", "𝕀")], {}),
        (v, "f4", "(ni = 0) ∨ (nj = 0)", [("ni", "𝕀"), ("nj", "𝕀")], {}),
    ]

    def three(sig, names, v, cases):
        yield (
            "c",
            "\n".join(
                [sig]
                + [f"@ {names} {par(p)} = {b}".replace("  ", " ") for p, b in cases]
            ),
        )
        arms = " | ".join(f"{p} ↦ {b}" for p, b in cases)
        yield "l", f"{sig}\n@ {names} {v} = elim {v} [ {arms} ]".replace("  ", " ")
        yield "t", f"{sig}\n@ {names} = elim [ {arms} ]".replace("@  =", "@ =")

    T = []

    # (No family stands under a prefix '[ φ ] →': that is a proof's binder of the function's own, under which 15.6 and trunk alike refuse every split.)
    def put(gap, name, tele, d, insts, under=None):
        T.append((gap, name, tele, d, insts))

    # (1) A MATCHED TYPE that computes at the line's end: a constructor, a tuple, a recursion; with a later or an earlier split that solves the line
    for tn, ty, cl in [
        ("B", "TB", [("true", "zero"), ("false", "suc zero")]),
        ("P", "TP", [("(a , b)", "a")]),
        ("L", "TL", [("lnil", "zero"), ("(lcons a l)", "suc a")]),
    ]:
        for od, bs, row in [
            ("xd", f"(p : Lp) (x : {ty} (p oi)) (d : DL p)", lambda q: f"p {q} mkL"),
            ("dx", f"(p : Lp) (d : DL p) (x : {ty} (p oi))", lambda q: f"p mkL {q}"),
            ("x", f"(p : Lp) (x : {ty} (p oi))", lambda q: f"p {q}"),
        ]:
            put(
                "type",
                f"{tn}-{od}",
                [oi],
                f"@ : {bs} → ℕ\n" + "\n".join(f"@ {row(q)} = {b}" for q, b in cl),
                DI("oi"),
            )
    for od, bs, row in [
        ("xd", "(p : Lp) (y : TL (p oi)) (d : DL p)", lambda q: f"p {q} mkL"),
        ("dx", "(p : Lp) (d : DL p) (y : TL (p oi))", lambda q: f"p mkL {q}"),
    ]:
        put(
            "type",
            f"Lrec-{od}",
            [oi],
            f"@ : {bs} → ℕ\n@ {row('lnil')} = zero\n@ {row('(lcons a l)')} = suc (@ {row('l')})",
            DI("oi"),
        )
    put(
        "type",
        "Z-index",
        [oi],
        "@ : (n : ℕ) (p : Lp) (x : TZ (p oi) n) (d : DLn p n) → ℕ\n@ n p zN0 mkLn = zero",
        DI("oi"),
    )
    for tn, ty, cl in [
        ("B", "NB", [("true", "zero"), ("false", "suc zero")]),
        ("L", "NL", [("lnil", "zero"), ("(lcons a l)", "suc a")]),
    ]:
        for od, bs, row in [
            ("xd", f"(q : Qn) (x : {ty} (q oi)) (d : DQ q)", lambda c: f"q {c} mkQ"),
            ("dx", f"(q : Qn) (d : DQ q) (x : {ty} (q oi))", lambda c: f"q mkQ {c}"),
            ("x", f"(q : Qn) (x : {ty} (q oi))", lambda c: f"q {c}"),
        ]:
            put(
                "type",
                f"N{tn}-{od}",
                [oi],
                f"@ : {bs} → ℕ\n" + "\n".join(f"@ {row(c)} = {b}" for c, b in cl),
                DI("oi"),
            )
    # (2) AN INDEX: one text at each step of section 7
    IX = [
        ("heads", "(q : Qn)", "q", "EH (suc (q oi))", [("mkH m", "m")]),
        ("conflict", "(q : Qn)", "q", "EH (q oi)", [("mkH m", "m")]),
        ("zero", "(q : Qn)", "q", "ZN (q oi)", [("zN0", "zero")]),
        ("binder", "(q : Qn) (n : ℕ)", "q n", "EE ℕ (q oi) n", [("ce", "n")]),
        ("binder-r", "(q : Qn) (n : ℕ)", "q n", "EE ℕ n (q oi)", [("ce", "n")]),
        ("binder-first", "(n : ℕ) (q : Qn)", "n q", "EE ℕ (q oi) n", [("ce", "n")]),
        ("same", "(q : Qn)", "q", "EE ℕ (q oi) (q oi)", [("ce", "zero")]),
        ("ends", "(q : Qn)", "q", "EE ℕ zero (q oi)", [("ce", "zero")]),
        (
            "record",
            "(q : Qp) (n : ℕ)",
            "q n",
            "EE (ℕ × ℕ) (q oi) (n , n)",
            [("ce", "n")],
        ),
        ("point", "(p : Lp)", "p", "IS (p oi)", [("is0 s k", "k")]),
        ("point-eq", "(p : Lp)", "p", "EE S1 base (p oi)", [("ce", "zero")]),
        ("two", "(q : Qn)", "q", "EE ℕ (q oi) (q oj)", [("ce", "zero")]),
    ]
    for nm, bs, names, ty, cases in IX:
        tele = [oi] + ([oj] if "oj" in words(ty) else [])
        for fk, d in three(f"@ : {bs} → {ty} → ℕ", names, "e", cases):
            put(
                "index",
                f"{nm}-{fk}",
                tele,
                d,
                D2_() if len(tele) == 2 else DI("oi"),
                under=(fk == "c"),
            )
    put(
        "index",
        "cycle",
        [oi],
        "@ : (q : Qt) (t : Tr) (x : EE Tr t (nd (q oi) t)) → ℕ\n@ q t x = elim x [ ]",
        DI("oi"),
    )
    put(
        "index",
        "refute",
        [oi],
        "@ : (q : Qn) (x : EE ℕ zero (suc (q oi))) → ℕ\n@ q x = elim x [ ]",
        DI("oi"),
    )
    # (3) A PARAMETER, and A RECURSION VARIABLE's TYPE
    for fk, d in three(
        "@ : (p : Lp) → D2 (p oi) → ℕ", "p", "d", [("d0", "zero"), ("d1", "suc zero")]
    ):
        put("param", f"D2-{fk}", [oi], d, DI("oi"), under=(fk == "c"))
    put(
        "param",
        "WS-rec",
        [oi],
        "@ : (p : Lp) → WS (p oi) → ℕ\n@ p ws0 = zero\n@ p (ws1 r) = suc (@ p r)",
        DI("oi"),
    )
    put(
        "param",
        "WS-rec-acc",
        [oi],
        "@ : (p : Lp) (n : ℕ) → WS (p oi) → ℕ\n@ p n ws0 = n\n@ p n (ws1 r) = @ p (suc n) r",
        DI("oi"),
    )
    put(
        "param",
        "WI-rec",
        [oi],
        "@ : (p : Lp) → WI (p oi) → ℕ\n@ p (wi0 s) = zero\n@ p (wi1 s r) = suc (@ p r)",
        DI("oi"),
    )
    put(
        "param",
        "LN",
        [oi],
        "@ : (q : Qn) → LN (q oi) → ℕ\n@ q (lN0 y) = zero",
        DI("oi"),
    )
    # (4) A BODY, and a recursion that carries the line
    put(
        "body",
        "leaf-S1",
        [oi],
        "@ : (x : S1) (q : Qn) → ℕ\n@ base q = q oi\n@ (loop j) q = q oi",
        DI("oi"),
    )
    put(
        "body",
        "leaf-rec",
        [oi],
        "@ : (n : ℕ) (q : Qn) → ℕ\n@ zero q = q oi\n@ (suc n) q = @ n q",
        DI("oi"),
    )
    put(
        "body",
        "leaf-loop",
        [oi],
        "@ : (b : Bool) → S1\n@ true = loop oi\n@ false = base",
        DI("oi"),
    )
    # (5) A PATH CONSTRUCTOR AT AN OUTER DIMENSION IN A CALL
    put(
        "call",
        "seg",
        [oi],
        "@ : (x : RS) → ⊤\n@ rpt = record {}\n@ (seg a zero j) = record {}\n@ (seg a (suc b) j) = @ (seg (suc a) b oi)",
        DI("oi"),
    )
    put(
        "call",
        "dg",
        [oi, oj],
        "@ : (x : RD) → ⊤\n@ dpt = record {}\n@ (dg a zero k l) = record {}\n@ (dg a (suc b) k l) = @ (dg (suc a) b oi oj)",
        D2_(),
    )
    # (6) AN ENTRY AT A CUBICAL SUBTYPE WHOSE FACE IS Γ's
    for fn, face, tele, insts in [
        ("i", "oi = 0", [oi], DI("oi")),
        ("φ", "oφ", [of_], CFd("oφ")),
        ("v", "(oi = 0) ∨ (oj = 0)", [oi, oj], D2_()),
    ]:
        put(
            "subtype",
            f"carried-{fn}",
            tele,
            f"@ : (b : Bool) (y : ℕ [ {face} ↦ zero ]) → ℕ\n@ true y = y\n@ false y = zero",
            insts,
            under=False,
        )
        put(
            "subtype",
            f"type-over-{fn}",
            tele,
            f"@ : (m : ℕ) (x : ℕ [ {face} ↦ m ]) (y : NB x) (d : ZN m) → ℕ\n@ m x true zN0 = zero\n@ m x false zN0 = suc zero",
            insts,
            under=False,
        )
        put(
            "subtype",
            f"type-over-first-{fn}",
            tele,
            f"@ : (m : ℕ) (d : ZN m) (x : ℕ [ {face} ↦ m ]) (y : NB x) → ℕ\n@ m zN0 x true = zero\n@ m zN0 x false = suc zero",
            insts,
            under=False,
        )
        put(
            "subtype",
            f"equation-{fn}",
            tele,
            f"@ : (n m : ℕ) (y : ℕ [ {face} ↦ n ]) (x : EE ℕ y m) → ℕ\n@ n m y ce = m",
            insts,
            under=False,
        )
        put(
            "subtype",
            f"equation-r-{fn}",
            tele,
            f"@ : (n m : ℕ) (y : ℕ [ {face} ↦ n ]) (x : EE ℕ m y) → ℕ\n@ n m y ce = m",
            insts,
            under=False,
        )
        put(
            "subtype",
            f"solved-{fn}",
            tele,
            f"@ : (n : ℕ) (y : ℕ [ {face} ↦ n ]) (d : ZN n) → ℕ\n@ n y zN0 = zero",
            insts,
            under=False,
        )
    # (7) V AT AN OUTER DIMENSION: at 0 it is its first type, which may have one element or be a record: 1.4 at d0
    for vn, a, b, x14 in [
        ("unit", "⊤", "ℕ", "plain"),
        ("pair", "ℕ × ℕ", "ℕ × ℕ", "plain"),
        ("nat", "ℕ", "ℕ", None),
    ]:
        tele = [oi, ("oe", f"Equiv {{0}} {par(a)} {par(b)}", "X")]
        vv = f"V oi {par(a)} {par(b)} oe"
        x1 = "plain" if (b in ("ℕ × ℕ",)) else None
        ins = [
            ("oi", "d0", "0", [], ({"x14": x14} if x14 else {})),
            ("oi", "d1", "1", [], ({"x14": x1} if x1 else {})),
            ("oi", "n1", "ni", [("ni", "𝕀")], {}),
        ]
        put(
            "V",
            f"eq-{vn}",
            tele,
            f"@ : (y w : {vv}) (x : EE ({vv}) y w) (b : Bool) → Bool\n@ y w ce b = b",
            ins,
            under=False,
        )
        put(
            "V",
            f"carried-{vn}",
            tele,
            f"@ : (b : Bool) (v : {vv}) → {vv}\n@ true v = v\n@ false v = v",
            ins,
            under=False,
        )
    # (8) A HYPOTHESIS IN THE TELESCOPE WHOSE FACE IS Γ's, and a body that calls under it
    for fn, face, tele, insts in [
        ("i", "oi = 0", [oi], DI("oi")),
        ("φ", "oφ", [of_], CFd("oφ")),
        ("v", "(oi = 0) ∨ (oj = 0)", [oi, oj], D2_()),
    ]:
        dead = lambda ins: [
            (
                v,
                l,
                t,
                n,
                dict(tg, nolaw="false-face")
                if (fn, l) in (("i", "d1"), ("φ", "e1"))  # noqa: B023
                else tg,
            )
            for v, l, t, n, tg in ins
        ]
        put(
            "proof",
            f"after-{fn}",
            tele,
            f"@ : (b : Bool) → [ {face} ] → (c : ℕ) → ℕ\n@ b c = c",
            dead(insts),
            under=False,
        )
        put(
            "proof",
            f"split-before-{fn}",
            tele,
            f"@ : (b : Bool) → [ {face} ] → (c : ℕ) → ℕ\n@ true c = c\n@ false c = zero",
            dead(insts),
            under=False,
        )
    # (8b) AN OPENING AND NO SPLIT beside such a hypothesis: a TUPLE pattern is no split, so 15.6 did not stop the base, and at a σ that makes the face false 3.8 refused: a flip of the
    # verdict, which (8)'s six families did not see. The proof is the function's own, in Δ: 1.5 does not cover it, and no instance is NOLAW.
    for fn, face, tele, insts in [
        ("i", "oi = 0", [oi], DI("oi")),
        ("φ", "oφ", [of_], CFd("oφ")),
        ("v", "(oi = 0) ∨ (oj = 0)", [oi, oj], D2_()),
        ("c", "oi = 0 ∧ oj = 1", [oi, oj], D2_()),
    ]:
        put(
            "proof",
            f"tuple-before-{fn}",
            tele,
            f"@ : (p : ℕ × ℕ) → [ {face} ] → ℕ\n@ (a , b) = a",
            insts,
        )
        put(
            "proof",
            f"tuple-after-{fn}",
            tele,
            f"@ : (c : ℕ) → [ {face} ] → (p : ℕ × ℕ) → ℕ\n@ c (a , b) = a",
            insts,
        )
        put(
            "proof",
            f"tuple-then-more-{fn}",
            tele,
            f"@ : (p : ℕ × ℕ) → [ {face} ] → (c : ℕ) → ℕ\n@ (a , b) c = c",
            insts,
        )
        put(
            "proof",
            f"tuple-of-a-unit-{fn}",
            tele,
            f"@ : (p : ⊤ × ℕ) → [ {face} ] → ℕ\n@ (u , b) = b",
            insts,
        )
        put(
            "proof",
            f"nested-tuple-{fn}",
            tele,
            f"@ : (p : (ℕ × ℕ) × ℕ) → [ {face} ] → ℕ\n@ ((a , b) , c) = b",
            insts,
        )
    # (9) A PROOF IN Γ: see add_where, after the templates. ('mod _ (oi : 𝕀) (op : [ oi = 0 ]) where' was tried first, 119 families: of every function by clauses under it both compilers say NotYetSupported.)
    # (10) BLOCKS OF FUNCTIONS: two members that recurse on a type that computes at the line's end, or on a parameter at it
    for od, bs, row in [
        (
            "dy",
            "(p : Lp) (d : DL p) (y : TL (p oi)) (n : ℕ)",
            lambda q, k: f"p mkL {q} {k}",
        ),
        (
            "yd",
            "(p : Lp) (y : TL (p oi)) (d : DL p) (n : ℕ)",
            lambda q, k: f"p {q} mkL {k}",
        ),
        ("y", "(p : Lp) (y : TL (p oi)) (n : ℕ)", lambda q, k: f"p {q} {k}"),
    ]:
        mem = lambda me, other, z: "\n".join(
            [
                f"  {me} : {bs} → ℕ",  # noqa: B023
                f"  {me} {row('lnil', 'n')} = {z}",  # noqa: B023
                f"  {me} {row('(lcons a l)', 'n')} = {other} {row('l', 'n')}",  # noqa: B023
            ]
        )
        put(
            "block",
            f"TL-{od}",
            [oi],
            "mutual\n" + mem("@", "@m", "zero") + "\n" + mem("@m", "@", "suc zero"),
            DI("oi"),
        )
    memw = lambda me, other, z: "\n".join(
        [
            f"  {me} : (p : Lp) → WS (p oi) → ℕ",
            f"  {me} p ws0 = {z}",
            f"  {me} p (ws1 r) = {other} p r",
        ]
    )
    put(
        "block",
        "WS",
        [oi],
        "mutual\n" + memw("@", "@m", "zero") + "\n" + memw("@m", "@", "suc zero"),
        DI("oi"),
    )
    memq = lambda me, other, z: "\n".join(
        [
            f"  {me} : (n : ℕ) (q : Qn) → ℕ",
            f"  {me} zero q = {z}",
            f"  {me} (suc n) q = {other} n q",
        ]
    )
    put(
        "block",
        "leaf",
        [oi],
        "mutual\n" + memq("@", "@m", "q oi") + "\n" + memq("@m", "@", "zero"),
        DI("oi"),
    )
    # 11.2a: a recursive call with a forced blank, applied to dimensions, under a face that names the function's own dimensions, outer ones, or both
    for fn, (face, outer, insts) in enumerate(
        [(f, [oi], DI("oi")) for f in BLANK_FACES]
        + [("oi = oj", [oi, oj], D2_()), ("i = oi ∧ i = oj", [oi, oj], D2_())]
        + [(f, [oi, of_], CFd("oφ")) for f in ("oφ", "oφ ∨ i = 0", "oφ ∧ i = 0")]
    ):
        tele = outer + [("oh", f"(i j : 𝕀) → ([ {face} ] → ℕ) → ℕ", "X")]
        rest = "EH k → ((a : ℕ) → EH a) → Up → (i j : 𝕀) → ℕ [ ]"
        for side, to in (("right", "t g p = λ i j."), ("left", "t g p i j =")):
            for shape, ns, ends, last, indices in [
                ("one", "k", ["zero"], "(suc m)", "m|p m i|p m j|p m oi"),
                ("deep", "k", ["zero", "(suc zero)"], "(suc (suc m))", "m|p m i"),
                ("two", "k n", ["k zero"], "k (suc n)", "k|suc k|p k i|p k oi"),
                (
                    "both",
                    "k n",
                    ["zero n", "(suc m) zero"],
                    "(suc m) (suc n)",
                    "m|suc m|p m i|p m oi",
                ),
            ]:
                for q, index in enumerate(indices.split("|")):
                    call = f"@ _{ns[1:]} (g {par(index)}) g p i j"
                    put(
                        "blank",
                        f"{shape}{q}-{side}-{fn}",
                        tele,
                        f"@ : ({ns} : ℕ) → {rest}\n"
                        + "".join(f"@ {end} {to} zero\n" for end in ends)
                        + f"@ {last} {to} oh i j ({call})",
                        insts,
                    )
    for gap, name, tele, d, insts in T:
        tags = {(i[0], i[1]): i[4] for i in insts}
        POINTWISE[0] = gap in ("subtype", "proof")
        add(
            gap,
            "N",
            d,
            dict(
                name=name,
                form=name.rsplit("-", 1)[-1]
                if name.rsplit("-", 1)[-1] in "clt"
                else "c",
            ),
            lambda sub, tags=tags: tags[
                (sub[0], sub[1].lstrip("f") if (sub[0], sub[1]) not in tags else sub[1])
            ],
            tele=tele,
            insts=insts,
        )
    POINTWISE[0] = False

    # (9) A PROOF IN Γ. A proof comes into Γ by a 'where' under a function that takes it (G3c, G4c), if the clause names an argument after it. antt reports such a helper under its enclosing function's name: so the ENCLOSING function has the family's name, g…, and the
    # helper is k…: the verdict that every script reads is the helper's. THE VERDICT's HALF ALONE: a helper's term cannot be asked for from outside, so set e has the same text and no question ("TERM not asked: a control fails").
    def add_where(name, tele, face, decl, insts):
        if WITH_OWN[0]:
            return
        fid = len(FAMS)
        for w in words(decl):
            assert w in G.LOCAL or w in G.OUTER or w in GL or w in G.SYMS, (
                "unclassified token",
                w,
                decl,
            )

        def text(lab, tl_, fc, d):
            sig = "(o0 : ℕ)" + "".join(f" ({n} : {t})" for n, t, _ in tl_)
            return (
                f"g{fid}-{lab} : {sig} → [ {fc} ] → ℕ → ℕ\ng{fid}-{lab} "
                + " ".join(["o0"] + [n for n, _, _ in tl_])
                + " o1 = zero\n  where\n"
                + "\n".join(
                    "    " + l for l in d.replace("@", f"k{fid}-{lab}").split("\n")
                )
                + "\n"
            )

        out = [text("b", tele, face, decl)]
        P = [dict(label="b")]
        for v, lab, term, new, tg in insts:
            fc = G.subst(face, v, term)
            L = f"{v[1:]}{lab}t"
            t = dict(tg)
            if all(a_.strip(" ()") in ("0 = 1", "1 = 0") for a_ in fc.split("∨")):
                t["nolaw"] = "false-face"  # 1.5: σ makes a face of Γ false
            out.append(
                text(L, G.new_tele(tele, v, term, new), fc, G.subst(decl, v, term))
            )
            P.append(dict(label=L, sub=(v, lab, term, "t"), tag=t))
        both = "\n".join(out)
        FAMS.append(
            (
                dict(
                    fid=fid,
                    gap="proof-in-Γ",
                    s="N",
                    decl=decl,
                    k3=False,
                    blank=False,
                    cub=True,
                    parts=P,
                    name=name,
                    form=name.rsplit("-", 2)[-2]
                    if name.rsplit("-", 2)[-2] in "clt"
                    else "c",
                ),
                both,
                both,
            )
        )

    UP = [
        ("i", [oi], "oi = 0", DI("oi")),
        ("φ", [oi, of_], "oφ", DI("oi") + CFd("oφ")),
        ("v", [oi, oj], "(oi = 0) ∨ (oj = 0)", D2_()),
    ]
    for un, tele, face, insts in UP:
        for tn, ty, cl in [
            ("B", "TB", [("true", "zero"), ("false", "suc zero")]),
            ("P", "TP", [("(a , b)", "a")]),
            ("L", "TL", [("lnil", "zero"), ("(lcons a l)", "suc a")]),
        ]:
            for od, bs, row in [
                (
                    "xd",
                    f"(p : Lp) (x : {ty} (p oi)) (d : DL p)",
                    lambda q: f"p {q} mkL",
                ),
                (
                    "dx",
                    f"(p : Lp) (d : DL p) (x : {ty} (p oi))",
                    lambda q: f"p mkL {q}",
                ),
                ("x", f"(p : Lp) (x : {ty} (p oi))", lambda q: f"p {q}"),
            ]:
                add_where(
                    f"{tn}{od}-c-{un}",
                    tele,
                    face,
                    f"@ : {bs} → ℕ\n" + "\n".join(f"@ {row(q)} = {b}" for q, b in cl),
                    insts,
                )
        add_where(
            f"Lrec-c-{un}",
            tele,
            face,
            "@ : (p : Lp) (y : TL (p oi)) → ℕ\n@ p lnil = zero\n@ p (lcons a l) = suc (@ p l)",
            insts,
        )
        for nm, bs, names, ty, cases in IX[:9]:
            for fk, d in three(f"@ : {bs} → {ty} → ℕ", names, "e", cases):
                add_where(f"{nm}-{fk}-{un}", tele, face, d, insts)
        add_where(
            f"WSrec-c-{un}",
            tele,
            face,
            "@ : (p : Lp) → WS (p oi) → ℕ\n@ p ws0 = zero\n@ p (ws1 r) = suc (@ p r)",
            insts,
        )
        add_where(
            f"leaf-c-{un}",
            tele,
            face,
            "@ : (b : Bool) (q : Qn) → ℕ\n@ true q = q oi\n@ false q = zero",
            insts,
        )
        for fn, above in enumerate(("i = 0", "oi = 0", "i = oi")):
            add_where(
                f"blank{fn}-c-{un}",
                tele + [("oh", f"(i : 𝕀) → ([ {above} ] → ℕ) → ℕ", "X")],
                face,
                "@ : (k : ℕ) → EH k → ((a : ℕ) → EH a) → (i : 𝕀) → ℕ [ ]\n@ zero t g = λ i. zero\n@ (suc m) t g = λ i. oh i (@ _ (g m) g i)",
                insts,
            )


def own():
    G.LOCAL |= {"sφ"}
    WITH_OWN[0] = True
    wide()
    dim()


def main():
    out, per, what = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    if what in ("sysb", "systopb"):
        (sysgen if what == "sysb" else sysgen_top)(int(sys.argv[4]), int(sys.argv[5]))
    elif what in ("sys", "systop"):
        bm = {m["fid"]: m["draw"] for m in json.load(open(sys.argv[6] + "/meta.json"))}
        only = set()
        for d in sorted(os.listdir(sys.argv[6] + "/v")):
            if not os.path.isdir(os.path.join(sys.argv[6], "v", d)):
                continue
            for x in json.load(
                open(os.path.join(sys.argv[6], "v", d, sys.argv[7] + ".json"))
            )["declarations"]:
                m = re.match(r"^g(\d+)-b$", x["name"].split(".")[-1])
                if m and x["status"] == "admitted":
                    only.add(bm[int(m.group(1))])
        (sysgen if what == "sys" else sysgen_top)(
            int(sys.argv[4]), int(sys.argv[5]), only
        )
    else:
        {"old": old, "wide": wide, "dim": dim, "own": own}[what]()
    cnt = {}
    files = {}
    for m, v, e in FAMS:
        c = "q" if m["cub"] else "p"
        m["folder"] = c + "%04d" % (cnt.get(c, 0) // per)
        cnt[c] = cnt.get(c, 0) + 1
        files.setdefault(m["folder"], []).append((v, e))
    for folder, L in files.items():
        for k, i in (("v", 0), ("e", 1)):
            p = os.path.join(out, k, folder)
            os.makedirs(p, exist_ok=True)
            open(os.path.join(p, "Lib.antt"), "w").write(
                PRE + "\n" + "\n".join(x[i] for x in L)
            )
            open(os.path.join(p, "antt-project.json"), "w").write(
                '{"name":"scratch","src":"."}'
            )
    json.dump(
        [m for m, _, _ in FAMS],
        open(os.path.join(out, "meta.json"), "w"),
        ensure_ascii=False,
    )

    print(
        what,
        "families",
        len(FAMS),
        "files",
        len(files),
        "instances",
        sum(len(m["parts"]) - 1 for m, _, _ in FAMS),
        "by gap",
        dict(collections.Counter(m["gap"] for m, _, _ in FAMS)),
    )


main()
