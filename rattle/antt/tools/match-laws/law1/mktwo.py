#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""mktwo.py ROOT LABEL [SET ...]: THE VERDICT HALF, SORTED. For each group at two verdicts under LABEL, and each refused member r beside the first admitted member a, it appends to the sister set
SET.conv.LABEL (which mkconv.py has just written; one run of antt then serves both halves):
  lawt<N>  the identity function from a's whole type to r's: are the two one type?
  lawy<N>  A HYBRID, where the two signatures differ both beneath a formal V, hcom, box, cap, vin or vproj and outside those forms: r's own text under a new name, with a's spelling put at the places BENEATH those forms,
           so that r's spelling stands only outside them. Refused: the places outside suffice for the refusal: a PLAIN failure. Admitted: the refusal needs the places beneath: K3.
  lawz<N>  a control on the hybrid: the identity from a's whole type to the hybrid's.
and writes two-index.json beside each text. sorttwo.py reads the reports."""

import collections
import copy
import difflib
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
try:
    from .mkconv import (
        PRELUDE,
        TOK as WTOK,
        indent,
        known_names,
        norm,
        read_defs,
        shape,
    )
    from .sets import SETS
    from .verdicts import groups, load, row
except ImportError:  # run by its path
    from mkconv import PRELUDE, TOK as WTOK, indent, known_names, norm, read_defs, shape
    from sets import SETS
    from verdicts import groups, load, row

TOK = re.compile(r"[()\[\]{},;.]|[^\s()\[\]{},;.]+")
FORMAL = set("V hcom box cap vin vproj".split())  # 1.3's list; coe is not on it


def heads(B):
    """for each token: the heads of the groups that enclose it"""
    st, out = [[None]], []
    for t in B:
        if t in "([{":
            st.append([None])
        elif t in ")]}":
            if len(st) > 1:
                st.pop()
        elif t in ("→", "↦", ";", "=", ","):
            st[-1][0] = None
        elif st[-1][0] is None and t != ".":
            st[-1][0] = t
        out.append(set(x[0] for x in st if x[0]))
    return out


def hybrid(sa, sr, own=None):
    """(tag, r's signature with a's spelling at the places beneath formal forms). A place counts as beneath only if one of the two spellings there names an OWN binder of the declaration (own; None: any):
    a witness is wanted only where a part spells a variable that a step removes; a part over Γ or closed terms alone is no excuse. 'An own binder' is the nearest that a walk over text can come to that."""
    ma, mr = list(TOK.finditer(sa)), list(TOK.finditer(sr))
    A, B = [m.group(0) for m in ma], [m.group(0) for m in mr]
    HA, HB = heads(A), heads(B)
    ops = [
        (i, j, k, l)
        for t, i, j, k, l in difflib.SequenceMatcher(
            None, A, B, autojunk=False
        ).get_opcodes()
        if t != "equal"
    ]
    und = [
        bool(
            ((HB[k] if k < len(HB) else set()) | (HA[i] if i < len(HA) else set()))
            & FORMAL
        )
        and (own is None or bool(set(A[i:j] + B[k:l]) & own))
        for i, j, k, l in ops
    ]
    tag = "same" if not ops else "all" if all(und) else "mixed" if any(und) else "none"
    s = sr
    for (i, j, k, l), u in sorted(zip(ops, und, strict=False), key=lambda x: -x[0][2]):
        if not u:
            continue
        ta = sa[ma[i].start() : ma[j - 1].end()] if j > i else ""
        if l > k:
            s = s[: mr[k].start()] + ta + s[mr[l - 1].end() :]
        else:
            p = mr[k].start() if k < len(mr) else len(s)
            s = s[:p] + ta + " " + s[p:]
    return tag, s


def balanced(s):
    st = []
    for t in TOK.findall(s):
        if t in "([{":
            st.append(t)
        elif t in ")]}":
            if not st or "([{".index(st.pop()) != ")]}".index(t):
                return False
    return not st


def main():
    root, label = sys.argv[1:3]
    for s in sys.argv[3:] or SETS:
        res, bad = load(root, s, label)
        by = collections.defaultdict(list)
        for g, ks in groups(res).items():
            if row(g, ks, res)[0] == "TWO":
                by[g.split("/")[0]].append((g, ks))
        c = collections.Counter()
        for f, gl in sorted(by.items()):
            src = os.path.join(root, s, f)
            dst = os.path.join(root, "%s.conv.%s" % (s, label), f)
            text = open(os.path.join(src, "Lib.antt"), encoding="utf8").read()
            lines, defs = read_defs(text)
            known = known_names(text)
            out, idx, n = [], [], 0
            for g, ks in sorted(gl):
                adm = [k.split("/")[-1] for k in ks if res[k][0] == "admitted"]
                ref = [k.split("/")[-1] for k in ks if res[k][0] != "admitted"]
                da = defs.get(adm[0])
                sa = shape(da)[0] if da else None
                for r in ref:
                    dr = defs.get(r)
                    sr = shape(dr)[0] if dr else None
                    e = dict(
                        g=g,
                        a=adm[0],
                        r=r,
                        kind=res[f + "/" + r][1] or res[f + "/" + r][0],
                        t=None,
                        y=None,
                        tag="unread",
                        one=False,
                    )
                    idx.append(e)
                    c["pairs"] += 1
                    if sa is None or sr is None:
                        continue
                    n += 1
                    pre = list(dict.fromkeys(sa[0] + sr[0] + da.unf + dr.unf))
                    lv = sorted(set(da.levels + dr.levels))
                    e["t"] = "lawt%d" % n
                    out.append(
                        "%s%s : %s(%s) → (%s)\n%s = λ x. x"
                        % (
                            e["t"],
                            " {%s}" % " ".join(lv) if lv else "",
                            "unfold %s in " % " ".join(pre) if pre else "",
                            sa[3],
                            sr[3],
                            e["t"],
                        )
                    )
                    e["one"] = norm(da, sa, lines, known, []) == norm(
                        dr, sr, lines, known, []
                    )
                    e["tag"], hs = hybrid(
                        da.sig,
                        dr.sig,
                        set(b[0] for b in sa[1][sa[4] :] + sr[1][sr[4] :]),
                    )
                    if e["tag"] == "mixed" and not balanced(hs):
                        c[
                            "hybrids not written: the respelling is not well bracketed"
                        ] += 1  # one such text would cost the whole file its report
                    elif e["tag"] == "mixed" and not dr.mut:
                        j = dr.first + 1
                        while j < dr.last and (
                            not lines[j].strip() or indent(lines[j]) > dr.ind
                        ):
                            j += 1
                        e["y"] = "lawy%d" % n
                        # a control: is the hybrid's whole type one with a's? (else the respelling went wrong, and its refusal says nothing)
                        dh = copy.copy(dr)
                        dh.sig = hs
                        shh = shape(dh)[0]
                        if shh is not None:
                            e["z"] = "lawz%d" % n
                            out.append(
                                "%s%s : %s(%s) → (%s)\n%s = λ x. x"
                                % (
                                    e["z"],
                                    " {%s}" % " ".join(lv) if lv else "",
                                    "unfold %s in " % " ".join(pre) if pre else "",
                                    sa[3],
                                    shh[3],
                                    e["z"],
                                )
                            )
                        body = re.sub(
                            WTOK % re.escape(r), e["y"], "\n".join(lines[j : dr.last])
                        )
                        out.append(
                            "\n".join(
                                dr.mods
                                + [
                                    " " * dr.ind
                                    + e["y"]
                                    + (
                                        " {%s}" % " ".join(dr.levels)
                                        if dr.levels
                                        else ""
                                    )
                                    + " : "
                                    + hs,
                                    body,
                                ]
                            )
                        )
                        c["hybrids"] += 1
            os.makedirs(dst, exist_ok=True)
            p = os.path.join(dst, "Lib.antt")
            if not os.path.isfile(
                p
            ):  # no group of this folder had two admitted members: mkconv wrote nothing
                open(p, "w", encoding="utf8").write(
                    text.rstrip("\n") + "\n\n" + PRELUDE.strip("\n") + "\n"
                )
                open(os.path.join(dst, "antt-project.json"), "w").write(
                    '{"name":"scratch","src":"."}'
                )
                json.dump(
                    {"pairs": [], "notasked": []},
                    open(os.path.join(dst, "law-index.json"), "w"),
                )
            open(p, "a", encoding="utf8").write("\n" + "\n\n".join(out) + "\n")
            json.dump(
                idx, open(os.path.join(dst, "two-index.json"), "w"), ensure_ascii=False
            )
        print(
            "%-6s folders %3d groups at two verdicts %5d (admitted, refused) pairs %5d hybrids %5d"
            % (s, len(by), sum(len(v) for v in by.values()), c["pairs"], c["hybrids"])
        )


if __name__ == "__main__":
    main()
