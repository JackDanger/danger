#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#
# gen.py OUT BACKEND: P2.1's harness cases of backend-a64's Statements/Floats.antt and
# Statements/Atomics.antt. It writes OUT/project (an antt project that mounts BACKEND as
# RattleMiniA64, with Cases.antt) and OUT/cases.h (for floats.c: each case's name, operation and
# types). Every case calls the real `float_code`, `load_code`, `update_code`, `exchange_code`,
# `fetch_code` or `fence_code` with a small Context and a Plan whose locals 0, 1 and 2 live at
# x29-64, x29-72 and x29-80 and whose result home is at x29-88. floats.c computes every expected
# value itself, from the inputs of each run.
import json, os, sys

out, backend = sys.argv[1], os.path.abspath(sys.argv[2])
os.makedirs(os.path.join(out, "src"), exist_ok=True)

# ---- the project: BACKEND's own mounts, made absolute, and BACKEND itself
own = json.load(open(os.path.join(backend, "antt-project.json")))
mounts = {k: os.path.normpath(os.path.join(backend, v)) for k, v in own["mounts"].items()}
mounts["RattleMiniA64"] = backend
json.dump({"name": "A64FloatCases", "mounts": mounts,
           "native-extensions": own.get("native-extensions", [])},
          open(os.path.join(out, "antt-project.json"), "w"), indent=2)

# ---- types: (AnTT term, C enum, bytes)
T = {
    "f32": ("(Ty.float binary32)", "T_F32", 4),
    "f64": ("(Ty.float binary64)", "T_F64", 8),
    "m64": ("(Ty.maybe_nan binary64)", "T_F64", 8),
    "m32": ("(Ty.maybe_nan binary32)", "T_F32", 4),
    "bool": ("Ty.bool", "T_BOOL", 1),
    "unit": ("Ty.unit", "T_UNIT", 0),
    "ptr": ("Ty.raw_pointer", "T_PTR", 8),
    "u128": ("(Ty.int u128)", "T_NONE", 16),
}
INTS = ["u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64"]
for i in INTS:
    T[i] = (f"(Ty.int {i})", f"T_{i.upper()}", int(i[1:]) // 8)

cases = []


def case(name, op, code, ta="unit", tb="unit", tc="unit", tr="unit", kind="K_RUN", bconst=None):
    cases.append(dict(name=name, op=op, code=code, ta=ta, tb=tb, tc=tc, tr=tr, kind=kind,
                      bconst=bconst))


def plan(ta, tb="unit", tc="unit"):
    return f"(plan_of {T[ta][0]} {T[tb][0]} {T[tc][0]})"


def res(tr):
    return f"(result_of {T[tr][0]} {T[tr][2]})"


def add(name, op, rvalue, ta, tb, tr, **kw):
    code = f"float_code context {plan(ta, tb)} {rvalue} {res(tr)}"
    case(name, op, code, ta=ta, tb=tb, tr=tr, **kw)


A, B = "(copy 0)", "(copy 1)"

# ---- binary operators, unary operators and casts between floats
binaries = [("add strict", "OP_ADD", None), ("sub strict", "OP_SUB", None),
            ("mul strict", "OP_MUL", None), ("div strict", "OP_DIV", None),
            ("min strict", "OP_MIN", None), ("max strict", "OP_MAX", None),
            ("minimum strict", "OP_MINIMUM", None), ("maximum strict", "OP_MAXIMUM", None),
            ("eq", "OP_EQ", "bool"), ("ne", "OP_NE", "bool"), ("lt", "OP_LT", "bool"),
            ("le", "OP_LE", "bool"), ("gt", "OP_GT", "bool"), ("ge", "OP_GE", "bool")]
unaries = [("neg", "OP_NEG", None), ("(abs strict)", "OP_ABS", None),
           ("(sqrt strict)", "OP_SQRT", None), ("(to_whole strict toward_zero)", "OP_TRUNC", None),
           ("(to_whole strict toward_negative)", "OP_FLOOR", None),
           ("(to_whole strict toward_positive)", "OP_CEIL", None),
           ("(to_whole strict ties_even)", "OP_RINT", None), ("UnaryOp.is_nan", "OP_ISNAN", "bool")]
for f in ["f64", "f32"]:
    for op, cop, tr in binaries:
        add(f"{f} {op}", cop, f"(binary ({op}) {T[f][0]} {A} {B})", f, f, tr or f)
    for op, cop, tr in unaries:
        add(f"{f} {op}", cop, f"(unary {op} {T[f][0]} {A})", f, "unit", tr or f)
    g = "f32" if f == "f64" else "f64"
    add(f"rounding_cast {f} -> {g}", "OP_ROUND", f"(rounding_cast strict {T[f][0]} {T[g][0]} {A})",
        f, "unit", g)
    add(f"rounding_cast {f} -> {f}", "OP_ROUND", f"(rounding_cast strict {T[f][0]} {T[f][0]} {A})",
        f, "unit", f)
    add(f"cast {f} -> {g}", "OP_CAST", f"(cast {T[f][0]} {T[g][0]} {A})", f, "unit", g)
    for i in INTS:
        add(f"rounding_cast {i} -> {f}", "OP_ROUND",
            f"(rounding_cast strict {T[i][0]} {T[f][0]} {A})", i, "unit", f)
        add(f"cast {i} -> {f}", "OP_CAST", f"(cast {T[i][0]} {T[f][0]} {A})", i, "unit", f)
        add(f"saturating_cast {f} -> {i}", "OP_SAT", f"(saturating_cast {T[f][0]} {T[i][0]} {A})",
            f, "unit", i)
        add(f"truncating_cast {f} -> {i}", "OP_TRUNCCAST",
            f"(truncating_cast {T[f][0]} {T[i][0]} {A})", f, "unit", i)
        add(f"cast {f} -> {i}", "OP_CAST", f"(cast {T[f][0]} {T[i][0]} {A})", f, "unit", i)

# The other kind of float, and a constant operand (1.5).
add("maybe_nan f64 add", "OP_ADD", f"(binary (add any_nan) {T['m64'][0]} {A} {B})", "m64", "m64",
    "m64")
add("maybe_nan f64 lt float", "OP_LT", f"(binary lt {T['m64'][0]} {A} {B})", "m64", "f64", "bool")
add("rounding_cast f64 -> maybe_nan f32", "OP_ROUND",
    f"(rounding_cast strict {T['f64'][0]} {T['m32'][0]} {A})", "f64", "unit", "m32")
add("f64 mul by constant 1.5", "OP_MUL",
    f"(binary (mul strict) {T['f64'][0]} {A} (constant {T['f64'][0]} {0x3FF8000000000000}))",
    "f64", "f64", "f64", bconst=0x3FF8000000000000)
add("f32 lt constant 1.5", "OP_LT",
    f"(binary lt {T['f32'][0]} {A} (constant {T['f32'][0]} {0x3FC00000}))", "f32", "f32", "bool",
    bconst=0x3FC00000)

# What has no A64 code yet: each must be `invalid` (the function becomes a stub).
for name, rvalue, ta in [
        ("f64 rem", f"(binary (rem strict) {T['f64'][0]} {A} {B})", "f64"),
        ("f64 copy_sign", f"(binary copy_sign {T['f64'][0]} {A} {B})", "f64"),
        ("f64 to_whole ties_away", f"(unary (to_whole strict ties_away) {T['f64'][0]} {A})", "f64"),
        ("f64 mul_add", f"(mul_add strict {T['f64'][0]} {A} {B} {B})", "f64"),
        ("u128 -> f64", f"(rounding_cast strict {T['u128'][0]} {T['f64'][0]} {A})", "u128"),
        ("f64 -> u128", f"(saturating_cast {T['f64'][0]} {T['u128'][0]} {A})", "f64"),
        ("u64 add (no float)", f"(binary (add wrapping) {T['u64'][0]} {A} {B})", "u64"),
        ("u32 -> u64 (no float)", f"(cast {T['u32'][0]} {T['u64'][0]} {A})", "u32")]:
    add(name, "OP_NONE", rvalue, ta, ta, "f64", kind="K_INVALID")

# ---- atomics: the pointer is local 0, the operands locals 1 and 2
for t in ["u8", "u16", "u32", "u64", "i32", "ptr"]:
    p = plan("ptr", t, t)
    ty = T[t][0]
    case(f"atomic_load {t}", "OP_LOAD", f"load_code context {p} {ty} {res(t)} {A}", "ptr", t, t, t)
    case(f"atomic_store {t}", "OP_STORE",
         f"update_code context {p} {ty} {res('unit')} LockedOp.Swap {A} {B}", "ptr", t, t, "unit")
    case(f"swap {t}", "OP_SWAP", f"update_code context {p} {ty} {res(t)} LockedOp.Swap {A} {B}",
         "ptr", t, t, t)
    case(f"compare_exchange {t}", "OP_CAS",
         f"exchange_code context {p} {ty} {res(t)} {A} {B} (copy 2)", "ptr", t, t, t)
    for op, cop in [("(add wrapping)", "OP_FADD"), ("(sub wrapping)", "OP_FSUB"),
                    ("bit_and", "OP_FAND"), ("bit_or", "OP_FOR"), ("bit_xor", "OP_FXOR")]:
        case(f"fetch {op} {t}", cop, f"fetch_code context {p} {ty} {res(t)} {op} {A} {B}", "ptr",
             t, t, t)
for name, code in [("fetch bit_nand u64", "fetch_code context {p} {ty} {r} bit_nand (copy 0) (copy 1)"),
                   ("fetch (add strict) u64",
                    "fetch_code context {p} {ty} {r} (add strict) (copy 0) (copy 1)"),
                   ("fetch (min strict) u64",
                    "fetch_code context {p} {ty} {r} (min strict) (copy 0) (copy 1)"),
                   ("update CompareSwap u64",
                    "update_code context {p} {ty} {r} LockedOp.CompareSwap (copy 0) (copy 1)")]:
    case(name, "OP_NONE", code.format(p=plan("ptr", "u64", "u64"), ty=T["u64"][0], r=res("u64")),
         "ptr", "u64", "u64", "u64", kind="K_INVALID")
case("fence", "OP_FENCE", "some fence_code", tr="unit")

antt = """-- Generated by tools/a64-harness/floats/gen.py: the code of each P2.1 harness case.

from Prim.Native.Nat use ℕ
from Rattle.assembler.specs.Instructions use LockedOp
from RattleDenotation.Context use Context
from RattleIeee.Arithmetic use ties_away, ties_even, toward_negative, toward_positive, toward_zero
from RattleIeee.Float use binary32, binary64
from RattleLanguage.Syntax use
    Ty, UnaryOp, abs, add, any_nan, binary, bit_and, bit_nand, bit_or, bit_xor, cast, constant,
    copy, copy_sign, div, eq, ge, gt, i16, i32, i64, i8, le, lt, max, maximum, min, minimum, mul,
    mul_add, ne, neg, rem, rounding_cast, saturating_cast, sqrt, strict, sub, to_whole,
    truncating_cast, u128, u16, u32, u64, u8, unary, wrapping
from RattleLanguage.Target use x86_64
from RattleLanguage.Types use scalar
from RattleMiniA64.Code use Code, bytes_of, is_valid, size_of
from RattleMiniA64.Frames use Home, Plan
from RattleMiniA64.Statements.Atomics use
    exchange_code, fence_code, fetch_code, load_code, update_code
from RattleMiniA64.Statements.Floats use float_code
from native.List use get_elem?
from std.Bool use false, true
from std.List use List, [], ◌∷◌
from std.Option use Option, none, some

abbrev pub context : Context
context = record {
  declarations = record {
    target = x86_64;
    limits = record { max_type_depth = 0 };
    types = λ _. none;
    impls = λ _. none;
    any_trait = 0;
    thread_locals = λ _. none;
  };
  environment = [];
}

abbrev pub home_at : (depth : ℕ) → Ty → Home
home_at depth ty = record { depth = depth; size = 8; type = scalar ty }

-- Locals 0, 1 and 2 at depths 64, 72 and 80.
abbrev pub plan_of : (a b c : Ty) → Plan
plan_of a b c = record {
  home = λ k. get_elem? [ home_at 64 a, home_at 72 b, home_at 80 c ] k;
  homes_end = 96;
  limit = 96;
  size = 112;
}

abbrev pub result_of : Ty → (size : ℕ) → Home
result_of ty size = record { depth = 88; size = size; type = scalar ty }

-- The size and the bytes, or 2^32 if there is no valid code.
unfoldable pub encoded : Option Code → List ℕ
encoded (some code) = elim (is_valid code) [
  | true ↦ size_of code ∷ bytes_of code
  | false ↦ 4294967296 ∷ []
]
encoded none = 4294967296 ∷ []

abbrev pub cases : List (List ℕ)
cases =
  """ + "\n  ∷ ".join(f"({i} ∷ encoded ({k['code']}))" for i, k in enumerate(cases)) + "\n  ∷ []\n"
open(os.path.join(out, "src", "Cases.antt"), "w").write(antt)
open(os.path.join(out, "src", "Lib.antt"), "w").write("pub mod Cases\n")

h = ["// Generated by tools/a64-harness/floats/gen.py.", "",
     "static const struct fcase fcases[] = {"]
for i, k in enumerate(cases):
    name = k["name"].replace('"', '\\"')
    bc = k["bconst"]
    h.append(f'  {{ {i}, "{name}", {k["kind"]}, {k["op"]}, {T[k["ta"]][1]}, {T[k["tb"]][1]}, '
             f'{T[k["tc"]][1]}, {T[k["tr"]][1]}, {T[k["tr"]][2]}, {0 if bc is None else 1}, '
             f'{0 if bc is None else bc:#x}ull }},')
h.append("};")
h.append(f"#define FCASES {len(cases)}")
open(os.path.join(out, "cases.h"), "w").write("\n".join(h) + "\n")
print(f"{len(cases)} cases")
