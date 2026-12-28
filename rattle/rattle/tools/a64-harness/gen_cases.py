#!/usr/bin/env python3
# gen_cases.py OUT: writes OUT/src/Cases.antt (the words of every case, compiled by backend-a64's
# A64.antt) and OUT/cases.h (for cases.c: each case's name, kind, inputs and the C expression of
# its expected value). The C side computes every expected value from the inputs of each run.
#
# A case is a Word. `word` cases run `word_code` (result in x6) and, if the word is a chain, also
# `into _ w X3` (result in x3, and no other working register may change). `test` cases run
# `jump_if_zero` and expect x8 = (value != 0). `invalid` cases expect code that is not valid.
import os, sys

M64 = 2 ** 64
cases = []


def case(name, word, expect, kind="word", mode="plain", depth=0, places="(places_at 4096)",
         chain=None, nonzero=()):
    cases.append(dict(name=name, word=word, expect=expect, kind=kind, mode=mode, depth=depth,
                      places=places, chain=chain, nonzero=nonzero))


def arg(k):
    return f"(arg {k})"


def num(n):
    return f"(number {n})"


def c(n):
    return f"0x{n % M64:x}ull"


A, B, C, D, E = "A", "B", "C", "D", "E"

# ---- number, frame addresses, items, the thread pointer
for n in [0, 1, 0xFFFF, 0x10000, 0x12345678, 0xFFFFFFFF, 2 ** 63, M64 - 1, 0x123456789ABCDEF0,
          0xFFFF0000FFFF0000, 0xFFFFFFFFFFFF1234, 0x0000FFFF00000000, M64 + 5, 2 ** 70 + 3]:
    case(f"number {n:#x}", num(n), c(n), chain=True)
for off in [0, 8, 4095, 4096, 0x123456, 2 ** 24 + 8, 2 ** 40]:
    case(f"below {off:#x}", f"(below {off})", f"X29 - {c(off)}", chain=True)
    case(f"above {off:#x}", f"(above {off})", f"X29 + {c(off)}", chain=True)
for p in [0, 4096, 0x12345, 2 ** 32 - 1]:
    case(f"address_of at {p:#x}", "(address_of item)", f"MEM + {c(p)}", places=f"(places_at {p})",
         chain=True)
case("address_of at 2^32 (invalid)", "(address_of item)", "0", kind="invalid",
     places=f"(places_at {2 ** 32})")
case("address_of nowhere (invalid)", "(address_of item)", "0", kind="invalid", places="nowhere")
case("thread_pointer", "thread_pointer", "X28", chain=True)

# ---- loads
widths = [("Bits8", 8), ("Bits16", 16), ("Bits32", 32), ("Bits64", 64)]
for w, bits in widths:
    ld = f"ld{bits}"
    case(f"load {w} frame below 24", f"(load {w} (below 24))", f"{ld}(X29 - 24)", chain=True)
    case(f"load {w} frame below 300", f"(load {w} (below 300))", f"{ld}(X29 - 300)", chain=True)
    case(f"load {w} frame below 70000", f"(load {w} (below 70000))", f"{ld}(X29 - 70000)",
         chain=True)
    case(f"load {w} frame above 16", f"(load {w} (above 16))", f"{ld}(X29 + 16)", chain=True)
    case(f"load {w} frame above 40000", f"(load {w} (above 40000))", f"{ld}(X29 + 40000)",
         chain=True)
    case(f"load {w} frame below 80 + 8", f"(load {w} (binary add (below 80) {num(8)}))",
         f"{ld}(X29 - 72)", chain=True)
    case(f"load {w} [a]", f"(load {w} {arg(0)})", f"{ld}(A)", mode="ptr", chain=True)
    for d in [0, 5, 4095, 32760, 0x80003]:
        case(f"load {w} [a + {d:#x}]", f"(load {w} (binary add {arg(0)} {num(d)}))",
             f"{ld}(A + {d})", mode="ptr", chain=True)
    case(f"load {w} [a - 3]", f"(load {w} (binary subtract {arg(0)} {num(3)}))", f"{ld}(A - 3)",
         mode="ptr", chain=True)
    case(f"load {w} [choose]", f"(load {w} (choose {arg(2)} {arg(0)} {arg(0)}))", f"{ld}(A)",
         mode="ptr", chain=False)

# ---- unary
unaries = [("(zero_extend Bits8)", "U_ZX8"), ("(zero_extend Bits16)", "U_ZX16"),
           ("(zero_extend Bits32)", "U_ZX32"), ("(zero_extend Bits64)", "U_ZX64"),
           ("(sign_extend_from Bits8)", "U_SX8"), ("(sign_extend_from Bits16)", "U_SX16"),
           ("(sign_extend_from Bits32)", "U_SX32"), ("(sign_extend_from Bits64)", "U_SX64"),
           ("leading_zeros", "U_CLZ"), ("trailing_zeros", "U_CTZ"), ("count_ones", "U_POP")]
for op, cop in unaries:
    case(f"unary {op} a", f"(unary {op} {arg(0)})", f"un({cop}, A)", chain=True)
    case(f"unary {op} (choose)", f"(unary {op} (choose {arg(2)} {arg(0)} {arg(0)}))",
         f"un({cop}, A)", chain=False)

# ---- binary
binaries = [
    ("add", "B_ADD", [0, 1, 4095, 4096, 0x123456, 0xFFFFFF, 0x1000000, 0x123456789, 2 ** 63, M64 - 1,
                      M64 - 4096, M64 - 0x123456]),
    ("subtract", "B_SUB", [0, 1, 4095, 4096, 0x123456, 0xFFFFFF, 0x1000000, 0x123456789, 2 ** 63,
                           M64 - 1, M64 - 4096, M64 - 0x123456]),
    ("multiply", "B_MUL", [0, 3, 0xFFFFFFFF, M64 - 1]),
    ("multiply_high", "B_MULH", [3, 2 ** 63, M64 - 1]),
    ("divide", "B_DIV", [1, 7, 2 ** 32 + 1, M64 - 1]),
    ("remainder", "B_REM", [1, 7, 2 ** 32 + 1, M64 - 1]),
    ("and", "B_AND", [0, 0xFF, 0xFFFFFFFFFFFFFFFE, 0x00FF00FF00FF00FF, 0x12345, M64 - 1]),
    ("or", "B_OR", [0, 0xFF, 0xFFFFFFFFFFFFFFFE, 0x00FF00FF00FF00FF, 0x12345, M64 - 1]),
    ("xor", "B_XOR", [0, 0xFF, 0xFFFFFFFFFFFFFFFE, 0x00FF00FF00FF00FF, 0x12345, M64 - 1]),
    ("shift_left", "B_SHL", [0, 1, 63, 64, 65, 200]),
    ("shift_right", "B_SHR", [0, 1, 63, 64, 65, 200]),
    ("shift_right_signed", "B_SAR", [0, 1, 63, 64, 65, 200]),
    ("is_equal", "B_EQ", [0, 1, 4095, 4096, 4097, 0x123000, 2 ** 63, M64 - 1, M64 - 4096,
                          0x123456789]),
    ("is_below", "B_BELOW", [0, 1, 4095, 4096, 4097, 0x123000, 2 ** 63, M64 - 1, M64 - 4096,
                             0x123456789]),
    ("is_less", "B_LESS", [0, 1, 4095, 4096, 4097, 0x123000, 2 ** 63, M64 - 1, M64 - 4096,
                           0x123456789]),
]
for op, cop, immediates in binaries:
    nz = (1,) if op in ("divide", "remainder") else ()
    mode = "plain"
    b = lambda word: f"(binary {op} {arg(0)} {word})"
    case(f"{op} a, frame b", b(arg(1)), f"ap({cop}, A, B)", chain=True, nonzero=nz)
    case(f"{op} a, frame b32", b("(load Bits32 (below 32))"), f"ap({cop}, A, B & 0xffffffffull)",
         chain=True, nonzero=("b32",) if nz else ())
    case(f"{op} a, chain b", b(f"(binary add {arg(1)} {num(0)})"), f"ap({cop}, A, B)",
         chain=False, nonzero=nz)
    case(f"{op} a, spilled b", b(f"(choose {arg(2)} {arg(1)} {arg(1)})"), f"ap({cop}, A, B)",
         chain=False, nonzero=nz)
    case(f"{op} spilled a, frame b", f"(binary {op} (choose {arg(2)} {arg(0)} {arg(0)}) {arg(1)})",
         f"ap({cop}, A, B)", chain=False, nonzero=nz)
    for n in immediates:
        case(f"{op} a, #{n:#x}", b(num(n)), f"ap({cop}, A, {c(n)})", chain=True)

# ---- choose and jump_if_zero
tests = [
    ("a", arg(0), "A"),
    ("a == d", f"(binary is_equal {arg(0)} {arg(3)})", "ap(B_EQ, A, D)"),
    ("a <u d", f"(binary is_below {arg(0)} {arg(3)})", "ap(B_BELOW, A, D)"),
    ("a <s d", f"(binary is_less {arg(0)} {arg(3)})", "ap(B_LESS, A, D)"),
    ("a <s 5", f"(binary is_less {arg(0)} {num(5)})", "ap(B_LESS, A, 5)"),
    ("a <u 0x5000", f"(binary is_below {arg(0)} {num(0x5000)})", "ap(B_BELOW, A, 0x5000)"),
    ("a == -1", f"(binary is_equal {arg(0)} {num(M64 - 1)})", f"ap(B_EQ, A, {c(M64 - 1)})"),
    ("a <s 0x123456789", f"(binary is_less {arg(0)} {num(0x123456789)})",
     "ap(B_LESS, A, 0x123456789ull)"),
    ("a == chain d", f"(binary is_equal {arg(0)} (binary add {arg(3)} {num(0)}))", "ap(B_EQ, A, D)"),
    ("a <u spilled d", f"(binary is_below {arg(0)} (choose {arg(4)} {arg(3)} {arg(3)}))",
     "ap(B_BELOW, A, D)"),
    ("spilled a <s d", f"(binary is_less (choose {arg(4)} {arg(0)} {arg(0)}) {arg(3)})",
     "ap(B_LESS, A, D)"),
    ("a == d32", f"(binary is_equal {arg(0)} (load Bits32 (below 48)))",
     "ap(B_EQ, A, D & 0xffffffffull)"),
    ("a + d", f"(binary add {arg(0)} {arg(3)})", "A + D"),
    ("a xor d", f"(binary xor {arg(0)} {arg(3)})", "A ^ D"),
]
for name, t, value in tests:
    case(f"choose ({name}) b c", f"(choose {t} {arg(1)} {arg(2)})", f"({value}) ? B : C",
         chain=False)
    case(f"jump_if_zero ({name})", t, value, kind="test")
case("choose nested", f"(choose {arg(0)} (choose {arg(3)} {arg(1)} {arg(2)}) {num(7)})",
     "A ? (D ? B : C) : 7", chain=False)
case("choose of long words",
     f"(choose {arg(4)} (binary multiply_high {arg(0)} {arg(1)}) (binary divide {arg(2)} {arg(3)}))",
     "E ? ap(B_MULH, A, B) : ap(B_DIV, C, D)", chain=False, nonzero=(3,))

# ---- long division
for half, hn in [("low", 0), ("high", 1)]:
    for kind, cname in [("long_quotient", "lq"), ("long_remainder", "lr")]:
        word = f"({kind} {half} {arg(0)} {arg(1)} {arg(2)} {arg(3)})"
        case(f"{kind} {half}", word, f"{cname}(A, B, C, D, {hn})", mode="long", chain=False)
        case(f"{kind} {half} at depth 5", word, f"{cname}(A, B, C, D, {hn})", mode="long",
             depth=5, chain=False)
        case(f"{kind} {half} by 10", f"({kind} {half} {arg(0)} {arg(1)} {num(10)} {num(0)})",
             f"{cname}(A, B, 10, 0, {hn})", chain=False)
        case(f"{kind} {half} by 2^127 + 3", f"({kind} {half} {arg(0)} {arg(1)} {num(3)} {num(2 ** 63)})",
             f"{cname}(A, B, 3, 0x8000000000000000ull, {hn})", chain=False)
        case(f"{kind} {half} spilled operands",
             f"({kind} {half} (choose {arg(4)} {arg(0)} {arg(0)}) {arg(1)}"
             f" (choose {arg(4)} {arg(2)} {arg(2)}) {arg(3)})",
             f"{cname}(A, B, C, D, {hn})", mode="long", chain=False)
case("long_quotient at depth 29", f"(long_quotient low {arg(0)} {arg(1)} {arg(2)} {arg(3)})",
     "lq(A, B, C, D, 0)", mode="long", depth=29, chain=False)
case("long_quotient at depth 30 (invalid)",
     f"(long_quotient low {arg(0)} {arg(1)} {arg(2)} {arg(3)})", "0", kind="invalid", depth=30)

# ---- compare_bytes
case("compare_bytes a b n", f"(compare_bytes {arg(0)} {arg(1)} {arg(2)})", "cmpb(A, B, C)",
     mode="bytes", chain=False)
case("compare_bytes a b n at depth 7", f"(compare_bytes {arg(0)} {arg(1)} {arg(2)})",
     "cmpb(A, B, C)", mode="bytes", depth=7, chain=False)
case("compare_bytes spilled count",
     f"(compare_bytes {arg(0)} {arg(1)} (choose {num(1)} {arg(2)} {arg(2)}))", "cmpb(A, B, C)",
     mode="bytes", chain=False)
case("compare_bytes spilled left",
     f"(compare_bytes (choose {arg(3)} {arg(0)} {arg(0)}) {arg(1)} {arg(2)})", "cmpb(A, B, C)",
     mode="bytes", chain=False)
case("compare_bytes chain left and right",
     f"(compare_bytes (binary add {arg(0)} {num(0)}) (binary add {arg(1)} {num(0)}) {arg(2)})",
     "cmpb(A, B, C)", mode="bytes", chain=False)

# ---- depth and nesting
deep = (f"(binary add (binary multiply_high {arg(0)} (choose {arg(2)} {arg(1)} {arg(1)}))"
        f" (binary remainder {arg(3)} (choose {arg(2)} {arg(4)} {arg(4)})))")
case("nested spills", deep, "ap(B_MULH, A, B) + ap(B_REM, D, E)", chain=False, nonzero=(4,))
spill = f"(binary add {arg(0)} (choose {arg(2)} {arg(1)} {arg(1)}))"
case("spill at depth 31", spill, "A + B", depth=31, chain=False)
case("spill at depth 32 (invalid)", spill, "0", kind="invalid", depth=32)
case("sum of compare and quotient",
     f"(binary add (compare_bytes {arg(0)} {arg(1)} {arg(2)}) "
     f"(long_quotient low {arg(2)} {num(0)} {num(3)} {num(0)}))",
     "cmpb(A, B, C) + C / 3", mode="bytes", chain=False)

# ---- output
out = sys.argv[1]
os.makedirs(os.path.join(out, "src"), exist_ok=True)
terms = []
for i, k in enumerate(cases):
    maker = {"word": "word_case", "invalid": "word_case", "test": "test_case"}[k["kind"]]
    terms.append(f"{maker} {i} {k['places']} {k['depth']} {k['word']}")
antt = """-- Generated by tools/a64-harness/gen_cases.py: the code of each harness case.

from Prim.Native.Nat use ℕ, ◌*◌, ◌+◌
from Rattle.assembler.specs.Instructions use Bits16, Bits32, Bits64, Bits8
from Rattle.object.types use Panic
from RattleMiniA64.A64 use into, is_chain, jump_if_zero
from RattleMiniA64.A64.Instructions use X3, X6, X8
from RattleMiniA64.Code use Code, bytes_of, is_valid, set_number, size_of, ◌++◌
from RattleMiniA64.Item use Item, Places, routine_item
from RattleMiniA64.Words use
    Word, above, add, address_of, and, below, binary, choose, compare_bytes, count_ones, divide,
    high, is_below, is_equal, is_less, leading_zeros, load, long_quotient, long_remainder, low,
    multiply, multiply_high, number, or, remainder, shift_left, shift_right, shift_right_signed,
    sign_extend_from, subtract, thread_pointer, trailing_zeros, unary, xor, zero_extend
from std.Bool use false, true
from std.List use List, [], ◌++◌ as append, ◌∷◌
from std.Option use none, some

abbrev pub arg : ℕ → Word
arg k = load Bits64 (below (24 + 8 * k))

abbrev pub places_at : ℕ → Places
places_at k _ = some k

abbrev pub nowhere : Places
nowhere _ = none

abbrev pub item : Item
item = routine_item Panic

-- The size and the bytes, or 2^32 if the code is not valid.
unfoldable pub encoded : Code → List ℕ → List ℕ
encoded code rest = elim (is_valid code) [
  | true ↦ size_of code ∷ append (bytes_of code) rest
  | false ↦ 4294967296 ∷ rest
]

-- The word into x6, then (0 if it is no chain) into x3.
unfoldable pub word_case : (id : ℕ) → Places → (depth : ℕ) → Word → List ℕ
word_case id places depth w = id ∷ encoded (into places w X6 depth) (elim (is_chain w) [
  | true ↦ encoded (into places w X3 depth) []
  | false ↦ 0 ∷ []
])

-- x8 becomes 1 unless the word is zero.
unfoldable pub test_case : (id : ℕ) → Places → (depth : ℕ) → Word → List ℕ
test_case id places depth w =
    id ∷ encoded (set_number X8 0 ++ jump_if_zero places w depth 4 ++ set_number X8 1) (0 ∷ [])

abbrev pub cases : List (List ℕ)
cases =
  """ + "\n  ∷ ".join("(" + t + ")" for t in terms) + "\n  ∷ []\n"
open(os.path.join(out, "src", "Cases.antt"), "w").write(antt)
open(os.path.join(out, "src", "Lib.antt"), "w").write("pub mod Cases\n")

kinds = {"word": "K_WORD", "invalid": "K_INVALID", "test": "K_TEST"}
modes = {"plain": "M_PLAIN", "ptr": "M_PTR", "long": "M_LONG", "bytes": "M_BYTES"}
h = ["// Generated by tools/a64-harness/gen_cases.py.", ""]
for i, k in enumerate(cases):
    h.append(f"static uint64_t expect_{i}(const struct env *e) {{ (void)e; return (uint64_t)({k["expect"]}); }}")
h.append("")
h.append("static const struct rw_case rw_cases[] = {")
for i, k in enumerate(cases):
    chain = {None: -1, True: 1, False: 0}[k["chain"]]
    nz = 0
    for s in k["nonzero"]:
        nz |= (1 << 8) if s == "b32" else (1 << s)
    name = k["name"].replace("\\", "\\\\").replace('"', '\\"')
    h.append(f'  {{ {i}, "{name}", {kinds[k["kind"]]}, {modes[k["mode"]]}, {chain}, {nz:#x}, expect_{i} }},')
h.append("};")
h.append(f"#define RW_CASES {len(cases)}")
open(os.path.join(out, "cases.h"), "w").write("\n".join(h) + "\n")
print(f"{len(cases)} cases")
