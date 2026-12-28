// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//
// floats.c: P2.1's harness for backend-a64's Floats.antt and Atomics.antt. run.sh builds it with
// the cases.h that gen.py writes, and runs it on the output of `antt nf Cases.antt cases`.
//
//   floats NF_OUTPUT [--only ID] [-v]
//
// Each case is the code of one rvalue or intrinsic, made by the real backend functions. Its
// operands are locals 0-2 at x29-64, x29-72 and x29-80 and its result goes to x29-88 (gen.py).
// Floats: every operand runs over a table of edge values (NaN of each sign, quiet and signalling,
// with and without a payload; +-inf; +-0; subnormals; the ends of every integer type; ties of
// rounding) plus random ones; binary operators run over all pairs. The bytes of an operand's home
// beyond its type's size are junk, since only a value's own bits are right. Every expected value
// is computed here in C: int -> float rounding also by a software round-to-nearest-even, and
// float -> int by comparisons, not by a C cast that saturates. A NaN result may be any NaN (Rattle
// lets a NaN have any NaN's bits) unless the operation only moves bits (neg, abs, min, max).
// Atomics: the pointer is to @mem+64, among bytes of a known pattern; each run checks the old
// value it gives and every byte of @mem around it afterwards.
// Every run also checks that x8, x19-x29 and sp survive.

#define RUNWORD_NO_MAIN
#include "../runword.c"

#include <fenv.h>
#include <math.h>

enum { K_RUN, K_INVALID };
enum {
  T_NONE, T_UNIT, T_BOOL, T_PTR, T_F32, T_F64,
  T_U8, T_U16, T_U32, T_U64, T_I8, T_I16, T_I32, T_I64
};
enum {
  OP_NONE, OP_ADD, OP_SUB, OP_MUL, OP_DIV, OP_MIN, OP_MAX, OP_MINIMUM, OP_MAXIMUM,
  OP_EQ, OP_NE, OP_LT, OP_LE, OP_GT, OP_GE,
  OP_NEG, OP_ABS, OP_SQRT, OP_TRUNC, OP_FLOOR, OP_CEIL, OP_RINT, OP_ISNAN,
  OP_ROUND, OP_CAST, OP_SAT, OP_TRUNCCAST,
  OP_LOAD, OP_STORE, OP_SWAP, OP_CAS, OP_FADD, OP_FSUB, OP_FAND, OP_FOR, OP_FXOR, OP_FENCE
};

struct fcase {
  int id;
  const char *name;
  int kind, op, ta, tb, tc, tr, rsize, has_bconst;
  uint64_t bconst;
};
#include "cases.h"

static int verbose;
static uint64_t rng = 0x9E3779B97F4A7C15ull;
static uint64_t next_random(void) {
  rng ^= rng << 13;
  rng ^= rng >> 7;
  rng ^= rng << 17;
  return rng;
}

// ---- types

static int is_float(int t) { return t == T_F32 || t == T_F64; }
static int is_int(int t) { return t >= T_U8 && t <= T_I64; }
static int is_signed_t(int t) { return t >= T_I8; }
static int bits_of(int t) {
  switch (t) {
    case T_U8: case T_I8: case T_BOOL: return 8;
    case T_U16: case T_I16: return 16;
    case T_U32: case T_I32: case T_F32: return 32;
    case T_U64: case T_I64: case T_F64: case T_PTR: return 64;
  }
  return 0;
}
static uint64_t mask_of(int bits) { return bits >= 64 ? ~0ull : (1ull << bits) - 1; }
static int64_t int_min(int t) { return is_signed_t(t) ? -(int64_t)(1ull << (bits_of(t) - 1)) : 0; }
static uint64_t int_max(int t) {
  return is_signed_t(t) ? (1ull << (bits_of(t) - 1)) - 1 : mask_of(bits_of(t));
}

static double d_of(uint64_t b) { double d; memcpy(&d, &b, 8); return d; }
static uint64_t b_of_d(double d) { uint64_t b; memcpy(&b, &d, 8); return b; }
static float f_of(uint64_t b) { uint32_t w = (uint32_t)b; float f; memcpy(&f, &w, 4); return f; }
static uint64_t b_of_f(float f) { uint32_t w; memcpy(&w, &f, 4); return w; }
static double as_double(int t, uint64_t bits) { return t == T_F64 ? d_of(bits) : (double)f_of(bits); }
static int nan_bits(int t, uint64_t b) {
  return t == T_F64 ? (((b >> 52) & 0x7ff) == 0x7ff && (b & 0xfffffffffffffull))
                    : (((b >> 23) & 0xff) == 0xff && (b & 0x7fffffull));
}
static uint64_t sign_bit(int t) { return t == T_F64 ? 1ull << 63 : 1ull << 31; }

// ---- edge values

static const uint64_t f64_edges[] = {
    0x0000000000000000ull, 0x8000000000000000ull,  // +0, -0
    0x3FF0000000000000ull, 0xBFF0000000000000ull,  // 1, -1
    0x3FF8000000000000ull, 0x3FB999999999999Aull, 0xC004000000000000ull,  // 1.5, 0.1, -2.5
    0x4008000000000000ull, 0x3FE0000000000000ull, 0xBFE0000000000000ull,  // 3, 0.5, -0.5
    0x4004000000000000ull, 0xBFF8000000000000ull,  // 2.5, -1.5
    0x7FEFFFFFFFFFFFFFull, 0xFFEFFFFFFFFFFFFFull,  // +-max
    0x0010000000000000ull, 0x8010000000000000ull,  // +-min normal
    0x000FFFFFFFFFFFFFull, 0x0000000000000001ull, 0x8000000000000001ull,  // subnormals
    0x0008000000000000ull,                          // a subnormal, half of min normal
    0x7FF0000000000000ull, 0xFFF0000000000000ull,  // +-inf
    0x7FF8000000000000ull, 0xFFF8000000000000ull,  // +-qNaN
    0x7FF0000000000001ull, 0xFFF4000000000000ull,  // sNaN
    0x7FF8000000001234ull,                          // qNaN with a payload
    0x4340000000000000ull, 0x4340000000000001ull,  // 2^53, 2^53 + 2
    0x43E0000000000000ull, 0xC3E0000000000000ull,  // 2^63, -2^63
    0x43DFFFFFFFFFFFFFull, 0x43F0000000000000ull, 0x43EFFFFFFFFFFFFFull,  // < 2^63, 2^64, < 2^64
    0xC3E0000000000001ull,                          // just below -2^63
    0x41E0000000000000ull, 0xC1E0000000200000ull,  // 2^31, -2^31 - 1
    0x41DFFFFFFFC00000ull, 0x41EFFFFFFFE00000ull,  // 2^31 - 1, 2^32 - 1
    0x41F0000000000000ull, 0xC1E0000000000000ull,  // 2^32, -2^31
    0x405FF9999999999Aull, 0x4060000000000000ull,  // 127.9, 128
    0xC060133333333333ull, 0xC060200000000000ull,  // -128.6, -129
    0x406FFCCCCCCCCCCDull, 0x4070000000000000ull,  // 255.9, 256
    0x40EFFFF000000000ull, 0x40F0000000000000ull,  // 65535.5, 65536
    0xC0E0000100000000ull, 0x40DFFFC000000000ull,  // -32768.03125, 32767
    0x47EFFFFFE0000000ull, 0x47EFFFFFF0000000ull,  // f32 max + half an ulp, its top
    0x36A0000000000000ull, 0x3690000000000000ull,  // 2^-149 (f32 min subnormal), 2^-150
    0x3698000000000000ull, 0x380FFFFFC0000000ull,  // 1.5 * 2^-150, f32 max subnormal
    0x3FF0000010000000ull, 0x3FF0000030000000ull,  // 1 + 2^-24 and 1 + 3 * 2^-24: ties
    0x3FF0000000000001ull, 0x7FE0000000000000ull,  // 1 + ulp, 2^1023
    0x3CB0000000000000ull, 0x4415AF1D78B58C40ull,  // 2^-52, 1e20
};
static const uint64_t f32_edges[] = {
    0x00000000, 0x80000000, 0x3F800000, 0xBF800000, 0x3FC00000, 0x3DCCCCCD, 0xC0200000,
    0x40400000, 0x3F000000, 0xBF000000, 0x40200000, 0xBFC00000,
    0x7F7FFFFF, 0xFF7FFFFF, 0x00800000, 0x80800000, 0x007FFFFF, 0x00000001, 0x80000001,
    0x00400000, 0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00000, 0x7F800001, 0xFFA00000,
    0x7FC01234, 0x4B800000, 0x4B800001, 0x5F000000, 0xDF000000, 0x5EFFFFFF, 0x5F800000,
    0x5F7FFFFF, 0xDF000001, 0x4F000000, 0xCF000000, 0x4EFFFFFF, 0x4F7FFFFF, 0x4F800000,
    0x42FFCCCD, 0x43000000, 0xC300999A, 0xC3010000, 0x437FE666, 0x43800000, 0x477FFF80,
    0x47800000, 0xC7000080, 0x46FFFE00, 0x33800000, 0x3F800001, 0x34000000, 0x60AD78EC,
};

static size_t float_values(int t, uint64_t *out, size_t cap) {
  size_t n = 0;
  if (t == T_F64)
    for (size_t i = 0; i < sizeof f64_edges / 8; i++) out[n++] = f64_edges[i];
  else
    for (size_t i = 0; i < sizeof f32_edges / 8; i++) out[n++] = f32_edges[i];
  while (n < cap) {
    uint64_t r = next_random();
    switch (n % 3) {
      case 0: out[n++] = t == T_F64 ? r : (uint32_t)r; break;  // any pattern
      case 1: {  // a moderate number
        double d = ((double)(int64_t)r / 9.2e18) * 1000.0;
        out[n++] = t == T_F64 ? b_of_d(d) : b_of_f((float)d);
        break;
      }
      default: {  // a number near the ends of the integers
        double d = ldexp((double)(r & 0xfffff) / 1048576.0 + 1.0, (int)(r >> 60) * 4 + 4);
        if (r & (1ull << 59)) d = -d;
        out[n++] = t == T_F64 ? b_of_d(d) : b_of_f((float)d);
      }
    }
  }
  return n;
}

static size_t int_values(int t, uint64_t *out, size_t cap) {
  size_t n = 0;
  int64_t lo = int_min(t);
  uint64_t hi = int_max(t), m = mask_of(bits_of(t));
  uint64_t list[] = {0, 1, 2, 3, (uint64_t)lo, (uint64_t)lo + 1, hi, hi - 1, (uint64_t)-1,
                     (uint64_t)-2, (1ull << 24) + 1, (1ull << 24) + 3, 1ull << 24,
                     (1ull << 53) + 1, (1ull << 53) + 3, 1ull << 53, (1ull << 53) - 1,
                     1ull << 63, (1ull << 63) + 1025, 0xFFFFFFFFFFFFF800ull, 0x7FFFFFFFFFFFFE00ull,
                     0x7FFFFFFFFFFFFDFFull, 0x7FFFFF7FFFFFFFFFull, 100, 127, 128, 255, 256,
                     32767, 32768, 65535, 0x7FFFFFFFull, 0x80000000ull, 0xFFFFFFFFull,
                     0xFFFFFF80ull, 0xFFFFFFC0ull};
  for (size_t i = 0; i < sizeof list / 8 && n < cap; i++) {
    uint64_t v = list[i] & m;
    if (is_signed_t(t) && bits_of(t) < 64 && (v >> (bits_of(t) - 1)) & 1) v |= ~m;  // sign
    out[n++] = v;
  }
  while (n < cap) {
    uint64_t r = next_random();
    r >>= (r & 63);
    uint64_t v = r & m;
    if (is_signed_t(t) && bits_of(t) < 64 && (v >> (bits_of(t) - 1)) & 1) v |= ~m;
    out[n++] = v;
  }
  return n;
}

// ---- expected values. `ok` is 0 if the operation is undefined for these inputs (the run is
// skipped), `any_nan` if any NaN is a right answer.

struct expect {
  int ok, any_nan;
  uint64_t value;
};

// Round-to-nearest-even of a magnitude to a float of `prec` bits of significand, as bits.
static uint64_t int_to_float_soft(uint64_t mag, int negative, int t) {
  int prec = t == T_F64 ? 53 : 24, bias = t == T_F64 ? 1023 : 127, frac = prec - 1;
  uint64_t sign = negative ? sign_bit(t) : 0;
  if (mag == 0) return sign;
  int h = 63 - __builtin_clzll(mag);
  uint64_t q;
  int shift = 0;
  if (h <= frac) {
    q = mag << (frac - h);
    shift = -(frac - h);
  } else {
    shift = h - frac;
    q = mag >> shift;
    uint64_t rem = mag & ((1ull << shift) - 1), half = 1ull << (shift - 1);
    if (rem > half || (rem == half && (q & 1))) q++;
    if (q >> prec) {
      q >>= 1;
      shift++;
    }
  }
  uint64_t exponent = (uint64_t)(frac + shift + bias);
  return sign | (exponent << frac) | (q & ((1ull << frac) - 1));
}

static struct expect float_binary(int op, int t, uint64_t a, uint64_t b) {
  struct expect e = {1, 0, 0};
  if (t == T_F64) {
    volatile double x = d_of(a), y = d_of(b);
    double r = 0;
    switch (op) {
      case OP_ADD: r = x + y; break;
      case OP_SUB: r = x - y; break;
      case OP_MUL: r = x * y; break;
      case OP_DIV: r = x / y; break;
      case OP_MIN: e.value = (isnan(x) || y < x) ? b : a; e.any_nan = nan_bits(t, e.value); return e;
      case OP_MAX: e.value = (isnan(x) || x < y) ? b : a; e.any_nan = nan_bits(t, e.value); return e;
      case OP_MINIMUM: case OP_MAXIMUM: {
        if (isnan(x) || isnan(y)) { e.any_nan = 1; return e; }
        int less = x < y || (x == y && signbit(x));
        e.value = (less == (op == OP_MINIMUM)) ? a : b;
        return e;
      }
      case OP_EQ: e.value = x == y; return e;
      case OP_NE: e.value = x != y; return e;
      case OP_LT: e.value = x < y; return e;
      case OP_LE: e.value = x <= y; return e;
      case OP_GT: e.value = x > y; return e;
      case OP_GE: e.value = x >= y; return e;
    }
    e.value = b_of_d(r);
  } else {
    volatile float x = f_of(a), y = f_of(b);
    float r = 0;
    switch (op) {
      case OP_ADD: r = x + y; break;
      case OP_SUB: r = x - y; break;
      case OP_MUL: r = x * y; break;
      case OP_DIV: r = x / y; break;
      case OP_MIN: e.value = (isnan(x) || y < x) ? b : a; e.any_nan = nan_bits(t, e.value); return e;
      case OP_MAX: e.value = (isnan(x) || x < y) ? b : a; e.any_nan = nan_bits(t, e.value); return e;
      case OP_MINIMUM: case OP_MAXIMUM: {
        if (isnan(x) || isnan(y)) { e.any_nan = 1; return e; }
        int less = x < y || (x == y && signbit(x));
        e.value = (less == (op == OP_MINIMUM)) ? a : b;
        return e;
      }
      case OP_EQ: e.value = x == y; return e;
      case OP_NE: e.value = x != y; return e;
      case OP_LT: e.value = x < y; return e;
      case OP_LE: e.value = x <= y; return e;
      case OP_GT: e.value = x > y; return e;
      case OP_GE: e.value = x >= y; return e;
    }
    e.value = b_of_f(r);
  }
  e.any_nan = nan_bits(t, e.value);
  return e;
}

static struct expect float_unary(int op, int t, uint64_t a) {
  struct expect e = {1, 0, 0};
  if (op == OP_NEG) { e.value = a ^ sign_bit(t); return e; }
  if (op == OP_ABS) { e.value = a & ~sign_bit(t); return e; }
  if (op == OP_ISNAN) { e.value = (uint64_t)nan_bits(t, a); return e; }
  if (t == T_F64) {
    volatile double x = d_of(a);
    double r = 0;
    switch (op) {
      case OP_SQRT: r = sqrt(x); break;
      case OP_TRUNC: r = trunc(x); break;
      case OP_FLOOR: r = floor(x); break;
      case OP_CEIL: r = ceil(x); break;
      case OP_RINT: r = nearbyint(x); break;
    }
    e.value = b_of_d(r);
  } else {
    volatile float x = f_of(a);
    float r = 0;
    switch (op) {
      case OP_SQRT: r = sqrtf(x); break;
      case OP_TRUNC: r = truncf(x); break;
      case OP_FLOOR: r = floorf(x); break;
      case OP_CEIL: r = ceilf(x); break;
      case OP_RINT: r = nearbyintf(x); break;
    }
    e.value = b_of_f(r);
  }
  e.any_nan = nan_bits(t, e.value);
  return e;
}

// The integer an int-typed operand stands for: its own bits, extended by its sign.
static void int_value(int t, uint64_t v, uint64_t *mag, int *negative) {
  int bits = bits_of(t);
  uint64_t m = mask_of(bits);
  v &= m;
  *negative = is_signed_t(t) && ((v >> (bits - 1)) & 1);
  *mag = *negative ? ((~v + 1) & m) : v;
  if (*negative && bits == 64) *mag = ~v + 1;
}

static struct expect conversion(int op, int from, int to, uint64_t a) {
  struct expect e = {1, 0, 0};
  if (is_float(from) && is_float(to)) {
    double x = as_double(from, a);
    if (from == to) {  // the same bits, or any NaN for a NaN
      e.value = a;
      e.any_nan = nan_bits(from, a);
      return e;
    }
    if (to == T_F32) {
      volatile double vx = d_of(a);
      e.value = b_of_f((float)vx);
    } else {
      e.value = b_of_d((double)f_of(a));
    }
    e.any_nan = nan_bits(to, e.value);
    if (op == OP_CAST && (isnan(x) || as_double(to, e.value) != x)) e.ok = 0;  // must not change
    return e;
  }
  if (is_int(from) && is_float(to)) {
    uint64_t mag;
    int negative;
    int_value(from, a, &mag, &negative);
    e.value = int_to_float_soft(mag, negative, to);
    // A C conversion must agree.
    int64_t sv = is_signed_t(from) ? (negative ? -(int64_t)(mag - 1) - 1 : (int64_t)mag) : 0;
    uint64_t c = to == T_F64 ? (is_signed_t(from) ? b_of_d((double)sv) : b_of_d((double)mag))
                             : (is_signed_t(from) ? b_of_f((float)sv) : b_of_f((float)mag));
    if (c != e.value) {
      fprintf(stderr, "floats: soft and C int -> float disagree on %llx: %llx %llx\n",
              (unsigned long long)a, (unsigned long long)e.value, (unsigned long long)c);
      exit(2);
    }
    int prec = to == T_F64 ? 53 : 24;
    if (op == OP_CAST && mag > (1ull << prec)) e.ok = 0;  // in_float: magnitude at most 2^prec
    return e;
  }
  if (is_float(from) && is_int(to)) {
    double x = as_double(from, a);
    int bits = bits_of(to);
    double top = ldexp(1.0, is_signed_t(to) ? bits - 1 : bits);  // first value past the end
    double bottom = is_signed_t(to) ? -top : 0.0;                 // the least value
    uint64_t m = mask_of(bits);
    if (op == OP_SAT) {
      if (isnan(x)) e.value = 0;
      else if (x >= top) e.value = int_max(to) & m;
      else if (x <= bottom) e.value = (uint64_t)int_min(to) & m;
      else {
        double t = trunc(x);
        e.value = (is_signed_t(to) ? (uint64_t)(int64_t)t : (uint64_t)t) & m;
      }
      return e;
    }
    // truncating_cast and cast: the number must fit, so only those inputs run.
    if (isnan(x) || isinf(x)) { e.ok = 0; return e; }
    double t = trunc(x);
    if (!(t < top && t >= bottom)) { e.ok = 0; return e; }
    if (op == OP_CAST) {
      int prec = from == T_F64 ? 53 : 24;
      if (t != x || fabs(x) > ldexp(1.0, prec) || (x == 0 && signbit(x))) { e.ok = 0; return e; }
    }
    e.value = (is_signed_t(to) ? (uint64_t)(int64_t)t : (uint64_t)t) & m;
    return e;
  }
  e.ok = 0;
  return e;
}

// ---- nf output: [id, size, bytes...] for each case, where the size is 2^32 if not valid

static const char *nf_text;
static uint64_t next_number(void) {
  while (*nf_text && (*nf_text < '0' || *nf_text > '9')) nf_text++;
  if (!*nf_text) {
    fprintf(stderr, "floats: the nf output ends early\n");
    exit(2);
  }
  uint64_t v = 0;
  while (*nf_text >= '0' && *nf_text <= '9') v = v * 10 + (uint64_t)(*nf_text++ - '0');
  return v;
}

struct code {
  int valid;
  size_t count;
  uint32_t *words;
};

static struct code read_code(void) {
  struct code c = {0, 0, NULL};
  uint64_t size = next_number();
  if (size == 1ull << 32) return c;
  if (size % 4 || size == 0) {
    fprintf(stderr, "floats: a code of %llu bytes\n", (unsigned long long)size);
    exit(2);
  }
  c.valid = 1;
  c.count = size / 4;
  c.words = calloc(c.count + 1, 4);
  for (size_t i = 0; i < size; i++) c.words[i / 4] |= (uint32_t)next_number() << (8 * (i % 4));
  return c;
}

// ---- runs

static struct rw_machine machine;
static const uint64_t RESULT_JUNK = 0x5A5A5A5A5A5A5A5Aull;

static uint64_t frame(uint64_t depth) {
  uint64_t v;
  memcpy(&v, (const void *)(machine.x29 - depth), 8);
  return v;
}
static void set_frame(uint64_t depth, uint64_t v) { memcpy((void *)(machine.x29 - depth), &v, 8); }

// An operand's home: its bits, and junk above them.
static uint64_t with_junk(int t, uint64_t v) {
  int bits = bits_of(t);
  if (bits >= 64) return v;
  return (v & mask_of(bits)) | (next_random() & ~mask_of(bits));
}

// Runs the code with locals a, b, c. Returns 0, or 1 with a message.
static int run(const struct code *c, uint64_t a, uint64_t b, uint64_t cc, char *why, size_t n) {
  struct rw_state s, before;
  rw_preset(&machine, &s);
  s.x[8] = 0x0808080808080808ull;
  set_frame(64, a);
  set_frame(72, b);
  set_frame(80, cc);
  set_frame(88, RESULT_JUNK);
  before = s;
  uint64_t pc = 0;
  int sig = rw_run(c->words, c->count, &s, &pc);
  if (sig) {
    snprintf(why, n, "signal %d at +%llu", sig, (unsigned long long)pc);
    return 1;
  }
  char kept[128];
  if (rw_check_kept(&before, &s, kept, sizeof kept) || s.x[8] != before.x[8]) {
    snprintf(why, n, "changed%s%s", kept, s.x[8] != before.x[8] ? " x8" : "");
    return 1;
  }
  return 0;
}

static long runs_done, runs_skipped;

static int check_value(const struct fcase *k, uint64_t got, struct expect e, char *why, size_t n) {
  uint64_t m = mask_of(k->rsize * 8);
  got &= m;
  if (e.any_nan && is_float(k->tr) && nan_bits(k->tr, got)) return 0;
  if (got == (e.value & m)) return 0;
  snprintf(why, n, "gave %#llx, expected %#llx%s", (unsigned long long)got,
           (unsigned long long)(e.value & m), e.any_nan ? " (or any NaN)" : "");
  return 1;
}

static int failures_in_case;
static void fail(const struct fcase *k, const char *inputs, const char *why) {
  if (failures_in_case++ < 8) printf("  FAIL %d %s: %s: %s\n", k->id, k->name, inputs, why);
}

static void run_float_case(const struct fcase *k, const struct code *c) {
  enum { N = 160 };
  uint64_t va[N], vb[N];
  size_t na = is_float(k->ta) ? float_values(k->ta, va, N) : int_values(k->ta, va, N);
  size_t nb = 1;
  int binary = k->op >= OP_ADD && k->op <= OP_GE;
  if (binary) {
    if (k->has_bconst) vb[0] = k->bconst;
    else nb = float_values(k->tb, vb, 90);
  }
  char why[256], inputs[128];
  for (size_t i = 0; i < na; i++)
    for (size_t j = 0; j < nb; j++) {
      struct expect e;
      if (binary) e = float_binary(k->op, k->ta, va[i], vb[j]);
      else if (k->op >= OP_NEG && k->op <= OP_ISNAN) e = float_unary(k->op, k->ta, va[i]);
      else e = conversion(k->op, k->ta, k->tr, va[i]);
      if (!e.ok) { runs_skipped++; continue; }
      snprintf(inputs, sizeof inputs, "a=%#llx b=%#llx", (unsigned long long)va[i],
               (unsigned long long)(binary ? vb[j] : 0));
      runs_done++;
      if (run(c, with_junk(k->ta, va[i]), binary ? with_junk(k->tb, vb[j]) : 0, 0, why,
              sizeof why)) {
        fail(k, inputs, why);
        continue;
      }
      if (check_value(k, frame(88), e, why, sizeof why)) fail(k, inputs, why);
    }
}

static void run_atomic_case(const struct fcase *k, const struct code *c) {
  int bits = k->tr == T_UNIT ? bits_of(k->tb) : bits_of(k->tr);
  int bytes = bits / 8;
  uint64_t m = mask_of(bits);
  char why[256], inputs[160];
  uint8_t pattern[128], after[128];
  for (int r = 0; r < 400; r++) {
    for (int i = 0; i < 128; i++) pattern[i] = (uint8_t)next_random();
    uint64_t old;
    memcpy(&old, pattern + 64, 8);
    old &= m;
    uint64_t x = next_random() >> (next_random() & 63), y = next_random();
    if (r % 7 == 0) x = 0;
    if (r % 11 == 1) x = ~0ull;
    if (k->op == OP_CAS && r % 2 == 0) x = old | (next_random() << 1 << (bits - 1));  // equal low bits
    if (bits == 64 && k->op == OP_CAS && r % 2 == 0) x = old;
    memcpy(machine.mem, pattern, 128);
    uint64_t now = old;  // the value in memory afterwards
    uint64_t gives = old;
    switch (k->op) {
      case OP_LOAD: break;
      case OP_STORE: now = x & m; break;
      case OP_SWAP: now = x & m; break;
      case OP_CAS: if ((x & m) == old) now = y & m; break;
      case OP_FADD: now = (old + x) & m; break;
      case OP_FSUB: now = (old - x) & m; break;
      case OP_FAND: now = old & x & m; break;
      case OP_FOR: now = (old | x) & m; break;
      case OP_FXOR: now = (old ^ x) & m; break;
      case OP_FENCE: break;
    }
    uint64_t pointer = (uint64_t)machine.mem + 64;
    snprintf(inputs, sizeof inputs, "old=%#llx operand=%#llx new=%#llx", (unsigned long long)old,
             (unsigned long long)x, (unsigned long long)y);
    runs_done++;
    uint64_t lb = bits < 64 ? (x & m) | (next_random() & ~m) : x;  // junk above the operand
    uint64_t lc = bits < 64 ? (y & m) | (next_random() & ~m) : y;
    if (run(c, pointer, lb, lc, why, sizeof why)) {
      fail(k, inputs, why);
      continue;
    }
    memcpy(after, machine.mem, 128);
    uint8_t want[128];
    memcpy(want, pattern, 128);
    for (int i = 0; i < bytes; i++) want[64 + i] = (uint8_t)(now >> (8 * i));
    if (memcmp(after, want, 128)) {
      int at = 0;
      while (after[at] == want[at]) at++;
      snprintf(why, sizeof why, "memory byte %d is %#x, expected %#x", at - 64, after[at],
               want[at]);
      fail(k, inputs, why);
      continue;
    }
    if (k->tr == T_UNIT || k->op == OP_FENCE) {
      if (frame(88) != RESULT_JUNK) {
        snprintf(why, sizeof why, "wrote %#llx to a result of no bytes",
                 (unsigned long long)frame(88));
        fail(k, inputs, why);
      }
      continue;
    }
    struct expect e = {1, 0, gives};
    if (check_value(k, frame(88), e, why, sizeof why)) fail(k, inputs, why);
  }
}

// The FPCR this process runs with must be the one Rattle code assumes: nearest even, no flush.
static void check_environment(void) {
  uint64_t fpcr;
  __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
  volatile double tiny = d_of(1), half = 0.5;
  if (b_of_d(tiny + tiny) != 2 || b_of_d(tiny * half) != 0 || fegetround() != FE_TONEAREST) {
    fprintf(stderr, "floats: subnormals or rounding are off (fpcr %#llx)\n",
            (unsigned long long)fpcr);
    exit(2);
  }
  printf("fpcr = %#llx; 2^-1074 + 2^-1074 = %#llx; 2^-1074 * 0.5 = %#llx\n",
         (unsigned long long)fpcr, (unsigned long long)b_of_d(tiny + tiny),
         (unsigned long long)b_of_d(tiny * half));
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr, "usage: floats NF_OUTPUT [--only ID] [-v]\n");
    return 2;
  }
  int only = -1;
  for (int i = 2; i < argc; i++) {
    if (!strcmp(argv[i], "--only") && i + 1 < argc) only = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-v")) verbose = 1;
    else {
      fprintf(stderr, "floats: unknown option %s\n", argv[i]);
      return 2;
    }
  }
  FILE *f = fopen(argv[1], "r");
  if (!f) {
    perror(argv[1]);
    return 2;
  }
  static char text[1 << 24];
  size_t len = fread(text, 1, sizeof text - 1, f);
  fclose(f);
  text[len] = 0;
  nf_text = text;
  check_environment();
  rw_machine_new(&machine, RW_MEM_BYTES);
  int failed_cases = 0, passed = 0;
  for (int i = 0; i < FCASES; i++) {
    const struct fcase *k = &fcases[i];
    uint64_t id = next_number();
    if (id != (uint64_t)k->id) {
      fprintf(stderr, "floats: case %d has id %llu in the nf output\n", i, (unsigned long long)id);
      return 2;
    }
    struct code c = read_code();
    if (only >= 0 && only != k->id) continue;
    failures_in_case = 0;
    long before = runs_done;
    if (k->kind == K_INVALID) {
      if (c.valid) fail(k, "-", "has code, expected none (invalid)");
    } else if (!c.valid) {
      fail(k, "-", "the code is not valid");
    } else if (k->op >= OP_LOAD) {
      run_atomic_case(k, &c);
    } else {
      run_float_case(k, &c);
    }
    if (failures_in_case) failed_cases++;
    else passed++;
    if (verbose || failures_in_case)
      printf("%s %d %s: %zu words, %ld runs%s\n", failures_in_case ? "FAILED" : "ok", k->id,
             k->name, c.count, runs_done - before,
             failures_in_case > 8 ? " (only the first 8 failures shown)" : "");
  }
  printf("%d cases: %d passed, %d failed; %ld runs, %ld input sets skipped as undefined\n",
         only >= 0 ? 1 : FCASES, passed, failed_cases, runs_done, runs_skipped);
  return failed_cases ? 1 : 0;
}
