// cases.c: the harness cases of backend-a64's A64.antt (Words to A64). run-cases.sh builds it with
// the cases.h that gen_cases.py writes, and runs it on the output of `antt nf Cases.antt cases`.
//
//   cases NF_OUTPUT [--runs N] [--seed S] [--only ID] [--write-words DIR] [-v]
//
// For each case it runs the word's code many times on fresh inputs (frame words at x29-24-8k and
// bytes of @mem) and compares the result with the value that C computes from the same inputs. It
// also checks what the code must leave alone: x8 and x19-x29 and sp always; for the code of a
// chain into x3, every other register of x0-x15 as well; and all memory but the 256 bytes of
// temporaries below sp and the input words.

#define RUNWORD_NO_MAIN
#include "runword.c"

struct env {
  uint64_t a[8];
  uint64_t x29, mem, x28;
};

enum { K_WORD, K_INVALID, K_TEST };
enum { M_PLAIN, M_PTR, M_LONG, M_BYTES };
enum { U_ZX8, U_ZX16, U_ZX32, U_ZX64, U_SX8, U_SX16, U_SX32, U_SX64, U_CLZ, U_CTZ, U_POP };
enum {
  B_ADD, B_SUB, B_MUL, B_MULH, B_DIV, B_REM, B_AND, B_OR, B_XOR, B_SHL, B_SHR, B_SAR,
  B_EQ, B_BELOW, B_LESS
};

struct rw_case {
  int id;
  const char *name;
  int kind, mode;
  int chain;          // 1, 0, or -1 for either
  unsigned nonzero;   // bit k: input k is not 0; bit 8: the low 32 bits of input 1 are not 0
  uint64_t (*expect)(const struct env *e);
};

#define A (e->a[0])
#define B (e->a[1])
#define C (e->a[2])
#define D (e->a[3])
#define E (e->a[4])
#define X29 (e->x29)
#define X28 (e->x28)
#define MEM (e->mem)

static uint64_t ld8(uint64_t p) { return *(const uint8_t *)p; }
static uint64_t ld16(uint64_t p) { uint16_t v; memcpy(&v, (const void *)p, 2); return v; }
static uint64_t ld32(uint64_t p) { uint32_t v; memcpy(&v, (const void *)p, 4); return v; }
static uint64_t ld64(uint64_t p) { uint64_t v; memcpy(&v, (const void *)p, 8); return v; }

static uint64_t un(int op, uint64_t a) {
  switch (op) {
    case U_ZX8: return a & 0xff;
    case U_ZX16: return a & 0xffff;
    case U_ZX32: return a & 0xffffffffull;
    case U_ZX64: return a;
    case U_SX8: return (uint64_t)(int64_t)(int8_t)a;
    case U_SX16: return (uint64_t)(int64_t)(int16_t)a;
    case U_SX32: return (uint64_t)(int64_t)(int32_t)a;
    case U_SX64: return a;
    case U_CLZ: return a ? (uint64_t)__builtin_clzll(a) : 64;
    case U_CTZ: return a ? (uint64_t)__builtin_ctzll(a) : 64;
    case U_POP: return (uint64_t)__builtin_popcountll(a);
  }
  abort();
}

static uint64_t ap(int op, uint64_t a, uint64_t b) {
  switch (op) {
    case B_ADD: return a + b;
    case B_SUB: return a - b;
    case B_MUL: return a * b;
    case B_MULH: return (uint64_t)(((unsigned __int128)a * b) >> 64);
    case B_DIV: return b ? a / b : 0;    // the inputs never divide by 0
    case B_REM: return b ? a % b : a;
    case B_AND: return a & b;
    case B_OR: return a | b;
    case B_XOR: return a ^ b;
    case B_SHL: return a << (b & 63);
    case B_SHR: return a >> (b & 63);
    case B_SAR: return (uint64_t)((int64_t)a >> (b & 63));
    case B_EQ: return a == b;
    case B_BELOW: return a < b;
    case B_LESS: return (int64_t)a < (int64_t)b;
  }
  abort();
}

static uint64_t lq(uint64_t a0, uint64_t a1, uint64_t b0, uint64_t b1, int high) {
  unsigned __int128 a = ((unsigned __int128)a1 << 64) | a0, b = ((unsigned __int128)b1 << 64) | b0;
  unsigned __int128 q = b ? a / b : ~(unsigned __int128)0;
  return (uint64_t)(high ? q >> 64 : q);
}

static uint64_t lr(uint64_t a0, uint64_t a1, uint64_t b0, uint64_t b1, int high) {
  unsigned __int128 a = ((unsigned __int128)a1 << 64) | a0, b = ((unsigned __int128)b1 << 64) | b0;
  unsigned __int128 r = b ? a % b : a;
  return (uint64_t)(high ? r >> 64 : r);
}

static uint64_t cmpb(uint64_t left, uint64_t right, uint64_t n) {
  const uint8_t *l = (const uint8_t *)left, *r = (const uint8_t *)right;
  for (uint64_t i = 0; i < n; i++)
    if (l[i] != r[i]) return l[i] < r[i] ? (uint64_t)-1 : 1;
  return 0;
}

#include "cases.h"

// ---- inputs

static uint64_t rng = 0x9e3779b97f4a7c15ull;
static uint64_t rnd(void) {
  rng ^= rng >> 12;
  rng ^= rng << 25;
  rng ^= rng >> 27;
  return rng * 0x2545f4914f6cdd1dull;
}

static const uint64_t edges[] = {
    0, 1, 2, 3, 7, 8, 63, 64, 0xff, 0x100, 0x7fff, 0x8000, 0xffff, 0x10000, 0x7fffffff,
    0x80000000ull, 0xffffffffull, 0x100000000ull, 0x7fffffffffffffffull, 0x8000000000000000ull,
    0xffffffffffffffffull, 0xfffffffffffffffeull, 0x123456789abcdef0ull, 4095, 4096, 4097,
    0x123000, 0x123456789ull, 0xfffffffffffff000ull};

static uint64_t pick(void) {
  switch (rnd() % 8) {
    case 0: case 1: case 2: return rnd();
    case 3: return rnd() % 16;
    case 4: return edges[rnd() % (sizeof edges / sizeof *edges)];
    case 5: return rnd() & 0xffffffffull;
    case 6: return 1ull << (rnd() % 64);
    default: return -(rnd() % 16);
  }
}

static void fill(uint8_t *p, size_t n) {
  for (size_t i = 0; i + 8 <= n; i += 8) {
    uint64_t v = rnd();
    memcpy(p + i, &v, 8);
  }
}

#define FRAME_BELOW 0x12000u
#define FRAME_ABOVE 0x10000u

static void inputs(const struct rw_case *k, struct rw_machine *m, struct env *e) {
  for (int i = 0; i < 8; i++) e->a[i] = pick();
  if (rnd() % 4 == 0) e->a[3] = e->a[0];
  if (rnd() % 8 == 0) e->a[1] = e->a[0];
  if (rnd() % 8 == 0) e->a[0] = 0;
  if (k->mode == M_PTR) {
    e->a[0] = (uint64_t)m->mem + 256 + rnd() % (65536 - 256);
  } else if (k->mode == M_LONG) {
    switch (rnd() % 8) {
      case 0: case 1: case 2: e->a[3] = 0; break;
      case 3: e->a[3] = rnd() % 4; break;
      case 4: e->a[3] |= 1ull << 63; break;
      case 5: e->a[2] = 1; e->a[3] = 0; break;
      default: break;
    }
    if (rnd() % 8 == 0) e->a[1] = 0;
    if (rnd() % 8 == 0) { e->a[0] = e->a[2]; e->a[1] = e->a[3]; }
    while (!(e->a[2] | e->a[3])) e->a[2] = pick();
  } else if (k->mode == M_BYTES) {
    uint8_t *l = m->mem + 4096 + rnd() % 8192, *r;
    switch (rnd() % 16) {
      case 0: r = l; break;
      case 1: r = l + rnd() % 16; break;
      default: r = m->mem + 16384 + rnd() % 8192; break;
    }
    uint64_t n;
    switch (rnd() % 20) {
      case 0: n = 0; break;
      case 1: case 2: case 3: n = 100 + rnd() % 200; break;
      default: n = rnd() % 2 ? rnd() % 20 : rnd() % 70; break;
    }
    memmove(r, l, n);
    if (rnd() % 4 != 0) r[rnd() % (n + 3)] ^= (uint8_t)(1 + rnd() % 255);
    e->a[0] = (uint64_t)l;
    e->a[1] = (uint64_t)r;
    e->a[2] = n;
  }
  for (int i = 0; i < 8; i++)
    if ((k->nonzero >> i) & 1)
      while (!e->a[i]) e->a[i] = pick();
  if (k->nonzero & 0x100)
    while (!(e->a[1] & 0xffffffffull)) e->a[1] = pick();
  for (int i = 0; i < 8; i++) memcpy((void *)(m->x29 - 24 - 8 * (uint64_t)i), &e->a[i], 8);
}

// ---- the output of antt nf: [id, code, code] for each case, where a code is its size and bytes,
// 2^32 if it is not valid, or 0 if there is none.

struct code {
  int present, valid;
  size_t count;
  uint32_t *words;
};

static const char *nf_text;
static uint64_t next_number(void) {
  while (*nf_text && (*nf_text < '0' || *nf_text > '9')) nf_text++;
  if (!*nf_text) {
    fprintf(stderr, "cases: the nf output ends early\n");
    exit(2);
  }
  uint64_t v = 0;
  while (*nf_text >= '0' && *nf_text <= '9') v = v * 10 + (uint64_t)(*nf_text++ - '0');
  return v;
}

static struct code read_code(void) {
  struct code c = {0};
  uint64_t size = next_number();
  if (size == 0) return c;
  c.present = 1;
  if (size == 1ull << 32) return c;
  if (size % 4) {
    fprintf(stderr, "cases: a code of %llu bytes\n", (unsigned long long)size);
    exit(2);
  }
  c.valid = 1;
  c.count = size / 4;
  c.words = calloc(c.count + 1, 4);
  for (size_t i = 0; i < size; i++) {
    uint64_t byte = next_number();
    if (byte > 255) {
      fprintf(stderr, "cases: a byte of %llu\n", (unsigned long long)byte);
      exit(2);
    }
    c.words[i / 4] |= (uint32_t)byte << (8 * (i % 4));
  }
  return c;
}

static void write_words(const char *dir, int id, const char *suffix, const struct code *c) {
  if (!dir || !c->valid) return;
  char path[1024];
  snprintf(path, sizeof path, "%s/case-%d%s.words", dir, id, suffix);
  FILE *f = fopen(path, "w");
  if (!f) {
    fprintf(stderr, "cases: %s: %s\n", path, strerror(errno));
    exit(2);
  }
  for (size_t i = 0; i < c->count; i++) fprintf(f, "0x%08x\n", c->words[i]);
  fclose(f);
}

// ---- runs

static void preset_all(const struct rw_machine *m, struct rw_state *s) {
  rw_preset(m, s);
  for (int i = 0; i <= 17; i++) s->x[i] = 0xa0a0000000000000ull + 0x1111ull * (uint64_t)i;
  s->x[28] = 0x0000777712345670ull;
}

static int failures_shown;

static void report(const struct rw_case *k, const char *what, const struct env *e, uint64_t got,
                   uint64_t want, const char *extra) {
  if (failures_shown++ < 3)
    printf("  FAIL %s: %s: a=[%llx %llx %llx %llx %llx] got 0x%llx want 0x%llx%s\n", k->name, what,
           (unsigned long long)e->a[0], (unsigned long long)e->a[1], (unsigned long long)e->a[2],
           (unsigned long long)e->a[3], (unsigned long long)e->a[4], (unsigned long long)got,
           (unsigned long long)want, extra);
}

// Runs a code once. Returns 1 if it did what it must.
static int run_once(const struct rw_case *k, struct rw_machine *m, const struct code *c, int into,
                    const struct env *e) {
  struct rw_state s, before;
  preset_all(m, &s);
  before = s;
  uint64_t want = k->expect(e), pc = 0;
  int sig = rw_run(c->words, c->count, &s, &pc);
  if (sig) {
    char extra[96];
    snprintf(extra, sizeof extra, " (signal %d at +0x%llx)", sig, (unsigned long long)pc);
    report(k, into == 3 ? "into x3" : "word_code", e, 0, want, extra);
    return 0;
  }
  char changed[256];
  if (rw_check_kept(&before, &s, changed, sizeof changed)) {
    report(k, "kept registers changed:", e, 0, 0, changed);
    return 0;
  }
  if (k->kind != K_TEST && s.x[8] != before.x[8]) {
    report(k, "x8 changed", e, s.x[8], before.x[8], "");
    return 0;
  }
  if (k->kind == K_TEST) {
    if (s.x[8] != (want != 0)) {
      report(k, "jump_if_zero", e, s.x[8], want != 0, "");
      return 0;
    }
    return 1;
  }
  if (into == 3) {
    for (int i = 0; i <= 15; i++)
      if (i != 3 && s.x[i] != before.x[i]) {
        char extra[64];
        snprintf(extra, sizeof extra, " (x%d changed by a chain)", i);
        report(k, "into x3", e, s.x[i], before.x[i], extra);
        return 0;
      }
  }
  uint64_t got = s.x[into];
  if (got != want) {
    report(k, into == 3 ? "into x3" : "word_code", e, got, want, "");
    return 0;
  }
  return 1;
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr, "usage: cases NF_OUTPUT [--runs N] [--seed S] [--only ID] [--write-words DIR] [-v]\n");
    return 2;
  }
  int runs = 300, only = -1, verbose = 0;
  const char *words_dir = NULL;
  for (int i = 2; i < argc; i++) {
    if (!strcmp(argv[i], "--runs") && i + 1 < argc) runs = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--seed") && i + 1 < argc) rng = strtoull(argv[++i], NULL, 0) | 1;
    else if (!strcmp(argv[i], "--only") && i + 1 < argc) only = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--write-words") && i + 1 < argc) words_dir = argv[++i];
    else if (!strcmp(argv[i], "-v")) verbose = 1;
    else {
      fprintf(stderr, "cases: bad argument %s\n", argv[i]);
      return 2;
    }
  }
  FILE *f = fopen(argv[1], "r");
  if (!f) {
    fprintf(stderr, "cases: %s: %s\n", argv[1], strerror(errno));
    return 2;
  }
  fseek(f, 0, SEEK_END);
  long size = ftell(f);
  fseek(f, 0, SEEK_SET);
  char *text = calloc((size_t)size + 1, 1);
  if (fread(text, 1, (size_t)size, f) != (size_t)size) return 2;
  fclose(f);
  nf_text = text;

  struct rw_machine m;
  rw_machine_new(&m, RW_MEM_BYTES);
  uint8_t *frame_low = (uint8_t *)(m.x29 - FRAME_BELOW);
  size_t frame_bytes = FRAME_BELOW + FRAME_ABOVE;
  uint8_t *frame_copy = malloc(frame_bytes), *mem_copy = malloc(RW_MEM_BYTES);
  int passed = 0, failed = 0;
  long total_runs = 0;
  for (int i = 0; i < RW_CASES; i++) {
    const struct rw_case *k = &rw_cases[i];
    uint64_t id = next_number();
    if (id != (uint64_t)i) {
      fprintf(stderr, "cases: case %d has id %llu in the nf output\n", i, (unsigned long long)id);
      return 2;
    }
    struct code first = read_code(), second = read_code();
    if (only >= 0 && i != only) continue;
    write_words(words_dir, i, "", &first);
    write_words(words_dir, i, "-x3", &second);
    failures_shown = 0;
    int ok = 1;
    if (k->kind == K_INVALID) {
      ok = first.present && !first.valid && !(second.present && second.valid);
      if (!ok) printf("  FAIL %s: the code is valid (%zu words)\n", k->name, first.count);
    } else if (!first.valid) {
      ok = 0;
      printf("  FAIL %s: the code is not valid\n", k->name);
    } else if (k->kind == K_WORD && k->chain >= 0 && second.present != k->chain) {
      ok = 0;
      printf("  FAIL %s: is_chain is %d, want %d\n", k->name, second.present, k->chain);
    } else if (second.present && !second.valid) {
      ok = 0;
      printf("  FAIL %s: the code into x3 is not valid\n", k->name);
    } else {
      fill(frame_low, frame_bytes);
      fill(m.mem, RW_MEM_BYTES);
      struct rw_state tmp;
      rw_preset(&m, &tmp);  // [x29-8] = @mem
      memcpy(frame_copy, frame_low, frame_bytes);
      memcpy(mem_copy, m.mem, RW_MEM_BYTES);
      for (int r = 0; r < runs && ok; r++) {
        struct env e;
        e.x29 = m.x29;
        e.mem = (uint64_t)m.mem;
        e.x28 = 0x0000777712345670ull;
        inputs(k, &m, &e);
        ok = run_once(k, &m, &first, 6, &e);
        total_runs++;
        if (ok && second.present) {
          ok = run_once(k, &m, &second, 3, &e);
          total_runs++;
        }
      }
      // Nothing but the temporaries and the input words may change.
      uint64_t temps = m.x29 - 4096 - 256, inputs_at = m.x29 - 88;
      for (size_t b = 0; ok && b < frame_bytes; b++) {
        uint64_t at = (uint64_t)frame_low + b;
        if ((at >= temps && at < m.x29 - 4096) || (at >= inputs_at && at < m.x29 - 16)) continue;
        if (frame_low[b] != frame_copy[b]) {
          ok = 0;
          printf("  FAIL %s: the frame changed at x29%+lld\n", k->name,
                 (long long)(at - m.x29));
        }
      }
      if (ok && k->mode != M_BYTES && memcmp(mem_copy, m.mem, RW_MEM_BYTES)) {
        ok = 0;
        printf("  FAIL %s: @mem changed\n", k->name);
      }
    }
    if (ok) passed++;
    else failed++;
    if (verbose || !ok)
      printf("%s %3d %s (%zu words%s)\n", ok ? "PASS" : "FAIL", i, k->name, first.count,
             second.present ? ", chain" : "");
  }
  printf("cases: %d passed, %d failed, of %d; %ld runs\n", passed, failed, passed + failed,
         total_runs);
  return failed ? 1 : 0;
}
