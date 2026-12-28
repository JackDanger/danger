// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Replays x86-oracle vectors against the A64 lowering (lower.c, the C twin of
// compiler/backend/arm64/assembler/src/encode.rt, on the crate's tests/ref/ref.c for the flag tracker).
//
// It reads one case per line on stdin (written by replay.py), lowers the instruction with `encode`
// starting from the given flags state, and runs the words natively in a MAP_JIT page with the sixteen
// x86 registers in their mapped A64 registers, NZCV set to stand for the given x86 flags in that state,
// and sentinels in every other register it loads. After the words it stores every register and NZCV,
// and then reads every condition that the tracker allows in the state that `encode` left, through
// `flags_condition` and `cset`, each from the same NZCV. It prints one result line per case; replay.py
// compares them with the vector's "out". The harness itself decides nothing about right or wrong.
//
// Input line (space-separated key=value):
//   id=<id> kind=<IKind name> r=<reg> from=<reg> src=reg:<reg>|imm:<int> alu=<AluOp> shift=<ShiftOp>
//   bits=<BitsOp> cond=<Condition> width=<8|16|32|64> n=<hex> regs=<16 hex, x86 order, comma-separated>
//   flags=<cf><pf><af><zf><sf><of> state=<SubLike|AddLike|Logic|Float|Unknown>
// Output line:
//   id=<id> state=<in> status=ok after=<state> words=<hex,...> regs=<16 hex> nzcv=<hex> tried=<mask>
//   conds=<mask> sentinels=<list of A64 registers that changed, or ->
//   or status=abort (the lowering called abort, e.g. a flag read the tracker refuses) / status=crash
//   sig=<n> (the words faulted).

// run.sh passes lower.c (or a mutated copy, see mutate.py) with -include.
#ifndef REPLAY_LOWER_INCLUDED
#include "lower.c"
#endif

#include <libkern/OSCacheControl.h>
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <string.h>
#include <sys/mman.h>

typedef struct {
  u64 x[32];  // x[31] is sp
  u64 nzcv;   // after the lowered words
  u64 saved_sp;
  u64 conds;  // bit c: condition c held, as read back
} State;

static u32 *jit;
#define JIT_WORDS 4096

// The registers loaded and stored: the mapped ones, the scratch x16/x17, and sentinels in the rest.
// x9 holds the State pointer and x10 is the harness's temporary; x18 is the platform's.
static const u32 loaded[] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22,
                             23, 24, 25, 26, 27, 28, 29, 30};
#define LOADED (sizeof loaded / sizeof loaded[0])

static size_t words_in(const Buf *m) { return m->len / 4; }
static u32 word_at(const Buf *m, size_t k) {
  u32 w;
  memcpy(&w, m->bytes + 4 * k, 4);
  return w;
}

static sigjmp_buf escape;
static volatile sig_atomic_t in_jit;

static void on_signal(int sig) { siglongjmp(escape, sig); }

// Runs `snippet` and then `readback` (which may use x22-x24 freely: they are stored before it runs).
static void run(const Buf *snippet, const Buf *readback, State *s) {
  static u32 words[JIT_WORDS];
  size_t n = 0;
#define W(w) (words[n++] = (w))
  W(pair(Store, Eight, PairPre, 29, 30, SP, imm_pair(-96, Eight).value));
  W(pair(Store, Eight, PairOffset, 19, 20, SP, imm_pair(16, Eight).value));
  W(pair(Store, Eight, PairOffset, 21, 22, SP, imm_pair(32, Eight).value));
  W(pair(Store, Eight, PairOffset, 23, 24, SP, imm_pair(48, Eight).value));
  W(pair(Store, Eight, PairOffset, 25, 26, SP, imm_pair(64, Eight).value));
  W(pair(Store, Eight, PairOffset, 27, 28, SP, imm_pair(80, Eight).value));
  W(mov_reg(X, 9, 0));
  W(mov_sp(X, 10, SP));
  W(load_store_scaled(Store, Eight, 10, 9, 264 / 8));
  W(load_store_scaled(Load, Eight, 10, 9, 256 / 8));
  W(system_write(NZCV, 10));
  W(load_store_scaled(Load, Eight, 10, 9, 248 / 8));
  W(mov_sp(X, SP, 10));
  for (size_t k = 0; k < LOADED; k++) W(load_store_scaled(Load, Eight, loaded[k], 9, loaded[k]));
  for (size_t k = 0; k < words_in(snippet); k++) W(word_at(snippet, k));
  for (size_t k = 0; k < LOADED; k++) W(load_store_scaled(Store, Eight, loaded[k], 9, loaded[k]));
  W(system_read(22, NZCV));
  W(load_store_scaled(Store, Eight, 22, 9, 256 / 8));
  for (size_t k = 0; k < words_in(readback); k++) W(word_at(readback, k));
  W(load_store_scaled(Store, Eight, 24, 9, 272 / 8));
  W(mov_sp(X, 10, SP));
  W(load_store_scaled(Store, Eight, 10, 9, 248 / 8));
  W(load_store_scaled(Load, Eight, 10, 9, 264 / 8));
  W(mov_sp(X, SP, 10));
  W(pair(Load, Eight, PairOffset, 27, 28, SP, imm_pair(80, Eight).value));
  W(pair(Load, Eight, PairOffset, 25, 26, SP, imm_pair(64, Eight).value));
  W(pair(Load, Eight, PairOffset, 23, 24, SP, imm_pair(48, Eight).value));
  W(pair(Load, Eight, PairOffset, 21, 22, SP, imm_pair(32, Eight).value));
  W(pair(Load, Eight, PairOffset, 19, 20, SP, imm_pair(16, Eight).value));
  W(pair(Load, Eight, PairPost, 29, 30, SP, imm_pair(96, Eight).value));
  W(ret());
#undef W
  assert(n <= JIT_WORDS);
  pthread_jit_write_protect_np(0);
  memcpy(jit, words, n * 4);
  pthread_jit_write_protect_np(1);
  sys_icache_invalidate(jit, n * 4);
  in_jit = 1;
  ((void (*)(State *))jit)(s);
  in_jit = 0;
}

// ---- Parsing

static const char *KINDS[] = {"Mov", "MovAbs", "Lea", "LeaWide", "Load", "Store", "ZeroExtend", "SignExtend",
                              "Alu", "Imul", "Cqo", "Mul", "Div", "Idiv", "Shift", "ShiftImm", "Rorx", "Set",
                              "Cmov", "Bits", "Ret", "Ud2", "Pause", NULL};
static const char *REGS[] = {"rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10",
                             "r11", "r12", "r13", "r14", "r15", NULL};
static const char *ALUS[] = {"Add", "Or", "Adc", "Sbb", "And", "Sub", "Xor", "Cmp", NULL};
static const char *SHIFTS[] = {"Shl", "Shr", "Sar", NULL};
static const char *BITSS[] = {"Popcnt", "Lzcnt", "Tzcnt", NULL};
static const char *CONDS[] = {"Below", "AboveOrEqual", "Equal", "NotEqual", "BelowOrEqual", "Above",
                              "Parity", "NoParity", "Less", "GreaterOrEqual", "LessOrEqual", "Greater", NULL};
static const char *STATES[] = {"SubLike", "AddLike", "Logic", "Float", "Unknown", NULL};

static int lookup(const char *const *names, const char *v) {
  for (int k = 0; names[k]; k++) {
    if (strcmp(names[k], v) == 0) return k;
  }
  fprintf(stderr, "replay harness: unknown name %s\n", v);
  exit(2);
}

typedef struct {
  char id[64];
  Instruction i;
  u64 regs[16];
  int cf, pf, af, zf, sf, of;
  Flags state;
} Case;

static void parse(char *line, Case *c) {
  memset(c, 0, sizeof *c);
  c->i.width = Bits64;
  c->state = KUnknown;
  for (char *tok = strtok(line, " \n"); tok; tok = strtok(NULL, " \n")) {
    char *eq = strchr(tok, '=');
    if (!eq) { fprintf(stderr, "replay harness: bad token %s\n", tok); exit(2); }
    *eq = 0;
    const char *k = tok, *v = eq + 1;
    if (!strcmp(k, "id")) snprintf(c->id, sizeof c->id, "%s", v);
    else if (!strcmp(k, "kind")) c->i.kind = (IKind)lookup(KINDS, v);
    else if (!strcmp(k, "r")) c->i.r = (Register)lookup(REGS, v);
    else if (!strcmp(k, "from")) c->i.from = (Register)lookup(REGS, v);
    else if (!strcmp(k, "src")) {
      if (!strncmp(v, "reg:", 4)) { c->i.src.kind = SrcReg; c->i.src.reg = (Register)lookup(REGS, v + 4); }
      else if (!strncmp(v, "imm:", 4)) { c->i.src.kind = SrcImm; c->i.src.imm = (int32_t)strtoll(v + 4, NULL, 10); }
      else { fprintf(stderr, "replay harness: bad src %s\n", v); exit(2); }
    } else if (!strcmp(k, "alu")) c->i.alu = (AluOp)lookup(ALUS, v);
    else if (!strcmp(k, "shift")) c->i.shift = (ShiftOp)lookup(SHIFTS, v);
    else if (!strcmp(k, "bits")) c->i.bits = (BitsOp)lookup(BITSS, v);
    else if (!strcmp(k, "cond")) c->i.cond = (Condition)lookup(CONDS, v);
    else if (!strcmp(k, "width")) {
      int w = atoi(v);
      c->i.width = w == 8 ? Bits8 : w == 16 ? Bits16 : w == 32 ? Bits32 : Bits64;
    } else if (!strcmp(k, "n")) c->i.n = strtoull(v, NULL, 16);
    else if (!strcmp(k, "regs")) {
      const char *p = v;
      for (int r = 0; r < 16; r++) {
        char *end;
        c->regs[r] = strtoull(p, &end, 16);
        p = *end == ',' ? end + 1 : end;
      }
    } else if (!strcmp(k, "flags")) {
      if (strlen(v) != 6) { fprintf(stderr, "replay harness: bad flags %s\n", v); exit(2); }
      c->cf = v[0] - '0'; c->pf = v[1] - '0'; c->af = v[2] - '0';
      c->zf = v[3] - '0'; c->sf = v[4] - '0'; c->of = v[5] - '0';
    } else if (!strcmp(k, "state")) c->state = (Flags)lookup(STATES, v);
    else { fprintf(stderr, "replay harness: unknown key %s\n", k); exit(2); }
  }
}

// NZCV that stands for the x86 flags in the given state (replay.py only asks for consistent ones).
static u64 nzcv_for(const Case *c, u64 noise) {
  u64 n, z, cc, v;
  switch (c->state) {
    case KSubLike: n = c->sf; z = c->zf; cc = !c->cf; v = c->of; break;
    case KAddLike: n = c->sf; z = c->zf; cc = c->cf; v = c->of; break;
    case KLogic: n = c->sf; z = c->zf; cc = 0; v = 0; break;
    case KFloat: n = c->pf; z = c->zf; cc = !c->cf; v = c->pf; break;
    default: return (noise & 0xF) << 28;
  }
  return n << 31 | z << 30 | cc << 29 | v << 28;
}

static u64 rng_state = 0x9E3779B97F4A7C15ull;
__attribute__((no_sanitize("integer"))) static u64 next(void) {
  u64 x = rng_state;
  x ^= x << 13; x ^= x >> 7; x ^= x << 17;
  return rng_state = x;
}

int main(void) {
  jit = mmap(NULL, JIT_WORDS * 4, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS | MAP_JIT, -1, 0);
  if (jit == MAP_FAILED) { perror("mmap MAP_JIT"); return 2; }
  // The words run with sp set to the vector's rsp, so a signal needs its own stack.
  static char altstack[1 << 16];
  stack_t ss = {.ss_sp = altstack, .ss_size = sizeof altstack, .ss_flags = 0};
  sigaltstack(&ss, NULL);
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = on_signal;
  sa.sa_flags = SA_ONSTACK;
  sigemptyset(&sa.sa_mask);
  int sigs[] = {SIGSEGV, SIGBUS, SIGILL, SIGTRAP, SIGFPE, SIGABRT};
  for (size_t k = 0; k < sizeof sigs / sizeof sigs[0]; k++) sigaction(sigs[k], &sa, NULL);

  static char line[8192];
  static Case c;
  while (fgets(line, sizeof line, stdin)) {
    if (line[0] == '\n' || line[0] == 0) continue;
    parse(line, &c);
    static const char *state_name;
    state_name = STATES[c.state];
    static Buf code, readback;
    static Flags flags;
    memset(&code, 0, sizeof code);
    memset(&readback, 0, sizeof readback);
    flags = c.state;
    int sig = sigsetjmp(escape, 1);
    if (sig) {
      if (in_jit) {
        in_jit = 0;
        pthread_jit_write_protect_np(1);
        printf("id=%s state=%s status=crash sig=%d words=", c.id, state_name, sig);
        for (size_t k = 0; k < words_in(&code); k++) printf("%s%08x", k ? "," : "", word_at(&code, k));
        printf("\n");
      } else {
        printf("id=%s state=%s status=abort sig=%d\n", c.id, state_name, sig);
      }
      fflush(stdout);
      free(code.bytes);
      free(readback.bytes);
      continue;
    }
    encode(&code, &flags, c.i);
    // Read back every condition the tracker allows after the words, each from the same NZCV (x22).
    u64 tried = 0;
    put(&readback, mov_reg(X, 24, ZR));
    if (flags != KUnknown) {
      for (int cond = 0; cond < CONDITIONS; cond++) {
        if ((cond == Parity || cond == NoParity) && flags != KFloat) continue;
        Flags copy = flags;
        put(&readback, system_write(NZCV, 22));
        Cond cc = flags_condition(&readback, &copy, (Condition)cond);
        put(&readback, cset(X, 23, cc));
        put(&readback, logic_reg(X, Orr, false, 24, 24, 23, Lsl, (u32)cond));
        tried |= 1ull << cond;
      }
    }
    put(&readback, system_write(NZCV, 22));

    static State s, before;
    memset(&s, 0, sizeof s);
    for (size_t k = 0; k < 32; k++) s.x[k] = 0xA5A5000000000000ull | k;  // sentinels
    for (int r = 0; r < 16; r++) s.x[number((Register)r)] = c.regs[r];
    s.x[16] = next();
    s.x[17] = next();
    s.nzcv = nzcv_for(&c, next());
    before = s;
    run(&code, &readback, &s);

    printf("id=%s state=%s status=ok after=%s words=", c.id, state_name, STATES[flags]);
    for (size_t k = 0; k < words_in(&code); k++) printf("%s%08x", k ? "," : "", word_at(&code, k));
    printf(" regs=");
    for (int r = 0; r < 16; r++) printf("%s%016llx", r ? "," : "", (unsigned long long)s.x[number((Register)r)]);
    printf(" nzcv=%llx tried=%llx conds=%llx sentinels=", (unsigned long long)s.nzcv, (unsigned long long)tried,
           (unsigned long long)s.conds);
    int bad = 0;
    for (size_t k = 0; k < LOADED; k++) {
      u32 x = loaded[k];
      bool mapped = false;
      for (int j = 0; j < 16; j++) mapped |= number((Register)j) == x;
      if (!mapped && x != 16 && x != 17 && s.x[x] != before.x[x]) printf("%sx%u", bad++ ? "," : "", x);
    }
    if (!bad) printf("-");
    printf("\n");
    free(code.bytes);
    free(readback.bytes);
  }
  return 0;
}
