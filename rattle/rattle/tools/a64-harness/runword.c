// runword.c: runs a snippet of A64 machine words natively on Apple Silicon, in MAP_JIT memory,
// with a preset register file, and dumps the registers (and memory) afterwards.
//
//   runword WORDS [xN=V | xN=@mem+K | --frame D=V | --mem K=V | --nzcv V | --dump K:LEN]...
//
// WORDS is a file of whitespace-separated 32-bit words (decimal or 0x hex; `#` starts a comment).
// A `ret` is appended. Before the run: x29 points into a 1 MiB stack with [x29-8] = the address of
// @mem (a zeroed 1 MiB buffer), sp = x29 - 4096, x27 = the stack's bottom + 64 KiB, x28 = 0, and
// every other register 0 unless set. `--frame D=V` stores the u64 V at x29-D, `--mem K=V` at @mem+K.
// After the run it prints `xN=0x...` for x0-x17 and `nzcv=0x...` (the four flags: N=8 Z=4 C=2 V=1;
// `--nzcv` takes them the same way), then `--dump`'s bytes in hex.
// x18 is never loaded (the platform register). x19-x26 are preset to marks and must survive, as
// must x27-x29 and sp; a change is reported (and is exit status 1). A fault (SIGSEGV, SIGBUS,
// SIGILL, SIGTRAP, SIGFPE) is reported with its pc as an offset into the snippet (exit status 3).
//
// Compiled with -DRUNWORD_NO_MAIN, this file is the runner library of cases.c.

#include <errno.h>
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/ucontext.h>
#include <unistd.h>

#define RW_STACK_BYTES (1u << 20)
#define RW_MEM_BYTES (1u << 20)
#define RW_JIT_BYTES (1u << 22)
#define RW_RET 0xd65f03c0u

struct rw_state {
  uint64_t x[31];  // x0-x30; x18 is neither loaded nor meaningful
  uint64_t sp;     // 248
  uint64_t nzcv;   // 256
};
_Static_assert(offsetof(struct rw_state, sp) == 248, "layout");
_Static_assert(offsetof(struct rw_state, nzcv) == 256, "layout");

struct rw_machine {
  uint8_t *stack;  // RW_STACK_BYTES
  uint8_t *mem;    // RW_MEM_BYTES (or more: mem_bytes)
  size_t mem_bytes;
  uint64_t x29;
};

uint64_t rw_host_sp;
struct rw_state *rw_current;
void rw_enter(struct rw_state *state, const void *code);

// Saves the host's callee-saved registers, loads the state (all but x18), calls the code with
// `blr`, and stores the registers back into the state.
__asm__(
    ".text\n"
    ".p2align 2\n"
    ".globl _rw_enter\n"
    "_rw_enter:\n"
    "  stp x29, x30, [sp, #-16]!\n"
    "  mov x29, sp\n"
    "  stp x19, x20, [sp, #-16]!\n"
    "  stp x21, x22, [sp, #-16]!\n"
    "  stp x23, x24, [sp, #-16]!\n"
    "  stp x25, x26, [sp, #-16]!\n"
    "  stp x27, x28, [sp, #-16]!\n"
    "  stp d8, d9, [sp, #-16]!\n"
    "  stp d10, d11, [sp, #-16]!\n"
    "  stp d12, d13, [sp, #-16]!\n"
    "  stp d14, d15, [sp, #-16]!\n"
    "  adrp x9, _rw_host_sp@PAGE\n"
    "  mov x10, sp\n"
    "  str x10, [x9, _rw_host_sp@PAGEOFF]\n"
    "  adrp x9, _rw_current@PAGE\n"
    "  str x0, [x9, _rw_current@PAGEOFF]\n"
    "  mov x30, x1\n"
    "  ldr x9, [x0, #256]\n"
    "  msr nzcv, x9\n"
    "  ldr x9, [x0, #248]\n"
    "  mov sp, x9\n"
    "  ldp x2, x3, [x0, #16]\n"
    "  ldp x4, x5, [x0, #32]\n"
    "  ldp x6, x7, [x0, #48]\n"
    "  ldp x8, x9, [x0, #64]\n"
    "  ldp x10, x11, [x0, #80]\n"
    "  ldp x12, x13, [x0, #96]\n"
    "  ldp x14, x15, [x0, #112]\n"
    "  ldp x16, x17, [x0, #128]\n"
    "  ldr x19, [x0, #152]\n"
    "  ldp x20, x21, [x0, #160]\n"
    "  ldp x22, x23, [x0, #176]\n"
    "  ldp x24, x25, [x0, #192]\n"
    "  ldp x26, x27, [x0, #208]\n"
    "  ldp x28, x29, [x0, #224]\n"
    "  ldp x0, x1, [x0, #0]\n"
    "  blr x30\n"
    "  str x16, [sp, #-16]!\n"
    "  adrp x16, _rw_current@PAGE\n"
    "  ldr x16, [x16, _rw_current@PAGEOFF]\n"
    "  stp x0, x1, [x16, #0]\n"
    "  stp x2, x3, [x16, #16]\n"
    "  stp x4, x5, [x16, #32]\n"
    "  stp x6, x7, [x16, #48]\n"
    "  stp x8, x9, [x16, #64]\n"
    "  stp x10, x11, [x16, #80]\n"
    "  stp x12, x13, [x16, #96]\n"
    "  stp x14, x15, [x16, #112]\n"
    "  str x17, [x16, #136]\n"
    "  str x19, [x16, #152]\n"
    "  stp x20, x21, [x16, #160]\n"
    "  stp x22, x23, [x16, #176]\n"
    "  stp x24, x25, [x16, #192]\n"
    "  stp x26, x27, [x16, #208]\n"
    "  stp x28, x29, [x16, #224]\n"
    "  str x30, [x16, #240]\n"
    "  ldr x17, [sp], #16\n"
    "  str x17, [x16, #128]\n"
    "  mov x17, sp\n"
    "  str x17, [x16, #248]\n"
    "  mrs x17, nzcv\n"
    "  str x17, [x16, #256]\n"
    "  adrp x9, _rw_host_sp@PAGE\n"
    "  ldr x9, [x9, _rw_host_sp@PAGEOFF]\n"
    "  mov sp, x9\n"
    "  ldp d14, d15, [sp], #16\n"
    "  ldp d12, d13, [sp], #16\n"
    "  ldp d10, d11, [sp], #16\n"
    "  ldp d8, d9, [sp], #16\n"
    "  ldp x27, x28, [sp], #16\n"
    "  ldp x25, x26, [sp], #16\n"
    "  ldp x23, x24, [sp], #16\n"
    "  ldp x21, x22, [sp], #16\n"
    "  ldp x19, x20, [sp], #16\n"
    "  ldp x29, x30, [sp], #16\n"
    "  ret\n");

static uint32_t *rw_jit;
static sigjmp_buf rw_jump;
static volatile sig_atomic_t rw_running;
static volatile int rw_signal;
static volatile uint64_t rw_pc;

static void rw_on_signal(int sig, siginfo_t *info, void *context) {
  (void)info;
  if (!rw_running) {
    signal(sig, SIG_DFL);
    raise(sig);
    return;
  }
  ucontext_t *uc = context;
  rw_signal = sig;
  rw_pc = uc->uc_mcontext->__ss.__pc;
  rw_running = 0;
  siglongjmp(rw_jump, 1);
}

static void rw_init(void) {
  if (rw_jit) return;
  rw_jit = mmap(NULL, RW_JIT_BYTES, PROT_READ | PROT_WRITE | PROT_EXEC,
                MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
  if (rw_jit == MAP_FAILED) {
    fprintf(stderr, "runword: mmap MAP_JIT: %s\n", strerror(errno));
    exit(2);
  }
  static uint8_t alt[1 << 16];
  stack_t ss = {.ss_sp = alt, .ss_size = sizeof alt, .ss_flags = 0};
  sigaltstack(&ss, NULL);
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = rw_on_signal;
  sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
  sigemptyset(&sa.sa_mask);
  int sigs[] = {SIGSEGV, SIGBUS, SIGILL, SIGTRAP, SIGFPE};
  for (size_t i = 0; i < sizeof sigs / sizeof *sigs; i++) sigaction(sigs[i], &sa, NULL);
}

static void *rw_map(size_t bytes) {
  void *p = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (p == MAP_FAILED) {
    fprintf(stderr, "runword: mmap: %s\n", strerror(errno));
    exit(2);
  }
  return p;
}

static void rw_machine_new(struct rw_machine *m, size_t mem_bytes) {
  m->stack = rw_map(RW_STACK_BYTES);
  m->mem_bytes = mem_bytes;
  m->mem = rw_map(mem_bytes);
  m->x29 = (uint64_t)(m->stack + RW_STACK_BYTES / 2);
}

// The registers before a run, as the header says.
static void rw_preset(const struct rw_machine *m, struct rw_state *s) {
  memset(s, 0, sizeof *s);
  for (int i = 19; i <= 26; i++) s->x[i] = 0x1900190019000000ull + (uint64_t)i;
  s->x[27] = (uint64_t)m->stack + (64u << 10);
  s->x[28] = 0;
  s->x[29] = m->x29;
  s->sp = m->x29 - 4096;
  uint64_t base = (uint64_t)m->mem;
  memcpy((void *)(m->x29 - 8), &base, 8);
}

// Copies the words and a `ret` into the JIT region and runs them. Returns 0, or the signal that
// stopped the run (and *pc_offset, its pc minus the snippet's start).
static int rw_run(const uint32_t *words, size_t count, struct rw_state *s, uint64_t *pc_offset) {
  rw_init();
  if ((count + 1) * 4 > RW_JIT_BYTES) {
    fprintf(stderr, "runword: %zu words do not fit\n", count);
    exit(2);
  }
  pthread_jit_write_protect_np(0);
  memcpy(rw_jit, words, count * 4);
  rw_jit[count] = RW_RET;
  pthread_jit_write_protect_np(1);
  sys_icache_invalidate(rw_jit, (count + 1) * 4);
  if (sigsetjmp(rw_jump, 1)) {
    if (pc_offset) *pc_offset = rw_pc - (uint64_t)rw_jit;
    return rw_signal;
  }
  rw_running = 1;
  rw_enter(s, rw_jit);
  rw_running = 0;
  return 0;
}

// The names of the registers that must survive a run but changed, written into `out`.
static int rw_check_kept(const struct rw_state *before, const struct rw_state *after, char *out,
                         size_t size) {
  int bad = 0;
  size_t used = 0;
  out[0] = 0;
  for (int i = 19; i <= 29; i++)
    if (before->x[i] != after->x[i]) {
      bad = 1;
      used += (size_t)snprintf(out + used, used < size ? size - used : 0, " x%d", i);
    }
  if (before->sp != after->sp) {
    bad = 1;
    snprintf(out + used, used < size ? size - used : 0, " sp");
  }
  return bad;
}

#ifndef RUNWORD_NO_MAIN

static uint64_t parse_u64(const char *text, const char *what) {
  char *end;
  errno = 0;
  uint64_t v = strtoull(text, &end, 0);
  if (errno || end == text || *end) {
    fprintf(stderr, "runword: bad %s: %s\n", what, text);
    exit(2);
  }
  return v;
}

static uint32_t *read_words(const char *path, size_t *count) {
  FILE *f = fopen(path, "r");
  if (!f) {
    fprintf(stderr, "runword: %s: %s\n", path, strerror(errno));
    exit(2);
  }
  size_t cap = 256, n = 0;
  uint32_t *w = malloc(cap * 4);
  char token[64];
  int ch;
  while ((ch = fgetc(f)) != EOF) {
    if (ch == '#') {
      while ((ch = fgetc(f)) != EOF && ch != '\n') {
      }
      continue;
    }
    if (ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' || ch == ',') continue;
    size_t len = 0;
    token[len++] = (char)ch;
    while ((ch = fgetc(f)) != EOF && ch != ' ' && ch != '\t' && ch != '\n' && ch != '\r' &&
           ch != ',' && len < sizeof token - 1)
      token[len++] = (char)ch;
    token[len] = 0;
    uint64_t v = parse_u64(token, "word");
    if (v >> 32) {
      fprintf(stderr, "runword: word over 32 bits: %s\n", token);
      exit(2);
    }
    if (n == cap) w = realloc(w, (cap *= 2) * 4);
    w[n++] = (uint32_t)v;
  }
  fclose(f);
  *count = n;
  return w;
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr,
            "usage: runword WORDS [xN=V | xN=@mem+K | --frame D=V | --mem K=V | --nzcv V | "
            "--dump K:LEN]...\n");
    return 2;
  }
  size_t count;
  uint32_t *words = read_words(argv[1], &count);
  struct rw_machine m;
  rw_machine_new(&m, RW_MEM_BYTES);
  struct rw_state s;
  rw_preset(&m, &s);
  uint64_t dump_at[16], dump_len[16];
  int dumps = 0;
  for (int i = 2; i < argc; i++) {
    const char *a = argv[i];
    if (!strcmp(a, "--dump") && i + 1 < argc) {
      const char *spec = argv[++i];
      const char *colon = strchr(spec, ':');
      if (!colon || dumps == 16) {
        fprintf(stderr, "runword: bad --dump %s\n", spec);
        return 2;
      }
      char head[64];
      snprintf(head, sizeof head, "%.*s", (int)(colon - spec), spec);
      dump_at[dumps] = parse_u64(head, "dump offset");
      dump_len[dumps] = parse_u64(colon + 1, "dump length");
      if (dump_at[dumps] + dump_len[dumps] > RW_MEM_BYTES) {
        fprintf(stderr, "runword: --dump past @mem\n");
        return 2;
      }
      dumps++;
    } else if ((!strcmp(a, "--frame") || !strcmp(a, "--mem")) && i + 1 < argc) {
      const char *spec = argv[++i];
      const char *eq = strchr(spec, '=');
      if (!eq) {
        fprintf(stderr, "runword: bad %s %s\n", a, spec);
        return 2;
      }
      char head[64];
      snprintf(head, sizeof head, "%.*s", (int)(eq - spec), spec);
      uint64_t at = parse_u64(head, "offset"), v = parse_u64(eq + 1, "value");
      if (!strcmp(a, "--frame")) {
        if (at < 8 || at > RW_STACK_BYTES / 2 - 8) {
          fprintf(stderr, "runword: --frame depth out of the stack\n");
          return 2;
        }
        memcpy((void *)(m.x29 - at), &v, 8);
      } else {
        if (at + 8 > RW_MEM_BYTES) {
          fprintf(stderr, "runword: --mem past @mem\n");
          return 2;
        }
        memcpy(m.mem + at, &v, 8);
      }
    } else if (!strcmp(a, "--nzcv") && i + 1 < argc) {
      s.nzcv = (parse_u64(argv[++i], "nzcv") & 0xfull) << 28;
    } else if (a[0] == 'x' && strchr(a, '=')) {
      char *end;
      long n = strtol(a + 1, &end, 10);
      if (*end != '=' || n < 0 || n > 30 || n == 18) {
        fprintf(stderr, "runword: bad register %s\n", a);
        return 2;
      }
      const char *v = end + 1;
      if (!strncmp(v, "@mem", 4)) {
        uint64_t k = 0;
        if (v[4] == '+') k = parse_u64(v + 5, "offset");
        else if (v[4]) {
          fprintf(stderr, "runword: bad value %s\n", v);
          return 2;
        }
        s.x[n] = (uint64_t)m.mem + k;
      } else {
        s.x[n] = parse_u64(v, "value");
      }
    } else {
      fprintf(stderr, "runword: bad argument %s\n", a);
      return 2;
    }
  }
  struct rw_state before = s;
  uint64_t pc = 0;
  int sig = rw_run(words, count, &s, &pc);
  if (sig) {
    printf("signal=%d (%s) pc=+0x%llx\n", sig, strsignal(sig), (unsigned long long)pc);
    return 3;
  }
  for (int i = 0; i <= 17; i++) printf("x%d=0x%llx\n", i, (unsigned long long)s.x[i]);
  printf("nzcv=0x%llx\n", (unsigned long long)(s.nzcv >> 28));
  for (int d = 0; d < dumps; d++) {
    printf("mem+0x%llx:", (unsigned long long)dump_at[d]);
    for (uint64_t k = 0; k < dump_len[d]; k++) printf(" %02x", m.mem[dump_at[d] + k]);
    printf("\n");
  }
  char changed[256];
  if (rw_check_kept(&before, &s, changed, sizeof changed)) {
    printf("changed:%s\n", changed);
    return 1;
  }
  return 0;
}

#endif
