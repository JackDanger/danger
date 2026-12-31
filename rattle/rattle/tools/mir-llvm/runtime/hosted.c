#if defined(__APPLE__)
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/random.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/uio.h>
#include <time.h>
#include <unistd.h>

typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int32_t i32;
typedef int64_t i64;

extern const u64 rattle_thread_local_size;
extern u8 (*const rattle_main_function)(void);
extern int __ulock_wait(uint32_t op, void *addr, uint64_t value, uint32_t timeout_us);
extern int __ulock_wake(uint32_t op, void *addr, uint64_t wake_value);

#define RATTLE_UL_COMPARE_AND_WAIT 1
#define RATTLE_ULF_WAKE_ALL 0x00000100

u64 rattle_input_bounds[6];
u64 rattle_input_bytes[1];
u64 rattle_input_pointers[1];

__attribute__((noreturn)) void rattle_resource_abort(void) {
    static const char msg[] = "danger: resource error\n";
    (void)!write(2, msg, sizeof(msg) - 1);
    _exit(127);
}

__attribute__((noreturn)) void rattle_user_abort(void) {
    _exit(101);
}

__attribute__((noreturn)) void rattle_unsupported(void) {
    static const char msg[] = "mir-llvm: the program reached a function that the LLVM back end does not compile yet\n";
    (void)!write(2, msg, sizeof(msg) - 1);
    _exit(125);
}

#define RATTLE_PAGE_CACHE_SLOTS 8
#define RATTLE_PAGE_CACHE_MAX_SIZE (1024u * 1024u)

struct rattle_cached_pages {
    void *ptr;
    u64 size;
};

static pthread_mutex_t rattle_page_cache_mu = PTHREAD_MUTEX_INITIALIZER;
static struct rattle_cached_pages rattle_page_cache[RATTLE_PAGE_CACHE_SLOTS];
static int rattle_page_cache_len = 0;

void *rattle_map_pages(u64 size) {
    if (size == 0) size = 4096;
    if (size <= RATTLE_PAGE_CACHE_MAX_SIZE) {
        void *cached = NULL;
        pthread_mutex_lock(&rattle_page_cache_mu);
        for (int i = rattle_page_cache_len - 1; i >= 0; --i) {
            if (rattle_page_cache[i].size == size) {
                cached = rattle_page_cache[i].ptr;
                rattle_page_cache[i] = rattle_page_cache[--rattle_page_cache_len];
                break;
            }
        }
        pthread_mutex_unlock(&rattle_page_cache_mu);
        if (cached) {
            memset(cached, 0, (size_t)size);
            return cached;
        }
    }
    void *p = mmap(NULL, (size_t)size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    return p == MAP_FAILED ? NULL : p;
}

void rattle_unmap_pages(void *pointer, u64 size) {
    if (!pointer || !size) return;
    if (size >= 4096 && size <= RATTLE_PAGE_CACHE_MAX_SIZE) {
        int stashed = 0;
        pthread_mutex_lock(&rattle_page_cache_mu);
        if (rattle_page_cache_len < RATTLE_PAGE_CACHE_SLOTS) {
            rattle_page_cache[rattle_page_cache_len].ptr = pointer;
            rattle_page_cache[rattle_page_cache_len].size = size;
            rattle_page_cache_len++;
            stashed = 1;
        }
        pthread_mutex_unlock(&rattle_page_cache_mu);
        if (stashed) return;
    }
    munmap(pointer, (size_t)size);
}

void *rattle_remap_pages(void *pointer, u64 old_size, u64 new_size) {
    if (old_size == 0 || old_size > new_size) return NULL;
    void *np = rattle_map_pages(new_size);
    if (!np) return NULL;
    memcpy(np, pointer, (size_t)old_size);
    rattle_unmap_pages(pointer, old_size);
    return np;
}

static _Thread_local u64 *rattle_tls_block = NULL;
static _Thread_local u64 rattle_tls_inline[64];
static pthread_key_t rattle_tls_key;
static pthread_once_t rattle_tls_once = PTHREAD_ONCE_INIT;

static void rattle_free_tls(void *p) {
    rattle_unmap_pages(p, rattle_thread_local_size ? rattle_thread_local_size : 4096);
}

static void rattle_make_tls_key(void) {
    if (pthread_key_create(&rattle_tls_key, rattle_free_tls) != 0) rattle_resource_abort();
}

u64 *rattle_thread_locals(void) {
    if (rattle_tls_block) return rattle_tls_block;
    u64 sz = rattle_thread_local_size;
    if (sz <= sizeof(rattle_tls_inline)) {
        rattle_tls_inline[0] = (u64)(uintptr_t)rattle_tls_inline;
        rattle_tls_block = rattle_tls_inline;
        return rattle_tls_inline;
    }
    if (sz < 4096) sz = 4096;
    u64 *b = rattle_map_pages(sz);
    if (!b) rattle_resource_abort();
    b[0] = (u64)(uintptr_t)b;
    pthread_once(&rattle_tls_once, rattle_make_tls_key);
    if (pthread_setspecific(rattle_tls_key, b) != 0) rattle_resource_abort();
    rattle_tls_block = b;
    return b;
}

struct rattle_spawn_arg {
    void (*entry)(void *);
    void *data;
};

static void *rattle_thread_tramp(void *raw) {
    struct rattle_spawn_arg *a = raw;
    void (*entry)(void *) = a->entry;
    void *data = a->data;
    free(a);
    rattle_thread_locals();
    entry(data);
    return NULL;
}

_Bool rattle_spawn(void (*entry)(void *), void *argument, u64 stack_size) {
    pthread_attr_t attr;
    if (pthread_attr_init(&attr) != 0) return 0;
    if (stack_size < (8u << 20)) stack_size = (8u << 20);
    stack_size = (stack_size + 16383u) & ~16383u;
    if (pthread_attr_setstacksize(&attr, (size_t)stack_size) != 0
        || pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED) != 0) {
        pthread_attr_destroy(&attr);
        return 0;
    }
    struct rattle_spawn_arg *a = malloc(sizeof(*a));
    if (!a) {
        pthread_attr_destroy(&attr);
        return 0;
    }
    a->entry = entry;
    a->data = argument;
    pthread_t t;
    int rc = pthread_create(&t, &attr, rattle_thread_tramp, a);
    pthread_attr_destroy(&attr);
    if (rc != 0) {
        free(a);
        return 0;
    }
    return 1;
}

void rattle_wait(u32 *word, u32 expected, i64 timeout_ns) {
    if (timeout_ns == 0) {
        sched_yield();
        return;
    }
    u32 us = 0;
    if (timeout_ns > 0) {
        i64 u = timeout_ns / 1000;
        us = u > 0xffffffffLL ? 0xffffffffU : (u32)(u ? u : 1);
    }
    __ulock_wait(RATTLE_UL_COMPARE_AND_WAIT, word, expected, us);
}

void rattle_wake(u32 *word, int count) {
    __ulock_wake(RATTLE_UL_COMPARE_AND_WAIT | (count > 1 || count < 0 ? RATTLE_ULF_WAKE_ALL : 0), word, 0);
}

/* Fill the 144-byte x86-64 Linux struct stat layout that Rattle's portable ABI expects. */
typedef u64 __attribute__((may_alias, aligned(1))) rattle_unaligned_u64;
typedef u32 __attribute__((may_alias, aligned(1))) rattle_unaligned_u32;

static void rattle_store_u64(u8 *at, u64 v) { *(rattle_unaligned_u64 *)at = v; }
static void rattle_store_u32(u8 *at, u32 v) { *(rattle_unaligned_u32 *)at = v; }

static void rattle_fill_x86_stat(u8 *dst, const struct stat *src) {
    memset(dst, 0, 144);
    rattle_store_u64(dst + 0, (u64)src->st_dev);
    rattle_store_u64(dst + 8, (u64)src->st_ino);
    rattle_store_u64(dst + 16, (u64)src->st_nlink);
    rattle_store_u32(dst + 24, (u32)src->st_mode);
    rattle_store_u32(dst + 28, (u32)src->st_uid);
    rattle_store_u32(dst + 32, (u32)src->st_gid);
    rattle_store_u32(dst + 36, 0);
    rattle_store_u64(dst + 40, (u64)src->st_rdev);
    rattle_store_u64(dst + 48, (u64)src->st_size);
    rattle_store_u64(dst + 56, (u64)(i64)(int)src->st_blksize);
    rattle_store_u64(dst + 64, (u64)src->st_blocks);
    rattle_store_u64(dst + 72, (u64)src->st_atimespec.tv_sec);
    rattle_store_u64(dst + 80, (u64)src->st_atimespec.tv_nsec);
    rattle_store_u64(dst + 88, (u64)src->st_mtimespec.tv_sec);
    rattle_store_u64(dst + 96, (u64)src->st_mtimespec.tv_nsec);
    rattle_store_u64(dst + 104, (u64)src->st_ctimespec.tv_sec);
    rattle_store_u64(dst + 112, (u64)src->st_ctimespec.tv_nsec);
}

static int rattle_map_open_flags(int lf) {
    int mf = lf & 3;
    if (lf & 0100) mf |= O_CREAT;
    if (lf & 0200) mf |= O_EXCL;
    if (lf & 01000) mf |= O_TRUNC;
    if (lf & 02000) mf |= O_APPEND;
    if (lf & 04000) mf |= O_NONBLOCK;
    if (lf & 0200000) mf |= O_DIRECTORY;
    if (lf & 0400000) mf |= O_NOFOLLOW;
    if (lf & 02000000) mf |= O_CLOEXEC;
    return mf;
}

/* AT_FDCWD (-100) may arrive zero-extended from i32 as 0xffffff9c. */
static int rattle_map_at_fd(i64 dfd) {
    return (int)dfd == -100 ? AT_FDCWD : (int)dfd;
}

static i64 rattle_linux_errno(int e) {
    switch (e) {
    case EAGAIN: return 11;
    case ENOSYS: return 38;
    default: return (i64)e;
    }
}

static i64 rattle_ret_errno(i64 r) {
    return r < 0 ? -rattle_linux_errno(errno) : r;
}

i64 rattle_last_os_error(void) {
    return rattle_linux_errno(errno);
}

i64 rattle_aarch64_fcntl_getfl(i64 fd, i64 command, i64 c, i64 d, i64 e, i64 f) {
    (void)command; (void)c; (void)d; (void)e; (void)f;
    return rattle_ret_errno(fcntl((int)fd, F_GETFL));
}

void *rattle_map_file(u64 descriptor, u64 offset, u64 size) {
    if (size == 0) return NULL;
    void *p = mmap(NULL, (size_t)size, PROT_READ, MAP_PRIVATE, (int)descriptor, (off_t)offset);
    return p == MAP_FAILED ? NULL : p;
}

void rattle_advise_file(void *pointer, u64 size, u64 advice) {
    if (!pointer || size == 0) return;
    int m = MADV_NORMAL;
    if (advice == 1) m = MADV_RANDOM;
    else if (advice == 2) m = MADV_SEQUENTIAL;
    else if (advice == 3) m = MADV_WILLNEED;
    else if (advice == 4) m = MADV_DONTNEED;
    (void)madvise(pointer, (size_t)size, m);
}

u64 rattle_getauxval(u64 kind) {
    /* Linux AT_HWCAP == 16: report Apple Silicon baseline FP|ASIMD|PMULL|CRC32|LSE. */
    if (kind == 16) {
        return (1ULL << 0) | (1ULL << 1) | (1ULL << 4) | (1ULL << 7) | (1ULL << 8);
    }
    return 0;
}

i64 rattle_aarch64_openat(i64 dfd, const char *path, i64 flags, i64 mode) {
    return rattle_ret_errno(openat(rattle_map_at_fd(dfd), path, rattle_map_open_flags((int)flags), (mode_t)mode));
}

i64 rattle_aarch64_fstat(i64 fd, void *buf) {
    struct stat st;
    if (fstat((int)fd, &st) != 0) return -(i64)errno;
    rattle_fill_x86_stat((u8 *)buf, &st);
    return 0;
}

i64 rattle_aarch64_lstat(const char *path, void *buf) {
    struct stat st;
    if (lstat(path, &st) != 0) return -(i64)errno;
    rattle_fill_x86_stat((u8 *)buf, &st);
    return 0;
}

i64 rattle_aarch64_newfstatat(i64 dfd, const char *path, void *buf, i64 flags) {
    struct stat st;
    int mf = (flags & 0x100) ? AT_SYMLINK_NOFOLLOW : 0;
    if (fstatat(rattle_map_at_fd(dfd), path, &st, mf) != 0) return -(i64)errno;
    rattle_fill_x86_stat((u8 *)buf, &st);
    return 0;
}

i64 rattle_aarch64_mkdir(const char *path, i64 mode) {
    return rattle_ret_errno(mkdir(path, (mode_t)mode));
}

i64 rattle_hosted_exit_group(i64 status, i64 b, i64 c, i64 d, i64 e, i64 f) {
    (void)b; (void)c; (void)d; (void)e; (void)f;
    exit((int)(status & 0xff));
}

i64 rattle_system_call(i64 nr, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) {
    switch (nr) {
    case 17: return getcwd((char *)a, (size_t)b) ? (i64)strlen((char *)a) + 1 : -(i64)errno;
    case 25: {
        int cmd = (int)b;
        if (cmd == 1) return rattle_ret_errno(fcntl((int)a, F_GETFD));
        if (cmd == 2) return rattle_ret_errno(fcntl((int)a, F_SETFD, (int)c));
        if (cmd == 3) return rattle_ret_errno(fcntl((int)a, F_GETFL));
        if (cmd == 4) return rattle_ret_errno(fcntl((int)a, F_SETFL, (int)c));
        if (cmd == 1030) return rattle_ret_errno(fcntl((int)a, F_DUPFD_CLOEXEC, (int)c));
        return -38;
    }
    case 34: return rattle_ret_errno(mkdirat(rattle_map_at_fd(a), (const char *)b, (mode_t)c));
    case 35: return rattle_ret_errno(unlinkat(rattle_map_at_fd(a), (const char *)b, (c & 0x200) ? AT_REMOVEDIR : 0));
    case 38: return rattle_ret_errno(renameat(rattle_map_at_fd(a), (const char *)b, rattle_map_at_fd(c), (const char *)d));
    case 46: return rattle_ret_errno(ftruncate((int)a, (off_t)b));
    case 52: return rattle_ret_errno(fchmod((int)a, (mode_t)b));
    case 56: return rattle_aarch64_openat(a, (const char *)b, c, d);
    case 57: return rattle_ret_errno(close((int)a));
    case 62: return rattle_ret_errno(lseek((int)a, (off_t)b, (int)c));
    case 63: return rattle_ret_errno(read((int)a, (void *)b, (size_t)c));
    case 64: return rattle_ret_errno(write((int)a, (const void *)b, (size_t)c));
    case 65: return rattle_ret_errno(readv((int)a, (const struct iovec *)b, (int)c));
    case 66: return rattle_ret_errno(writev((int)a, (const struct iovec *)b, (int)c));
    case 67: return rattle_ret_errno(pread((int)a, (void *)b, (size_t)c, (off_t)d));
    case 68: return rattle_ret_errno(pwrite((int)a, (const void *)b, (size_t)c, (off_t)d));
    case 78: return rattle_ret_errno(readlinkat(rattle_map_at_fd(a), (const char *)b, (char *)c, (size_t)d));
    case 79: return rattle_aarch64_newfstatat(a, (const char *)b, (void *)c, d);
    case 80: return rattle_aarch64_fstat(a, (void *)b);
    case 82: return rattle_ret_errno(fsync((int)a));
    case 93: case 94: exit((int)(a & 0xff));
    case 101: return rattle_ret_errno(nanosleep((const struct timespec *)a, (struct timespec *)b));
    case 113: {
        clockid_t clk = (a == 1) ? CLOCK_MONOTONIC : CLOCK_REALTIME;
        return rattle_ret_errno(clock_gettime(clk, (struct timespec *)b));
    }
    case 115: return rattle_ret_errno(nanosleep((const struct timespec *)c, (struct timespec *)d));
    case 122: return 0; /* sched_setaffinity: macOS has no CPU pinning syscall; succeed cleanly */
    case 123: {
        /* Linux sched_getaffinity(pid, cpusetsize, mask): expose online CPUs. */
        size_t sz = (size_t)b;
        u8 *mask = (u8 *)c;
        if (!mask || sz == 0) return -22;
        memset(mask, 0, sz);
        long n = sysconf(_SC_NPROCESSORS_ONLN);
        if (n < 1) n = 1;
        size_t bits = sz * 8;
        if ((size_t)n > bits) n = (long)bits;
        for (long i = 0; i < n; i++) {
            mask[i >> 3] |= (u8)(1u << (i & 7));
        }
        return (i64)sz;
    }
    case 124: return (i64)sched_yield();
    case 172: return (i64)getpid();
    case 178: return (i64)pthread_self();
    case 215: return rattle_ret_errno(munmap((void *)a, (size_t)b));
    case 222: {
        int prot = (int)c;
        int flags = MAP_PRIVATE | ((d & 0x20) ? MAP_ANON : 0);
        void *p = mmap((void *)a, (size_t)b, prot, flags, (int)e, (off_t)f);
        return p == MAP_FAILED ? -rattle_linux_errno(errno) : (i64)(uintptr_t)p;
    }
    case 226: return rattle_ret_errno(mprotect((void *)a, (size_t)b, (int)c));
    case 233: return rattle_ret_errno(madvise((void *)a, (size_t)b, (int)c));
    case 278: {
        size_t want = (size_t)(b > 256 ? 256 : b);
        return getentropy((void *)a, want) == 0 ? (i64)want : -rattle_linux_errno(errno);
    }
    case 291: return -38; /* statx -> caller falls back to newfstatat */
    default: return -38;
    }
}

#ifndef RATTLE_LIBRARY
static void rattle_find_input_bounds(int count, char **arguments, char **variables) {
    char **end = variables;
    while (*end) end++;
    const char *strings_end = count ? arguments[0] : (const char *)0;
    for (char **p = arguments; p < end; p++) {
        if (*p == 0) continue;
        const char *s = *p;
        while (*s) s++;
        if (s + 1 > strings_end) strings_end = s + 1;
    }
    rattle_input_bounds[0] = count ? (u64)(uintptr_t)arguments[0] : (u64)(uintptr_t)strings_end;
    rattle_input_bounds[1] = *variables ? (u64)(uintptr_t)*variables : (u64)(uintptr_t)strings_end;
    rattle_input_bounds[2] = (u64)(uintptr_t)strings_end;
    rattle_input_bounds[3] = (u64)(uintptr_t)arguments;
    rattle_input_bounds[4] = (u64)(uintptr_t)variables;
    rattle_input_bounds[5] = (u64)(uintptr_t)(end + 1);
}

int main(int count, char **arguments, char **variables) {
    rattle_find_input_bounds(count, arguments, variables);
    signal(SIGPIPE, SIG_IGN);
    rattle_thread_locals();
    u8 status = rattle_main_function();
    exit(status);
}
#endif
#else
#define RATTLE_HOSTED
#include "runtime.c"

typedef u64 pthread_handle;
typedef u32 pthread_key;
typedef int pthread_once_flag;

union pthread_attributes {
    u64 words[8];
    long double alignment;
};

int pthread_attr_init(union pthread_attributes *attributes);
int pthread_attr_destroy(union pthread_attributes *attributes);
int pthread_attr_setstacksize(union pthread_attributes *attributes, u64 size);
int pthread_attr_setguardsize(union pthread_attributes *attributes, u64 size);
int pthread_attr_setdetachstate(union pthread_attributes *attributes, int state);
int pthread_create(pthread_handle *thread, const union pthread_attributes *attributes, void *(*entry)(void *), void *argument);
int pthread_join(pthread_handle thread, void **result);
int pthread_key_create(pthread_key *key, void (*destructor)(void *));
int pthread_setspecific(pthread_key key, const void *value);
int pthread_once(pthread_once_flag *flag, void (*routine)(void));
void *malloc(u64 size);
void free(void *pointer);
void (*signal(int number, void (*handler)(int)))(int);
__attribute__((noreturn)) void exit(int status);

enum {
    HOSTED_SELF_SLOT = 0, HOSTED_SIGPIPE = 13, PTHREAD_DETACHED = 1, HOSTED_GUARD_BYTES = 64 << 10,
    HOSTED_STACK_BYTES = 16 << 20, HOSTED_LEAST_STACK_BYTES = 1 << 16,
};

static __thread u64 *thread_block __attribute__((tls_model("initial-exec")));
static pthread_key block_key;
static pthread_once_flag block_key_made;

static void free_block(void *block) {
    rattle_unmap_pages(block, rattle_thread_local_size);
}

static void make_block_key(void) {
    if (pthread_key_create(&block_key, free_block) != 0) rattle_resource_abort();
}

u64 *rattle_thread_locals(void) {
    u64 *block = thread_block;
    if (block) return block;
    block = rattle_map_pages(rattle_thread_local_size);
    if (!block) rattle_resource_abort();
    block[HOSTED_SELF_SLOT] = (u64)block;
    pthread_once(&block_key_made, make_block_key);
    if (pthread_setspecific(block_key, block) != 0) rattle_resource_abort();
    thread_block = block;
    return block;
}

static int thread_attributes(union pthread_attributes *attributes, u64 stack_size, int detached) {
    if (stack_size < HOSTED_LEAST_STACK_BYTES) stack_size = HOSTED_STACK_BYTES;
    stack_size = (stack_size + 4095) & ~4095UL;
    if (pthread_attr_init(attributes) != 0) return 0;
    if (pthread_attr_setstacksize(attributes, stack_size) != 0 || pthread_attr_setguardsize(attributes, HOSTED_GUARD_BYTES) != 0
        || (detached && pthread_attr_setdetachstate(attributes, PTHREAD_DETACHED) != 0)) {
        pthread_attr_destroy(attributes);
        return 0;
    }
    return 1;
}

struct hosted_start {
    void (*entry)(void *);
    void *argument;
};

static void *run_spawned(void *given) {
    struct hosted_start start = *(struct hosted_start *)given;
    free(given);
    start.entry(start.argument);
    return 0;
}

_Bool rattle_spawn(void (*entry)(void *), void *argument, u64 stack_size) {
    struct hosted_start *start = malloc(sizeof *start);
    if (!start) return 0;
    start->entry = entry;
    start->argument = argument;
    union pthread_attributes attributes;
    if (!thread_attributes(&attributes, stack_size, 1)) {
        free(start);
        return 0;
    }
    pthread_handle thread;
    int failed = pthread_create(&thread, &attributes, run_spawned, start);
    pthread_attr_destroy(&attributes);
    if (failed) {
        free(start);
        return 0;
    }
    return 1;
}

i64 rattle_hosted_exit_group(i64 status, i64 b, i64 c, i64 d, i64 e, i64 f) {
    exit((int)(status & 0xff));
}

/* A library (RATTLE_LIBRARY) has no main: the code that links it starts it, from its own threads. */
#ifndef RATTLE_LIBRARY
static void *run_main(void *status) {
    *(u8 *)status = rattle_main_function();
    return 0;
}

static void find_input_bounds(int count, char **arguments, char **variables) {
    char **end = variables;
    while (*end) end++;
    const char *strings_end = count ? arguments[0] : (const char *)0;
    for (char **p = arguments; p < end; p++) {
        if (*p == 0) continue;
        const char *s = *p;
        while (*s) s++;
        if (s + 1 > strings_end) strings_end = s + 1;
    }
    rattle_input_bounds[0] = count ? (u64)arguments[0] : (u64)strings_end;
    rattle_input_bounds[1] = *variables ? (u64)*variables : (u64)strings_end;
    rattle_input_bounds[2] = (u64)strings_end;
    rattle_input_bounds[3] = (u64)arguments;
    rattle_input_bounds[4] = (u64)variables;
    rattle_input_bounds[5] = (u64)(end + 1);
}

int main(int count, char **arguments, char **variables) {
    find_input_bounds(count, arguments, variables);
    signal(HOSTED_SIGPIPE, (void (*)(int))1);
    union pthread_attributes attributes;
    if (!thread_attributes(&attributes, HOSTED_STACK_BYTES, 0)) rattle_resource_abort();
    u8 status = 0;
    pthread_handle thread;
    int failed = pthread_create(&thread, &attributes, run_main, &status);
    pthread_attr_destroy(&attributes);
    if (failed || pthread_join(thread, 0) != 0) rattle_resource_abort();
    exit(status);
}
#endif

#ifdef RATTLE_UNWINDS
#include "unwind.c"
#endif
#endif
