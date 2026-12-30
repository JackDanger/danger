typedef unsigned long u64;
typedef long i64;
typedef unsigned int u32;
typedef unsigned char u8;

extern const u64 rattle_thread_local_size;
extern u8 (*const rattle_main_function)(void);

u64 rattle_input_bounds[6];
u64 rattle_input_bytes[1];
u64 rattle_input_pointers[1];

#if defined(__x86_64__)
enum {
    SYS_write = 1, SYS_mmap = 9, SYS_mprotect = 10, SYS_munmap = 11, SYS_rt_sigaction = 13,
    SYS_mremap = 25, SYS_sched_yield = 24, SYS_clone = 56, SYS_exit = 60, SYS_sigaltstack = 131,
    SYS_arch_prctl = 158, SYS_futex = 202, SYS_exit_group = 231, SYS_rt_sigprocmask = 14,
    SYS_madvise = 28, SYS_getpid = 39, SYS_gettid = 186, SYS_tgkill = 234,
};
#elif defined(__aarch64__) || defined(__riscv)
enum {
    SYS_write = 64, SYS_mmap = 222, SYS_mprotect = 226, SYS_munmap = 215, SYS_rt_sigaction = 134,
    SYS_mremap = 216, SYS_sched_yield = 124, SYS_clone = 220, SYS_exit = 93, SYS_sigaltstack = 132,
    SYS_futex = 98, SYS_exit_group = 94, SYS_rt_sigprocmask = 135, SYS_madvise = 233,
    SYS_getpid = 172, SYS_gettid = 178, SYS_tgkill = 131,
};
#endif

enum { SYS_RATTLE_SET_FTZ = 0x7fff0001 };

u64 rattle_set_flush_to_zero(u64 enable) {
#if defined(__x86_64__)
    u32 old_mxcsr = 0;
    __asm__ volatile("stmxcsr %0" : "=m"(old_mxcsr));
    u32 new_mxcsr = enable ? (old_mxcsr | 0x8040u) : (old_mxcsr & ~0x8040u);
    __asm__ volatile("ldmxcsr %0" : : "m"(new_mxcsr));
    return (u64)old_mxcsr;
#elif defined(__aarch64__)
    u64 old_fpcr = 0;
    __asm__ volatile("mrs %0, fpcr" : "=r"(old_fpcr));
    u64 new_fpcr = enable ? (old_fpcr | (1ul << 24)) : (old_fpcr & ~(1ul << 24));
    __asm__ volatile("msr fpcr, %0" : : "r"(new_fpcr));
    return old_fpcr;
#else
    (void)enable;
    return 0;
#endif
}

u32 rattle_enable_flush_to_zero(void) {
    return (u32)rattle_set_flush_to_zero(1);
}

u32 rattle_disable_flush_to_zero(void) {
    return (u32)rattle_set_flush_to_zero(0);
}

i64 rattle_system_call(i64 number, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) {
    if (__builtin_expect(number == SYS_RATTLE_SET_FTZ, 0)) {
        return (i64)rattle_set_flush_to_zero((u64)a);
    }
#if defined(__x86_64__)
    i64 result;
    register i64 r10 __asm__("r10") = d;
    register i64 r8 __asm__("r8") = e;
    register i64 r9 __asm__("r9") = f;
    __asm__ volatile("syscall"
                     : "=a"(result)
                     : "a"(number), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                     : "rcx", "r11", "memory");
    return result;
#elif defined(__aarch64__)
    register i64 x8 __asm__("x8") = number;
    register i64 x0 __asm__("x0") = a;
    register i64 x1 __asm__("x1") = b;
    register i64 x2 __asm__("x2") = c;
    register i64 x3 __asm__("x3") = d;
    register i64 x4 __asm__("x4") = e;
    register i64 x5 __asm__("x5") = f;
    __asm__ volatile("svc 0"
                     : "+r"(x0)
                     : "r"(x8), "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5)
                     : "memory");
    return x0;
#elif defined(__riscv)
    register i64 a7 __asm__("a7") = number;
    register i64 a0 __asm__("a0") = a;
    register i64 a1 __asm__("a1") = b;
    register i64 a2 __asm__("a2") = c;
    register i64 a3 __asm__("a3") = d;
    register i64 a4 __asm__("a4") = e;
    register i64 a5 __asm__("a5") = f;
    __asm__ volatile("ecall"
                     : "+r"(a0)
                     : "r"(a7), "r"(a1), "r"(a2), "r"(a3), "r"(a4), "r"(a5)
                     : "memory");
    return a0;
#endif
}

static i64 call6(i64 number, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) {
    return rattle_system_call(number, a, b, c, d, e, f);
}

#ifdef RATTLE_HOSTED
__attribute__((noreturn)) void abort(void);
#endif

__attribute__((noreturn)) void rattle_user_abort(void) {
#if defined(RATTLE_HOSTED)
    abort();
#elif defined(__x86_64__)
    __asm__ volatile("ud2");
#elif defined(__aarch64__)
    __asm__ volatile("udf #0");
#elif defined(__riscv)
    __asm__ volatile("unimp");
#endif
    __builtin_unreachable();
}

__attribute__((noreturn)) static void trap(void) {
#if defined(__x86_64__)
    __asm__ volatile("int3; ud2");
#elif defined(__aarch64__)
    __asm__ volatile("brk #0; udf #0");
#elif defined(__riscv)
    __asm__ volatile("ebreak; unimp");
#endif
    __builtin_unreachable();
}

__attribute__((noreturn)) void rattle_resource_abort(void) {
    static const char message[] = "the program ran out of memory, or used a type that is too large\n";
    call6(SYS_write, 2, (i64)message, sizeof message - 1, 0, 0, 0);
    trap();
}

__attribute__((noreturn)) static void end_out_of_stack(void) {
    static const char message[] =
        "the program ran out of stack. Look for recursion that does not end, or do the work in a thread with a larger `stack_size`\n";
    call6(SYS_write, 2, (i64)message, sizeof message - 1, 0, 0, 0);
    trap();
}

__attribute__((noreturn)) void rattle_unsupported(void) {
    static const char message[] = "mir-llvm: the program reached a function that the LLVM back end does not compile yet\n";
    call6(SYS_write, 2, (i64)message, sizeof message - 1, 0, 0, 0);
    call6(SYS_exit_group, 125, 0, 0, 0, 0, 0);
    __builtin_unreachable();
}

typedef u64 __attribute__((may_alias, aligned(1))) unaligned_word;

static u64 load_word(const u8 *at) {
    return *(const unaligned_word *)at;
}

static void store_word(u8 *at, u64 word) {
    *(unaligned_word *)at = word;
}

#if defined(__aarch64__) || defined(__riscv)
enum {
    SYS_mknodat = 33, SYS_mkdirat = 34, SYS_unlinkat = 35, SYS_symlinkat = 36, SYS_linkat = 37,
    SYS_eventfd2 = 19, SYS_epoll_create1 = 20, SYS_epoll_pwait = 22, SYS_dup3 = 24, SYS_fcntl = 25,
    SYS_inotify_init1 = 26, SYS_faccessat = 48, SYS_fchmodat = 53, SYS_fchownat = 54, SYS_openat = 56,
    SYS_pipe2 = 59, SYS_getdents64 = 61, SYS_pselect6 = 72, SYS_ppoll = 73, SYS_readlinkat = 78,
    SYS_newfstatat = 79, SYS_fstat = 80, SYS_utimensat = 88, SYS_clock_gettime = 113,
    SYS_getpgid = 155, SYS_renameat2 = 276, SYS_epoll_ctl = 21, SYS_mq_open = 180, SYS_semctl = 191,
    SYS_openat2 = 437, SYS_epoll_pwait2 = 441,
};

#if defined(__riscv)
static u64 open_flags_from_x86(u64 flags) {
    return flags;
}

static u64 open_flags_as_x86(u64 flags) {
    return flags;
}
#else
enum {
    X86_DIRECT = 040000, X86_LARGEFILE = 0100000, X86_DIRECTORY = 0200000, X86_NOFOLLOW = 0400000,
    GENERIC_DIRECTORY = 040000, GENERIC_NOFOLLOW = 0100000, GENERIC_DIRECT = 0200000, GENERIC_LARGEFILE = 0400000,
    MOVED_OPEN_FLAGS = 0740000,
};

static u64 open_flags_from_x86(u64 flags) {
    u64 moved = flags & ~(u64)MOVED_OPEN_FLAGS;
    if (flags & X86_DIRECT) moved |= GENERIC_DIRECT;
    if (flags & X86_LARGEFILE) moved |= GENERIC_LARGEFILE;
    if (flags & X86_DIRECTORY) moved |= GENERIC_DIRECTORY;
    if (flags & X86_NOFOLLOW) moved |= GENERIC_NOFOLLOW;
    return moved;
}

static u64 open_flags_as_x86(u64 flags) {
    u64 moved = flags & ~(u64)MOVED_OPEN_FLAGS;
    if (flags & GENERIC_DIRECT) moved |= X86_DIRECT;
    if (flags & GENERIC_LARGEFILE) moved |= X86_LARGEFILE;
    if (flags & GENERIC_DIRECTORY) moved |= X86_DIRECTORY;
    if (flags & GENERIC_NOFOLLOW) moved |= X86_NOFOLLOW;
    return moved;
}
#endif

enum {
    AT_FDCWD = -100, AT_SYMLINK_NOFOLLOW = 0x100, AT_REMOVEDIR = 0x200, AT_EMPTY_PATH = 0x1000,
    F_GETFD = 1, F_GETFL = 3, SIGCHLD = 17, E2BIG = 7, EINVAL = 22, OPEN_HOW_LEAST_BYTES = 24, OPEN_HOW_MOST_BYTES = 64,
    X86_EVENT_BYTES = 12, EVENT_BYTES = 16, EVENT_BATCH = 128, IPC_PERMISSION_BYTES = 48, X86_SEMAPHORE_SET_BYTES = 104,
    SEMAPHORE_SET_BYTES = 88, SIGNAL_SET_BYTES = 8, X86_STATUS_BYTES = 144, STATUS_BYTES = 128,
};

typedef u32 __attribute__((may_alias, aligned(1))) unaligned_half;

static u32 load_half(const u8 *at) {
    return *(const unaligned_half *)at;
}

static void store_half(u8 *at, u32 half) {
    *(unaligned_half *)at = half;
}

static i64 as_int(i64 narrow) {
    return (int)(u32)narrow;
}

static i64 status_as_x86(i64 result, const u8 *generic, u8 *x86) {
    if (result < 0) {
        return result;
    }
    store_word(x86 + 0, load_word(generic + 0));
    store_word(x86 + 8, load_word(generic + 8));
    store_word(x86 + 16, load_half(generic + 20));
    store_half(x86 + 24, load_half(generic + 16));
    store_half(x86 + 28, load_half(generic + 24));
    store_half(x86 + 32, load_half(generic + 28));
    store_half(x86 + 36, 0);
    store_word(x86 + 40, load_word(generic + 32));
    store_word(x86 + 48, load_word(generic + 48));
    store_word(x86 + 56, (u64)(i64)(int)load_half(generic + 56));
    for (u64 at = 64; at < 120; at += 8) {
        store_word(x86 + at, load_word(generic + at));
    }
    for (u64 at = 120; at < X86_STATUS_BYTES; at += 8) {
        store_word(x86 + at, 0);
    }
    return result;
}

static i64 status_at(i64 directory, i64 path, i64 buffer, i64 flags) {
    u8 generic[STATUS_BYTES];
    i64 result = call6(SYS_newfstatat, directory, path, (i64)generic, flags, 0, 0);
    return status_as_x86(result, generic, (u8 *)buffer);
}

i64 rattle_aarch64_fstat(i64 fd, i64 buffer, i64 c, i64 d, i64 e, i64 f) {
    u8 generic[STATUS_BYTES];
    i64 result = call6(SYS_fstat, as_int(fd), (i64)generic, 0, 0, 0, 0);
    return status_as_x86(result, generic, (u8 *)buffer);
}

i64 rattle_aarch64_newfstatat(i64 directory, i64 path, i64 buffer, i64 flags, i64 e, i64 f) {
    return status_at(as_int(directory), path, buffer, flags);
}

i64 rattle_aarch64_stat(i64 path, i64 buffer, i64 c, i64 d, i64 e, i64 f) {
    return status_at(AT_FDCWD, path, buffer, 0);
}

i64 rattle_aarch64_lstat(i64 path, i64 buffer, i64 c, i64 d, i64 e, i64 f) {
    return status_at(AT_FDCWD, path, buffer, AT_SYMLINK_NOFOLLOW);
}

i64 rattle_aarch64_fork(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) {
    return call6(SYS_clone, SIGCHLD, 0, 0, 0, 0, 0);
}

i64 rattle_aarch64_open(i64 path, i64 flags, i64 mode, i64 d, i64 e, i64 f) {
    return call6(SYS_openat, AT_FDCWD, path, (i64)open_flags_from_x86((u32)flags), mode, 0, 0);
}

i64 rattle_aarch64_openat(i64 directory, i64 path, i64 flags, i64 mode, i64 e, i64 f) {
    return call6(SYS_openat, as_int(directory), path, (i64)open_flags_from_x86((u32)flags), mode, 0, 0);
}

i64 rattle_aarch64_openat_raw(i64 directory, i64 path, i64 flags, i64 mode, i64 e, i64 f) {
    return rattle_aarch64_openat(directory, path, flags, mode, e, f);
}

i64 rattle_aarch64_openat2(i64 directory, i64 path, i64 how, i64 size, i64 e, i64 f) {
    if ((u64)size < OPEN_HOW_LEAST_BYTES) return -EINVAL;
    if ((u64)size > OPEN_HOW_MOST_BYTES) return -E2BIG;
    u8 copy[OPEN_HOW_MOST_BYTES];
    const u8 *given = (const u8 *)how;
    for (u64 at = 0; at < (u64)size; at++) copy[at] = given[at];
    store_word(copy, open_flags_from_x86(load_word(copy)));
    return call6(SYS_openat2, as_int(directory), path, (i64)copy, size, 0, 0);
}

i64 rattle_aarch64_pipe2(i64 fds, i64 flags, i64 c, i64 d, i64 e, i64 f) {
    return call6(SYS_pipe2, fds, (i64)open_flags_from_x86((u32)flags), 0, 0, 0, 0);
}

i64 rattle_aarch64_mq_open(i64 name, i64 flags, i64 mode, i64 attributes, i64 e, i64 f) {
    return call6(SYS_mq_open, name, (i64)open_flags_from_x86((u32)flags), mode, attributes, 0, 0);
}

i64 rattle_aarch64_fcntl_getfl(i64 fd, i64 command, i64 c, i64 d, i64 e, i64 f) {
    i64 result = call6(SYS_fcntl, as_int(fd), F_GETFL, 0, 0, 0, 0);
    return result < 0 ? result : (i64)open_flags_as_x86((u64)result);
}

i64 rattle_aarch64_semctl_stat(i64 id, i64 number, i64 command, i64 buffer, i64 e, i64 f) {
    u8 generic[SEMAPHORE_SET_BYTES];
    i64 result = call6(SYS_semctl, as_int(id), as_int(number), as_int(command), (i64)generic, 0, 0);
    if (result < 0) {
        return result;
    }
    u8 *x86 = (u8 *)buffer;
    for (u64 at = 0; at < IPC_PERMISSION_BYTES; at += 8) {
        store_word(x86 + at, load_word(generic + at));
    }
    store_word(x86 + 48, load_word(generic + 48));
    store_word(x86 + 56, 0);
    store_word(x86 + 64, load_word(generic + 56));
    store_word(x86 + 72, 0);
    for (u64 at = 64; at < SEMAPHORE_SET_BYTES; at += 8) {
        store_word(x86 + at + 16, load_word(generic + at));
    }
    return result;
}

i64 rattle_aarch64_dup2(i64 from, i64 to, i64 c, i64 d, i64 e, i64 f) {
    if (as_int(from) == as_int(to)) {
        i64 result = call6(SYS_fcntl, as_int(from), F_GETFD, 0, 0, 0, 0);
        return result < 0 ? result : as_int(from);
    }
    return call6(SYS_dup3, as_int(from), as_int(to), 0, 0, 0, 0);
}

i64 rattle_aarch64_access(i64 path, i64 mode, i64 c, i64 d, i64 e, i64 f) {
    return call6(SYS_faccessat, AT_FDCWD, path, mode, 0, 0, 0);
}

i64 rattle_aarch64_readlink(i64 path, i64 buffer, i64 size, i64 d, i64 e, i64 f) {
    return call6(SYS_readlinkat, AT_FDCWD, path, buffer, size, 0, 0);
}

i64 rattle_aarch64_getdents(i64 fd, i64 buffer, i64 count, i64 d, i64 e, i64 f) {
    i64 result = call6(SYS_getdents64, as_int(fd), buffer, count, 0, 0, 0);
    u8 *records = (u8 *)buffer;
    for (i64 at = 0; at < result;) {
        u8 *record = records + at;
        u32 length = (u32)record[16] | (u32)record[17] << 8;
        u8 type = record[18];
        for (u32 place = 19; place < length; place++) {
            record[place - 1] = record[place];
        }
        record[length - 1] = type;
        at += length;
    }
    return result;
}

i64 rattle_aarch64_rename(i64 from, i64 to, i64 c, i64 d, i64 e, i64 f) {
    return call6(SYS_renameat2, AT_FDCWD, from, AT_FDCWD, to, 0, 0);
}

i64 rattle_aarch64_unlink(i64 path, i64 b, i64 c, i64 d, i64 e, i64 f) {
    return call6(SYS_unlinkat, AT_FDCWD, path, 0, 0, 0, 0);
}

i64 rattle_aarch64_mkdir(i64 path, i64 mode, i64 c, i64 d, i64 e, i64 f) {
    return call6(SYS_mkdirat, AT_FDCWD, path, mode, 0, 0, 0);
}

i64 rattle_aarch64_rmdir(i64 path, i64 b, i64 c, i64 d, i64 e, i64 f) {
    return call6(SYS_unlinkat, AT_FDCWD, path, AT_REMOVEDIR, 0, 0, 0);
}

i64 rattle_aarch64_link(i64 from, i64 to, i64 c, i64 d, i64 e, i64 f) {
    return call6(SYS_linkat, AT_FDCWD, from, AT_FDCWD, to, 0, 0);
}

i64 rattle_aarch64_symlink(i64 target, i64 path, i64 c, i64 d, i64 e, i64 f) {
    return call6(SYS_symlinkat, target, AT_FDCWD, path, 0, 0, 0);
}

i64 rattle_aarch64_mknod(i64 path, i64 mode, i64 device, i64 d, i64 e, i64 f) {
    return call6(SYS_mknodat, AT_FDCWD, path, mode, device, 0, 0);
}

i64 rattle_aarch64_chmod(i64 path, i64 mode, i64 c, i64 d, i64 e, i64 f) {
    return call6(SYS_fchmodat, AT_FDCWD, path, mode, 0, 0, 0);
}

i64 rattle_aarch64_chown(i64 path, i64 user, i64 group, i64 d, i64 e, i64 f) {
    return call6(SYS_fchownat, AT_FDCWD, path, as_int(user), as_int(group), 0, 0);
}

i64 rattle_aarch64_lchown(i64 path, i64 user, i64 group, i64 d, i64 e, i64 f) {
    return call6(SYS_fchownat, AT_FDCWD, path, as_int(user), as_int(group), AT_SYMLINK_NOFOLLOW, 0);
}

i64 rattle_aarch64_utime(i64 path, i64 times, i64 c, i64 d, i64 e, i64 f) {
    if (times == 0) {
        return call6(SYS_utimensat, AT_FDCWD, path, 0, 0, 0, 0);
    }
    const u8 *given = (const u8 *)times;
    i64 stamps[4] = {(i64)load_word(given), 0, (i64)load_word(given + 8), 0};
    return call6(SYS_utimensat, AT_FDCWD, path, (i64)stamps, 0, 0, 0);
}

static i64 times_at(i64 directory, i64 path, i64 times) {
    if (times == 0) {
        return call6(SYS_utimensat, directory, path, 0, 0, 0, 0);
    }
    const u8 *given = (const u8 *)times;
    i64 stamps[4];
    for (int which = 0; which < 2; which++) {
        i64 micros = (i64)load_word(given + 16 * which + 8);
        if (micros < 0 || micros >= 1000000) {
            return -EINVAL;
        }
        stamps[2 * which] = (i64)load_word(given + 16 * which);
        stamps[2 * which + 1] = micros * 1000;
    }
    return call6(SYS_utimensat, directory, path, (i64)stamps, 0, 0, 0);
}

i64 rattle_aarch64_utimes(i64 path, i64 times, i64 c, i64 d, i64 e, i64 f) {
    return times_at(AT_FDCWD, path, times);
}

i64 rattle_aarch64_futimesat(i64 directory, i64 path, i64 times, i64 d, i64 e, i64 f) {
    return times_at(as_int(directory), path, times);
}

i64 rattle_aarch64_pipe(i64 fds, i64 b, i64 c, i64 d, i64 e, i64 f) {
    return call6(SYS_pipe2, fds, 0, 0, 0, 0, 0);
}

i64 rattle_aarch64_eventfd(i64 count, i64 b, i64 c, i64 d, i64 e, i64 f) {
    return call6(SYS_eventfd2, count, 0, 0, 0, 0, 0);
}

i64 rattle_aarch64_epoll_create(i64 size, i64 b, i64 c, i64 d, i64 e, i64 f) {
    if (as_int(size) <= 0) {
        return -EINVAL;
    }
    return call6(SYS_epoll_create1, 0, 0, 0, 0, 0, 0);
}

i64 rattle_aarch64_inotify_init(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) {
    return call6(SYS_inotify_init1, 0, 0, 0, 0, 0, 0);
}

static i64 wait_for_events(i64 number, i64 epoll, i64 events, i64 most, i64 timeout) {
    i64 count = as_int(most);
    if (count <= 0) {
        return call6(number, as_int(epoll), events, count, timeout, 0, SIGNAL_SET_BYTES);
    }
    if (count > EVENT_BATCH) count = EVENT_BATCH;
    u8 wide[EVENT_BATCH * EVENT_BYTES];
    i64 result = call6(number, as_int(epoll), (i64)wide, count, timeout, 0, SIGNAL_SET_BYTES);
    u8 *packed = (u8 *)events;
    for (i64 event = 0; event < result; event++) {
        store_half(packed + X86_EVENT_BYTES * event, load_half(wide + EVENT_BYTES * event));
        store_word(packed + X86_EVENT_BYTES * event + 4, load_word(wide + EVENT_BYTES * event + 8));
    }
    return result;
}

i64 rattle_aarch64_epoll_wait(i64 epoll, i64 events, i64 most, i64 timeout, i64 e, i64 f) {
    return wait_for_events(SYS_epoll_pwait, epoll, events, most, as_int(timeout));
}

i64 rattle_aarch64_epoll_pwait(i64 epoll, i64 events, i64 most, i64 timeout, i64 mask, i64 f) {
    return wait_for_events(SYS_epoll_pwait, epoll, events, most, as_int(timeout));
}

i64 rattle_aarch64_epoll_pwait2(i64 epoll, i64 events, i64 most, i64 timeout, i64 mask, i64 f) {
    return wait_for_events(SYS_epoll_pwait2, epoll, events, most, timeout);
}

static i64 control_events(i64 epoll, i64 operation, i64 fd, i64 event) {
    if (event == 0) {
        return call6(SYS_epoll_ctl, as_int(epoll), as_int(operation), as_int(fd), 0, 0, 0);
    }
    const u8 *packed = (const u8 *)event;
    u8 wide[EVENT_BYTES];
    store_half(wide, load_half(packed));
    store_half(wide + 4, 0);
    store_word(wide + 8, load_word(packed + 4));
    return call6(SYS_epoll_ctl, as_int(epoll), as_int(operation), as_int(fd), (i64)wide, 0, 0);
}

i64 rattle_aarch64_epoll_ctl_add(i64 epoll, i64 operation, i64 fd, i64 event, i64 e, i64 f) {
    return control_events(epoll, operation, fd, event);
}

i64 rattle_aarch64_epoll_ctl_mod(i64 epoll, i64 operation, i64 fd, i64 event, i64 e, i64 f) {
    return control_events(epoll, operation, fd, event);
}

i64 rattle_aarch64_time(i64 into, i64 b, i64 c, i64 d, i64 e, i64 f) {
    i64 now[2];
    i64 result = call6(SYS_clock_gettime, 0, (i64)now, 0, 0, 0, 0);
    if (result < 0) {
        return result;
    }
    if (into != 0) {
        store_word((u8 *)into, (u64)now[0]);
    }
    return now[0];
}

i64 rattle_aarch64_getpgrp(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) {
    return call6(SYS_getpgid, 0, 0, 0, 0, 0, 0);
}

i64 rattle_aarch64_poll(i64 fds, i64 count, i64 timeout, i64 d, i64 e, i64 f) {
    i64 millis = as_int(timeout);
    if (millis < 0) {
        return call6(SYS_ppoll, fds, count, 0, 0, SIGNAL_SET_BYTES, 0);
    }
    i64 wait[2] = {millis / 1000, millis % 1000 * 1000000};
    return call6(SYS_ppoll, fds, count, (i64)wait, 0, SIGNAL_SET_BYTES, 0);
}

i64 rattle_aarch64_select(i64 count, i64 reads, i64 writes, i64 errors, i64 timeout, i64 f) {
    if (timeout == 0) {
        return call6(SYS_pselect6, as_int(count), reads, writes, errors, 0, 0);
    }
    u8 *given = (u8 *)timeout;
    i64 seconds = (i64)load_word(given), micros = (i64)load_word(given + 8);
    if (seconds < 0 || micros < 0) {
        return -EINVAL;
    }
    i64 wait[2] = {seconds + micros / 1000000, micros % 1000000 * 1000};
    i64 result = call6(SYS_pselect6, as_int(count), reads, writes, errors, (i64)wait, 0);
    store_word(given, (u64)wait[0]);
    store_word(given + 8, (u64)(wait[1] / 1000));
    return result;
}
#endif

#if defined(__riscv)
i64 rattle_riscv64_renameat(i64 from, i64 old, i64 to, i64 new, i64 e, i64 f) {
    return call6(SYS_renameat2, as_int(from), old, as_int(to), new, 0, 0);
}

i64 rattle_riscv64_rt_sigaction(i64 number, i64 action, i64 old, i64 size, i64 e, i64 f) {
    enum { X86_HANDLER = 0, X86_FLAGS = 8, X86_MASK = 24, RESTORER = 0x04000000 };
    u64 given[3], was[3];
    if (action != 0) {
        const u8 *x86 = (const u8 *)action;
        given[0] = load_word(x86 + X86_HANDLER);
        given[1] = load_word(x86 + X86_FLAGS) & ~(u64)RESTORER;
        given[2] = load_word(x86 + X86_MASK);
    }
    i64 result = call6(SYS_rt_sigaction, as_int(number), action ? (i64)given : 0, old ? (i64)was : 0, size, 0, 0);
    if (result == 0 && old != 0) {
        u8 *x86 = (u8 *)old;
        store_word(x86 + X86_HANDLER, was[0]);
        store_word(x86 + X86_FLAGS, was[1]);
        store_word(x86 + X86_FLAGS + 8, 0);
        store_word(x86 + X86_MASK, was[2]);
    }
    return result;
}
#endif

#ifndef RATTLE_HOSTED
void *memcpy(void *to, const void *from, u64 count) {
    u8 *t = to;
    const u8 *f = from;
    u64 i = 0;
    for (; i + 8 <= count; i += 8) store_word(t + i, load_word(f + i));
    for (; i < count; i++) t[i] = f[i];
    return to;
}

void *memmove(void *to, const void *from, u64 count) {
    u8 *t = to;
    const u8 *f = from;
    if (t < f) {
        u64 i = 0;
        for (; i + 8 <= count; i += 8) store_word(t + i, load_word(f + i));
        for (; i < count; i++) t[i] = f[i];
    } else {
        u64 i = count;
        for (; i >= 8; i -= 8) store_word(t + i - 8, load_word(f + i - 8));
        for (; i > 0; i--) t[i - 1] = f[i - 1];
    }
    return to;
}

void *memset(void *to, int byte, u64 count) {
    u8 *t = to;
    u64 word = (u8)byte * 0x0101010101010101ul;
    u64 i = 0;
    for (; i + 8 <= count; i += 8) store_word(t + i, word);
    for (; i < count; i++) t[i] = (u8)byte;
    return to;
}

int memcmp(const void *left, const void *right, u64 count) {
    const u8 *l = left, *r = right;
    u64 i = 0;
    for (; i + 8 <= count; i += 8) {
        u64 a = load_word(l + i), b = load_word(r + i);
        if (a != b) {
            a = __builtin_bswap64(a);
            b = __builtin_bswap64(b);
            return a < b ? -1 : 1;
        }
    }
    for (; i < count; i++) {
        if (l[i] != r[i]) return l[i] < r[i] ? -1 : 1;
    }
    return 0;
}

int bcmp(const void *left, const void *right, u64 count) {
    const u8 *l = left, *r = right;
    u64 i = 0;
    for (; i + 8 <= count; i += 8) {
        if (load_word(l + i) != load_word(r + i)) return 1;
    }
    for (; i < count; i++) {
        if (l[i] != r[i]) return 1;
    }
    return 0;
}

#endif

enum { PROT_READ_WRITE = 3, MAP_PRIVATE_ANONYMOUS = 0x22, MAP_STACK_FLAGS = 0x20022, MREMAP_MAYMOVE = 1 };

void *rattle_map_pages(u64 size) {
    i64 result = call6(SYS_mmap, 0, (i64)size, PROT_READ_WRITE, MAP_PRIVATE_ANONYMOUS, -1, 0);
    return result < 0 && result > -4096 ? 0 : (void *)result;
}

void rattle_unmap_pages(void *pointer, u64 size) {
    call6(SYS_munmap, (i64)pointer, (i64)size, 0, 0, 0, 0);
}

void *rattle_remap_pages(void *pointer, u64 old_size, u64 new_size) {
    if (old_size == 0 || old_size > new_size) return 0;
    i64 result = call6(SYS_mremap, (i64)pointer, (i64)old_size, (i64)new_size, MREMAP_MAYMOVE, 0, 0);
    return result < 0 && result > -4096 ? 0 : (void *)result;
}

enum { PROT_READ = 1, MAP_PRIVATE = 2, SIG_UNBLOCK = 1 };

void *rattle_map_file(u64 descriptor, u64 offset, u64 size) {
    if (size == 0) return 0;
    i64 result = call6(SYS_mmap, 0, (i64)size, PROT_READ, MAP_PRIVATE, (i64)descriptor, (i64)offset);
    return result < 0 && result > -4096 ? 0 : (void *)result;
}

void rattle_advise_file(void *pointer, u64 size, u64 advice) {
    call6(SYS_madvise, (i64)pointer, (i64)size, (i64)advice, 0, 0, 0);
}

i64 rattle_end_by_signal(u64 signal) {
    signal &= 0xff;
    u64 set = (u64)1 << (signal - 1);
    call6(SYS_rt_sigprocmask, SIG_UNBLOCK, (i64)&set, 0, 8, 0, 0);
    i64 process = call6(SYS_getpid, 0, 0, 0, 0, 0, 0);
    i64 thread = call6(SYS_gettid, 0, 0, 0, 0, 0, 0);
    call6(SYS_tgkill, process, thread, (i64)signal, 0, 0, 0);
    for (;;) call6(SYS_exit_group, (i64)(128 + signal), 0, 0, 0, 0, 0);
}

#if defined(__APPLE__)
extern int *__error(void);
i64 rattle_last_os_error(void) {
    return (i64)(*__error());
}
#else
extern int *__errno_location(void) __attribute__((weak));
i64 rattle_last_os_error(void) {
    return __errno_location ? (i64)(*__errno_location()) : 0;
}
#endif

enum { FUTEX_WAIT_PRIVATE = 128, FUTEX_WAKE_PRIVATE = 129 };

struct timespec_ {
    i64 seconds;
    i64 nanoseconds;
};

void rattle_wait(u32 *word, u32 expected, i64 timeout) {
    if (timeout == 0) {
        call6(SYS_sched_yield, 0, 0, 0, 0, 0, 0);
        return;
    }
    struct timespec_ limit = {timeout / 1000000000, timeout % 1000000000};
    call6(SYS_futex, (i64)word, FUTEX_WAIT_PRIVATE, expected, timeout < 0 ? 0 : (i64)&limit, 0, 0);
}

void rattle_wake(u32 *word, int count) {
    call6(SYS_futex, (i64)word, FUTEX_WAKE_PRIVATE, count < 0 ? 0x7fffffff : count, 0, 0, 0);
}

#ifndef RATTLE_HOSTED
enum { SELF_SLOT, GUARD_LOW_SLOT, GUARD_HIGH_SLOT, STACK_BYTES_SLOT, SIGNAL_STACK_SLOT };

static u64 *new_thread_locals(void) {
    u64 *block = rattle_map_pages(rattle_thread_local_size);
    if (!block) rattle_resource_abort();
    block[SELF_SLOT] = (u64)block;
    return block;
}

u64 *rattle_thread_locals(void) {
    u64 *block;
#if defined(__x86_64__)
    __asm__("mov %%fs:0, %0" : "=r"(block));
#elif defined(__aarch64__)
    __asm__("mrs %0, tpidr_el0" : "=r"(block));
#elif defined(__riscv)
    __asm__("mv %0, tp" : "=r"(block));
#endif
    return block;
}

static void set_thread_locals(void *block) {
#if defined(__x86_64__)
    call6(SYS_arch_prctl, 0x1002, (i64)block, 0, 0, 0, 0);
#elif defined(__aarch64__)
    __asm__ volatile("msr tpidr_el0, %0" : : "r"(block));
#elif defined(__riscv)
    __asm__ volatile("mv tp, %0" : : "r"(block));
#endif
}

#if defined(__riscv)
enum { GUARD_SIZE = 16 << 20 };
#else
enum { GUARD_SIZE = 64 << 10 };
#endif

enum { PROT_NONE = 0, SIGNAL_STACK_SIZE = 64 << 10, DEFAULT_STACK_SIZE = 8 << 20 };

static u64 new_guarded_stack(u64 size, u64 *locals) {
    size = (size + 4095) & ~4095UL;
    i64 base = call6(SYS_mmap, 0, (i64)(size + GUARD_SIZE), PROT_READ_WRITE, MAP_STACK_FLAGS, -1, 0);
    if (base < 0 && base > -4096) return 0;
    if (call6(SYS_mprotect, base, GUARD_SIZE, PROT_NONE, 0, 0, 0) != 0) {
        rattle_unmap_pages((void *)base, size + GUARD_SIZE);
        return 0;
    }
    locals[GUARD_LOW_SLOT] = (u64)base;
    locals[GUARD_HIGH_SLOT] = (u64)base + GUARD_SIZE;
    locals[STACK_BYTES_SLOT] = size + GUARD_SIZE;
    return (u64)base + GUARD_SIZE + size;
}

struct sigaction_ {
    u64 handler;
    u64 flags;
#if !defined(__riscv)
    u64 restorer;
#endif
    u64 mask;
};

struct signal_stack {
    void *base;
    int flags;
    u64 size;
};

struct signal_information {
    int number;
    int error;
    int code;
    int padding;
    u64 address;
};

enum { SIGSEGV = 11, SIGPIPE = 13, SA_SIGINFO = 4, SA_ONSTACK = 0x08000000, SA_RESTORER = 0x04000000, SS_DISABLE = 2, SIG_BLOCK = 0 };

#if defined(__riscv)
#define ACTION(handler, flags) {(handler), (flags), 0}
#else
#define ACTION(handler, flags) {(handler), (flags) | SA_RESTORER, (u64)rattle_signal_return, 0}
void rattle_signal_return(void);
#endif

#if defined(__x86_64__)
__asm__(".text\n.globl rattle_signal_return\nrattle_signal_return:\n"
        "  mov $15, %eax\n"
        "  syscall\n");
#elif defined(__aarch64__)
__asm__(".text\n.globl rattle_signal_return\nrattle_signal_return:\n"
        "  mov x8, #139\n"
        "  svc 0\n");
#endif

static void on_segmentation_fault(int number, struct signal_information *information, void *context) {
    (void)number;
    (void)context;
    u64 *locals = rattle_thread_locals();
    if (locals && information->address >= locals[GUARD_LOW_SLOT] && information->address < locals[GUARD_HIGH_SLOT]) {
        end_out_of_stack();
    }
    struct sigaction_ fallback = ACTION(0, 0);
    call6(SYS_rt_sigaction, SIGSEGV, (i64)&fallback, 0, 8, 0, 0);
}

static void watch_for_stack_overflow(void) {
    void *base = rattle_map_pages(SIGNAL_STACK_SIZE);
    if (!base) rattle_resource_abort();
    struct signal_stack stack = {base, 0, SIGNAL_STACK_SIZE};
    call6(SYS_sigaltstack, (i64)&stack, 0, 0, 0, 0, 0);
    rattle_thread_locals()[SIGNAL_STACK_SLOT] = (u64)base;
}

__attribute__((noreturn)) void rattle_exit_unmapping(u64 base, u64 size);

#if defined(__x86_64__)
__asm__(".text\n.globl rattle_exit_unmapping\nrattle_exit_unmapping:\n"
        "  mov $11, %eax\n"
        "  syscall\n"
        "  xor %edi, %edi\n"
        "  mov $60, %eax\n"
        "  syscall\n");
#elif defined(__aarch64__)
__asm__(".text\n.globl rattle_exit_unmapping\nrattle_exit_unmapping:\n"
        "  mov x8, #215\n"
        "  svc 0\n"
        "  mov x0, xzr\n"
        "  mov x8, #93\n"
        "  svc 0\n");
#elif defined(__riscv)
__asm__(".text\n.globl rattle_exit_unmapping\nrattle_exit_unmapping:\n"
        "  li a7, 215\n"
        "  ecall\n"
        "  li a0, 0\n"
        "  li a7, 93\n"
        "  ecall\n");
#endif

__attribute__((noreturn)) static void end_thread(void) {
    u64 every_signal = ~0UL;
    call6(SYS_rt_sigprocmask, SIG_BLOCK, (i64)&every_signal, 0, 8, 0, 0);
    u64 *locals = rattle_thread_locals();
    struct signal_stack disabled = {0, SS_DISABLE, 0};
    call6(SYS_sigaltstack, (i64)&disabled, 0, 0, 0, 0, 0);
    rattle_unmap_pages((void *)locals[SIGNAL_STACK_SLOT], SIGNAL_STACK_SIZE);
    u64 stack_base = locals[GUARD_LOW_SLOT], stack_bytes = locals[STACK_BYTES_SLOT];
    rattle_unmap_pages(locals, rattle_thread_local_size);
    rattle_exit_unmapping(stack_base, stack_bytes);
}

struct start {
    void (*entry)(void *);
    void *argument;
};

__attribute__((noreturn, used)) void rattle_thread_main(struct start *start) {
    watch_for_stack_overflow();
    start->entry(start->argument);
    end_thread();
}

i64 rattle_clone(u64 flags, void *stack, void *tls);

#if defined(__x86_64__)
__asm__(".text\n.globl rattle_clone\nrattle_clone:\n"
        "  mov %rdx, %r8\n"
        "  mov $56, %eax\n"
        "  xor %edx, %edx\n"
        "  xor %r10d, %r10d\n"
        "  syscall\n"
        "  test %rax, %rax\n"
        "  jnz 1f\n"
        "  xor %ebp, %ebp\n"
        "  mov (%rsp), %rdi\n"
        "  and $-16, %rsp\n"
        "  call rattle_thread_main\n"
        "1: ret\n");
#elif defined(__aarch64__)
__asm__(".text\n.globl rattle_clone\nrattle_clone:\n"
        "  mov x3, x2\n"
        "  mov x2, xzr\n"
        "  mov x4, xzr\n"
        "  mov x8, #220\n"
        "  svc 0\n"
        "  cbnz x0, 1f\n"
        "  mov x29, xzr\n"
        "  mov x30, xzr\n"
        "  ldr x0, [sp]\n"
        "  bl rattle_thread_main\n"
        "1: ret\n");
#elif defined(__riscv)
__asm__(".text\n.globl rattle_clone\nrattle_clone:\n"
        "  mv a3, a2\n"
        "  li a2, 0\n"
        "  li a4, 0\n"
        "  li a7, 220\n"
        "  ecall\n"
        "  bnez a0, 1f\n"
        "  li s0, 0\n"
        "  li ra, 0\n"
        "  ld a0, 0(sp)\n"
        "  call rattle_thread_main\n"
        "1: ret\n");
#endif

enum {
    CLONE_VM = 0x100, CLONE_FS = 0x200, CLONE_FILES = 0x400, CLONE_SIGHAND = 0x800,
    CLONE_THREAD = 0x10000, CLONE_SYSVSEM = 0x40000, CLONE_SETTLS = 0x80000,
};

_Bool rattle_spawn(void (*entry)(void *), void *argument, u64 stack_size) {
    if (stack_size < (1 << 16)) stack_size = DEFAULT_STACK_SIZE;
    u64 *locals = new_thread_locals();
    u64 stack_top = new_guarded_stack(stack_size, locals);
    if (!stack_top) {
        rattle_unmap_pages(locals, rattle_thread_local_size);
        return 0;
    }
    u64 *top = (u64 *)(stack_top - 64);
    struct start *start = (struct start *)(top + 2);
    start->entry = entry;
    start->argument = argument;
    top[0] = (u64)start;
    u64 flags = CLONE_VM | CLONE_FS | CLONE_FILES | CLONE_SIGHAND | CLONE_THREAD | CLONE_SYSVSEM | CLONE_SETTLS;
    i64 result = rattle_clone(flags, top, locals);
    if (result <= 0) {
        rattle_unmap_pages((void *)locals[GUARD_LOW_SLOT], locals[STACK_BYTES_SLOT]);
        rattle_unmap_pages(locals, rattle_thread_local_size);
        return 0;
    }
    return 1;
}

void rattle_switch_stack(u64 top);

#if defined(__x86_64__)
__asm__(".text\n.globl rattle_switch_stack\nrattle_switch_stack:\n"
        "  mov %rdi, %rsp\n"
        "  xor %ebp, %ebp\n"
        "  call rattle_run_main\n"
        "  ud2\n");
#elif defined(__aarch64__)
__asm__(".text\n.globl rattle_switch_stack\nrattle_switch_stack:\n"
        "  mov sp, x0\n"
        "  mov x29, xzr\n"
        "  mov x30, xzr\n"
        "  bl rattle_run_main\n"
        "  udf #0\n");
#elif defined(__riscv)
__asm__(".text\n.globl rattle_switch_stack\nrattle_switch_stack:\n"
        "  mv sp, a0\n"
        "  li s0, 0\n"
        "  li ra, 0\n"
        "  call rattle_run_main\n"
        "  unimp\n");
#endif

typedef void (*rattle_init_fn)(void);
extern rattle_init_fn __init_array_start[] __attribute__((weak));
extern rattle_init_fn __init_array_end[] __attribute__((weak));

__attribute__((noreturn, used)) void rattle_run_main(void) {
    watch_for_stack_overflow();
    if (__init_array_start && __init_array_end) {
        for (rattle_init_fn *fn = __init_array_start; fn < __init_array_end; fn++) {
            if (*fn) (*fn)();
        }
    }
    u8 status = rattle_main_function();
    call6(SYS_exit_group, status, 0, 0, 0, 0, 0);
    __builtin_unreachable();
}

#if defined(__aarch64__) || defined(__riscv)
#define AUXILIARY_HARDWARE_CAPABILITIES 16
#define HARDWARE_CAPABILITY_ATOMICS (1 << 8)
#define AUXILIARY_PAGE_SIZE 6
#define THE_TARGETS_PAGE_SIZE 4096

#if defined(__aarch64__)
__attribute__((visibility("hidden"))) _Bool __aarch64_have_lse_atomics;
#endif

__attribute__((noreturn)) static void refuse_the_page_size(void) {
    static const char message[] = "this program was proved for 4096-byte pages, and the kernel's pages are larger\n";
    call6(SYS_write, 2, (i64)message, sizeof message - 1, 0, 0, 0);
    call6(SYS_exit_group, 126, 0, 0, 0, 0, 0);
    __builtin_unreachable();
}

static void read_the_auxiliary_vector(u64 *auxiliary) {
    _Bool told_page_size = 0;
    for (; auxiliary[0]; auxiliary += 2) {
#if defined(__aarch64__)
        if (auxiliary[0] == AUXILIARY_HARDWARE_CAPABILITIES)
            __aarch64_have_lse_atomics = (auxiliary[1] & HARDWARE_CAPABILITY_ATOMICS) != 0;
#endif
        if (auxiliary[0] == AUXILIARY_PAGE_SIZE) {
            if (auxiliary[1] != THE_TARGETS_PAGE_SIZE) refuse_the_page_size();
            told_page_size = 1;
        }
    }
    if (!told_page_size) refuse_the_page_size();
}
#endif

__attribute__((noreturn, used)) void rattle_start(u64 *stack) {
    u64 count = stack[0];
    char **arguments = (char **)(stack + 1);
    char **variables = arguments + count + 1;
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
#if defined(__aarch64__) || defined(__riscv)
    read_the_auxiliary_vector((u64 *)(end + 1));
#endif

    u64 *locals = new_thread_locals();
    set_thread_locals(locals);
    u64 main_stack_top = new_guarded_stack(DEFAULT_STACK_SIZE, locals);
    if (!main_stack_top) rattle_resource_abort();
    struct sigaction_ ignore = ACTION(1, 0);
    call6(SYS_rt_sigaction, SIGPIPE, (i64)&ignore, 0, 8, 0, 0);
    struct sigaction_ overflow = ACTION((u64)on_segmentation_fault, SA_SIGINFO | SA_ONSTACK);
    call6(SYS_rt_sigaction, SIGSEGV, (i64)&overflow, 0, 8, 0, 0);
    rattle_switch_stack(main_stack_top);
    __builtin_unreachable();
}

#if defined(__x86_64__)
__asm__(".text\n.globl _start\n_start:\n"
        "  xor %ebp, %ebp\n"
        "  mov %rsp, %rdi\n"
        "  and $-16, %rsp\n"
        "  call rattle_start\n");
#elif defined(__aarch64__)
__asm__(".text\n.globl _start\n_start:\n"
        "  mov x29, xzr\n"
        "  mov x30, xzr\n"
        "  mov x0, sp\n"
        "  bl rattle_start\n");
#elif defined(__riscv)
__asm__(".text\n.globl _start\n_start:\n"
        "  li s0, 0\n"
        "  li ra, 0\n"
        "  mv a0, sp\n"
        "  call rattle_start\n");
#endif

#endif

u64 rattle_getauxval(u64 kind) {
    for (const u64 *entry = (const u64 *)rattle_input_bounds[5]; entry && entry[0]; entry += 2) {
        if (entry[0] == kind) {
            return entry[1];
        }
    }
    return 0;
}

typedef unsigned __int128 u128;

static u32 rank_below(u128 mask, u32 place) {
    u128 below = place == 0 ? 0 : mask & (((u128)1 << place) - 1);
    u32 count = 0;
    while (below) {
        below &= below - 1;
        count++;
    }
    return count;
}

u128 rattle_bit_deposit(u128 bits, u128 mask) {
    u128 spread = 0;
    for (u32 place = 0; place < 128; place++) {
        if ((mask >> place & 1) && (bits >> rank_below(mask, place) & 1)) spread |= (u128)1 << place;
    }
    return spread;
}

u128 rattle_bit_extract(u128 bits, u128 mask) {
    u128 packed = 0;
    for (u32 place = 0; place < 128; place++) {
        if ((mask & bits) >> place & 1) packed |= (u128)1 << rank_below(mask, place);
    }
    return packed;
}

u128 rattle_carryless_low(u128 a, u128 b, u32 width) {
    u128 low = 0;
    for (u32 place = 0; place < width; place++) {
        if (b >> place & 1) low ^= a << place;
    }
    return low;
}

u128 rattle_carryless_high(u128 a, u128 b, u32 width) {
    u128 high = 0;
    for (u32 place = 0; place < width; place++) {
        u32 shift = width - place;
        if ((b >> place & 1) && shift < 128) high ^= a >> shift;
    }
    return high;
}

#ifdef RATTLE_HOSTED
#define RATTLE_UNLESS_LIBC_HAS_IT __attribute__((weak))
#else
#define RATTLE_UNLESS_LIBC_HAS_IT
#endif

double rint(double);
float rintf(float);

RATTLE_UNLESS_LIBC_HAS_IT double roundeven(double x) {
    return rint(x);
}

RATTLE_UNLESS_LIBC_HAS_IT float roundevenf(float x) {
    return rintf(x);
}

static u32 rotate_right(u32 value, u32 amount) {
    return value >> amount | value << (32 - amount);
}

static void sha256_round(u32 v[8], u32 sum) {
    u32 big_sigma0 = rotate_right(v[0], 2) ^ rotate_right(v[0], 13) ^ rotate_right(v[0], 22);
    u32 big_sigma1 = rotate_right(v[4], 6) ^ rotate_right(v[4], 11) ^ rotate_right(v[4], 25);
    u32 choice = (v[4] & v[5]) ^ (~v[4] & v[6]);
    u32 majority = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
    u32 temp1 = v[7] + big_sigma1 + choice + sum;
    u32 temp2 = big_sigma0 + majority;
    u32 next[8] = {temp1 + temp2, v[0], v[1], v[2], v[3] + temp1, v[4], v[5], v[6]};
    for (int k = 0; k < 8; k++) v[k] = next[k];
}

void rattle_sha256_rounds(u32 *out, const u32 *state, const u32 *sums) {
    u32 v[8];
    for (int k = 0; k < 8; k++) v[k] = state[k];
    for (int k = 0; k < 4; k++) sha256_round(v, sums[k]);
    for (int k = 0; k < 8; k++) out[k] = v[k];
}

static u32 sha256_next(u32 w2, u32 w7, u32 w15, u32 w16) {
    u32 small_sigma0 = rotate_right(w15, 7) ^ rotate_right(w15, 18) ^ (w15 >> 3);
    u32 small_sigma1 = rotate_right(w2, 17) ^ rotate_right(w2, 19) ^ (w2 >> 10);
    return small_sigma1 + w7 + small_sigma0 + w16;
}

void rattle_sha256_schedule(u32 *out, const u32 *w) {
    u32 first = sha256_next(w[14], w[9], w[1], w[0]);
    u32 second = sha256_next(w[15], w[10], w[2], w[1]);
    out[0] = first;
    out[1] = second;
    out[2] = sha256_next(first, w[11], w[3], w[2]);
    out[3] = sha256_next(second, w[12], w[4], w[3]);
}
