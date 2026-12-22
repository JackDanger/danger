typedef unsigned long u64;
typedef long i64;
typedef unsigned int u32;
typedef unsigned char u8;

extern i64 rattle_system_call(i64 number, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f);
extern _Bool rattle_spawn(void (*entry)(void *), void *argument, u64 stack_size);
extern void rattle_wait(u32 *word, u32 expected, i64 timeout);
extern void rattle_wake(u32 *word, int count);
extern u64 catch_one(u64 depth);
extern u64 catch_after_cleanup(u64 depth);
extern u64 catch_through_big_frame(u64 depth);
extern u64 catch_above_barrier(u64 depth);
extern u64 catch_around_raise_in_cleanup(u64 depth);
extern u64 catch_around_nested(u64 depth);
extern _Bool rattle_unwinding(void);

#if defined(__x86_64__)
enum { SYS_write = 1 };
#elif defined(__aarch64__)
enum { SYS_write = 64 };
#endif

#ifndef CASE
#define CASE 0
#endif
#ifndef THREADS
#define THREADS 16
#endif
#ifndef ROUNDS
#define ROUNDS 1000000
#endif

const u64 rattle_thread_local_size = 4096;
const u64 rattle_unwind_area_bytes = 4096;
static u64 cleanups, unwinding_in_cleanup, caught_in_cleanup;

void keep(void *frame) {
    __asm__ volatile("" : : "r"(frame) : "memory");
}

static void print(const char *text) {
    u64 length = 0;
    while (text[length]) length++;
    rattle_system_call(SYS_write, 1, (i64)text, (i64)length, 0, 0, 0);
}

void record(u64 what) {
    if (what == 3 || what == 4) unwinding_in_cleanup = what - 3;
    if (what == 5 || what == 6) caught_in_cleanup = what - 5;
    if (what != 1) return;
    cleanups++;
    if (CASE == 1) print("cleanup ran\n");
}

static void print_number(u64 value) {
    char digits[24];
    int at = 23;
    digits[at] = 0;
    do {
        digits[--at] = (char)('0' + value % 10);
        value /= 10;
    } while (value);
    print(digits + at);
}

static u32 remaining = THREADS;
static u64 total_caught;

static void worker(void *argument) {
    u64 depth = (u64)argument;
    u64 caught = 0;
    for (u64 i = 0; i < ROUNDS; i++) caught += catch_one(depth);
    __atomic_add_fetch(&total_caught, caught, __ATOMIC_RELAXED);
    if (__atomic_sub_fetch(&remaining, 1, __ATOMIC_RELEASE) == 0) rattle_wake(&remaining, -1);
}

static u8 run(void) {
    switch (CASE) {
    case 0:
        print("caught ");
        print_number(catch_one(0) + catch_one(5));
        print("\ncleanup then caught ");
        print_number(catch_after_cleanup(3));
        print(", cleanups ");
        print_number(cleanups);
        print("\ncaught through a 160 KB frame ");
        print_number(catch_through_big_frame(2));
        print("\n");
        return 0;
    case 1:
        print("before the barrier\n");
        catch_above_barrier(2);
        print("caught above the barrier\n");
        return 0;
    case 3:
        print("before the second panic\n");
        catch_around_raise_in_cleanup(2);
        print("the second panic was caught\n");
        return 0;
    case 4:
        print("caught ");
        print_number(catch_around_nested(2));
        print(", caught inside the cleanup ");
        print_number(caught_in_cleanup);
        print(", unwinding inside the cleanup ");
        print_number(unwinding_in_cleanup);
        print(", unwinding after the catch ");
        print_number(rattle_unwinding());
        print("\n");
        return 0;
    case 2:
        for (u64 i = 0; i < THREADS; i++) {
            if (!rattle_spawn(worker, (void *)(i % 4), 0)) return 2;
        }
        for (;;) {
            u32 left = __atomic_load_n(&remaining, __ATOMIC_ACQUIRE);
            if (left == 0) break;
            rattle_wait(&remaining, left, -1);
        }
        print("threads caught ");
        print_number(__atomic_load_n(&total_caught, __ATOMIC_RELAXED));
        print("\n");
        return total_caught == (u64)THREADS * ROUNDS ? 0 : 1;
    }
    return 3;
}

u8 (*const rattle_main_function)(void) = run;
