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
    HOSTED_STACK_BYTES = 8 << 20, HOSTED_LEAST_STACK_BYTES = 1 << 16,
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
