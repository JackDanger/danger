#include <unwind.h>

typedef unsigned long u64;
typedef long i64;
typedef unsigned int u32;
typedef unsigned short u16;
typedef unsigned char u8;

extern u64 *rattle_thread_locals(void);
extern void rattle_wait(u32 *word, u32 expected, i64 timeout);
extern void rattle_wake(u32 *word, int count);
extern i64 rattle_system_call(i64 number, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f);
extern __attribute__((noreturn)) void rattle_user_abort(void);
extern __attribute__((noreturn)) void rattle_resource_abort(void);
extern const u64 rattle_unwind_area_bytes;

enum {
    UNWIND_LOCALS_OFFSET = 48,
    UNWIND_THREAD_LOCAL_BYTES = 4096,
    POOL_SIZE = 8,
    MESSAGE_BYTES = 192,
};

static const u64 DANGER_CLASS = 0x01005245474e4144ul;

#ifndef RATTLE_HOSTED
#if defined(__x86_64__)
enum { SYS_write = 1, SYS_exit_group = 231 };
#elif defined(__aarch64__)
enum { SYS_write = 64, SYS_exit_group = 94 };
#endif
#endif

enum { STANDARD_ERROR = 2, UNWINDER_FAILURE_STATUS = 134 };

static u64 text_length(const char *text) {
    u64 length = 0;
    while (text[length]) length++;
    return length;
}

static void write_error(const char *text, u64 length) {
    rattle_system_call(SYS_write, STANDARD_ERROR, (i64)text, (i64)length, 0, 0, 0);
}

static __attribute__((noreturn)) void unwinder_failure(const char *why) {
    static const char prefix[] = "unwinder failure: ";
    write_error(prefix, sizeof prefix - 1);
    write_error(why, text_length(why));
    write_error("\n", 1);
#ifdef RATTLE_HOSTED
    abort();
#else
    rattle_system_call(SYS_exit_group, UNWINDER_FAILURE_STATUS, 0, 0, 0, 0, 0);
#endif
    __builtin_unreachable();
}

/// The panic's own message, before this one, says where it began.
static __attribute__((noreturn)) void end_at_barrier(void) {
    static const char text[] = "fatal runtime error: the panic reached a function that it can't unwind through, aborting\n";
    write_error(text, sizeof text - 1);
    rattle_user_abort();
}

struct rattle_panic {
    struct _Unwind_Exception header;
    u64 payload_data, payload_table;
    u32 message_length;
    u8 message[MESSAGE_BYTES];
    u8 in_use;
};

struct rattle_payload {
    u64 data, table;
    u32 message_length;
    u8 message[MESSAGE_BYTES];
};

struct unwind_locals {
    u64 panics_in_flight;
    struct rattle_panic *caught;
    struct rattle_payload pending;
    int error;
    struct rattle_panic pool[POOL_SIZE];
};

_Static_assert(UNWIND_LOCALS_OFFSET % 16 == 0, "the pool's headers need 16-byte alignment");
_Static_assert(UNWIND_LOCALS_OFFSET + sizeof(struct unwind_locals) <= UNWIND_THREAD_LOCAL_BYTES,
               "mir-llvm reserves UNWIND_THREAD_LOCAL_BYTES of each thread's block in an unwind program");

u64 rattle_panics_in_flight;

static struct unwind_locals *unwind_locals(void) {
    return (struct unwind_locals *)((u8 *)rattle_thread_locals() + UNWIND_LOCALS_OFFSET);
}

static void copy_bytes(u8 *to, const u8 *from, u64 count) {
    for (u64 i = 0; i < count; i++) to[i] = from[i];
}

void rattle_pend(u64 data, u64 table, const u8 *message, u64 length) {
    struct rattle_payload *pending = &unwind_locals()->pending;
    pending->data = data;
    pending->table = table;
    pending->message_length = length < MESSAGE_BYTES ? (u32)length : MESSAGE_BYTES;
    copy_bytes(pending->message, message, pending->message_length);
}

static void release_panic(_Unwind_Reason_Code reason, struct _Unwind_Exception *exception) {
    (void)reason;
    ((struct rattle_panic *)exception)->in_use = 0;
}

__attribute__((noreturn)) void rattle_raise(void) {
    if (rattle_unwind_area_bytes != UNWIND_THREAD_LOCAL_BYTES) unwinder_failure("the thread's unwind area has the wrong size");
    struct unwind_locals *locals = unwind_locals();
    struct rattle_panic *panic = 0;
    for (int i = 0; i < POOL_SIZE; i++) {
        if (!locals->pool[i].in_use) {
            panic = &locals->pool[i];
            break;
        }
    }
    if (!panic) rattle_resource_abort();
    panic->in_use = 1;
    panic->header.exception_class = DANGER_CLASS;
    panic->header.exception_cleanup = release_panic;
    panic->payload_data = locals->pending.data;
    panic->payload_table = locals->pending.table;
    panic->message_length = locals->pending.message_length;
    copy_bytes(panic->message, locals->pending.message, panic->message_length);
    locals->pending.data = 0;
    locals->pending.table = 0;
    locals->pending.message_length = 0;
    __atomic_add_fetch(&rattle_panics_in_flight, 1, __ATOMIC_RELAXED);
    locals->panics_in_flight += 1;
    if (_Unwind_RaiseException(&panic->header) == _URC_END_OF_STACK) rattle_user_abort();
    unwinder_failure("_Unwind_RaiseException failed");
}

void rattle_caught(struct _Unwind_Exception *exception) {
    if (exception->exception_class != DANGER_CLASS) unwinder_failure("caught an exception of another class");
    struct unwind_locals *locals = unwind_locals();
    if (locals->caught) unwinder_failure("a panic was caught before the last one was taken");
    locals->panics_in_flight -= 1;
    __atomic_sub_fetch(&rattle_panics_in_flight, 1, __ATOMIC_RELAXED);
    locals->caught = (struct rattle_panic *)exception;
}

void rattle_take_caught(struct rattle_payload *out) {
    struct unwind_locals *locals = unwind_locals();
    struct rattle_panic *panic = locals->caught;
    if (!panic) rattle_user_abort();
    out->data = panic->payload_data;
    out->table = panic->payload_table;
    out->message_length = panic->message_length;
    copy_bytes(out->message, panic->message, panic->message_length);
    panic->in_use = 0;
    locals->caught = 0;
}

_Bool rattle_unwinding(void) {
    return __atomic_load_n(&rattle_panics_in_flight, __ATOMIC_RELAXED) != 0 && unwind_locals()->panics_in_flight != 0;
}

enum {
    ENCODING_ABSOLUTE = 0x00,
    ENCODING_ULEB128 = 0x01,
    ENCODING_UDATA2 = 0x02,
    ENCODING_UDATA4 = 0x03,
    ENCODING_UDATA8 = 0x04,
    ENCODING_SLEB128 = 0x09,
    ENCODING_SDATA2 = 0x0a,
    ENCODING_SDATA4 = 0x0b,
    ENCODING_SDATA8 = 0x0c,
    ENCODING_PC_RELATIVE = 0x10,
    ENCODING_FUNCTION_RELATIVE = 0x40,
    ENCODING_INDIRECT = 0x80,
    ENCODING_OMIT = 0xff,
};

typedef u16 __attribute__((may_alias, aligned(1))) unaligned_u16;
typedef u32 __attribute__((may_alias, aligned(1))) unaligned_u32;
typedef u64 __attribute__((may_alias, aligned(1))) unaligned_u64;

static u64 read_uleb128(const u8 **at) {
    u64 value = 0;
    unsigned shift = 0;
    u8 byte;
    do {
        byte = *(*at)++;
        if (shift < 64) value |= (u64)(byte & 0x7f) << shift;
        shift += 7;
    } while (byte & 0x80);
    return value;
}

static i64 read_sleb128(const u8 **at) {
    u64 value = 0;
    unsigned shift = 0;
    u8 byte;
    do {
        byte = *(*at)++;
        if (shift < 64) value |= (u64)(byte & 0x7f) << shift;
        shift += 7;
    } while (byte & 0x80);
    if (shift < 64 && (byte & 0x40)) value |= ~0ul << shift;
    return (i64)value;
}

static u64 read_encoded(const u8 **at, u8 encoding, u64 function_start) {
    const u8 *start = *at;
    u64 value;
    switch (encoding & 0x0f) {
    case ENCODING_ABSOLUTE:
    case ENCODING_UDATA8:
    case ENCODING_SDATA8:
        value = *(const unaligned_u64 *)start;
        *at += 8;
        break;
    case ENCODING_ULEB128:
        value = read_uleb128(at);
        break;
    case ENCODING_SLEB128:
        value = (u64)read_sleb128(at);
        break;
    case ENCODING_UDATA2:
        value = *(const unaligned_u16 *)start;
        *at += 2;
        break;
    case ENCODING_SDATA2:
        value = (u64)(i64)(short)*(const unaligned_u16 *)start;
        *at += 2;
        break;
    case ENCODING_UDATA4:
        value = *(const unaligned_u32 *)start;
        *at += 4;
        break;
    case ENCODING_SDATA4:
        value = (u64)(i64)(int)*(const unaligned_u32 *)start;
        *at += 4;
        break;
    default:
        rattle_user_abort();
    }
    switch (encoding & 0x70) {
    case 0:
        break;
    case ENCODING_PC_RELATIVE:
        value += (u64)start;
        break;
    case ENCODING_FUNCTION_RELATIVE:
        value += function_start;
        break;
    default:
        rattle_user_abort();
    }
    if (value && (encoding & ENCODING_INDIRECT)) value = *(const u64 *)value;
    return value;
}

static _Unwind_Reason_Code enter_pad(struct _Unwind_Context *context, struct _Unwind_Exception *exception,
                                     u64 landing_pad, i64 selector) {
    _Unwind_SetGR(context, __builtin_eh_return_data_regno(0), (u64)exception);
    _Unwind_SetGR(context, __builtin_eh_return_data_regno(1), (u64)selector);
    _Unwind_SetIP(context, landing_pad);
    return _URC_INSTALL_CONTEXT;
}

static i64 first_catch(const u8 *record) {
    for (;;) {
        i64 filter = read_sleb128(&record);
        if (filter < 0) end_at_barrier();
        if (filter > 0) return filter;
        const u8 *next_at = record;
        i64 next = read_sleb128(&record);
        if (next == 0) return 0;
        record = next_at + next;
    }
}

_Unwind_Reason_Code rattle_personality(int version, _Unwind_Action actions, u64 exception_class,
                                       struct _Unwind_Exception *exception, struct _Unwind_Context *context) {
    if (version != 1) unwinder_failure("the personality was called with another version");
    if (exception_class != DANGER_CLASS) unwinder_failure("an exception of another class reached a Danger frame");
    if (actions & _UA_FORCE_UNWIND) unwinder_failure("a forced unwind reached a Danger frame");
    const u8 *at = (const u8 *)_Unwind_GetLanguageSpecificData(context);
    if (!at) return _URC_CONTINUE_UNWIND;
    int before_instruction = 0;
    u64 address = _Unwind_GetIPInfo(context, &before_instruction);
    if (!before_instruction) address -= 1;
    u64 function_start = _Unwind_GetRegionStart(context);
    u8 landing_base_encoding = *at++;
    u64 landing_base = landing_base_encoding == ENCODING_OMIT
                           ? function_start
                           : read_encoded(&at, landing_base_encoding, function_start);
    u8 type_encoding = *at++;
    if (type_encoding != ENCODING_OMIT) read_uleb128(&at);
    u8 site_encoding = *at++;
    u64 site_table_length = read_uleb128(&at);
    const u8 *action_table = at + site_table_length;
    _Bool searching = (actions & _UA_SEARCH_PHASE) != 0;
    while (at < action_table) {
        u64 start = function_start + read_encoded(&at, site_encoding, 0);
        u64 length = read_encoded(&at, site_encoding, 0);
        u64 pad = read_encoded(&at, site_encoding, 0);
        u64 action = read_uleb128(&at);
        if (address < start) break;
        if (address >= start + length) continue;
        if (pad == 0) return _URC_CONTINUE_UNWIND;
        i64 caught = action == 0 ? 0 : first_catch(action_table + action - 1);
        if (searching) return caught ? _URC_HANDLER_FOUND : _URC_CONTINUE_UNWIND;
        return enter_pad(context, exception, landing_base + pad, caught);
    }
    rattle_user_abort();
}

// The rest is what libunwind needs of a C library, which a hosted program has.
#ifndef RATTLE_HOSTED
struct elf_header {
    u8 identity[16];
    u16 type, machine;
    u32 version;
    u64 entry, program_headers, section_headers;
    u32 flags;
    u16 header_size, program_header_size, program_header_count;
    u16 section_header_size, section_header_count, section_names;
};

struct program_header {
    u32 type, flags;
    u64 offset, virtual_address, physical_address, file_size, memory_size, alignment;
};

struct dl_phdr_info {
    u64 dlpi_addr;
    const char *dlpi_name;
    const struct program_header *dlpi_phdr;
    u16 dlpi_phnum;
    unsigned long long dlpi_adds, dlpi_subs;
    u64 dlpi_tls_modid;
    void *dlpi_tls_data;
};

enum { PT_LOAD = 1 };

extern const struct elf_header __ehdr_start __attribute__((visibility("hidden")));

int dl_iterate_phdr(int (*callback)(struct dl_phdr_info *, u64, void *), void *data) {
    const struct elf_header *image = &__ehdr_start;
    const struct program_header *headers =
        (const struct program_header *)((const u8 *)image + image->program_headers);
    u64 bias = 0;
    for (u16 i = 0; i < image->program_header_count; i++) {
        if (headers[i].type == PT_LOAD && headers[i].offset == 0) {
            bias = (u64)image - headers[i].virtual_address;
            break;
        }
    }
    struct dl_phdr_info info = {bias, "", headers, image->program_header_count, 1, 0, 0, 0};
    return callback(&info, sizeof info, data);
}

void *dlsym(void *handle, const char *name) {
    (void)handle;
    (void)name;
    return 0;
}

__attribute__((noreturn)) void abort(void) {
    unwinder_failure("libunwind aborted");
}

void *stderr;

int fflush(void *stream) {
    (void)stream;
    return 0;
}

static void write_unsigned(u64 value, unsigned base) {
    char digits[24];
    int at = 24;
    do {
        digits[--at] = "0123456789abcdef"[value % base];
        value /= base;
    } while (value);
    write_error(digits + at, (u64)(24 - at));
}

int fprintf(void *stream, const char *format, ...) {
    (void)stream;
    __builtin_va_list arguments;
    __builtin_va_start(arguments, format);
    const char *run = format;
    for (const char *at = format; *at; at++) {
        if (*at != '%') continue;
        write_error(run, (u64)(at - run));
        at++;
        while (*at == 'l' || *at == 'z' || *at == '0' || (*at >= '1' && *at <= '9') || *at == '#') at++;
        switch (*at) {
        case 's': {
            const char *text = __builtin_va_arg(arguments, const char *);
            write_error(text ? text : "(null)", text ? text_length(text) : 6);
            break;
        }
        case 'd':
        case 'i': {
            i64 value = __builtin_va_arg(arguments, i64);
            if (value < 0) {
                write_error("-", 1);
                value = -value;
            }
            write_unsigned((u64)value, 10);
            break;
        }
        case 'u':
            write_unsigned(__builtin_va_arg(arguments, u64), 10);
            break;
        case 'x':
        case 'p':
            write_unsigned(__builtin_va_arg(arguments, u64), 16);
            break;
        case '%':
            write_error("%", 1);
            break;
        default:
            __builtin_va_end(arguments);
            return 0;
        }
        run = at + 1;
    }
    write_error(run, text_length(run));
    __builtin_va_end(arguments);
    return 0;
}

int *__errno_location(void) {
    return &unwind_locals()->error;
}

#if defined(__aarch64__)
long syscall(long number, ...) {
    __builtin_va_list arguments;
    __builtin_va_start(arguments, number);
    i64 a = __builtin_va_arg(arguments, i64), b = __builtin_va_arg(arguments, i64);
    i64 c = __builtin_va_arg(arguments, i64), d = __builtin_va_arg(arguments, i64);
    i64 e = __builtin_va_arg(arguments, i64), f = __builtin_va_arg(arguments, i64);
    __builtin_va_end(arguments);
    i64 result = rattle_system_call(number, a, b, c, d, e, f);
    if (result < 0 && result > -4096) {
        *__errno_location() = (int)-result;
        return -1;
    }
    return result;
}
#endif

enum { WRITER = 1u << 31 };

int pthread_rwlock_rdlock(u32 *lock) {
    for (;;) {
        u32 state = __atomic_load_n(lock, __ATOMIC_RELAXED);
        if (!(state & WRITER)) {
            if (__atomic_compare_exchange_n(lock, &state, state + 1, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) return 0;
            continue;
        }
        rattle_wait(lock, state, -1);
    }
}

int pthread_rwlock_wrlock(u32 *lock) {
    for (;;) {
        u32 state = 0;
        if (__atomic_compare_exchange_n(lock, &state, WRITER, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) return 0;
        rattle_wait(lock, state, -1);
    }
}

int pthread_rwlock_unlock(u32 *lock) {
    u32 state = __atomic_load_n(lock, __ATOMIC_RELAXED);
    if (state == WRITER) {
        __atomic_store_n(lock, 0, __ATOMIC_RELEASE);
        rattle_wake(lock, -1);
    } else if (__atomic_sub_fetch(lock, 1, __ATOMIC_RELEASE) == 0) {
        rattle_wake(lock, -1);
    }
    return 0;
}
#endif
