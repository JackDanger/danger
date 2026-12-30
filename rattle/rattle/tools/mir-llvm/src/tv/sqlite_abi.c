/* Independent C callers for the 15 SQLite functions in contracts.rs.
 * Every reference calculation uses the raw arguments. A runtime call,
 * a mismatch, a partial run or a missing completion line fails the test. */
#include <stdint.h>
#include <stddef.h>
#define COMPLETE "6232063 checks"
#if defined(__linux__) && defined(__aarch64__)
// A static executable allows Linux AArch64 testing under QEMU without
// a cross libc. The only system calls are write and exit.
#define STATIC_ARM64
static int report(void) {
    static const char result[] = COMPLETE "\n";
    register long fd __asm__("x0") = 1;
    register const char *text __asm__("x1") = result;
    register long size __asm__("x2") = sizeof(result) - 1;
    register long call __asm__("x8") = 64;
    __asm__ volatile("svc 0" : "+r"(fd) : "r"(text), "r"(size), "r"(call) : "memory");
    return fd == (long)sizeof(result) - 1 ? 0 : 117;
}
__attribute__((noreturn)) static void finish(int status) {
    register long code __asm__("x0") = status;
    register long call __asm__("x8") = 93;
    __asm__ volatile("svc 0" : : "r"(code), "r"(call) : "memory");
    __builtin_unreachable();
}
void *memset(void *to, int v, size_t n) {
    unsigned char *out = to;
    for (size_t i = 0; i < n; ++i) {
        out[i] = v;
    }
    return to;
}
void *memcpy(void *to, const void *from, size_t n) {
    unsigned char *out = to;
    const unsigned char *in = from;
    for (size_t i = 0; i < n; ++i) {
        out[i] = in[i];
    }
    return to;
}
#else
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int report(void) { return puts(COMPLETE) < 0 ? 117 : 0; }
__attribute__((noreturn)) static void finish(int status) { _Exit(status); }
#endif

// No valid input here needs a Rattle runtime service.
__attribute__((noreturn)) void rattle_user_abort(void) { finish(115); }
__attribute__((noreturn)) int64_t rattle_system_call(int64_t n, int64_t a, int64_t b, int64_t c,
                                                     int64_t d, int64_t e, int64_t f) {
    (void)n;
    (void)a;
    (void)b;
    (void)c;
    (void)d;
    (void)e;
    (void)f;
    finish(116);
}

static int upper(int c) { return c >= 97 && c <= 122 ? c - 32 : c; }
static int lower(int c) { return c >= 65 && c <= 90 ? c + 32 : c; }

extern int32_t sqlite_wal_hash(uint32_t);
extern int32_t sqlite_wal_frame_page(uint32_t);
extern uint32_t sqlite_vdbe_serial_type_len(uint32_t);
extern uint8_t sqlite_vdbe_one_byte_serial_type_len(uint8_t);
extern uint8_t sqlite_hex_to_int(int32_t);
extern int32_t sqlite_varint_len(uint64_t);
extern int32_t sqlite_date_days_of_month(int32_t, int32_t);
extern int32_t logest_add_delta(int32_t);
extern int32_t sqlite_logest_add(int16_t, int16_t);
extern int32_t sqlite_where_range_adjust(int16_t, uint16_t, int16_t);
extern int32_t sqlite_is_all_zero(const uint8_t *, size_t);
extern int32_t sqlite_memcmp_slice(const uint8_t *, size_t, const uint8_t *, size_t);
extern int32_t sqlite_ascii_upper_slice(uint8_t *, size_t, const uint8_t *, size_t);
extern int32_t sqlite_ascii_lower_slice(uint8_t *, size_t, const uint8_t *, size_t);
extern uint32_t sqlite_pager_cksum_slice(uint32_t, const uint8_t *, size_t);
extern uint32_t sqlite_btree_cell_offset(const uint8_t *, size_t, size_t);
extern uint32_t sqlite_btree_mid_index(uint32_t, uint32_t);
extern uint32_t sqlite_vdbe_int_serial_type(int64_t);
extern int32_t sqlite_ascii_tolower_byte(uint8_t);
extern uint32_t sqlite_utf8_lead_len(uint8_t);

#define CHECK(q)                                                                               \
    do {                                                                                       \
        ++total;                                                                               \
        if (!(q))                                                                              \
            return __LINE__ % 112 + 1;                                                         \
    } while (0)

static const uint8_t adjust[] = {10, 10, 9, 9, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 5, 4,
                                 4,  4,  4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2};

static uint32_t serial(uint32_t s) {
    static const uint8_t len[] = {0, 1, 2, 3, 4, 6, 8, 8, 0, 0, 0, 0};
    return s < 12 ? len[s] : (s / 2) - 6;
}

static int varlen(uint64_t n) {
    int k = 1;
    while (n >= 128 && k < 9) {
        ++k;
        n /= 128;
    }
    return k;
}

static int exercise(void) {
    unsigned total = 0;
    for (int i = 0; i < 32; ++i) {
        CHECK(logest_add_delta(i) == adjust[i]);
    }
    for (unsigned i = 0; i < 256; ++i) {
        CHECK(sqlite_vdbe_one_byte_serial_type_len((uint8_t)i) == serial(i % 128));
        CHECK(sqlite_hex_to_int(i) == (i + (i & 64 ? 9 : 0)) % 16);
    }
    for (unsigned i = 0; i < 64; ++i) {
        uint64_t n = UINT64_C(1) << i;
        CHECK(sqlite_varint_len(n) == varlen(n));
        CHECK(sqlite_varint_len(n - 1) == varlen(n - 1));
    }
    CHECK(sqlite_varint_len(UINT64_MAX) == 9);

    // Cover every signed 16-bit truth value, both flag cases and both
    // ends of the unsigned 32-bit range.
    for (int i = INT16_MIN; i <= INT16_MAX; ++i) {
        int16_t truth = (int16_t)i;
        for (unsigned j = 0; j < 2; ++j) {
            int16_t x =
                j ? (int16_t)~i : ((i > INT16_MIN + 50) ? (int16_t)(i - (i & 63)) : INT16_MIN);
            int max = i > x ? i : x;
            int d = i > x ? i - x : x - i;
            uint16_t flags = j ? UINT16_MAX : 0;
            CHECK(sqlite_logest_add(truth, x) == max + (d < 32 ? adjust[d] : (d <= 49)));
            CHECK(sqlite_where_range_adjust(truth, flags, x) ==
                  x + (i <= 0 ? i : (j ? 0 : -20)));
            uint32_t y = j ? (uint32_t)(i - INT16_MIN) : UINT32_MAX - (uint32_t)(i - INT16_MIN);
            CHECK((uint32_t)sqlite_wal_hash(y) == ((uint64_t)y * 383) % 8192);
            CHECK((uint32_t)sqlite_wal_frame_page(y) == ((uint64_t)y + 33) / 4096);
            CHECK(sqlite_vdbe_serial_type_len(y) == serial(y));
        }
    }

    for (int y = -400; y <= 2400; ++y) {
        for (int m = 1; m <= 12; ++m) {
            int days = (int[]){0, 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31}[m];
            if (m == 2 && y % 4 == 0 && (y % 100 || y % 400 == 0)) {
                ++days;
            }
            CHECK(sqlite_date_days_of_month(y, m) == days);
        }
    }

    // Include empty and mismatched slices, vector tails and checksum
    // strides. Check the untouched suffix of the destination as well.
    uint8_t a[4097], b[4097], dst[4097];
    for (size_t i = 0; i < sizeof a; ++i) {
        a[i] = (uint8_t)(i * 139u + 7);
    }
    const size_t sizes[] = {0,  1,  2,  3,   4,   7,   8,   15,  16,  17,  31,  32,   33,
                            63, 64, 65, 127, 128, 199, 200, 201, 399, 400, 401, 4096, 4097};
    for (size_t x = 0; x < sizeof sizes / sizeof sizes[0]; ++x) {
        size_t n = sizes[x];
        uint32_t sum = UINT32_MAX - 7;
        for (size_t i = 200; i < n; i += 200) {
            sum += a[n - i];
        }
        CHECK(sqlite_pager_cksum_slice(UINT32_MAX - 7, a, n) == sum);
        memset(b, 0, sizeof b);
        CHECK(sqlite_is_all_zero(b, n) == 1);
        if (n) {
            b[n - 1] = 1;
            CHECK(sqlite_is_all_zero(b, n) == 0);
        }
        for (size_t y = 0; y < sizeof sizes / sizeof sizes[0]; ++y) {
            size_t m = sizes[y], shared = n < m ? n : m;
            memcpy(b, a, sizeof b);
            CHECK(sqlite_memcmp_slice(a, n, b, m) == 0);
            if (shared) {
                b[shared - 1] ^= 255;
                CHECK(sqlite_memcmp_slice(a, n, b, m) == (int)a[shared - 1] - b[shared - 1]);
            }
            memset(dst, 0xa5, sizeof dst);
            CHECK(sqlite_ascii_upper_slice(dst, m, a, n) == 0);
            for (size_t i = 0; i < sizeof dst; ++i) {
                CHECK(dst[i] == (i < shared ? upper(a[i]) : 0xa5));
            }
            memset(dst, 0x5a, sizeof dst);
            CHECK(sqlite_ascii_lower_slice(dst, m, a, n) == 0);
            for (size_t i = 0; i < sizeof dst; ++i) {
                CHECK(dst[i] == (i < shared ? lower(a[i]) : 0x5a));
            }
        }
    }
    // Exercise the 5 additional safe contracted B-tree / VDBE / UTF-8 kernels.
    for (unsigned i = 0; i < 256; ++i) {
        CHECK(sqlite_ascii_tolower_byte((uint8_t)i) == lower((int)i));
        uint32_t exp_utf8 = i < 0x80 ? 1u : (i < 0xE0 ? 2u : (i < 0xF0 ? 3u : 4u));
        CHECK(sqlite_utf8_lead_len((uint8_t)i) == exp_utf8);
    }
    const int64_t int_cases[] = {
        0, 1, -1, 127, -128, 128, -129, 32767, -32768, 32768, -32769,
        8388607, -8388608, 8388608, -8388609, 2147483647LL, -2147483648LL,
        2147483648LL, -2147483649LL, 140737488355327LL, -140737488355328LL,
        140737488355328LL, INT64_MAX, INT64_MIN
    };
    const uint32_t int_expect[] = {
        8, 9, 1, 1, 1, 2, 2, 2, 2, 3, 3,
        3, 3, 4, 4, 4, 4,
        5, 5, 5, 5,
        6, 6, 6
    };
    for (size_t i = 0; i < sizeof int_cases / sizeof int_cases[0]; ++i) {
        CHECK(sqlite_vdbe_int_serial_type(int_cases[i]) == int_expect[i]);
    }
    CHECK(sqlite_btree_mid_index(0, 0) == 0);
    CHECK(sqlite_btree_mid_index(0, 10) == 5);
    CHECK(sqlite_btree_mid_index(3, 10) == 6);
    CHECK(sqlite_btree_mid_index(UINT32_MAX - 10, UINT32_MAX) == UINT32_MAX - 5);
    CHECK(sqlite_btree_cell_offset(a, 0, 0) == 0);
    CHECK(sqlite_btree_cell_offset(a, 1, 0) == 0);
    CHECK(sqlite_btree_cell_offset(a, 16, 4) == (((uint32_t)a[4] << 8) | (uint32_t)a[5]));
    CHECK(sqlite_btree_cell_offset(a, 16, 15) == 0);
    return total == 6232063u ? report() : 114;
}

#ifdef STATIC_ARM64
__attribute__((noreturn)) void _start(void) { finish(exercise()); }
#else
int main(void) { return exercise(); }
#endif
