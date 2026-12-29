// A C host of life.dg linked statically with musl, as ClickHouse links it (tests/hosted.rs).
#include <stddef.h>
#include <stdint.h>
int printf(const char *, ...);
int32_t life_start(void);
int32_t life_join(void);
int32_t life_shutdown(int32_t mode);
int32_t life_post(uint32_t pid, const uint8_t *msg, size_t len);
uint32_t life_pid_counter(uint32_t index);
static uint64_t sum;
void host_seen(uint64_t v) { __atomic_fetch_add(&sum, v, __ATOMIC_SEQ_CST); }
int main(void) {
    // Msg::Add(3, 2): the variant index, then a u64 and a u32, little-endian.
    uint8_t m[16] = {0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0};
    if (life_start() != 0) return 2;
    for (uint32_t i = 0; i < 100; ++i) if (life_post(life_pid_counter(i % 2), m, sizeof m) != 0) return 3;
    if (life_shutdown(0) != 0 || life_join() != 0) return 4;
    if (__atomic_load_n(&sum, __ATOMIC_SEQ_CST) != 600) return 5;
    if (life_start() != 0 || life_shutdown(1) != 0 || life_join() != 0) return 6;
    printf("musl ok %lu\n", (unsigned long) sum);
    return 0;
}
