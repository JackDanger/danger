// C++ host of life.dg: posts from several threads, drains, cancels and starts the library again.
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <thread>
#include <vector>
#include "life.h"   // danger emit life.dg --abi cpp
using namespace life_abi;
static std::atomic<uint64_t> sum{0}, calls{0};
extern "C" void host_seen(uint64_t v) { sum += v; ++calls; }

static std::vector<uint8_t> add(uint64_t n, uint32_t k) {
    std::vector<uint8_t> b(16);
    uint32_t tag = 0;
    std::memcpy(&b[0], &tag, 4); std::memcpy(&b[4], &n, 8); std::memcpy(&b[12], &k, 4);
    return b;
}
#define CHECK(c) do { if (!(c)) { std::printf("FAILED line %d: %s\n", __LINE__, #c); return 1; } } while (0)

int main() {
    CHECK(life_post(life_pid_counter(0), nullptr, 0) == -3);   // not started
    CHECK(life_start() == 0);
    CHECK(life_start() == -3);
    CHECK(life_pid_counter(2) == UINT32_MAX);
    CHECK(life_pid_once(0) != UINT32_MAX);
    // Four host threads post 1000 messages each, then a drain processes every one of them.
    std::vector<std::thread> posters;
    std::atomic<int> refused{0};
    for (int t = 0; t < 4; ++t) posters.emplace_back([&, t] {
        for (int i = 0; i < 1000; ++i) { auto m = add(1, 2); if (life_post(life_pid_counter(t % 2), m.data(), m.size()) != 0) ++refused; }
    });
    for (auto & p : posters) p.join();
    CHECK(refused == 0);
    CHECK(life_post_counter_Flag(1, true) == POST_OK);
    CHECK(life_post_counter_Many(0, {1, 2, 3}) == POST_OK);
    CHECK(life_post_counter_Nothing(0) == POST_OK);
    CHECK(life_post_counter_Add(7, 1, 1) == POST_NO_MAILBOX);   // no counter[7]
    uint8_t bad_bool[5] = {1, 0, 0, 0, 7};
    CHECK(life_post(life_pid_counter(0), bad_bool, 5) == -2);
    uint8_t long_msg[6] = {3, 0, 0, 0, 0, 0};
    CHECK(life_post(life_pid_counter(0), long_msg, 6) == -2);
    uint8_t bad_tag[4] = {9, 0, 0, 0};
    CHECK(life_post(life_pid_counter(0), bad_tag, 4) == -2);
    CHECK(life_post(life_pid_once(0), bad_tag, 4) == -1);       // no mailbox
    CHECK(life_post(4242, bad_tag, 4) == -1);
    // `once` ends; `counter` and `waiter` never do, so join is for `once` and waits for nothing else.
    std::thread joiner([] { life_join(); });
    CHECK(life_shutdown(SHUTDOWN_DRAIN) == 0);                   // drain: every post is seen
    joiner.join();
    CHECK(sum == 8000 + 1000000 + 6);
    CHECK(calls == 4002);
    auto m = add(5, 1);
    CHECK(life_post(life_pid_counter(0), m.data(), m.size()) == -3);
    CHECK(life_shutdown(0) == -3);
    CHECK(life_join() == 0);                                      // after the end: the run's status
    // Again, and this time cancel while posts are queued: it returns, and some may go unseen.
    CHECK(life_start() == 0);
    for (int i = 0; i < 100000; ++i) life_post(life_pid_counter(i % 2), m.data(), m.size());
    CHECK(life_shutdown(SHUTDOWN_CANCEL) == 0);
    CHECK(life_join() == 0);
    CHECK(life_join() == 0);
    // A process that panics: the run's status is -4, from shutdown and from join, and not the next run's.
    CHECK(life_start() == 0);
    CHECK(life_post_counter_Boom(1) == POST_OK);
    std::this_thread::sleep_for(std::chrono::milliseconds(50));
    CHECK(life_shutdown(SHUTDOWN_CANCEL) == -4);
    CHECK(life_join() == -4);
    CHECK(life_start() == 0);
    CHECK(life_shutdown(SHUTDOWN_DRAIN) == 0);
    CHECK(life_join() == 0);
    std::printf("life ok sum %lu\n", (unsigned long) sum.load());
    return 0;
}
