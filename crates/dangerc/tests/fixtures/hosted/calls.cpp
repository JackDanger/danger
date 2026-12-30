// C++ host of calls.dg: it calls the adders from many threads at once and checks each reply, then
// calls one that never replies and cancels, which must wake every caller with -3 at once.
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <thread>
#include <vector>
#include "calls.h"  // `danger emit calls.dg --abi cpp`
using namespace calls_abi;
using clock_ = std::chrono::steady_clock;

static int fail(const char *why) { std::printf("FAIL %s\n", why); return 1; }

// Calls from more threads than there are slots for waiting callers (64): each reply is the
// adder's running total, so the largest is the number of calls it took.
static int many() {
    std::vector<std::thread> threads;
    std::atomic<int> bad{0};
    std::atomic<std::uint64_t> top[2] = {0, 0};
    for (int t = 0; t < 100; ++t) {
        threads.emplace_back([&, t] {
            for (int k = 0; k < 20; ++k) {
                std::uint64_t reply = 0;
                if (calls_call_adder_Add(t % 2, 1, &reply) != 0 || reply == 0) { ++bad; return; }
                std::uint64_t seen = top[t % 2].load();
                while (reply > seen && !top[t % 2].compare_exchange_weak(seen, reply)) {}
            }
        });
    }
    for (auto &th : threads) th.join();
    if (bad != 0) return fail("a call failed");
    if (top[0] != 1000 || top[1] != 1000) return fail("an adder's total is not the calls it took");
    return 0;
}

// Callers of `Stall` wait for a reply that never comes; a cancel returns -3 to each of them at once.
static int cancelled(int mode) {
    std::vector<std::thread> threads;
    std::atomic<int> woken{0}, other{0};
    for (int t = 0; t < 4; ++t) {
        threads.emplace_back([&, t] {
            std::uint64_t reply = 0;
            int r = calls_call_adder_Stall(t % 2, &reply);
            if (r == -3) ++woken; else ++other;
        });
    }
    std::this_thread::sleep_for(std::chrono::milliseconds(100));
    auto before = clock_::now();
    if (calls_shutdown(mode) != 0) return fail("shutdown");
    for (auto &th : threads) th.join();
    auto took = std::chrono::duration_cast<std::chrono::milliseconds>(clock_::now() - before).count();
    if (woken != 4 || other != 0) return fail("a blocked caller was not woken with -3");
    if (took > 2000) return fail("the cancel took too long to wake the callers");
    std::uint64_t reply = 0;
    if (calls_call_adder_Add(0, 1, &reply) != -3) return fail("a call after shutdown is not -3");
    return 0;
}

int main() {
    if (calls_start() != 0) return fail("start");
    std::uint64_t reply = 7;
    if (calls_call(12345, nullptr, 0, &reply) != -1 || reply != 7) return fail("a call to no process is -1");
    std::uint8_t bad[3] = {9, 0, 0};
    if (calls_call(calls_pid_adder(0), bad, 3, &reply) != -2) return fail("a malformed call is -2");
    if (int r = many()) return r;
    if (int r = cancelled(1)) return r;
    // Again from the first state: a drain waits for the processes, then cancels what still waits.
    if (calls_start() != 0) return fail("start again");
    if (calls_call_adder_Add(1, 5, &reply) != 0 || reply != 5) return fail("a new run starts from 0");
    if (int r = cancelled(0)) return r;
    std::printf("calls ok\n");
    return 0;
}
