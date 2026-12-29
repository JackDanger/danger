// C++ host: posts events, performs the Keeper effect, collects replies.
#include <condition_variable>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <mutex>
#include <thread>
#include <vector>
extern "C" int32_t rt_danger_start();
extern "C" uint64_t rt_part_of(uint64_t);
static std::mutex m; static std::condition_variable cv; static std::deque<uint64_t> q;
static std::mutex km; static uint64_t keeper[2] = {0, 0};
static std::mutex rm; static std::vector<std::pair<uint64_t,uint64_t>> replies;
extern "C" uint64_t host_next_event() { std::unique_lock l(m); cv.wait(l, []{ return !q.empty(); }); auto e = q.front(); q.pop_front(); return e; }
extern "C" uint64_t host_keeper_multi(uint64_t p, uint64_t v) { std::lock_guard l(km); if (keeper[p] != v) return 1; ++keeper[p]; return 0; }
extern "C" void host_reply(uint64_t e, uint64_t c) { std::lock_guard l(rm); replies.emplace_back(e, c); }
int main() {
    std::thread rt([]{ rt_danger_start(); });
    for (uint64_t i = 1; i <= 1000; ++i) { std::lock_guard l(m); q.push_back(i); cv.notify_one(); }
    { std::lock_guard l(m); q.push_back(0); cv.notify_one(); }
    rt.join();
    if (rt_part_of(3) != 1) return 2;
    std::size_t ok = 0; for (auto & [e, c] : replies) ok += c == 0;
    std::printf("replies %zu ok %zu keeper %lu %lu\n", replies.size(), ok, keeper[0], keeper[1]);
    return (ok == 1000 && keeper[0] + keeper[1] == 1000) ? 0 : 1;
}
