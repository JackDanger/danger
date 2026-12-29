// C++ host of effects.dg: a Keeper with a version per partition. With LOSE=1 in the environment it
// loses every 7th answer after applying the change, which `spec Keeper` allows; with LIE=1 it says
// "applied" to a multi whose version is stale, which the spec does not allow, and replay finds it.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
extern "C" int32_t effects_danger_start();
static std::mutex m;
static uint64_t ver[2] = {0, 0}, commits = 0, calls = 0;
static bool lose = std::getenv("LOSE") != nullptr, lie = std::getenv("LIE") != nullptr;
extern "C" uint64_t keeper_multi(uint64_t p, uint64_t v) {
    std::lock_guard l(m);
    ++calls;
    if (lie && calls == 5) return 0;                      // claims a commit it did not make
    if (ver[p] != v) return 1;
    ++ver[p]; ++commits;
    return (lose && calls % 7 == 0) ? 2 : 0;
}
extern "C" void keeper_get(uint64_t p, uint64_t *out, uint64_t *seen) {
    std::lock_guard l(m);
    *out = ver[p]; *seen = commits;
}
int main() {
    if (effects_danger_start() != 0) return 3;
    std::printf("commits %lu ver %lu %lu\n", (unsigned long) commits, (unsigned long) ver[0], (unsigned long) ver[1]);
    return commits == ver[0] + ver[1] ? 0 : 1;
}
