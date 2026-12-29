// C++ host of effects.dg: a Keeper with a version per partition. With LOSE=1 in the environment it
// loses every 7th answer after applying the change, which `spec Keeper` allows; with LIE=1 it says
// "applied" to a multi whose version is stale, which the spec does not allow, and replay finds it.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
extern "C" int32_t effects_danger_start();
extern "C" int32_t effects_start();
extern "C" int32_t effects_join();
static std::mutex m;
static uint64_t ver[2] = {0, 0}, commits = 0, calls = 0, last = 0;  // last: the code of the last multi
static bool lose = std::getenv("LOSE") != nullptr, lie = std::getenv("LIE") != nullptr;
extern "C" uint64_t keeper_multi(uint64_t p, uint64_t v) {
    std::lock_guard l(m);
    ++calls;
    if (lie && calls == 5) return last = 0;               // claims a commit it did not make
    if (ver[p] != v) return last = 1;
    ++ver[p]; ++commits;
    return last = (lose && calls % 7 == 0) ? 2 : 0;
}
extern "C" void keeper_get(uint64_t p, uint64_t *out, uint64_t *seen) {
    std::lock_guard l(m);
    *out = ver[p]; *seen = commits;
}
extern "C" void keeper_vers(uint64_t *out) {
    std::lock_guard l(m);
    out[0] = ver[0]; out[1] = ver[1];
}
extern "C" void keeper_stat(uint64_t p, uint64_t *v, uint64_t *c, uint64_t *l, uint64_t *v0, uint64_t *v1,
                            uint64_t *sum, uint64_t *z0, uint64_t *z1) {
    std::lock_guard l_(m);
    *v = ver[p]; *c = commits; *l = last; *v0 = ver[0]; *v1 = ver[1]; *sum = ver[0] + ver[1]; *z0 = 0; *z1 = 0;
}
int main() {
    if (effects_danger_start() != 0) return 3;
    // The run ended by itself: a join gives its status, and the library starts again from the start.
    if (effects_join() != 0) return 4;
    if (effects_start() != 0 || effects_join() != 0) return 5;
    std::printf("commits %lu ver %lu %lu\n", (unsigned long) commits, (unsigned long) ver[0], (unsigned long) ver[1]);
    return commits == ver[0] + ver[1] ? 0 : 1;
}
