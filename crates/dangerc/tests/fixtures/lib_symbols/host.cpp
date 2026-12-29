// A C++ host that links two Danger libraries (alpha, beta) and a foreign Rust static library, each with
// its own std. `host` runs them all; `host panic` calls a Danger function that panics, which must abort
// at the C boundary and never unwind into the host's `catch`.
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <stdexcept>
#include <thread>
extern "C" int32_t alpha_danger_start();
extern "C" int32_t beta_danger_start();
extern "C" uint64_t alpha_sum(uint64_t), beta_sum(uint64_t);
extern "C" uint64_t alpha_caught(), beta_caught();
extern "C" uint64_t alpha_tls_bump(), beta_tls_bump(), foreign_tls_bump();
extern "C" uint64_t fixture_alpha_answer(), fixture_beta_answer();
extern "C" void alpha_boom();
extern "C" uint64_t foreign_allocs(), foreign_work(uint64_t);
static std::atomic<uint64_t> records[3];
extern "C" void host_record(uint64_t lib, uint64_t v) { records[lib] += v; }
#define CHECK(c) do { if (!(c)) { std::printf("FAILED %s\n", #c); return 1; } } while (0)
int main(int argc, char ** argv) {
    if (argc > 1 && std::strcmp(argv[1], "panic") == 0) {
        try { alpha_boom(); } catch (...) { std::printf("caught a Rust panic in C++\n"); return 3; }
        return 4;
    }
    int32_t a = -1, b = -1;
    std::thread ta([&]{ a = alpha_danger_start(); }), tb([&]{ b = beta_danger_start(); });
    ta.join(); tb.join();
    CHECK(a == 0 && b == 0);
    CHECK(records[1] == 2 && records[2] == 2);
    // Neither Danger library allocates through the foreign library's global allocator.
    uint64_t before = foreign_allocs();
    CHECK(alpha_sum(100000) == 4999950000ull && beta_sum(1000) == 499500ull);
    CHECK(foreign_allocs() == before);
    // The foreign library still allocates through its own.
    CHECK(foreign_work(1000) == 4 * 499500ull + 1 + 2 + 3 + 4 + 1);
    CHECK(foreign_allocs() > before);
    // Each library catches its own panics, with its own personality routine.
    CHECK(alpha_caught() == 1 && beta_caught() == 1);
    // And C++ still unwinds through the host's.
    bool cpp = false;
    try { throw std::runtime_error("c++"); } catch (const std::runtime_error &) { cpp = true; }
    CHECK(cpp);
    // Thread locals are per library and per thread.
    CHECK(alpha_tls_bump() == 1 && alpha_tls_bump() == 2 && beta_tls_bump() == 1 && foreign_tls_bump() == 1);
    uint64_t other = 0;
    std::thread([&]{ other = alpha_tls_bump() * 100 + beta_tls_bump() * 10 + foreign_tls_bump(); }).join();
    CHECK(other == 111);
    CHECK(alpha_tls_bump() == 3 && beta_tls_bump() == 2 && foreign_tls_bump() == 2);
    CHECK(fixture_alpha_answer() == 42 && fixture_beta_answer() == 43);
    std::printf("hosted two Danger libraries and a foreign Rust library\n");
    return 0;
}
