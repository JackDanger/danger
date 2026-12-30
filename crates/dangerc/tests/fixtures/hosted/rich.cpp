// C++ host of rich.dg: a catalog that keeps the last part it was given. Its effects take and give
// values in the wire form of a post: a String as a u32 length and its bytes, a struct as its
// fields, an enum (and a Result) as a u32 variant index and its fields. With BUSY=1 it answers every
// other read with `Err(Busy(count))`; with LIE=1 it gives back a level other than the one it kept,
// which `spec Catalog` does not allow, and replay finds it.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <string>
#include <vector>
#include "rich.h"  // `danger emit rich.dg --abi cpp`
static std::mutex m;
static std::string last_name;
static uint32_t last_level = 0, count = 0, reads = 0;
static bool busy = std::getenv("BUSY") != nullptr, lie = std::getenv("LIE") != nullptr;

static uint32_t u32(const uint8_t *&p) { uint32_t v; std::memcpy(&v, p, 4); p += 4; return v; }
static std::string str(const uint8_t *&p) { uint32_t n = u32(p); std::string s((const char *) p, n); p += n; return s; }
static void put32(std::vector<uint8_t> &b, uint32_t v) { uint8_t x[4]; std::memcpy(x, &v, 4); b.insert(b.end(), x, x + 4); }
static void putstr(std::vector<uint8_t> &b, const std::string &s) { put32(b, s.size()); b.insert(b.end(), s.begin(), s.end()); }

extern "C" uint32_t cat_put(const uint8_t *part, size_t len) {
    std::lock_guard l(m);
    const uint8_t *p = part;
    std::string name = str(p);
    uint32_t level = u32(p);
    if ((size_t) (p - part) != len) std::abort();
    last_name = name; last_level = level;
    return ++count;
}
extern "C" void cat_get(const uint8_t *name, size_t len, danger_put put, void *slot) {
    std::lock_guard l(m);
    const uint8_t *p = name;
    std::string asked = str(p);
    if ((size_t) (p - name) != len) std::abort();
    std::vector<uint8_t> b;
    if (busy && ++reads % 2 == 0) {
        put32(b, 1); put32(b, 1); put32(b, count);             // Err(Fault::Busy(count))
    } else if (asked == last_name) {
        put32(b, 0); putstr(b, last_name); put32(b, last_level + (lie ? 7 : 0));  // Ok(Part { .. })
    } else {
        put32(b, 1); put32(b, 0);                              // Err(Fault::Missing)
    }
    put(slot, b.data(), b.size());
}
extern "C" void cat_names(danger_put put, void *slot) {
    std::lock_guard l(m);
    std::vector<uint8_t> b;
    put32(b, 1); putstr(b, last_name);                         // vec![last_name]
    put(slot, b.data(), b.size());
}
int main() {
    int status = rich_danger_start();
    std::printf("status %d count %u last %s\n", status, count, last_name.c_str());
    return status == 0 && count == 2 ? 0 : 1;
}
