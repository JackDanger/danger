// C++ host of calls_wire.dg: checks wire-form replies from `STEM_call_bytes` and generated wrappers.
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>
#include <thread>
#include <vector>
#include "calls_wire.h"
using namespace calls_wire_abi;
using clock_ = std::chrono::steady_clock;

static int fail(const char *why) { std::printf("FAIL %s\n", why); return 1; }

static void custom_put(void *slot, const std::uint8_t *bytes, std::size_t len) {
    auto *out = static_cast<std::vector<std::uint8_t> *>(slot);
    out->assign(bytes, bytes + len);
}

template <class T>
static bool take(const std::uint8_t *&p, const std::uint8_t *end, T &out) {
    if (static_cast<std::size_t>(end - p) < sizeof(T)) return false;
    std::memcpy(&out, p, sizeof(T));
    p += sizeof(T);
    return true;
}

static bool check_found(const std::vector<std::uint8_t> &buf, std::uint32_t n, std::uint64_t extra) {
    const std::uint8_t *p = buf.data();
    const std::uint8_t *end = p + buf.size();
    std::uint32_t tag = 99, slen = 0, vlen = 0, i0 = 0, i1 = 0;
    std::uint16_t mtag = 0;
    std::uint8_t mok = 0, some = 0;
    std::uint64_t got_extra = 0;
    if (!take(p, end, tag) || tag != 0) return false;
    if (!take(p, end, slen) || slen != 2) return false;
    if (static_cast<std::size_t>(end - p) < 2) return false;
    if (std::string(reinterpret_cast<const char *>(p), 2) != "ok") return false;
    p += 2;
    if (!take(p, end, vlen) || vlen != 2) return false;
    if (!take(p, end, i0) || !take(p, end, i1) || i0 != n || i1 != n + 1) return false;
    if (!take(p, end, mtag) || mtag != 7) return false;
    if (!take(p, end, mok) || mok != 1) return false;
    if (!take(p, end, some) || some != 1) return false;
    if (!take(p, end, got_extra) || got_extra != extra) return false;
    return p == end;
}

static bool check_empty(const std::vector<std::uint8_t> &buf) {
    const std::uint8_t *p = buf.data();
    const std::uint8_t *end = p + buf.size();
    std::uint32_t tag = 99;
    std::uint8_t a = 0, b = 0;
    if (!take(p, end, tag) || tag != 1) return false;
    if (!take(p, end, a) || a != 3) return false;
    if (!take(p, end, b) || b != 1) return false;
    return p == end;
}

int main() {
    if (calls_wire_start() != 0) return fail("start");

    std::vector<std::uint8_t> out;
    if (calls_wire_call_bytes(12345, nullptr, 0, danger_wire::put_vec, &out) != -1) return fail("bad pid should be -1");
    std::uint8_t bad[3] = {9, 0, 0};
    if (calls_wire_call_bytes(calls_wire_pid_store(0), bad, 3, danger_wire::put_vec, &out) != -2) return fail("malformed should be -2");

    if (calls_wire_call_store_Get(0, 42, &out) != 0 || !check_found(out, 42, 10)) return fail("store[0] Get mismatch");

    std::vector<std::uint8_t> custom_out;
    if (calls_wire_call_store_Pair(1, custom_put, &custom_out) != 0 || !check_empty(custom_out)) return fail("store[1] Pair mismatch");

    std::vector<std::uint8_t> raw_msg;
    danger_wire::put<std::uint32_t>(raw_msg, 0u);
    danger_wire::put<std::uint32_t>(raw_msg, 9u);
    std::vector<std::uint8_t> raw_out;
    if (calls_wire_call_bytes(calls_wire_pid_store(1), raw_msg.data(), raw_msg.size(), custom_put, &raw_out) != 0 || !check_found(raw_out, 9, 11)) {
        return fail("raw call_bytes mismatch");
    }

    std::atomic<int> woken{0};
    std::thread th([&] {
        std::vector<std::uint8_t> stalled;
        if (calls_wire_call_store_Stall(0, &stalled) == -3) ++woken;
    });
    std::this_thread::sleep_for(std::chrono::milliseconds(80));
    auto before = clock_::now();
    if (calls_wire_shutdown(1) != 0) return fail("shutdown");
    th.join();
    auto took = std::chrono::duration_cast<std::chrono::milliseconds>(clock_::now() - before).count();
    if (woken != 1 || took > 2000) return fail("stalled caller was not woken promptly");
    if (calls_wire_call_store_Get(0, 1, &out) != -3) return fail("call after shutdown should be -3");

    std::printf("calls_wire ok\n");
    return 0;
}
