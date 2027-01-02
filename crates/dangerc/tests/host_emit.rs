//! `danger host FILE.dg --header OUT.h`: a model's cells, anchors, tasks and jobs as C++ types
//! (docs/host-emit.md). The model's claims are checked and proved over the cells' lowering, and the
//! emitted header refuses at run time and at compile time what the model refuses.
#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};
use std::process::Output;

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/host_emit").join(name)
}

fn scratch(name: &str, text: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("host_emit");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join(name);
    std::fs::write(&file, text).unwrap();
    file
}

fn run(args: &[&str]) -> (i32, String, String) {
    let Output { status, stdout, stderr } = start::danger().args(args).output().expect("danger runs");
    (status.code().unwrap_or(-1), String::from_utf8_lossy(&stdout).into_owned(), String::from_utf8_lossy(&stderr).into_owned())
}

/// ClickHouse's warnings (cmake/warnings.cmake), and the ones a host header must pass besides.
const FLAGS: &[&str] = &["-std=c++20", "-Werror", "-Weverything", "-Wno-c++98-compat", "-Wno-c++98-compat-pedantic", "-Wno-c++20-compat", "-Wno-pre-c++20-compat-pedantic", "-Wno-padded", "-Wno-unsafe-buffer-usage", "-Wno-switch-default", "-Wno-switch-enum", "-Wno-global-constructors", "-Wno-exit-time-destructors", "-Wno-missing-variable-declarations", "-Wno-sign-conversion", "-Wno-thread-safety-negative", "-Wno-missing-noreturn", "-Wno-unused-template", "-Wno-weak-vtables", "-Wthread-safety", "-Wctad-maybe-unsupported", "-Wshadow", "-Wold-style-cast", "-Wundef"];

fn clang() -> Option<&'static str> {
    ["clang++", "clang++-21", "clang++-19", "clang++-18"].into_iter().find(|c| std::process::Command::new(c).arg("--version").output().is_ok_and(|o| o.status.success()))
}

#[test]
fn a_refused_transition_and_a_task_that_outlives_its_anchor_break_their_claims() {
    let file = fixture("cells.dg");
    let (code, out, err) = run(&["test", file.to_str().unwrap()]);
    assert_eq!(code, 0, "{out}{err}");
    let text = out + &err;
    assert!(text.contains(" matched, 0 failed"), "{text}");
    for said in ["violates drop_state_tomb_refused", "violates merge_task_within_parts"] {
        assert!(text.contains(said), "{said} in {text}");
    }
}

#[test]
fn prove_proves_no_run_takes_a_transition_whose_guard_is_false() {
    let file = scratch("proved.dg", &std::fs::read_to_string(fixture("proved.dg")).unwrap());
    let (code, out, err) = run(&["test", file.to_str().unwrap()]);
    assert_eq!(code, 0, "{out}{err}");
    let (code, out, err) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
    assert_eq!(code, 0, "{out}{err}");
    for said in ["invariant `drop_state_tomb_refused`: proved for runs of every length", "invariant `one_drop`: proved for runs of every length"] {
        assert!(out.contains(said), "{said} in {out}");
    }
}

#[test]
fn the_lowering_refuses_what_the_cell_does_not_allow() {
    let base = "shared m: Mutex<bool> level 5 = false;\ncell c guarded by m { var n: u64 = 0; transition bump() notifies all { n = n + 1; } wait moved(seen: u64) until n != seen; }\ncell a { var on: bool = false; transition set() { on = true; } }\n";
    for (body, said) in [
        ("proc p { c.bump(); }", "is outside a `lock .. = m { .. }` block: the cell is guarded by `m`"),
        ("proc p { let x: u64 = c.n; }", "is outside a `lock .. = m { .. }` block: the cell is guarded by `m`"),
        ("proc p { store a.on = true; }", "is written only by the transitions of cell `a`"),
        ("proc p { a.on = true; }", "is written only by the transitions of cell `a`"),
        ("proc p { a.nope(); }", "has no transition `nope`"),
        ("proc p { let s: u64 = 0; lock g = m { if true { c.wait_moved(s); } } }", "is a statement of the body of the `lock`"),
        ("cell b { var x: u64 = 0; transition t() { x = x << 1; } }\nproc p { }", "`<<` is not allowed"),
        ("cell b { var x: u64 = 0; transition t() when !x { x = 1; } }\nproc p { }", "`!` negates a `bool`"),
        ("cell b { var x: u8 = 0; var y: u64 = 0; transition t() { y = x + y; } }\nproc p { }", "a cell does not convert between widths"),
    ] {
        let file = scratch("refused.dg", &format!("{base}{body}\n"));
        let (code, out, err) = run(&["check", file.to_str().unwrap()]);
        assert_ne!(code, 0, "{body}: {out}{err}");
        assert!(err.contains(said) || out.contains(said), "{body}: {said} in {out}{err}");
    }
    // A guarded cell's mutex is a type of the locks header.
    let file = fixture("cells.dg");
    let (code, _, err) = run(&["host", file.to_str().unwrap(), "--header", "-"]);
    assert_ne!(code, 0);
    assert!(err.contains("give its path with --locks-include"), "{err}");
}

#[test]
fn the_header_refuses_at_run_time_and_at_compile_time_what_the_model_refuses() {
    let file = fixture("cells.dg");
    let (code, locks, err) = run(&["locks", file.to_str().unwrap(), "--header", "-", "--guards"]);
    assert_eq!(code, 0, "{err}");
    let locks_h = scratch("HostLocks.h", &locks);
    let (code, header, err) = run(&["host", file.to_str().unwrap(), "--header", "-", "--locks-include", locks_h.to_str().unwrap()]);
    assert_eq!(code, 0, "{err}");
    for said in [
        "enum class Transition : std::uint32_t { drop_state_leave = 0, drop_state_rejoin = 1, drop_state_tomb = 2, sync_state_synced = 3 };",
        "template <class Host>\nclass drop_state",
        "template <class Host, class Mutex>\nclass sync_state",
        "if (danger_word.compare_exchange_weak(danger_seen, danger_encode(danger_next), std::memory_order_seq_cst, std::memory_order_seq_cst))",
        "void wait_progressed(Mutex & held, std::uint64_t seen) DANGER_HOST_REQUIRES(held)",
        "#define DANGER_CELL_sync_state(Host, Mutex) ::danger::host::cell::sync_state<Host, Mutex> sync_state{state_mutex}",
        "#define DANGER_ANCHOR_parts(Host) ::danger::host::Anchored<::danger::host::Anchor::parts, Host> parts",
    ] {
        assert!(header.contains(said), "{said} in {header}");
    }
    let Some(clang) = clang() else { return };
    let h = scratch("HostCells.h", &header);
    let cpp = scratch("host.cpp", &HOST_CPP.replace("CELLS_H", &h.display().to_string()));
    let exe = cpp.with_extension("out");
    let compile = |define: Option<&str>| {
        let mut c = std::process::Command::new(clang);
        c.args(FLAGS).arg("-pthread").arg(&cpp);
        match define {
            Some(d) => c.args([d, "-fsyntax-only"]),
            None => c.arg("-O2").arg("-o").arg(&exe),
        };
        let o = c.output().unwrap();
        (o.status.success(), String::from_utf8_lossy(&o.stderr).into_owned())
    };
    let (ok, text) = compile(None);
    assert!(ok, "{text}");
    // At run time: a refused transition reaches the Host, try_ says false, a guarded call without
    // its mutex is refused, a wait wakes on the emitted notify, and the users of an anchor count.
    let o = std::process::Command::new(&exe).output().unwrap();
    let out = String::from_utf8_lossy(&o.stdout);
    assert!(o.status.success(), "{out}");
    for said in ["try_tomb again: false", "refused drop_state.tomb", "unguarded sync_state", "woke at 1", "timed out: true", "users 3", "users after 0 refused 2"] {
        assert!(out.contains(said), "{said} in {out}");
    }
    // An anchor released while a task that captures it is active.
    let o = std::process::Command::new(&exe).arg("outlived").output().unwrap();
    let out = String::from_utf8_lossy(&o.stdout);
    assert!(!o.status.success() && out.contains("outlived: parts by merge_task"), "{out}");
    // At compile time: the storage is private and has no assignment, and a guarded transition needs its mutex.
    let (ok, text) = compile(Some("-DBAD_STORE"));
    assert!(!ok && text.contains("'danger_word' is a private member") && text.contains("deleted operator '='"), "{text}");
    let (ok, text) = compile(Some("-DBAD_LOCK"));
    assert!(!ok && text.contains("calling function 'synced' requires holding mutex 's.state_mutex' exclusively"), "{text}");
}

#[test]
fn a_wait_takes_only_the_cells_it_reads_and_anchor_is_declared_without_anchors() {
    let file = fixture("waits.dg");
    let (code, locks, err) = run(&["locks", file.to_str().unwrap(), "--header", "-", "--guards"]);
    assert_eq!(code, 0, "{err}");
    let locks_h = scratch("WaitsLocks.h", &locks);
    let (code, header, err) = run(&["host", file.to_str().unwrap(), "--header", "-", "--locks-include", locks_h.to_str().unwrap()]);
    assert_eq!(code, 0, "{err}");
    for said in [
        "void wait_moved(Mutex & held, std::uint64_t seen) DANGER_HOST_REQUIRES(held)",
        "void wait_moved_or_fired(Mutex & held, const watch<Host> & watch_cell, std::uint64_t seen, std::uint64_t g) DANGER_HOST_REQUIRES(held)",
        "enum class Anchor : std::uint32_t {  };",
        "static void outlived(Anchor, const char *) noexcept",
    ] {
        assert!(header.contains(said), "{said} in {header}");
    }
    assert!(!header.contains("wait_moved(Mutex & held, const watch"), "{header}");
    let Some(clang) = clang() else { return };
    let h = scratch("WaitsCells.h", &header);
    let cpp = scratch("waits.cpp", &WAITS_CPP.replace("CELLS_H", &h.display().to_string()));
    let o = std::process::Command::new(clang).args(FLAGS).args(["-Wunused-parameter", "-pthread", "-fsyntax-only"]).arg(&cpp).output().unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
}

#[test]
fn a_stop_ends_the_waits_that_name_it_and_a_wait_that_names_none_sleeps_for_ever() {
    let file = fixture("stops.dg");
    let (code, out, err) = run(&["test", file.to_str().unwrap()]);
    assert_eq!(code, 0, "{out}{err}");
    assert!((out.clone() + &err).contains("4 matched, 0 failed"), "{out}{err}");
    // An atomic cell's wait is woken by the transitions that notify it; one that does not leaves it asleep.
    let watch = "cell watch { var fired: u8 = 0; transition fire() notifies all { fired = 1; } wait changed(seen: u8) until fired != seen; }\nproc watcher { watch.wait_changed(0); }\nproc firer { watch.fire(); }\n";
    let file = scratch("watch.dg", watch);
    let (code, out, err) = run(&["check", file.to_str().unwrap(), "--brief"]);
    assert_eq!(code, 0, "{out}{err}");
    let file = scratch("watch_silent.dg", &watch.replace(" notifies all", ""));
    let (code, out, err) = run(&["check", file.to_str().unwrap(), "--brief"]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(out.contains("watch_lost_wakeup"), "{out}");
    // A deadline ends a wait with `false`, and a stop that comes first ends it too.
    let timed = "clock;\nstop killed;\ncell watch { var fired: u8 = 0; transition fire() notifies all { fired = 1; } wait changed(seen: u8) until fired != seen unless killed; }\nproc watcher { let ok: bool = watch.wait_changed(0) for 2; assert!(!ok); }\n";
    let file = scratch("watch_timed.dg", timed);
    let (code, out, err) = run(&["check", file.to_str().unwrap(), "--brief"]);
    assert_eq!(code, 0, "{out}{err}");
    let file = scratch("watch_fired.dg", &format!("{timed}proc firer {{ watch.fire(); }}\n"));
    let (code, out, err) = run(&["check", file.to_str().unwrap(), "--brief"]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(out.contains("panic"), "{out}");
}

#[test]
fn prove_proves_a_stop_leaves_no_waiter_asleep_for_runs_of_every_length() {
    for (name, claim) in [("stop_proved", "sync_state_lost_wakeup"), ("watch_proved", "watch_lost_wakeup")] {
        let file = scratch(&format!("{name}.dg"), &std::fs::read_to_string(fixture(&format!("{name}.dg"))).unwrap());
        std::fs::write(file.with_extension("proof"), std::fs::read_to_string(fixture(&format!("{name}.proof"))).unwrap()).unwrap();
        let (code, out, err) = run(&["prove", file.to_str().unwrap()]);
        assert_eq!(code, 0, "{out}{err}");
        for said in [format!("invariant `{claim}`: proved for runs of every length"), "`deadlock`: proved for runs of every length".to_string()] {
            assert!(out.contains(&said), "{said} in {out}");
        }
    }
}

#[test]
fn the_lowering_refuses_a_stoppable_wait_whose_outcome_is_dropped() {
    let base = "shared m: Mutex<bool> level 5 = false;\nstop killed;\ncell c guarded by m { var n: u64 = 0; transition bump() notifies all { n = n + 1; } wait moved(seen: u64) until n != seen unless killed; }\n";
    for (body, said) in [
        ("proc p { let s: u64 = 0; lock g = m { c.wait_moved(s); } }", "its outcome is a `bool` the code must handle"),
        ("proc p { lock g = m { killed.stop(); } }", "call it outside the `lock .. = m` block"),
        ("proc p { killed.stop(); }\ninvariant i: killed.stop();", "a stop has `killed.stop();`"),
        ("cell d guarded by m { var n: u64 = 0; wait w() until n != 0 unless nope; }\nproc p { }", "there is no `stop nope;`"),
        ("cell d guarded by m { var n: u64 = 0; wait w(killed: u64) until n != killed unless killed; }\nproc p { }", "has the name of a stop"),
        ("cell d { var a: u64 = 0; var b: u64 = 0; wait w() until a != b; }\nproc p { }", "only when its vars fit in 64 bits"),
        ("cell d { var a: u64 = 0; var b: u64 = 0; transition t() notifies all { a = 1; } }\nproc p { }", "only when its vars fit in 64 bits"),
        ("stop c;\nproc p { }", "names two cells, anchors or stops"),
    ] {
        let file = scratch("stop_refused.dg", &format!("{base}{body}\n"));
        let (code, out, err) = run(&["check", file.to_str().unwrap()]);
        assert_ne!(code, 0, "{body}: {out}{err}");
        assert!(err.contains(said) || out.contains(said), "{body}: {said} in {out}{err}");
    }
}

#[test]
fn the_header_ends_a_killed_a_shut_down_and_a_timed_out_wait_and_refuses_one_whose_outcome_is_dropped() {
    let file = fixture("stops.dg");
    let (code, locks, err) = run(&["locks", file.to_str().unwrap(), "--header", "-", "--guards"]);
    assert_eq!(code, 0, "{err}");
    let locks_h = scratch("StopsLocks.h", &locks);
    let (code, header, err) = run(&["host", file.to_str().unwrap(), "--header", "-", "--locks-include", locks_h.to_str().unwrap()]);
    assert_eq!(code, 0, "{err}");
    for said in [
        "enum class Stop : std::uint32_t { killed = 0, shutdown = 1 };",
        "enum class Wait : std::uint32_t { sync_state_progressed = 0, sync_state_progressed_only = 1, watch_changed = 2 };",
        "enum class Woke : std::uint8_t { ready = 0, timed_out = 1, stopped = 2 };",
        "[[nodiscard]] bool wait_progressed(Mutex & held, StopSource<Stop::killed, Host> & killed, StopSource<Stop::shutdown, Host> & shutdown, std::uint64_t seen) DANGER_HOST_REQUIRES(held)",
        "void wait_progressed_only(Mutex & held, std::uint64_t seen) DANGER_HOST_REQUIRES(held)",
        "[[nodiscard]] bool wait_changed(StopSource<Stop::shutdown, Host> & shutdown, std::uint8_t seen)",
        "[[nodiscard]] bool wait_changed_until(const std::chrono::time_point<Clock, Duration> & deadline, StopSource<Stop::shutdown, Host> & shutdown, std::uint8_t seen)",
        "#define DANGER_STOP_shutdown(Host) ::danger::host::StopSource<::danger::host::Stop::shutdown, Host> shutdown",
    ] {
        assert!(header.contains(said), "{said} in {header}");
    }
    let Some(clang) = clang() else { return };
    let h = scratch("StopsCells.h", &header);
    let cpp = scratch("stops.cpp", &STOPS_CPP.replace("CELLS_H", &h.display().to_string()));
    let exe = cpp.with_extension("out");
    let compile = |define: Option<&str>| {
        let mut c = std::process::Command::new(clang);
        c.args(FLAGS).arg("-pthread").arg(&cpp);
        match define {
            Some(d) => c.args([d, "-fsyntax-only"]),
            None => c.arg("-O2").arg("-o").arg(&exe),
        };
        let o = c.output().unwrap();
        (o.status.success(), String::from_utf8_lossy(&o.stderr).into_owned())
    };
    let (ok, text) = compile(None);
    assert!(ok, "{text}");
    // At run time: a kill ends the query's wait, a stop before the wait ends it at once, a deadline and a
    // notify end theirs, an untimed wait under a leveled lock is refused, and a shutdown ends every wait
    // that names it, of both cells, once; the trace hooks see each wait and stop.
    let o = std::process::Command::new(&exe).output().unwrap();
    let out = String::from_utf8_lossy(&o.stdout);
    assert!(o.status.success(), "{out}");
    // The query may say that it woke before the thread that kills it says that it did.
    let (killed, _) = out.split_once("killed query: false\n").unwrap_or_else(|| panic!("{out}"));
    let mut killed: Vec<&str> = killed.lines().collect();
    killed.sort_unstable();
    assert_eq!(killed, ["stopped killed", "woke sync_state.progressed stopped"], "{out}");
    for said in [
        "stopped before: false",
        "woke sync_state.progressed timed_out\ndeadline: false",
        "woke watch.changed ready\nfired: true",
        "unguarded watch",
        "shutdown ended 4 of 4, stops 3, slept 1, notifies 1",
    ] {
        assert!(out.contains(said), "{said} in {out}");
    }
    // At compile time: the outcome of a stoppable wait is used, its stops are the model's, and its mutex is held.
    let (ok, text) = compile(Some("-DBAD_DISCARD"));
    assert!(!ok && text.contains("ignoring return value of function declared with 'nodiscard' attribute"), "{text}");
    let (ok, text) = compile(Some("-DBAD_STOP"));
    assert!(!ok && text.contains("cannot bind to a value of unrelated type 'StopSource<::danger::host::Stop::shutdown"), "{text}");
    let (ok, text) = compile(Some("-DBAD_LOCK"));
    assert!(!ok && text.contains("calling function 'wait_progressed' requires holding mutex 's.state_mutex' exclusively"), "{text}");
}

/// A host of `stops.dg`: a Host with every trace hook of the waits, a query killed while it waits, a deadline,
/// an atomic cell's notify, and a shutdown of four waiters.
const STOPS_CPP: &str = r#"#include "CELLS_H"
#include <atomic>
#include <cstdio>
#include <cstring>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
namespace dh = danger::host;
namespace dl = danger::locks;
static std::atomic<int> sleeps{0};
static std::atomic<int> stops{0};
static std::atomic<int> notifies{0};
struct Traced : dl::Untraced
{
    static void refused(dh::Transition) {}
    static void unguarded(dh::Cell c) { throw std::logic_error(std::string("unguarded ") + dh::cell_names[static_cast<unsigned>(c)]); }
    static void outlived(dh::Anchor, const char *) noexcept {}
    static void waiting(dh::Wait, const void *) noexcept { sleeps.fetch_add(1); }
    static void woke(dh::Wait w, const void *, dh::Woke how) noexcept
    {
        std::printf("woke %s %s\n", dh::wait_names[static_cast<unsigned>(w)], dh::woke_names[static_cast<unsigned>(how)]);
        std::fflush(stdout);
    }
    static void stopped(dh::Stop s, const void *) noexcept
    {
        stops.fetch_add(1);
        std::printf("stopped %s\n", dh::stop_names[static_cast<unsigned>(s)]);
        std::fflush(stdout);
    }
    static void notified(dh::Cell, const void *) noexcept { notifies.fetch_add(1); }
};
using M = dl::mutex::state_mutex<Traced>;
struct S
{
    DANGER_CELL_watch(Traced);
    DANGER_MUTEX_state_mutex(Traced);
    DANGER_CELL_sync_state(Traced, M);
    DANGER_STOP_shutdown(Traced);
};
using Killed = dh::StopSource<dh::Stop::killed, Traced>;
static void settle()
{
    std::this_thread::sleep_for(std::chrono::milliseconds(30));
}
int main()
{
    S s;
    // A query killed while it waits returns false.
    {
        Killed killed;
        bool got = true;
        std::thread query([&]
        {
            dl::Guard g(s.state_mutex);
            got = s.sync_state.wait_progressed(s.state_mutex, killed, s.shutdown, std::uint64_t{0});
        });
        settle();
        killed.stop();
        query.join();
        std::printf("killed query: %s\n", got ? "true" : "false");
    }
    // A killed token ends a later wait at once.
    {
        Killed killed;
        killed.stop();
        dl::Guard g(s.state_mutex);
        bool got = s.sync_state.wait_progressed(s.state_mutex, killed, s.shutdown, std::uint64_t{0});
        std::printf("stopped before: %s\n", got ? "true" : "false");
    }
    // A deadline returns false, and a notify wakes the waiter with true.
    {
        Killed killed;
        dl::Guard g(s.state_mutex);
        bool got = s.sync_state.wait_progressed_until(s.state_mutex, std::chrono::steady_clock::now() + std::chrono::milliseconds(5), killed, s.shutdown, std::uint64_t{0});
        std::printf("deadline: %s\n", got ? "true" : "false");
    }
    {
        bool got = false;
        std::thread watcher([&] { got = s.watch.wait_changed(s.shutdown, std::uint8_t{0}); });
        settle();
        s.watch.fire();
        watcher.join();
        std::printf("fired: %s\n", got ? "true" : "false");
    }
    // A wait with no deadline under a leveled lock it does not release is refused.
    try
    {
        dl::Guard g(s.state_mutex);
        bool got = s.watch.wait_changed(s.shutdown, std::uint8_t{1});
        std::printf("not refused %d\n", got);
    }
    catch (const std::logic_error & e)
    {
        std::printf("%s\n", e.what());
    }
    // A shutdown wakes every waiter: of both cells, whatever their tokens.
    {
        std::atomic<int> ended{0};
        std::vector<Killed> tokens(3);
        std::vector<std::thread> waiters;
        for (int k = 0; k < 3; ++k)
            waiters.emplace_back([&, k]
            {
                dl::Guard g(s.state_mutex);
                if (!s.sync_state.wait_progressed(s.state_mutex, tokens[static_cast<std::size_t>(k)], s.shutdown, std::uint64_t{0}))
                    ended.fetch_add(1);
            });
        waiters.emplace_back([&] { if (!s.watch.wait_changed(s.shutdown, std::uint8_t{1})) ended.fetch_add(1); });
        settle();
        s.shutdown.stop();
        s.shutdown.stop();
        for (auto & t : waiters)
            t.join();
        std::printf("shutdown ended %d of 4, stops %d, slept %d, notifies %d\n", ended.load(), stops.load(), sleeps.load() >= 4 ? 1 : 0, notifies.load());
    }
#ifdef BAD_DISCARD
    {
        Killed killed;
        dl::Guard g(s.state_mutex);
        s.sync_state.wait_progressed(s.state_mutex, killed, s.shutdown, std::uint64_t{0});
    }
#endif
#ifdef BAD_STOP
    {
        dl::Guard g(s.state_mutex);
        bool got = s.sync_state.wait_progressed(s.state_mutex, s.shutdown, s.shutdown, std::uint64_t{0});
        static_cast<void>(got);
    }
#endif
#ifdef BAD_LOCK
    {
        Killed killed;
        bool got = s.sync_state.wait_progressed(s.state_mutex, killed, s.shutdown, std::uint64_t{0});
        static_cast<void>(got);
    }
#endif
    return 0;
}
"#;

#[test]
fn an_effect_is_performed_only_with_its_trace_event_and_trace_check_refuses_what_the_model_does_not_declare() {
    let file = fixture("effects.dg");
    let (code, out, err) = run(&["test", file.to_str().unwrap()]);
    assert_eq!(code, 0, "{out}{err}");
    let (code, locks, err) = run(&["locks", file.to_str().unwrap(), "--header", "-", "--guards"]);
    assert_eq!(code, 0, "{err}");
    let locks_h = scratch("EffectsLocks.h", &locks);
    let (code, header, err) = run(&["host", file.to_str().unwrap(), "--header", "-", "--locks-include", locks_h.to_str().unwrap()]);
    assert_eq!(code, 0, "{err}");
    for said in [
        "enum class Effect : std::uint32_t { keeper_multi = 0, keeper_member = 1, s3_put = 2, s3_remove = 3 };",
        "inline constexpr std::size_t effect_arity[] = { 2, 0, 1, 2 };",
        "inline constexpr const char * effect_arg_names[] = { \"op\", \"id\", \"key\", \"key\", \"force\" };",
        "/// `effect s3_remove(key: u64, force: bool) by S3.remove`\ntemplate <class Host>\nstruct Perform<Effect::s3_remove, Host>",
        "decltype(auto) keeper_multi(F && danger_perform, std::uint64_t op, std::uint64_t id)",
        "::danger::locks::blocking<Host>(::danger::locks::Effect::s3_put);",
        "static void begin(Effect, const std::uint64_t *, std::size_t) noexcept",
    ] {
        assert!(header.contains(said), "{said} in {header}");
    }
    // s3_remove is not blocking: no lock check before it.
    assert!(!header.contains("::danger::locks::Effect::s3_remove"), "{header}");
    // An argument the trace cannot record is refused.
    let odd = scratch("odd_effect.dg", "spec S3 { var n: u64 = 0; action put(keys: [u64; 2]) { n = n + 1; } }\neffect s3_put(keys: [u64; 2]) by S3.put;\nproc p { s3_put([1, 2]); }\n");
    let (code, _, err) = run(&["host", odd.to_str().unwrap(), "--header", "-"]);
    assert_ne!(code, 0);
    assert!(err.contains("its argument `keys` is a `[u64; 2]`"), "{err}");
    let Some(clang) = clang() else { return };
    let h = scratch("EffectsCells.h", &header);
    let cpp = scratch("effects.cpp", &EFFECTS_CPP.replace("CELLS_H", &h.display().to_string()));
    let exe = cpp.with_extension("out");
    let compile = |define: Option<&str>| {
        let mut c = std::process::Command::new(clang);
        c.args(FLAGS).arg("-pthread").arg(&cpp);
        match define {
            Some(d) => c.args([d, "-fsyntax-only"]),
            None => c.arg("-O2").arg("-o").arg(&exe),
        };
        let o = c.output().unwrap();
        (o.status.success(), String::from_utf8_lossy(&o.stderr).into_owned())
    };
    let (ok, text) = compile(None);
    assert!(ok, "{text}");
    // At run time: each effect records its begin with its arguments and its end, when it throws too, and a
    // blocking one under a lock the model does not hold across it is refused before it begins.
    let o = std::process::Command::new(&exe).output().unwrap();
    let out = String::from_utf8_lossy(&o.stdout).into_owned();
    assert!(o.status.success(), "{out}");
    for said in [
        "threw ZSESSIONEXPIRED",
        "held across s3_put 0",
        "ok 1 member 1 puts 1",
        "{\"thread\": 1, \"op\": \"begin\", \"effect\": \"keeper_multi\", \"args\": [1, 9]}\n{\"thread\": 1, \"op\": \"end\", \"effect\": \"keeper_multi\"}",
        "{\"thread\": 1, \"op\": \"begin\", \"effect\": \"s3_remove\", \"args\": [1, 1]}",
    ] {
        assert!(out.contains(said), "{said} in {out}");
    }
    // The trace it wrote names only what the model declares.
    let events: String = out.lines().filter(|l| l.starts_with('{')).map(|l| format!("{l}\n")).collect();
    let more = "{\"thread\": 2, \"op\": \"acquire\", \"lock\": \"state_mutex\"}\n{\"thread\": 2, \"op\": \"transition\", \"name\": \"drop_state.tomb\"}\n{\"thread\": 2, \"op\": \"release\", \"lock\": \"state_mutex\"}\n{\"thread\": 3, \"op\": \"stop\", \"name\": \"shutdown\"}\n";
    let trace = scratch("effects.jsonl", &format!("{events}{more}"));
    let (code, said, err) = run(&["trace", "check", file.to_str().unwrap(), trace.to_str().unwrap()]);
    assert_eq!(code, 0, "{said}{err}");
    assert!(said.contains("KEPT: 14 events of 3 threads"), "{said}");
    for (event, message) in [
        ("{\"thread\": 1, \"op\": \"begin\", \"effect\": \"s3_delete\", \"args\": [1]}", "performs `s3_delete`, and the model declares no such effect"),
        ("{\"thread\": 1, \"op\": \"begin\", \"effect\": \"s3_put\"}", "the begin of `s3_put` gives its `args`"),
        ("{\"thread\": 1, \"op\": \"begin\", \"effect\": \"s3_put\", \"args\": [1, 2]}", "`s3_put` takes 1 argument (key: u64), and the event gives 2"),
        ("{\"thread\": 1, \"op\": \"begin\", \"effect\": \"s3_remove\", \"args\": [1, 2]}", "`s3_remove`'s argument `force` is a `bool`, and the event gives 2"),
        ("{\"thread\": 1, \"op\": \"transition\", \"name\": \"drop_state.rejoin\"}", "the model declares no transition `drop_state.rejoin`"),
        ("{\"thread\": 1, \"op\": \"stop\", \"name\": \"killed\"}", "the model declares no stop `killed`"),
        ("{\"thread\": 1, \"op\": \"acquire\", \"lock\": \"nope\"}", "the model declares no such lock"),
        ("{\"thread\": 1, \"op\": \"commit\", \"name\": \"x\"}", "not `commit`"),
    ] {
        let trace = scratch("undeclared.jsonl", &format!("{events}{event}\n"));
        let (code, said, err) = run(&["trace", "check", file.to_str().unwrap(), trace.to_str().unwrap(), "--json"]);
        assert_eq!(code, 1, "{event}: {said}{err}");
        assert!(said.contains("\"rule\":\"undeclared\"") && said.contains(message), "{event}: {message} in {said}");
    }
    // `danger locks --trace` reads only lock and effect events: those of the cells and stops are for `trace check`.
    let (code, said, err) = run(&["locks", file.to_str().unwrap(), "--trace", trace.to_str().unwrap()]);
    assert_eq!(code, 4, "{said}{err}");
    // At compile time: only the traced call makes the token an implementation takes, and it is E's own.
    let (ok, text) = compile(Some("-DBAD_FORGE"));
    assert!(!ok && text.contains("calling a private constructor of class 'danger::host::Performing<danger::host::Effect::s3_put>'"), "{text}");
    let (ok, text) = compile(Some("-DBAD_OTHER"));
    assert!(!ok && text.contains("no matching function for call to object of type"), "{text}");
}

/// A host of `effects.dg`: a Host that writes the trace `danger trace check` reads, and implementations of the
/// effects that take the token of the call that traces them.
const EFFECTS_CPP: &str = r#"#include "CELLS_H"
#include <cstdio>
#include <stdexcept>
#include <string>
namespace dh = danger::host;
namespace dl = danger::locks;
static std::string trace;
/// Writes the trace `danger trace check` reads: one JSON object per event.
struct Recording : dl::Untraced
{
    static void refused(dh::Transition) {}
    static void outlived(dh::Anchor, const char *) noexcept {}
    static void held_across(dl::Lock held, dl::Effect effect)
    {
        throw std::logic_error(std::string("held across ") + dh::effect_names[static_cast<unsigned>(effect)] + " " + std::to_string(static_cast<unsigned>(held)));
    }
    static void begin(dh::Effect e, const std::uint64_t * args, std::size_t count) noexcept
    {
        trace += std::string("{\"thread\": 1, \"op\": \"begin\", \"effect\": \"") + dh::effect_names[static_cast<unsigned>(e)] + "\", \"args\": [";
        for (std::size_t k = 0; k < count; ++k)
            trace += (k ? ", " : "") + std::to_string(args[k]);
        trace += "]}\n";
    }
    static void end(dh::Effect e) noexcept
    {
        trace += std::string("{\"thread\": 1, \"op\": \"end\", \"effect\": \"") + dh::effect_names[static_cast<unsigned>(e)] + "\"}\n";
    }
};
/// The host's implementations: each takes the token that only the traced call makes.
struct Storage
{
    int puts = 0;
    bool put(const dh::Performing<dh::Effect::s3_put> &, std::uint64_t key)
    {
        ++puts;
        return key == 1;
    }
    void multi(const dh::Performing<dh::Effect::keeper_multi> &, std::uint64_t, std::uint64_t id)
    {
        if (id == 9)
            throw std::runtime_error("ZSESSIONEXPIRED");
    }
};
struct S
{
    DANGER_MUTEX_state_mutex(Recording);
};
int main()
{
    Storage st;
    bool ok = dh::effect::s3_put<Recording>([&](const auto & token, std::uint64_t key) { return st.put(token, key); }, 1);
    dh::effect::keeper_multi<Recording>([&](const auto & token, std::uint64_t op, std::uint64_t id) { st.multi(token, op, id); }, 1, 2);
    try
    {
        dh::effect::keeper_multi<Recording>([&](const auto & token, std::uint64_t op, std::uint64_t id) { st.multi(token, op, id); }, 1, 9);
    }
    catch (const std::runtime_error & e)
    {
        std::printf("threw %s\n", e.what());
    }
    bool member = dh::effect::keeper_member<Recording>([](const dh::Performing<dh::Effect::keeper_member> &) { return true; });
    dh::effect::s3_remove<Recording>([](const dh::Performing<dh::Effect::s3_remove> &, std::uint64_t, bool) {}, 1, true);
    S s;
    try
    {
        dl::Guard g(s.state_mutex);
        dh::effect::s3_put<Recording>([&](const auto & token, std::uint64_t key) { return st.put(token, key); }, 2);
    }
    catch (const std::logic_error & e)
    {
        std::printf("%s\n", e.what());
    }
#ifdef BAD_FORGE
    st.put(dh::Performing<dh::Effect::s3_put>{}, 1);
#endif
#ifdef BAD_OTHER
    dh::effect::s3_put<Recording>([&](const dh::Performing<dh::Effect::keeper_multi> &, std::uint64_t) { return true; }, 1);
#endif
    std::printf("ok %d member %d puts %d\n%s", ok, member, st.puts, trace.c_str());
    return 0;
}
"#;

/// A host of `waits.dg`: its Host declares `outlived(Anchor, ..)` though the model has no anchor.
const WAITS_CPP: &str = r#"#include "CELLS_H"
namespace dh = danger::host;
struct H : danger::locks::Untraced
{
    static void refused(dh::Transition) noexcept {}
    static void unguarded(dh::Cell) noexcept {}
    static void outlived(dh::Anchor, const char *) noexcept {}
};
using M = danger::locks::Mutex<danger::locks::Lock::state_mutex, H>;
struct S
{
    DANGER_CELL_watch(H);
    DANGER_MUTEX_state_mutex(H);
    DANGER_CELL_sync_state(H, M);
};
int main()
{
    S s;
    danger::locks::Guard g(s.state_mutex);
    bool a = s.sync_state.wait_moved_until(s.state_mutex, std::chrono::steady_clock::now(), std::uint64_t{1});
    bool b = s.sync_state.wait_moved_or_fired_until(s.state_mutex, std::chrono::steady_clock::now(), s.watch, std::uint64_t{1}, std::uint64_t{1});
    return a || b ? 0 : 1;
}
"#;

/// A host of `cells.dg`: a Host that throws on a refusal and prints an outlived anchor, a fake task
/// holder, and a storage whose members are declared by the emitted macros.
const HOST_CPP: &str = r#"#include "CELLS_H"
#include <cstdio>
#include <cstring>
#include <stdexcept>
#include <string>
#include <thread>
namespace dh = danger::host;
namespace dl = danger::locks;
struct Throwing : dl::Untraced
{
    static void refused(dh::Transition t) { throw std::logic_error(std::string("refused ") + dh::transition_names[static_cast<unsigned>(t)]); }
    static void unguarded(dh::Cell c) { throw std::logic_error(std::string("unguarded ") + dh::cell_names[static_cast<unsigned>(c)]); }
    static void outlived(dh::Anchor a, const char * user) noexcept
    {
        std::printf("outlived: %s by %s\n", dh::anchor_names[static_cast<unsigned>(a)], user);
        std::fflush(stdout);
    }
};
struct Info
{
    int runs = 0;
    bool on = true;
    bool activate() { on = true; return true; }
    void activateAndSchedule() { on = true; ++runs; }
    bool schedule() { if (on) ++runs; return on; }
    bool scheduleAfter(std::size_t) { return schedule(); }
    void deactivate() { on = false; }
};
struct Holder
{
    Info * info;
    Info * operator->() const { return info; }
    explicit operator bool() const { return info != nullptr; }
};
using StateMutex = dl::mutex::state_mutex<Throwing>;
struct Storage
{
    DANGER_ANCHOR_parts(Throwing);
    DANGER_CELL_drop_state(Throwing);
    mutable DANGER_MUTEX_state_mutex(Throwing);
    DANGER_CELL_sync_state(Throwing, StateMutex);
};
static void unguarded_at_run_time(Storage & s) __attribute__((no_thread_safety_analysis))
{
    s.sync_state.synced(s.state_mutex);
}
int main(int argc, char ** argv)
{
    Storage s;
    Info info;
    if (argc > 1 && std::strcmp(argv[1], "outlived") == 0)
    {
        dh::Task<dh::Work::merge_task, Throwing, Holder> task(Holder{&info}, s.parts);
        s.parts.release();
        return 0;
    }
    int refused = 0;
    s.drop_state.leave();
    s.drop_state.tomb();
    bool again = s.drop_state.try_tomb();
    std::printf("try_tomb again: %s\n", again ? "true" : "false");
    try { s.drop_state.tomb(); } catch (const std::logic_error & e) { std::printf("%s\n", e.what()); ++refused; }
    try { unguarded_at_run_time(s); } catch (const std::logic_error & e) { std::printf("%s\n", e.what()); ++refused; }
    std::uint64_t seen = 0;
    std::thread waiter([&]
    {
        dl::Guard lock(s.state_mutex);
        s.sync_state.wait_progressed(s.state_mutex, seen);
        std::printf("woke at %llu\n", static_cast<unsigned long long>(s.sync_state.sync_generation(s.state_mutex)));
    });
    std::this_thread::sleep_for(std::chrono::milliseconds(20));
    {
        dl::Guard lock(s.state_mutex);
        s.sync_state.synced(s.state_mutex);
    }
    waiter.join();
    {
        dl::Guard lock(s.state_mutex);
        bool timed = s.sync_state.wait_progressed_until(s.state_mutex, std::chrono::steady_clock::now() + std::chrono::milliseconds(5), std::uint64_t{1});
        std::printf("timed out: %s\n", timed ? "false" : "true");
    }
    {
        dh::Task<dh::Work::merge_task, Throwing, Holder> task(Holder{&info}, s.parts);
        task->schedule();
        dh::Job<dh::Work::fetch, Throwing> job(s.parts);
        auto closure = [job] {};
        closure();
        std::printf("users %llu\n", static_cast<unsigned long long>(s.parts.users()));
        task->deactivate();
    }
    std::printf("users after %llu refused %d\n", static_cast<unsigned long long>(s.parts.users()), refused);
#ifdef BAD_STORE
    s.drop_state.danger_word.store(0);
    s.drop_state = dh::cell::drop_state<Throwing>();
#endif
#ifdef BAD_LOCK
    s.sync_state.synced(s.state_mutex);
#endif
    s.parts.release();
    return refused == 2 ? 0 : 1;
}
"#;

#[test]
fn a_budget_is_the_models_invariant_and_the_header_counts_it_and_aborts_a_debug_build_over_its_bound() {
    let file = fixture("budget.dg");
    let (code, out, err) = run(&["test", file.to_str().unwrap()]);
    assert_eq!(code, 0, "{out}{err}");
    let text = out + &err;
    assert!(text.contains(" matched, 0 failed") && text.contains("violates sync_coalesced"), "{text}");
    // What a budget and a counted effect allow.
    let base = "spec K { var n: u64 = 0; action sync(p: u64 in 0..4u64) { n = n + 1; } }\neffect keeper_sync(p: u64) by K.sync;\nshared m: Mutex<bool> level 5 = false;\n";
    let cell = "cell b { var syncs: u32 = 0; var views: u32 = 0; transition synced() counts keeper_sync { syncs = syncs + 1; } budget c: syncs <= views; }\n";
    for (body, said) in [
        (format!("{cell}proc p {{ if keeper_sync(1) {{ }} }}"), "effect `keeper_sync` is counted by `b.synced`: call it as a statement"),
        (format!("{cell}proc p {{ let x: u64 = 1 + keeper_sync(1); }}"), "call it as a statement"),
        ("cell b { var s: u32 = 0; transition t() counts nope { s = s + 1; } }\nproc p { }".into(), "counts `nope`, and there is no `effect nope(..)`"),
        ("cell b guarded by m { var s: u32 = 0; transition t() counts keeper_sync { s = s + 1; } }\nproc p { }".into(), "its cell is guarded by a mutex"),
        ("cell b { var s: u32 = 0; transition t(x: u32) counts keeper_sync { s = x; } }\nproc p { }".into(), "counts an effect, and takes no arguments"),
        ("cell b { var on: bool = false; budget c: on <= 1; }\nproc p { }".into(), "is not an integer var of the cell"),
        ("cell b { var s: u32 = 0; var w: u64 = 0; budget c: s <= w; }\nproc p { }".into(), "a cell does not convert between widths"),
        ("cell b { var s: u32 = 0; budget c: s; }\nproc p { }".into(), "a budget is `budget c: COUNTER <= BOUND;`"),
    ] {
        let f = scratch("budget_refused.dg", &format!("{base}{body}\n"));
        let (code, out, err) = run(&["check", f.to_str().unwrap()]);
        assert_ne!(code, 0, "{body}: {out}{err}");
        assert!(err.contains(said) || out.contains(said), "{body}: {said} in {out}{err}");
    }
    let (code, header, err) = run(&["host", file.to_str().unwrap(), "--header", "-"]);
    assert_eq!(code, 0, "{err}");
    for said in [
        "enum class Budget : std::uint32_t { sync_coalesced = 0 };",
        "inline constexpr const char * budget_claims[] = { \"syncs <= views\" };",
        "inline constexpr Cell budget_cell[] = { Cell::sync_budget };",
        "static void over_budget(Budget, std::uint64_t, std::uint64_t) noexcept",
        "static decltype(auto) call(cell::sync_budget<Host> & danger_counter, F && danger_perform, std::uint64_t p)\n    {\n        danger_counter.synced();\n",
        "decltype(auto) keeper_sync(cell::sync_budget<Host> & danger_counter, F && danger_perform, std::uint64_t p)",
    ] {
        assert!(header.contains(said), "{said} in {header}");
    }
    let Some(clang) = clang() else { return };
    let h = scratch("BudgetCells.h", &header);
    let cpp = scratch("budget.cpp", &BUDGET_CPP.replace("CELLS_H", &h.display().to_string()));
    let compile = |defines: &[&str], exe: Option<&Path>| {
        let mut c = std::process::Command::new(clang);
        c.args(FLAGS).arg("-pthread").arg(&cpp).args(defines);
        match exe {
            Some(exe) => c.arg("-O2").arg("-o").arg(exe),
            None => c.arg("-fsyntax-only"),
        };
        let o = c.output().unwrap();
        (o.status.success(), String::from_utf8_lossy(&o.stderr).into_owned())
    };
    let debug = cpp.with_extension("debug.out");
    let (ok, text) = compile(&[], Some(&debug));
    assert!(ok, "{text}");
    // Counting through the emitted effect; a Host that says not to abort hears every count over the bound.
    let o = std::process::Command::new(&debug).arg("hear").output().unwrap();
    let out = String::from_utf8_lossy(&o.stdout).into_owned();
    assert!(o.status.success(), "{out}");
    for said in ["synced 1 of 1 within 1", "over sync_coalesced (syncs <= views) 2 > 1", "synced 2 of 1 within 0", "performed 2"] {
        assert!(out.contains(said), "{said} in {out}");
    }
    // A debug build aborts at the first count over its bound, naming it first; the effect is not performed.
    let o = std::process::Command::new(&debug).arg("abort").output().unwrap();
    let out = String::from_utf8_lossy(&o.stdout).into_owned();
    assert!(!o.status.success(), "{out}");
    assert!(out.contains("over sync_coalesced (syncs <= views) 2 > 1") && !out.contains("performed 2") && !out.contains("not reached"), "{out}");
    // With NDEBUG it goes on.
    let release = cpp.with_extension("release.out");
    let (ok, text) = compile(&["-DNDEBUG"], Some(&release));
    assert!(ok, "{text}");
    let o = std::process::Command::new(&release).arg("abort").output().unwrap();
    let out = String::from_utf8_lossy(&o.stdout).into_owned();
    assert!(o.status.success() && out.contains("not reached"), "{out}");
    // At compile time: the counted effect is not performed without its cell, nor with another one.
    let (ok, text) = compile(&["-DBAD_UNCOUNTED"], None);
    assert!(!ok && text.contains("no matching function for call to 'keeper_sync'"), "{text}");
    let (ok, text) = compile(&["-DBAD_FORGE"], None);
    assert!(!ok && text.contains("calling a private constructor of class 'danger::host::Performing<danger::host::Effect::keeper_sync>'"), "{text}");
    // A guarded cell's budget is read under its mutex, and checked by its transitions there.
    let guarded = scratch("budget_guarded.dg", "#[host(class = \"S\", name = \"state_mutex\")]\nshared state_mutex: Mutex<bool> level 5 = false;\n#[host(class = \"S\", name = \"lanes\")]\ncell lanes guarded by state_mutex { var held: u8 = 0; transition take() { held = held + 1; } budget few: held < 3; }\nproc p { lock g = state_mutex { lanes.take(); lanes.take(); } }\nexpect [] => pass;\n");
    let (code, out, err) = run(&["test", guarded.to_str().unwrap()]);
    assert_eq!(code, 0, "{out}{err}");
    let (code, locks, err) = run(&["locks", guarded.to_str().unwrap(), "--header", "-", "--guards"]);
    assert_eq!(code, 0, "{err}");
    let locks_h = scratch("BudgetLocks.h", &locks);
    let (code, header, err) = run(&["host", guarded.to_str().unwrap(), "--header", "-", "--locks-include", locks_h.to_str().unwrap()]);
    assert_eq!(code, 0, "{err}");
    let h = scratch("BudgetGuarded.h", &header);
    let cpp = scratch("budget_guarded.cpp", &GUARDED_BUDGET_CPP.replace("CELLS_H", &h.display().to_string()));
    let exe = cpp.with_extension("out");
    let o = std::process::Command::new(clang).args(FLAGS).arg("-pthread").arg(&cpp).arg("-O2").arg("-o").arg(&exe).output().unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let o = std::process::Command::new(&exe).output().unwrap();
    let out = String::from_utf8_lossy(&o.stdout).into_owned();
    assert!(!o.status.success() && out.contains("held 2 of 3\nover few 3 3"), "{out}");
}

const GUARDED_BUDGET_CPP: &str = r#"#include "CELLS_H"
#include <cstdio>
namespace dh = danger::host;
struct H : danger::locks::Untraced
{
    static void refused(dh::Transition) noexcept {}
    static void unguarded(dh::Cell) noexcept {}
    static void outlived(dh::Anchor, const char *) noexcept {}
    static void over_budget(dh::Budget b, std::uint64_t count, std::uint64_t bound) noexcept
    {
        std::printf("over %s %llu %llu\n", dh::budget_names[static_cast<unsigned>(b)], static_cast<unsigned long long>(count), static_cast<unsigned long long>(bound));
        std::fflush(stdout);
    }
};
using M = danger::locks::Mutex<danger::locks::Lock::state_mutex, H>;
struct S
{
    DANGER_MUTEX_state_mutex(H);
    DANGER_CELL_lanes(H, M);
};
int main()
{
    S s;
    danger::locks::Guard g(s.state_mutex);
    s.lanes.take(s.state_mutex);
    s.lanes.take(s.state_mutex);
    std::printf("held %llu of %llu\n", static_cast<unsigned long long>(dh::budget::few::count(s.lanes, s.state_mutex)), static_cast<unsigned long long>(dh::budget::few::bound(s.lanes, s.state_mutex)));
    std::fflush(stdout);
    s.lanes.take(s.state_mutex);
    return 0;
}
"#;

/// A host of `budget.dg`: every sync goes through the emitted effect, which counts it.
const BUDGET_CPP: &str = r#"#include "CELLS_H"
#include <cstdio>
#include <cstring>
namespace dh = danger::host;
static void heard(dh::Budget b, std::uint64_t count, std::uint64_t bound) noexcept
{
    const auto k = static_cast<unsigned>(b);
    std::printf("over %s (%s) %llu > %llu\n", dh::budget_names[k], dh::budget_claims[k], static_cast<unsigned long long>(count), static_cast<unsigned long long>(bound));
    std::fflush(stdout);
}
/// Hears a budget over its bound, and goes on.
struct Hearing : dh::Aborting
{
    static constexpr bool abort_over_budget = false;
    static void over_budget(dh::Budget b, std::uint64_t count, std::uint64_t bound) noexcept { heard(b, count, bound); }
};
/// The default policy: abort unless NDEBUG.
struct Debug : dh::Aborting
{
    static void over_budget(dh::Budget b, std::uint64_t count, std::uint64_t bound) noexcept { heard(b, count, bound); }
};
struct Keeper
{
    int performed = 0;
    void sync(const dh::Performing<dh::Effect::keeper_sync> &, std::uint64_t) { ++performed; }
};
template <class Host>
struct Storage
{
    DANGER_CELL_sync_budget(Host);
    Keeper keeper;
    void sync() { dh::effect::keeper_sync<Host>(sync_budget, [&](const auto & token, std::uint64_t p) { keeper.sync(token, p); }, 1); }
    void report()
    {
        using B = dh::budget::sync_coalesced;
        std::printf("synced %llu of %llu within %d\n", static_cast<unsigned long long>(B::count(sync_budget)), static_cast<unsigned long long>(B::bound(sync_budget)), B::within(sync_budget.snapshot()));
    }
};
template <class Host>
static void run()
{
    Storage<Host> s;
    s.sync_budget.installed();
    s.sync();
    s.report();
    s.sync();
    s.report();
    std::printf("performed %d\n", s.keeper.performed);
}
int main(int argc, char ** argv)
{
    if (argc > 1 && std::strcmp(argv[1], "abort") == 0)
    {
        Storage<Debug> s;
        s.sync_budget.installed();
        s.sync();
        s.sync();
        std::printf("not reached: performed %d\n", s.keeper.performed);
        return 0;
    }
    run<Hearing>();
#ifdef BAD_UNCOUNTED
    Keeper k;
    dh::effect::keeper_sync<Hearing>([&](const auto & token, std::uint64_t p) { k.sync(token, p); }, 1);
#endif
#ifdef BAD_FORGE
    Keeper k2;
    k2.sync(dh::Performing<dh::Effect::keeper_sync>{}, 1);
#endif
    return 0;
}
"#;
