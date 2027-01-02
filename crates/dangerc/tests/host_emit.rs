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
        ("proc p { c.bump(); }", "is in a `lock .. = m { .. }` block"),
        ("proc p { let x: u64 = c.n; }", "is in a `lock .. = m { .. }` block"),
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
