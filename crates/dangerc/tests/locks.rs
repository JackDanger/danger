//! `danger locks FILE.dg [--trace T.jsonl] [--header OUT.h]`: a model's lock discipline, a host's
//! lock trace held against it, and the C++ header that carries it into a host build.
#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};
use std::process::Output;

fn example() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/host_locks.dg")
}

fn scratch(name: &str, text: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("locks");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join(name);
    std::fs::write(&file, text).unwrap();
    file
}

fn run(args: &[&str]) -> (i32, String, String) {
    let Output { status, stdout, stderr } = start::danger().args(args).output().expect("danger runs");
    (status.code().unwrap_or(-1), String::from_utf8_lossy(&stdout).into_owned(), String::from_utf8_lossy(&stderr).into_owned())
}

fn replay(name: &str, events: &[&str], json: bool) -> (i32, String) {
    let trace = scratch(name, &(events.join("\n") + "\n"));
    let model = example();
    let mut args = vec!["locks", model.to_str().unwrap(), "--trace", trace.to_str().unwrap()];
    if json {
        args.push("--json");
    }
    let (code, out, err) = run(&args);
    (code, out + &err)
}

#[test]
fn the_table_lists_each_lock_its_rules_and_each_exception_with_its_reason() {
    let model = example();
    let (code, out, err) = run(&["locks", model.to_str().unwrap(), "--json"]);
    assert_eq!(code, 0, "{out}{err}");
    for said in [
        r#""name":"parts","kind":"array","level":50,"host":"sync->mutex""#,
        r#""order":"ascending""#,
        r#""name":"lanes","kind":"semaphore","level":40"#,
        r#""capacity":"LANES","demand":3,"contended":true"#,
        r#""reason":"a lane is the executor of one step's requests""#,
        r#"{"name":"s3_put","blocking":true,"waits":false"#,
        r#"{"outer":"parts","inner":"lanes","proc":"sync""#,
        r#"{"lock":"merge_mutex","effect":"s3_put","proc":"merger""#,
    ] {
        assert!(out.contains(said), "{said} in {out}");
    }
    // `danger check` says each exception too: on stderr, and in its JSON.
    let (code, out, err) = run(&["check", model.to_str().unwrap(), "--json"]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(err.contains("`merge_mutex` may be held across blocking `s3_put`, `keeper_multi`"), "{err}");
    assert!(out.contains(r#""held_across":[{"#) && out.contains(r#""lock":"lanes","effects":["keeper_multi","s3_put"]"#), "{out}");
}

#[test]
fn a_trace_that_keeps_the_rules_passes_and_the_first_event_that_breaks_one_is_named() {
    let good = [
        r#"{"thread": 1, "op": "acquire", "lock": "merge_mutex"}"#,
        r#"{"thread": 1, "op": "acquire", "lock": "parts", "index": 0}"#,
        r#"{"thread": 1, "op": "acquire", "lock": "sync->mutex", "index": 1}"#,
        r#"{"thread": 2, "op": "acquire", "lock": "lanes"}"#,
        r#"{"thread": 2, "op": "begin", "effect": "keeper_multi"}"#,
        r#"{"thread": 2, "op": "end", "effect": "keeper_multi"}"#,
        r#"{"thread": 2, "op": "release", "lock": "lanes"}"#,
        r#"{"thread": 1, "op": "release", "lock": "parts", "index": 1}"#,
        r#"{"thread": 1, "op": "release", "lock": "parts", "index": 0}"#,
        r#"{"thread": 1, "op": "begin", "effect": "s3_put"}"#,
        r#"{"thread": 1, "op": "end", "effect": "s3_put"}"#,
        r#"{"thread": "t3", "op": "acquire", "lock": "state_mutex"}"#,
        r#"{"thread": "t3", "op": "acquire", "lock": "parts", "index": 0, "try": true}"#,
        r#"{"thread": 1, "op": "release", "lock": "merge_mutex"}"#,
    ];
    let (code, text) = replay("good.jsonl", &good, false);
    assert_eq!(code, 0, "{text}");
    assert!(text.contains("KEPT: 14 events of 3 threads") && text.contains("2 still held at the end"), "{text}");

    let state = r#"{"thread": 4, "op": "acquire", "lock": "state_mutex"}"#;
    let cases: [(&[&str], &str, &str); 7] = [
        (&[state, r#"{"thread": 4, "op": "acquire", "lock": "merge_mutex"}"#], "order", "`merge_mutex` (level 70) is taken while holding `state_mutex` (level 20, line 1)"),
        (&[r#"{"thread": 4, "op": "acquire", "lock": "parts", "index": 1}"#, r#"{"thread": 4, "op": "acquire", "lock": "parts", "index": 0}"#], "order", "`parts` is `ascending`, so a later element has a higher index"),
        (&[state, r#"{"thread": 4, "op": "begin", "effect": "s3_put"}"#], "blocking", "begins the blocking effect `s3_put` while holding `state_mutex` (line 1)"),
        (&[r#"{"thread": 4, "op": "acquire", "lock": "parts", "index": 0}"#, r#"{"thread": 4, "op": "begin", "effect": "s3_put"}"#], "blocking", "which does not say `held across s3_put`"),
        (&[r#"{"thread": 4, "op": "acquire", "lock": "lanes"}"#, r#"{"thread": 5, "op": "acquire", "lock": "lanes"}"#, r#"{"thread": 6, "op": "acquire", "lock": "lanes"}"#], "capacity", "3 are then out of 2"),
        (&[state, state], "self", "takes `state_mutex` again, which it took at line 1"),
        (&[r#"{"thread": 4, "op": "release", "lock": "state_mutex"}"#], "release", "which it does not hold"),
    ];
    for (events, rule, said) in cases {
        let (code, text) = replay("bad.jsonl", events, true);
        assert_eq!(code, 1, "{events:?}: {text}");
        assert!(text.contains(&format!(r#""rule":"{rule}""#)) && text.contains(said), "{events:?}: {said} in {text}");
        assert!(text.contains(&format!(r#""line":{}"#, events.len())), "{events:?}: the last line breaks it: {text}");
    }
    // The witness: what the thread held, each with the line that took it.
    let (_, text) = replay("held.jsonl", &[r#"{"thread": 4, "op": "acquire", "lock": "parts", "index": 0}"#, r#"{"thread": 4, "op": "acquire", "lock": "lanes"}"#, r#"{"thread": 4, "op": "acquire", "lock": "merge_mutex"}"#], false);
    assert!(text.contains("BROKEN: line 3") && text.contains("thread 4 holds `parts[0]`, taken at line 1") && text.contains("thread 4 holds `lanes`, taken at line 2"), "{text}");

    for (event, said) in [
        (r#"{"thread": 1, "op": "acquire", "lock": "nope"}"#, "no lock `nope` in the model"),
        (r#"{"thread": 1, "op": "acquire", "lock": "parts"}"#, "its event gives the `index`"),
        (r#"{"thread": 1, "op": "begin", "effect": "nope"}"#, "no effect `nope`"),
        (r#"{"thread": 1, "op": "wait", "lock": "lanes"}"#, "not `wait`"),
        (r#"{"op": "acquire", "lock": "lanes"}"#, "names its `thread`"),
    ] {
        let (code, text) = replay("invalid.jsonl", &[event], true);
        assert_eq!(code, 4, "{event}: {text}");
        assert!(text.contains(r#""outcome":"invalid""#) && text.contains(said), "{event}: {said} in {text}");
    }
}

#[test]
fn the_header_orders_the_mutexes_for_clang_and_excludes_them_from_blocking_calls() {
    let model = example();
    let (code, header, err) = run(&["locks", model.to_str().unwrap(), "--header", "-"]);
    assert_eq!(code, 0, "{err}");
    for said in [
        "#define DANGER_LOCK_ORDER_merge_mutex /* mutex, level 70 */",
        "#define DANGER_LOCK_ORDER_parts /* array, level 50 */",
        "#define DANGER_LOCK_ORDER_state_mutex DANGER_TSA_ACQUIRED_AFTER(merge_mutex) /* level 20 */",
        "#define DANGER_BLOCKING_EFFECTS(X) X(keeper_multi) X(s3_put)",
        "#define DANGER_HELD_ACROSS_lanes(X) X(keeper_multi) X(s3_put)",
        "#define DANGER_EXCLUDES_s3_put DANGER_TSA_EXCLUDES(state_mutex)",
        r#"inline constexpr const char * lock_names[] = { "merge_mutex", "parts", "lanes", "state_mutex" };"#,
    ] {
        assert!(header.contains(said), "{said} in {header}");
    }
    // Where a Clang is installed, its thread safety analysis enforces the order and the exclusions.
    let Some(clang) = ["clang++", "clang++-21", "clang++-19", "clang++-18"].into_iter().find(|c| std::process::Command::new(c).arg("--version").output().is_ok_and(|o| o.status.success())) else {
        return;
    };
    let h = scratch("DangerLocks.h", &header);
    let source = format!(
        "#include \"{}\"\n\
         struct __attribute__((capability(\"mutex\"))) Mutex {{ void lock() __attribute__((acquire_capability())); void unlock() __attribute__((release_capability())); }};\n\
         struct Table {{\n  Mutex merge_mutex DANGER_LOCK_ORDER_merge_mutex;\n  Mutex state_mutex DANGER_LOCK_ORDER_state_mutex;\n  void s3_put() DANGER_EXCLUDES_s3_put;\n\
           void good() {{ merge_mutex.lock(); state_mutex.lock(); state_mutex.unlock(); s3_put(); merge_mutex.unlock(); }}\n\
         #ifdef BAD\n  void order() {{ state_mutex.lock(); merge_mutex.lock(); merge_mutex.unlock(); state_mutex.unlock(); }}\n  void put() {{ state_mutex.lock(); s3_put(); state_mutex.unlock(); }}\n#endif\n}};\n",
        h.display()
    );
    let cpp = scratch("tsa.cpp", &source);
    let compile = |bad: bool| {
        let mut c = std::process::Command::new(clang);
        c.args(["-std=c++20", "-fsyntax-only", "-Wthread-safety", "-Wthread-safety-beta", "-Wctad-maybe-unsupported", "-Werror"]).arg(&cpp);
        if bad {
            c.arg("-DBAD");
        }
        let o = c.output().unwrap();
        (o.status.success(), String::from_utf8_lossy(&o.stderr).into_owned())
    };
    let (ok, text) = compile(false);
    assert!(ok, "{text}");
    let (ok, text) = compile(true);
    assert!(!ok && text.contains("mutex 'merge_mutex' must be acquired before 'state_mutex'") && text.contains("cannot call function 's3_put' while mutex 'state_mutex' is held"), "{text}");
}

#[test]
fn the_header_orders_mutexes_of_two_classes_and_hides_the_compilers_own_lock() {
    let model = scratch(
        "two_classes.dg",
        "clock;\n\
         spec K { var z: u64 = 0; action multi() { z = z + 1; } }\n\
         effect keeper_multi() by K.multi blocking;\n\
         #[host(class = \"Replica\", name = \"alloc_mutex\")]\n\
         shared alloc: Mutex<u64> level 45 held across keeper_multi \"the allocation's requests run under it\" = 0;\n\
         #[host(class = \"KeeperSessions\", name = \"mutex\")]\n\
         shared sessions: Mutex<u64> level 36 = 0;\n\
         #[host(class = \"Replica\")]\n\
         shared session_mutex: Mutex<u64> level 12 = 0;\n\
         proc a { lock g = alloc { keeper_multi(); lock k = sessions { lock s = session_mutex { } } } sleep for 1; }\n\
         expect [] => pass;\n",
    );
    let (code, header, err) = run(&["locks", model.to_str().unwrap(), "--header", "-"]);
    assert_eq!(code, 0, "{err}");
    assert!(!header.contains("__host"), "{header}");
    for said in [
        "#define DANGER_LOCK_ORDER_session_mutex DANGER_TSA_ACQUIRED_AFTER(alloc_mutex) /* level 12 */",
        "#define DANGER_LOCK_AFTER_sessions_Replica DANGER_TSA_ACQUIRED_AFTER(Replica::alloc_mutex)",
        "#define DANGER_LOCK_BEFORE_sessions_Replica DANGER_TSA_ACQUIRED_BEFORE(Replica::session_mutex)",
        "#define DANGER_EXCLUDES_keeper_multi_IN_Replica DANGER_TSA_EXCLUDES(session_mutex)",
        "inline constexpr bool may_take(Lock held, Lock taken)",
    ] {
        assert!(header.contains(said), "{said} in {header}");
    }
    let (code, table, err) = run(&["locks", model.to_str().unwrap()]);
    assert_eq!(code, 0, "{err}");
    assert!(!table.contains("__host"), "{table}");
    // A trace names a member by its qualified name.
    let trace = scratch("two_classes.jsonl", "{\"thread\": 1, \"op\": \"acquire\", \"lock\": \"KeeperSessions::mutex\"}\n{\"thread\": 1, \"op\": \"acquire\", \"lock\": \"Replica::alloc_mutex\"}\n");
    let (code, out, _) = run(&[
        "locks",
        model.to_str().unwrap(),
        "--trace",
        trace.to_str().unwrap(),
    ]);
    assert_eq!(code, 1, "{out}");
    let Some(clang) = ["clang++", "clang++-21", "clang++-19", "clang++-18"]
        .into_iter()
        .find(|c| {
            std::process::Command::new(c)
                .arg("--version")
                .output()
                .is_ok_and(|o| o.status.success())
        })
    else {
        return;
    };
    let h = scratch("TwoClasses.h", &header);
    let source = format!(
        "#include \"{}\"\n\
         struct __attribute__((capability(\"mutex\"))) Mutex {{ void lock() __attribute__((acquire_capability())); void unlock() __attribute__((release_capability())); }};\n\
         void keeper_multi();\n\
         struct Replica {{\n  Mutex alloc_mutex DANGER_LOCK_ORDER_alloc;\n  Mutex session_mutex DANGER_LOCK_ORDER_session_mutex;\n  void multi() DANGER_EXCLUDES_keeper_multi_IN_Replica;\n}};\n\
         struct KeeperSessions {{\n  Mutex mutex DANGER_LOCK_ORDER_sessions DANGER_LOCK_AFTER_sessions_Replica DANGER_LOCK_BEFORE_sessions_Replica;\n}};\n\
         void good(Replica & r, KeeperSessions & k) {{ r.alloc_mutex.lock(); r.multi(); k.mutex.lock(); r.session_mutex.lock(); r.session_mutex.unlock(); k.mutex.unlock(); r.alloc_mutex.unlock(); }}\n\
         static_assert(danger::locks::may_take(danger::locks::Lock::alloc, danger::locks::Lock::sessions));\n\
         static_assert(!danger::locks::may_take(danger::locks::Lock::session_mutex, danger::locks::Lock::sessions));\n\
         #ifdef BAD\n\
         void across(Replica & r, KeeperSessions & k) {{ k.mutex.lock(); r.alloc_mutex.lock(); r.alloc_mutex.unlock(); k.mutex.unlock(); }}\n\
         void inner(Replica & r, KeeperSessions & k) {{ r.session_mutex.lock(); k.mutex.lock(); k.mutex.unlock(); r.session_mutex.unlock(); }}\n\
         void same(Replica & r) {{ r.session_mutex.lock(); r.alloc_mutex.lock(); r.alloc_mutex.unlock(); r.session_mutex.unlock(); }}\n\
         void put(Replica & r) {{ r.session_mutex.lock(); r.multi(); r.session_mutex.unlock(); }}\n\
         #endif\n",
        h.display()
    );
    let cpp = scratch("two_classes.cpp", &source);
    let compile = |bad: bool| {
        let mut c = std::process::Command::new(clang);
        c.args([
            "-std=c++20",
            "-fsyntax-only",
            "-Wthread-safety",
            "-Wthread-safety-beta",
            "-Werror",
        ])
        .arg(&cpp);
        if bad {
            c.arg("-DBAD");
        }
        let o = c.output().unwrap();
        (
            o.status.success(),
            String::from_utf8_lossy(&o.stderr).into_owned(),
        )
    };
    let (ok, text) = compile(false);
    assert!(ok, "{text}");
    let (ok, text) = compile(true);
    assert!(!ok, "{text}");
    for said in [
        "mutex 'alloc_mutex' must be acquired before 'mutex'",
        "mutex 'mutex' must be acquired before 'session_mutex'",
        "mutex 'alloc_mutex' must be acquired before 'session_mutex'",
        "cannot call function 'multi' while mutex 'r.session_mutex' is held",
    ] {
        assert!(text.contains(said), "{said} in {text}");
    }
}

#[test]
fn the_guards_make_each_mutex_a_type_that_refuses_a_forbidden_order_or_effect_at_compile_and_run_time() {
    let model = example();
    let (code, header, err) = run(&["locks", model.to_str().unwrap(), "--header", "-", "--guards"]);
    assert_eq!(code, 0, "{err}");
    // The header without --guards is the start of the one with it.
    let (code, plain, err) = run(&["locks", model.to_str().unwrap(), "--header", "-"]);
    assert_eq!(code, 0, "{err}");
    assert!(header.starts_with(&plain), "{header}");
    for said in [
        "inline constexpr bool lock_held_across[] = { true, true, true, false, true, true, false, false };",
        "template <Lock L, class Host, class Backing = std::mutex, bool Nests = false>\nclass DANGER_TSA_CAPABILITY Mutex",
        "using state_mutex = Mutex<Lock::state_mutex, Host, Backing>;",
        "using parts = Mutex<Lock::parts, Host, Backing, true>;",
        "#define DANGER_MUTEX_merge_mutex(...) ::danger::locks::Mutex<::danger::locks::Lock::merge_mutex, __VA_ARGS__> merge_mutex DANGER_LOCK_ORDER_merge_mutex",
    ] {
        assert!(header.contains(said), "{said} in {header}");
    }
    // An array in no class has no member macro: no one member declares a C++ array.
    assert!(!header.contains("DANGER_MUTEX_parts"), "{header}");
    let (code, _, err) = run(&["locks", model.to_str().unwrap(), "--guards"]);
    assert_ne!(code, 0, "{err}");
    assert!(err.contains("--guards adds the locks as C++ types to the header"), "{err}");
    let Some(clang) = ["clang++", "clang++-21", "clang++-19", "clang++-18"].into_iter().find(|c| std::process::Command::new(c).arg("--version").output().is_ok_and(|o| o.status.success())) else {
        return;
    };
    let h = scratch("Guards.h", &header);
    let cpp = scratch("guards.cpp", &GUARDS_CPP.replace("GUARDS_H", &h.display().to_string()));
    let exe = cpp.with_extension("out");
    let compile = |bad: bool| {
        let mut c = std::process::Command::new(clang);
        c.args(["-std=c++20", "-Wall", "-Wextra", "-Wthread-safety", "-Wthread-safety-beta", "-Wctad-maybe-unsupported", "-Werror"]).arg(&cpp);
        if bad {
            c.args(["-DBAD", "-fsyntax-only"]);
        } else {
            c.arg("-o").arg(&exe);
        }
        let o = c.output().unwrap();
        (o.status.success(), String::from_utf8_lossy(&o.stderr).into_owned())
    };
    let (ok, text) = compile(false);
    assert!(ok, "{text}");
    // At run time: the order and the effect each refused before anything is taken, the trace hooks
    // called once per acquire and release, a condition wait through both, and nothing left held.
    let o = std::process::Command::new(&exe).output().unwrap();
    let out = String::from_utf8_lossy(&o.stdout);
    assert!(o.status.success(), "{out}");
    for said in ["refused: merge_mutex under state_mutex after 1", "refused: s3_put under state_mutex", "+merge_mutex +state_mutex -state_mutex +state_mutex -state_mutex -merge_mutex", "depth 0 refused 2"] {
        assert!(out.contains(said), "{said} in {out}");
    }
    // At compile time: Clang sees the emitted Guard, so the same two mistakes do not build.
    let (ok, text) = compile(true);
    assert!(!ok, "{text}");
    for said in ["mutex 'merge_mutex' must be acquired before 'state_mutex'", "cannot call function 's3_put' while mutex 'state_mutex' is held"] {
        assert!(text.contains(said), "{said} in {text}");
    }
}

#[test]
fn a_gated_lock_is_a_type_whose_release_wakes_the_waiters_that_check_it_under_its_gate() {
    let model = scratch("gated.dg", GATED);
    let (code, table, err) = run(&["locks", model.to_str().unwrap(), "--json"]);
    assert_eq!(code, 0, "{err}");
    assert!(table.contains(r#""name":"parts","kind":"array","level":60,"host":"parts","line":5,"order":"ascending","gated_by":"part_free""#), "{table}");
    let (code, header, err) = run(&["locks", model.to_str().unwrap(), "--header", "-", "--guards"]);
    assert_eq!(code, 0, "{err}");
    for said in [
        "#include <condition_variable>",
        "template <Lock L, class Host, class Backing = std::mutex, bool Nests = false>\nclass DANGER_TSA_CAPABILITY GatedMutex",
        "using parts = GatedMutex<Lock::parts, Host, Backing, true>;",
        "using one = GatedMutex<Lock::one, Host, Backing, false>;",
    ] {
        assert!(header.contains(said), "{said} in {header}");
    }
    // A header with no gated lock has none of it.
    let (code, plain, err) = run(&["locks", example().to_str().unwrap(), "--header", "-", "--guards"]);
    assert_eq!(code, 0, "{err}");
    assert!(!plain.contains("GatedMutex") && !plain.contains("<condition_variable>"), "{plain}");
    let Some(clang) = ["clang++", "clang++-21", "clang++-19", "clang++-18"].into_iter().find(|c| std::process::Command::new(c).arg("--version").output().is_ok_and(|o| o.status.success())) else {
        return;
    };
    let h = scratch("Gated.h", &header);
    let cpp = scratch("gated.cpp", &GATED_CPP.replace("GATED_H", &h.display().to_string()));
    let exe = cpp.with_extension("out");
    let o = std::process::Command::new(clang)
        .args(["-std=c++20", "-Wall", "-Wextra", "-Wthread-safety", "-Werror", "-pthread"])
        .arg(&cpp)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let o = std::process::Command::new(&exe).output().unwrap();
    let out = String::from_utf8_lossy(&o.stdout);
    assert!(o.status.success(), "{out}");
    for said in ["released: taken", "woken: stopped", "deadline: expired", "nested: 2", "refused: parts under state_mutex", "depth 0"] {
        assert!(out.contains(said), "{said} in {out}");
    }
}

#[test]
fn an_array_of_mutexes_is_an_element_type_whose_ascending_elements_nest() {
    let model = scratch("elements.dg", ELEMENTS);
    let (code, header, err) = run(&["locks", model.to_str().unwrap(), "--header", "-", "--guards"]);
    assert_eq!(code, 0, "{err}");
    for said in [
        "namespace element\n{",
        "using parts = Mutex<Lock::parts, Host, Backing, true>;",
        "using slots = Mutex<Lock::slots, Host, Backing, false>;",
        // The element of an array a class holds one of per element is declared by its member macro.
        "#define DANGER_MUTEX_parts(...) ::danger::locks::element::parts<__VA_ARGS__> mutex DANGER_LOCK_ORDER_parts",
    ] {
        assert!(header.contains(said), "{said} in {header}");
    }
    // `slots` names no member: no macro.
    assert!(!header.contains("DANGER_MUTEX_slots"), "{header}");
    let Some(clang) = ["clang++", "clang++-21", "clang++-19", "clang++-18"].into_iter().find(|c| std::process::Command::new(c).arg("--version").output().is_ok_and(|o| o.status.success())) else {
        return;
    };
    let h = scratch("Elements.h", &header);
    let cpp = scratch("elements.cpp", &ELEMENTS_CPP.replace("ELEMENTS_H", &h.display().to_string()));
    let exe = cpp.with_extension("out");
    let o = std::process::Command::new(clang)
        .args(["-std=c++20", "-Wall", "-Wextra", "-Wthread-safety", "-Werror"])
        .arg(&cpp)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let o = std::process::Command::new(&exe).output().unwrap();
    let out = String::from_utf8_lossy(&o.stdout);
    assert!(o.status.success(), "{out}");
    for said in ["nested: 3", "refused: slots under slots", "refused: parts under state_mutex", "depth 0"] {
        assert!(out.contains(said), "{said} in {out}");
    }
}

const ELEMENTS: &str = "
param NP: usize = 2;
#[host(class = \"PartitionSync\", name = \"mutex\")]
shared parts: [Mutex<u64>; NP] level 60 ascending = [0; NP];
shared slots: [Mutex<u64>; NP] level 40 = [0; NP];
shared state_mutex: Mutex<u64> level 20 = 0;
proc p {
    lock a = parts[0] { lock b = parts[1] { lock c = slots[0] { lock s = state_mutex { *s = 1; } *c = 1; } *b = 1; } *a = 1; }
}
";

/// The elements at run time: two of an ascending array nest, a second element of an array without `ascending` is
/// refused, and so is an element under a lower lock.
const ELEMENTS_CPP: &str = r#"#include "ELEMENTS_H"
#include <cstdio>
#include <mutex>
#include <stdexcept>
#include <string>
namespace dl = danger::locks;
struct Throwing : dl::Untraced
{
    template <dl::Lock L> static void out_of_order(State &, const void *, dl::Lock held) { throw std::logic_error(std::string(dl::lock_names[unsigned(L)]) + " under " + dl::lock_names[unsigned(held)]); }
};
struct PartitionSync
{
    DANGER_MUTEX_parts(Throwing);
};
int main()
{
    PartitionSync a, b;
    dl::element::slots<Throwing> s0, s1;
    {
        std::lock_guard la(a.mutex);
        std::lock_guard lb(b.mutex);
        std::lock_guard ls(s0);
        std::printf("nested: %zu\n", dl::Held::depth());
        try { std::lock_guard l1(s1); } catch (const std::logic_error & e) { std::printf("refused: %s\n", e.what()); }
    }
    dl::mutex::state_mutex<Throwing> s;
    try { std::lock_guard ls(s); std::lock_guard la(a.mutex); } catch (const std::logic_error & e) { std::printf("refused: %s\n", e.what()); }
    std::printf("depth %zu\n", dl::Held::depth());
    return dl::Held::depth() == 0 ? 0 : 1;
}
"#;

const GATED: &str = "
param NP: usize = 2;
condvar part_free;
shared one: Mutex<u64> level 70 gated by part_free = 0;
shared parts: [Mutex<u64>; NP] level 60 ascending gated by part_free = [0; NP];
shared state_mutex: Mutex<u64> level 20 = 0;
proc p {
    lock o = one { lock a = parts[0] { lock b = parts[1] { lock s = state_mutex { *s = 1; } *b = 1; } *a = 1; } *o = 1; }
}
";

/// The gate at run time: a release wakes a waiter at once, wake() after a stop, a deadline on its own, the
/// elements of an ascending array nest, and the order of the other locks is still refused.
const GATED_CPP: &str = r#"#include "GATED_H"
#include <atomic>
#include <chrono>
#include <cstdio>
#include <stdexcept>
#include <string>
#include <thread>
namespace dl = danger::locks;
struct Throwing : dl::Untraced
{
    template <dl::Lock L> static void out_of_order(State &, const void *, dl::Lock held) { throw std::logic_error(std::string(dl::lock_names[unsigned(L)]) + " under " + dl::lock_names[unsigned(held)]); }
};
using Clock = std::chrono::steady_clock;
int main()
{
    dl::gated::parts<Throwing> a, b;
    const auto far = Clock::now() + std::chrono::hours(1);
    std::atomic<bool> stop{false};
    // A release: the waiter holds the lock as soon as the holder lets it go, long before its deadline.
    a.lock();
    std::thread t1([&] { if (a.lock_unless([&] { return stop.load(); }, far)) { std::printf("released: taken\n"); a.unlock(); } });
    std::this_thread::yield();
    a.unlock();
    t1.join();
    // A stop: wake() sends the waiter back to its predicate.
    a.lock();
    std::thread t2([&] { if (a.lock_unless([&] { return stop.load(); }, far)) a.unlock(); else std::printf("woken: stopped\n"); });
    stop = true;
    a.wake();
    t2.join();
    stop = false;
    // A deadline, with nobody to wake it.
    std::thread t3([&] { if (a.lock_unless([&] { return stop.load(); }, Clock::now() + std::chrono::milliseconds(20))) a.unlock(); else std::printf("deadline: expired\n"); });
    t3.join();
    a.unlock();
    // Two elements of the ascending array, the second under the first.
    {
        std::lock_guard la(a);
        std::lock_guard lb(b);
        std::printf("nested: %zu\n", dl::Held::depth());
    }
    dl::mutex::state_mutex<Throwing> s;
    try { std::lock_guard ls(s); a.lock(); a.unlock(); } catch (const std::logic_error & e) { std::printf("refused: %s\n", e.what()); }
    std::printf("depth %zu\n", dl::Held::depth());
    return dl::Held::depth() == 0 ? 0 : 1;
}
"#;

/// A host of the guards of `examples/host_locks.dg`: a Host that throws on a refusal and logs the
/// trace hooks, and a table whose two mutexes are declared by their macros.
const GUARDS_CPP: &str = r#"#include "GUARDS_H"
#include <condition_variable>
#include <cstdio>
#include <shared_mutex>
#include <stdexcept>
#include <string>
namespace dl = danger::locks;
struct Throwing : dl::Untraced
{
    struct State { int acquires = 0; };
    inline static std::string log;
    template <dl::Lock L> static void acquired(State & s, const void *, bool tried) noexcept { ++s.acquires; log += std::string("+") + dl::lock_names[unsigned(L)] + (tried ? "?" : "") + " "; }
    template <dl::Lock L> static void released(State &, const void *) noexcept { log += std::string("-") + dl::lock_names[unsigned(L)] + " "; }
    template <dl::Lock L> static void out_of_order(State & s, const void *, dl::Lock held) { throw std::logic_error(std::string(dl::lock_names[unsigned(L)]) + " under " + dl::lock_names[unsigned(held)] + " after " + std::to_string(s.acquires)); }
    static void held_across(dl::Lock held, dl::Effect e) { throw std::logic_error(std::string(dl::effect_names[unsigned(e)]) + " under " + dl::lock_names[unsigned(held)]); }
};
struct Table
{
    DANGER_MUTEX_merge_mutex(Throwing);
    mutable DANGER_MUTEX_state_mutex(Throwing, std::shared_mutex);
    std::condition_variable_any cv;
    bool ready = false;
    void s3_put() DANGER_EXCLUDES_s3_put { dl::Blocking<dl::Effect::s3_put, Throwing> b; }
    void good()
    {
        dl::Guard m(merge_mutex);
        { std::lock_guard<decltype(state_mutex)> s(state_mutex); }
        s3_put();
        { std::shared_lock<decltype(state_mutex)> s(state_mutex); }
    }
    void wait()
    {
        std::unique_lock<decltype(state_mutex)> s(state_mutex);
        ready = true;
        cv.wait(s, [&] { return ready; });
    }
#ifdef BAD
    void order() { dl::Guard s(state_mutex); dl::Guard m(merge_mutex); }
    void put() { dl::Guard s(state_mutex); s3_put(); }
#endif
    void order_at_run_time() { std::lock_guard<decltype(state_mutex)> s(state_mutex); merge_mutex.lock(); merge_mutex.unlock(); }
    void put_at_run_time() { std::lock_guard<decltype(state_mutex)> s(state_mutex); dl::blocking<Throwing>(dl::Effect::s3_put); }
};
static_assert(dl::mutex::state_mutex<Throwing>::level == 20);
static_assert(!dl::may_hold_across(dl::Lock::state_mutex, dl::Effect::s3_put));
static_assert(dl::may_hold_across(dl::Lock::merge_mutex, dl::Effect::s3_put));
int main()
{
    Table t;
    t.good();
    t.wait();
    int refused = 0;
    try { t.order_at_run_time(); } catch (const std::logic_error & e) { std::printf("refused: %s\n", e.what()); ++refused; }
    try { t.put_at_run_time(); } catch (const std::logic_error & e) { std::printf("refused: %s\n", e.what()); ++refused; }
    std::printf("%s\ndepth %zu refused %d\n", Throwing::log.c_str(), dl::Held::depth(), refused);
    return refused == 2 && dl::Held::depth() == 0 ? 0 : 1;
}
"#;

/// Partition locks in ascending order, a semaphore of lanes under them, and a state mutex below.
const RANKED: &str = r#"
param NP: usize = 2;
param LANES: u64 = 2;
param NS: usize = 2;
model { constraint LANES >= 1; constraint NP >= 2; }
shared parts: [Mutex<u64>; NP] level 50 ascending = [0; NP];
shared lanes: Semaphore level 40 = LANES;
shared state_mutex: Mutex<bool> level 20 = false;

proc merger {
    lock a = parts[0] {
        lock b = parts[0 + 1] {
            acquire lanes { *a = 1; }
            *b = 1;
        }
    }
    lock s = state_mutex { *s = true; }
}

proc sync[p in 0..NS] {
    lock part = parts[p % NP] {
        acquire lanes { *part = 2; }
    }
    lock s = state_mutex { *s = true; }
}

invariant capacity: *lanes <= LANES;
"#;

#[test]
fn prove_settles_deadlock_by_the_lock_ranks_and_a_semaphores_capacity_without_a_lemma() {
    let file = scratch("ranked.dg", RANKED);
    let (code, out, err) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
    assert_eq!(code, 0, "{out}{err}");
    for said in [
        "lemma `lanes_conserved`: proved for runs of every length and every NP, LANES, NS where LANES >= 1 and NP >= 2",
        "invariant `capacity`: proved for runs of every length and every NP, LANES, NS",
        "`deadlock`: no set of processes waits for one another, for any number of processes, elements and units where LANES >= 1",
        "proofs/src/LockRanks.antt, `no_stuck_set`",
    ] {
        assert!(out.contains(said), "{said} in {out}");
    }
}

#[test]
fn the_lock_ranks_name_what_keeps_them_from_settling_deadlock() {
    // No constraint keeps a lane free to take.
    let file = scratch("unbounded.dg", &RANKED.replace("constraint LANES >= 1; ", ""));
    let (_, out, err) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
    assert!(out.contains("the lock ranks of S6 do not settle it") && out.contains("state `constraint LANES >= 1;` in the model"), "{out}{err}");
    // A lock with no level is outside the ranks.
    let file = scratch("unleveled.dg", &RANKED.replace("Mutex<bool> level 20", "Mutex<bool>").replace("acquire lanes { *part = 2; }", "*part = 2;").replace("acquire lanes { *a = 1; }", "*a = 1;"));
    let (_, out, err) = run(&["prove", file.to_str().unwrap(), "--fresh"]);
    assert!(!out.contains("no_stuck_set"), "{out}{err}");
}

#[test]
fn the_server_slice_is_proved_for_every_size_from_its_saved_proof() {
    let home = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let file = scratch("server_slice.dg", &std::fs::read_to_string(home.join("server_slice.dg")).unwrap());
    std::fs::copy(home.join("server_slice.proof"), file.with_extension("proof")).unwrap();
    let (code, out, err) = run(&["prove", file.to_str().unwrap()]);
    assert_eq!(code, 0, "{out}{err}");
    for said in [
        "`counted`: proved for runs of every length, for every value of the params where LANES >= 1 and NP >= 2\n",
        "`capacity`: proved for runs of every length, for every value of the params where LANES >= 1 and NP >= 2\n",
        "`installs`: proved for runs of every length, for every value of the params where LANES >= 1 and NP >= 2\n",
        "`deadlock`: no set of processes waits for one another, for any number of processes, elements and units where LANES >= 1",
    ] {
        assert!(out.contains(said), "{said} in {out}");
    }
}
