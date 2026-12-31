use std::{fs, path::PathBuf, process::Command};

const EXECUTOR: &str = include_str!("../../../docs/listing-example/executor.dg");
const INSTALL: &str = include_str!("../../../docs/listing-example/install.trace");
const GC: &str = include_str!("../../../docs/listing-example/gc.trace");
const FINAL: &str = include_str!("../../../docs/listing-example/final.trace");

struct Test(PathBuf);
impl Drop for Test {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
impl Test {
    fn new(name: &str) -> Self {
        let t = Self(std::env::temp_dir().join(format!("listing-{name}-{}", std::process::id())));
        fs::create_dir(&t.0).unwrap();
        t.write("executor.dg", EXECUTOR);
        t
    }
    fn write(&self, name: &str, text: &str) {
        fs::write(self.0.join(name), text).unwrap();
    }
    fn run(&self, args: &[&str], code: i32, expected: &str) -> String {
        let out = Command::new(env!("CARGO_BIN_EXE_danger"))
            .current_dir(&self.0)
            .args(["plan", "executor.dg"])
            .args(args)
            .output()
            .unwrap();
        let msg = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.status.code(), Some(code), "{msg}");
        assert!(msg.contains(expected), "expected {expected}: {msg}");
        msg
    }
    fn trace(&self, key: &str, trace: &str, code: i32, expected: &str) -> String {
        self.write("run", trace);
        self.run(&["--trace", key, "run"], code, expected)
    }
}

#[test]
fn asynchronous_refill_and_conformance() {
    let t = Test::new("install");
    let result = t.trace("install", INSTALL, 0, r#""statement":"s""#);
    assert!(result.contains(r#""parameters":{"n":3,"p":2,"w":2}"#));
    t.run(
        &["--trace", "install", "run", "--statement", "other"],
        4,
        "statement",
    );
    for (from, to, reason) in [
        ("begin install", "begin sync", "wrong value"),
        ("s done 1", "other done 1", "wrong statement"),
        ("q,p", "p,p", "duplicate"),
        ("b,a", "a,a", "duplicate"),
        ("s start 2 keeper.parts q -\n", "", "active"),
        ("s start 3 s3.list p a", "s done 2 a", "active"),
        ("3 s3.list p a", "4 s3.load p a", "not ready"),
        ("3 s3.list p a", "3 s3.load p a", "wrong resource"),
        ("3 s3.list p a", "3 s3.list q a", "identity"),
        ("3 s3.list p a", "3 s3.list p b", "identity"),
        ("s done 3 -", "s done 3 a", "reply kind"),
        (
            "s done 8 -",
            "s done 8 -\ns done 8 -",
            "unexpected completion",
        ),
        ("s done 6 -\n", "", "incomplete"),
        ("end s", "end s\nextra", "expected begin VALUE STATEMENT"),
        ("s done 1 b,a", "s done 1 b,a 2", "invalid event"),
    ] {
        t.trace("install", &INSTALL.replace(from, to), 4, reason);
    }
    t.trace("install", "", 4, "no statements");
    t.trace("install", &INSTALL.repeat(2), 4, "repeated");
    let empty = "begin install x\nx start 0 keeper.partitions - -\nx done 0 -\nend x\n";
    let out = t.trace(
        "install",
        &format!("{INSTALL}{empty}"),
        0,
        r#""parameters":{"n":0,"p":0,"w":2}"#,
    );
    assert_eq!(out.matches(r#""trace":true"#).count(), 2);
}

#[test]
fn ragged_batches_and_actual_merge_outputs() {
    let t = Test::new("packing");
    t.trace("gc", GC, 0, r#""parameters":{"n":4,"p":2,"pages":3,"w":2}"#);
    t.trace("gc", &GC.replace("p a,b", "p a,c"), 4, "identity");
    t.trace(
        "gc",
        &GC.replace("5 s3.delete_batch p c", "1 keeper.dead p -"),
        4,
        "repeated",
    );
    let out = t.trace(
        "optimize",
        FINAL,
        0,
        r#""survivors":{"p":"result","q":"a"}"#,
    );
    assert!(out.contains(r#""groups":4,"levels":3,"n":6"#));
    for (from, to, reason) in [
        ("p a,b", "p a,e", "identity"),
        ("p x,y", "p x,x", "identity"),
        ("done 5 z", "done 5 a", "duplicate"),
        ("done 6 result", "done 6 -", "reply kind"),
        ("f start 6 merge p z,e\nf done 6 result\n", "", "incomplete"),
    ] {
        t.trace("optimize", &FINAL.replace(from, to), 4, reason);
    }
}

#[test]
fn universal_gate_refuses_sample_only_claims() {
    let t = Test::new("symbolic");
    for (from, to) in [
        ("== n;", "== 6;"),
        ("2 + levels", "5"),
        ("== pages;", "== n;"),
        ("packed(2)", "packed(1)"),
    ] {
        t.write("executor.dg", &EXECUTOR.replace(from, to));
        t.run(&[], 4, if to == "packed(1)" { "fan-in" } else { "all_n" });
    }
    t.write(
        "executor.dg",
        include_str!("../../../docs/plan-example/executor.dg"),
    );
    let cost = include_str!("../../../docs/plan-example/cost.dg");
    t.write("cost.dg", cost);
    t.run(&["--all-n"], 0, r#""all_n":true"#);
    t.write("cost.dg", &cost.replace("== n;", "== min(n,3);"));
    t.run(&[], 0, "pass");
    t.run(&["--all-n"], 4, "all_n");
}

#[test]
#[cfg(target_os = "linux")]
fn cpp_runtime_to_checker() {
    let t = Test::new("abi");
    t.write(
        "runtime.rs",
        &t.run(&["--emit-runtime"], 0, "danger_plan_next"),
    );
    t.write(
        "danger_plan.h",
        include_str!("../../../docs/listing-example/danger_plan.h"),
    );
    t.write(
        "driver.cpp",
        r#"
#include "danger_plan.h"
#include <iostream>
#include <deque>
#include <string>
#include <cassert>
int main() {
    assert(!danger_plan_open("absent"));
    auto *h=danger_plan_open("install");
    assert(h);
    std::deque<size_t> outstanding;
    std::cout << "begin install test\n";
    for (;;) {
        std::string s=danger_plan_next(h);
        if (s=="end") break;
        if (s!="wait") {
            std::cout << "test start " << s << '\n';
            outstanding.push_back(std::stoul(s));
            continue;
        }
        auto id=outstanding.front(); outstanding.pop_front();
        auto reply=id==0 ? "q,p" : id==1 ? "a,b,c" : id==2 ? "d" : "-";
        std::cout << "test done " << id << ' ' << reply << '\n';
        assert(!danger_plan_done(h,id,reply));
    }
    std::cout << "end test\n";
    danger_plan_close(h);
}
"#,
    );
    for (bin, args) in [
        (
            "rustc",
            vec!["--edition=2021", "--crate-type=cdylib", "runtime.rs"],
        ),
        (
            "c++",
            vec![
                "-std=c++17",
                "driver.cpp",
                "-L.",
                "-lruntime",
                "-Wl,-rpath,$ORIGIN",
                "-o",
                "driver",
            ],
        ),
    ] {
        assert!(Command::new(bin)
            .args(args)
            .current_dir(&t.0)
            .status()
            .unwrap()
            .success());
    }
    let out = Command::new(t.0.join("driver")).output().unwrap();
    assert!(out.status.success());
    t.trace(
        "install",
        &String::from_utf8(out.stdout).unwrap(),
        0,
        r#""parameters":{"n":4,"p":2,"w":2}"#,
    );
}
