// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program that drives the Rust API, installs `antt_elab::panic_hook::quiet_resource_limit_unwinds`
//! and catches nothing says why it ends: when the session's arena fills outside any task, stderr
//! holds a line that names the limit, and the status is 101. `harness = false`, because libtest
//! would catch the panic. Run plainly, whatever its arguments, it runs itself once for each way of
//! driving, which it names in an environment variable.

use antt_terms::Globals;
use antt_terms::level::Level;
use antt_terms::store::{Limits, Resource, ResourceLimitExceeded, catch_resource_limit};
use antt_terms::syntax::{ArenaCapacity, Tm};

const WAY: &str = "ANTT_UNCAUGHT_LIMIT_WAY";

/// Adds nodes until a table of the session's arena is full, which unwinds.
fn fill_the_arena(g: &Globals) -> ! {
    let ts = g.terms();
    let mut t = ts.add(Tm::Type(ts.level(Level::constant(0))));
    loop {
        t = ts.add(Tm::App(t, t));
    }
}

fn drive(way: String) {
    let default = std::panic::take_hook();
    std::panic::set_hook(antt_elab::panic_hook::quiet_resource_limit_unwinds(
        default, false,
    ));
    antt_terms::with_large_stack(move |stack| {
        let arena = ArenaCapacity::with_nodes(1);
        let g = Globals::with_limits(Limits::on(stack).with_arena(arena));
        match way.as_str() {
            "the same limit caught first" => {
                catch_resource_limit(|| fill_the_arena(&g)).expect_err("the arena fills");
            }
            "another limit caught first" => {
                let ids = ResourceLimitExceeded {
                    resource: Resource::Ids,
                    bytes: 0,
                    limit: 7,
                    steps: 0,
                };
                catch_resource_limit(|| std::panic::panic_any(ids)).expect_err("raised");
            }
            _ => {}
        }
        fill_the_arena(&g)
    })
}

fn main() {
    if let Ok(way) = std::env::var(WAY) {
        return drive(way);
    }
    for (way, lines) in [
        ("nothing caught", 1),
        ("the same limit caught first", 1),
        ("another limit caught first", 2),
    ] {
        let out = std::process::Command::new(std::env::current_exe().expect("this program"))
            .env(WAY, way)
            .output()
            .expect("this program runs");
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(101), "{way}: {err}");
        assert_eq!(err.lines().count(), lines, "{way}: {err}");
        let last = err.lines().last().unwrap_or_default();
        assert!(
            last.starts_with("antt: the session's term arena is full"),
            "{way}: {err}"
        );
        assert!(
            last.contains("`ArenaCapacity`") && last.contains("status 101"),
            "{way}: {err}"
        );
    }
    println!("uncaught_limit: ok");
}
