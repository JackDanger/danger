//! A Rust Cargo binary that imports a concurrent coordination module written in Danger
//! (`mod work_queue;` -> `src/work_queue.dg`).
//!
//! Because `work_queue.dg` uses Danger operations (`load`, `fetch`, `aux`) directly inside
//! ordinary `pub fn`s called from `main.rs`, checking and building this mixed crate requires
//! the Linux x86-64 Danger fork of Rattle (`DANGER_BUILD_HOST` or `RATTLE_SOURCES`):
//!
//! - `danger test examples/mixed_cargo`         model-checks `work_queue.dg` via the MIR explorer
//! - `danger check examples/mixed_cargo`        runs the MIR explorer on `work_queue.dg`
//! - `danger build examples/mixed_cargo --backend llvm --release` compiles the mixed `.rs` + `.dg`
//!   Cargo crate to a native x86-64 binary with all `aux`, `spec`, and `monitor` code erased.
//!
//! For a workflow that runs locally everywhere (macOS/Linux/Windows) without Rattle, put
//! self-contained `.dg` models in your repo (shared operations inside `proc` blocks) and run
//! `danger test path/to/model.dg` (or `danger test --explorer local`).

mod work_queue;

fn main() {
    let before = work_queue::snapshot();
    assert_eq!(before, (0, 0));

    work_queue::submit(3);
    work_queue::complete(2);
    work_queue::submit(1);
    work_queue::complete(2);

    let (submitted, completed) = work_queue::snapshot();
    assert_eq!(submitted, 4);
    assert_eq!(completed, 4);
    println!("mixed_cargo native ok: submitted={submitted} completed={completed}");
}
