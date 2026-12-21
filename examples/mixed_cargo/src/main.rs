//! A normal Rust Cargo binary that incrementally adopts Danger by moving its concurrent
//! coordination module into `src/work_queue.dg`.
//!
//! - `danger test examples/mixed_cargo`         model-checks `work_queue.dg` (and its TLA+ spec)
//! - `danger check examples/mixed_cargo`        runs the MIR explorer on `work_queue.dg`
//! - `danger build examples/mixed_cargo --backend llvm --release` compiles the mixed `.rs` + `.dg`
//!   Cargo crate to a native x86-64 binary with all `aux`, `spec`, and `monitor` code erased.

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
