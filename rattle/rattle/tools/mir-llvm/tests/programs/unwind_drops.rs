#![panic(unwind)]
use std::panic;

struct Noisy(&'static str);

impl Drop for Noisy {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

struct PanicsOnDrop(&'static str);

impl Drop for PanicsOnDrop {
    fn drop(&mut self) {
        println!("drop {}", self.0);
        if std::hint::black_box(self.0 == "old") {
            panic!("in drop of {}", self.0);
        }
    }
}

struct Pair {
    left: Noisy,
    right: Noisy,
}

fn fail(n: u32) -> u32 {
    if std::hint::black_box(n) > 0 {
        panic!("fail {n}");
    }
    n
}

fn reverse_order() -> u32 {
    let _a = Noisy("a");
    let _b = Noisy("b");
    let _c = Noisy("c");
    fail(1)
}

fn keep(value: Noisy) {
    println!("kept {}", value.0);
}

fn moved_in_one_branch(moved: bool) -> u32 {
    let value = Noisy("maybe moved");
    if std::hint::black_box(moved) {
        keep(value);
    }
    fail(2)
}

fn partly_moved() -> u32 {
    let pair = Pair { left: Noisy("left"), right: Noisy("right") };
    keep(pair.left);
    fail(3)
}

fn replaced() -> u32 {
    let mut slot = PanicsOnDrop("old");
    let _guard = Noisy("guard");
    slot = PanicsOnDrop("new");
    std::mem::forget(slot);
    0
}

fn box_moved_out() -> u32 {
    let boxed = Box::new(Noisy("boxed"));
    let inner = *boxed;
    let _ = &inner;
    fail(4)
}

fn in_a_loop() -> u32 {
    let mut total = 0;
    for n in 0..5 {
        let _each = Noisy(["n0", "n1", "n2", "n3", "n4"][n as usize]);
        if n == 3 {
            total += fail(n);
        }
        total += n;
    }
    total
}

fn run(name: &str, f: fn() -> u32) {
    println!("{name}:");
    let caught = panic::catch_unwind(f);
    println!("{name} caught: {}", caught.is_err());
}

fn main() {
    run("reverse order", reverse_order);
    run("moved", || moved_in_one_branch(true));
    run("not moved", || moved_in_one_branch(false));
    run("partly moved", partly_moved);
    run("replaced", replaced);
    run("box moved out", box_moved_out);
    run("loop", in_a_loop);
    println!("done");
}
