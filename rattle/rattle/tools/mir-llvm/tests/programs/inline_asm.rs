use std::arch::asm;

fn add(a: u64, b: u64) -> u64 {
    let mut sum = a;
    unsafe { asm!("add {0}, {1}", inout(reg) sum, in(reg) b) };
    sum
}

fn low_half(x: u64) -> u64 {
    let y: u64;
    unsafe { asm!("mov {out:e}, {inp:e}", inp = in(reg) x, out = lateout(reg) y) };
    y
}

fn wide_product(a: u64, b: u64) -> (u64, u64) {
    let low: u64;
    let high: u64;
    unsafe {
        asm!(
            "mul rdx",
            inlateout("rax") a => low,
            inlateout("rdx") b => high,
            options(pure, nomem, nostack),
        )
    };
    (high, low)
}

fn plus_five(mut value: u64) -> u64 {
    unsafe { asm!("add {0}, {1}", inout(reg) value, const 5) };
    value
}

fn store(slot: &mut u64, value: u64) {
    let at = slot as *mut u64;
    unsafe { asm!("mov qword ptr [{0}], {1}", in(reg) at, in(reg) value, options(nostack)) };
}

fn cleared() -> u32 {
    let mut kept: u32 = 7;
    unsafe { asm!("xor eax, eax", "mov {0:e}, 9", inout(reg) kept, out("eax") _) };
    kept
}

fn add_att(a: u64, b: u64) -> u64 {
    let mut sum = a;
    unsafe { asm!("addq {1}, {0}", inout(reg) sum, in(reg) b, options(att_syntax)) };
    sum
}

fn add_floats(a: f64, b: f64) -> f64 {
    let mut sum = a;
    unsafe { asm!("addsd {0}, {1}", inout(xmm_reg) sum, in(xmm_reg) b) };
    sum
}

fn sixteen() -> u64 {
    let result: u64;
    unsafe { asm!("mov {0}, 1", "shl {0}, 4", out(reg) result) };
    result
}

fn nothing() {
    unsafe { asm!("nop", options(raw, nomem, nostack, preserves_flags)) };
    unsafe { asm!("nop", clobber_abi("C")) };
}

fn trap(never: bool) {
    if never {
        unsafe { asm!("ud2", options(noreturn)) }
    }
}

fn main() {
    println!("{}", add(40, 2));
    println!("{}", low_half(0x1_0000_0007));
    let (high, low) = wide_product(u64::MAX, 3);
    println!("{high} {low}");
    println!("{}", plus_five(10));
    let mut slot = 0u64;
    store(&mut slot, 42);
    println!("{slot}");
    println!("{}", cleared());
    println!("{}", add_att(100, 23));
    println!("{}", add_floats(1.5, 2.25));
    println!("{}", sixteen());
    nothing();
    trap(std::env::args().count() > 99);
    println!("done");
}
