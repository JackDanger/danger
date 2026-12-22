use std::arch::{asm, global_asm};

global_asm!(
    ".globl rattle_asm_triple",
    "rattle_asm_triple:",
    "lea rax, [rdi + rdi*2]",
    "ret",
);

global_asm!(
    ".globl rattle_asm_seven",
    "rattle_asm_seven:",
    "movl $7, %eax",
    "ret",
    options(att_syntax),
);

fn triple(x: u64) -> u64 {
    let result: u64;
    unsafe { asm!("call rattle_asm_triple", inlateout("rdi") x => _, lateout("rax") result, clobber_abi("C")) };
    result
}

fn seven() -> u32 {
    let result: u32;
    unsafe { asm!("call rattle_asm_seven", lateout("eax") result, clobber_abi("C")) };
    result
}

fn main() {
    println!("{}", triple(14));
    println!("{}", seven());
}
