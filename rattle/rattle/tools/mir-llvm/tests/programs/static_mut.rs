use std::thread;

static mut COUNTER: u64 = 0;
static mut TABLE: [u32; 4] = [1, 2, 3, 4];
static mut NAME: &str = "start";
static mut LOGGER: Logger = Logger { level: 3, lines: 0 };
static mut CALLBACK: Option<fn(u64) -> u64> = None;
static mut BUFFER: [u8; 64] = [0; 64];

struct Logger {
    level: u8,
    lines: u32,
}

fn bump(by: u64) -> u64 {
    unsafe {
        COUNTER += by;
        COUNTER
    }
}

fn double(value: u64) -> u64 {
    value * 2
}

fn log(level: u8) -> bool {
    unsafe {
        let logger = &raw mut LOGGER;
        if level <= (*logger).level {
            (*logger).lines += 1;
            return true;
        }
        false
    }
}

fn fill(byte: u8) -> usize {
    let buffer = &raw mut BUFFER;
    let mut written = 0;
    for index in 0..64 {
        if index % 3 == 0 {
            unsafe { (*buffer)[index] = byte.wrapping_add(index as u8) };
            written += 1;
        }
    }
    written
}

fn main() {
    let mut total = 0;
    for step in 0..10 {
        total += bump(step);
    }
    let table = unsafe {
        TABLE[2] = 30;
        let pointer = &raw mut TABLE;
        (*pointer)[3] += 36;
        TABLE
    };
    unsafe {
        NAME = "end";
        CALLBACK = Some(double);
    }
    let logged = (0..6).filter(|level| log(*level)).count();
    let written = fill(7);
    let sum: u32 = unsafe { (*&raw const BUFFER).iter().map(|byte| *byte as u32).sum() };
    let finished = thread::spawn(|| unsafe { COUNTER }).join().unwrap();
    let doubled = unsafe { CALLBACK.map(|callback| callback(COUNTER)) };
    println!("counter {} total {} finished {}", unsafe { COUNTER }, total, finished);
    println!("table {:?} name {}", table, unsafe { NAME });
    println!("logged {} lines {} level {}", logged, unsafe { LOGGER.lines }, unsafe { LOGGER.level });
    println!("written {} sum {} doubled {:?}", written, sum, doubled);
}
