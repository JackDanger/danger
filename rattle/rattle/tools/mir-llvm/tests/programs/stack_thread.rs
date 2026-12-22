use std::thread;

fn depth(n: u64, pad: [u64; 32]) -> u64 {
    if n == 0 { pad[1] } else { depth(n - 1, pad) + pad[(n % 32) as usize] }
}

fn big_frame(n: u64) -> u64 {
    let mut block = [0u64; 20_000];
    block[(n as usize) % 20_000] = n;
    std::hint::black_box(&mut block);
    if n == 0 { block[0] } else { big_frame(n - 1) + block[(n as usize) % 20_000] }
}

fn main() {
    let shallow = thread::spawn(|| depth(500, [2; 32])).join().unwrap();
    println!("shallow {shallow}");
    let framed = thread::spawn(|| big_frame(20)).join().unwrap();
    println!("framed {framed}");
    let deep = thread::spawn(|| big_frame(1_000_000)).join().unwrap();
    println!("deep {deep}");
}
