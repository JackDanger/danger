// Tiled quantized int8 -> i32 GEMM compute kernel (differential correctness + speed).
// Deterministic PRNG matrix generation, 4x4 register-blocked accumulation, FNV-1a digest.

const N: usize = 128;

fn lcg(state: &mut u64) -> u64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *state
}

fn matmul_i8_i32(a: &[i8], b_t: &[i8], c: &mut [i32], n: usize) {
    let mut i = 0;
    while i < n {
        let a_row = &a[i * n..(i + 1) * n];
        let c_row = &mut c[i * n..(i + 1) * n];
        let mut j = 0;
        while j < n {
            let b_row = &b_t[j * n..(j + 1) * n];
            let mut acc0: i32 = 0;
            let mut acc1: i32 = 0;
            let mut acc2: i32 = 0;
            let mut acc3: i32 = 0;
            let mut k = 0;
            while k + 4 <= n {
                acc0 = acc0.wrapping_add((a_row[k] as i32).wrapping_mul(b_row[k] as i32));
                acc1 = acc1.wrapping_add((a_row[k + 1] as i32).wrapping_mul(b_row[k + 1] as i32));
                acc2 = acc2.wrapping_add((a_row[k + 2] as i32).wrapping_mul(b_row[k + 2] as i32));
                acc3 = acc3.wrapping_add((a_row[k + 3] as i32).wrapping_mul(b_row[k + 3] as i32));
                k += 4;
            }
            let mut acc = acc0.wrapping_add(acc1).wrapping_add(acc2).wrapping_add(acc3);
            while k < n {
                acc = acc.wrapping_add((a_row[k] as i32).wrapping_mul(b_row[k] as i32));
                k += 1;
            }
            c_row[j] = acc;
            j += 1;
        }
        i += 1;
    }
}

fn main() {
    let mut rng = 0x1234_5678_9abc_def0u64;
    let mut a = vec![0i8; N * N];
    let mut b_t = vec![0i8; N * N];
    let mut c = vec![0i32; N * N];
    for x in a.iter_mut() {
        *x = (lcg(&mut rng) >> 56) as i8;
    }
    for x in b_t.iter_mut() {
        *x = (lcg(&mut rng) >> 56) as i8;
    }

    let mut hash: u64 = 0xcbf29ce484222325;
    for iter in 0..8u32 {
        a[(iter as usize) * 17 % (N * N)] = a[(iter as usize) * 17 % (N * N)].wrapping_add(1);
        matmul_i8_i32(&a, &b_t, &mut c, N);
        for &v in &c {
            hash ^= v as u32 as u64;
            hash = hash.wrapping_mul(0x100000001b3);
        }
    }
    println!("quant_gemm {hash:016x}");
}
