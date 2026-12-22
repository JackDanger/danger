// Full and partially consumed IntoIter, early return, continue, and a non-pair.
use std::hint::black_box;

#[inline(never)]
fn visit(mut it: std::array::IntoIter<u32, 2>, skip: usize) -> u32 {
    for _ in 0..skip {
        let _ = it.next();
    }
    let mut result = 0;
    for item in it {
        if item == 0 {
            return result;
        }
        if item == 5 {
            continue;
        }
        result = result * 10 + item;
    }
    result
}

fn main() {
    let mut total = 0;
    for n in black_box([1u32, 2]) {
        total = total * 10 + n;
    }
    println!("{}", total);
    for n in 0..3 {
        for p in [[3, 4], [5, 6], [0, 7], [8, 0]] {
            println!("{}", visit(black_box(p).into_iter(), n));
        }
    }
}
