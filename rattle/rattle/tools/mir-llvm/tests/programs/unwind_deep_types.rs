#![panic(unwind)]
use std::hint::black_box;
use std::panic;

struct Layer<T>(T);

type Four<T> = Layer<Layer<Layer<Layer<T>>>>;
type Sixteen<T> = Four<Four<Four<Four<T>>>>;
/// The native back ends unwind past a value only if its type nests at most 64 deep.
type Sixty<T> = Four<Four<Four<Sixteen<Sixteen<Sixteen<T>>>>>>;

trait Make {
    fn make(n: usize) -> Self;
    fn sum(&self) -> usize;
}

impl Make for usize {
    fn make(n: usize) -> Self {
        n
    }

    fn sum(&self) -> usize {
        *self
    }
}

impl<T: Make> Make for Layer<T> {
    fn make(n: usize) -> Self {
        Layer(T::make(n))
    }

    fn sum(&self) -> usize {
        self.0.sum()
    }
}

struct Noisy(&'static str);

impl Drop for Noisy {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

/// The library's code holds the values that are made when `last` panics.
fn fill<T: Make>(last: usize) -> usize {
    let _outer = Noisy("outer");
    let made = (0..4).map(|index| {
        if index == black_box(last) {
            panic!("at {}", index);
        }
        T::make(index)
    });
    let all: Vec<T> = made.collect();
    all.iter().map(T::sum).sum()
}

fn main() {
    println!("filled: {}", fill::<Sixty<usize>>(4));
    let caught = panic::catch_unwind(|| fill::<Sixty<usize>>(2));
    println!("caught: {}", caught.is_err());
}
