use std::time::Instant;

const ITEMS: usize = 4096;
const ROUNDS: u64 = 30_000;

trait Stage {
    fn apply(&self, value: u64) -> u64;
}

struct AddConstant(u64);
struct Multiply(u64);
struct Rotate(u32);
struct Then<A, B>(A, B);
struct Repeat<S> {
    stage: S,
    times: u32,
}

impl Stage for AddConstant {
    fn apply(&self, value: u64) -> u64 {
        value.wrapping_add(self.0)
    }
}

impl Stage for Multiply {
    fn apply(&self, value: u64) -> u64 {
        value.wrapping_mul(self.0)
    }
}

impl Stage for Rotate {
    fn apply(&self, value: u64) -> u64 {
        value.rotate_left(self.0)
    }
}

impl<A: Stage, B: Stage> Stage for Then<A, B> {
    fn apply(&self, value: u64) -> u64 {
        self.1.apply(self.0.apply(value))
    }
}

impl<S: Stage> Stage for Repeat<S> {
    fn apply(&self, value: u64) -> u64 {
        let mut value = value;
        for _ in 0..self.times {
            value = self.stage.apply(value);
        }
        value
    }
}

trait Shape {
    fn area(&self) -> u64;
    fn grow(&mut self, by: u64);
}

#[derive(Clone)]
struct Square(u64);
#[derive(Clone)]
struct Rectangle(u64, u64);
#[derive(Clone)]
struct Triangle(u64, u64);

impl Shape for Square {
    fn area(&self) -> u64 {
        self.0.wrapping_mul(self.0)
    }
    fn grow(&mut self, by: u64) {
        self.0 = self.0.wrapping_add(by) & 0xffff;
    }
}

impl Shape for Rectangle {
    fn area(&self) -> u64 {
        self.0.wrapping_mul(self.1)
    }
    fn grow(&mut self, by: u64) {
        self.0 = self.0.wrapping_add(by) & 0xffff;
        self.1 = self.1.wrapping_add(by >> 1) & 0xffff;
    }
}

impl Shape for Triangle {
    fn area(&self) -> u64 {
        self.0.wrapping_mul(self.1) >> 1
    }
    fn grow(&mut self, by: u64) {
        self.1 = self.1.wrapping_add(by) & 0xffff;
    }
}

fn run<S: Stage>(stage: &S, values: &mut [u64]) -> u64 {
    let mut sum = 0u64;
    for value in values.iter_mut() {
        *value = stage.apply(*value);
        sum = sum.wrapping_add(*value);
    }
    sum
}

fn total_area<T: Shape>(shapes: &mut [T], by: u64) -> u64 {
    let mut total = 0u64;
    for shape in shapes.iter_mut() {
        shape.grow(by);
        total = total.wrapping_add(shape.area());
    }
    total
}

fn dynamic_area(shapes: &[Box<dyn Shape>]) -> u64 {
    shapes.iter().fold(0u64, |total, shape| total.wrapping_add(shape.area()))
}

fn main() {
    let start = Instant::now();
    let pipeline = Then(
        Then(AddConstant(0x9e37_79b9), Repeat { stage: Then(Multiply(0x5851_f42d), Rotate(13)), times: 3 }),
        Then(Rotate(7), AddConstant(11)),
    );
    let mut values: Vec<u64> = (0..ITEMS as u64).collect();
    let mut squares: Vec<Square> = (0..ITEMS as u64).map(Square).collect();
    let mut rectangles: Vec<Rectangle> = (0..ITEMS as u64).map(|i| Rectangle(i, i ^ 0x55)).collect();
    let mut triangles: Vec<Triangle> = (0..ITEMS as u64).map(|i| Triangle(i | 1, i >> 2)).collect();
    let mut checksum = 0u64;
    for round in 0..ROUNDS {
        checksum = checksum.rotate_left(1) ^ run(&pipeline, &mut values);
        checksum = checksum.wrapping_add(total_area(&mut squares, round & 3));
        checksum = checksum.wrapping_add(total_area(&mut rectangles, round & 5));
        checksum = checksum.wrapping_add(total_area(&mut triangles, round & 7));
    }
    let statically = start.elapsed();
    let mut boxed: Vec<Box<dyn Shape>> = Vec::new();
    for i in 0..ITEMS {
        match i % 3 {
            0 => boxed.push(Box::new(squares[i].clone())),
            1 => boxed.push(Box::new(rectangles[i].clone())),
            _ => boxed.push(Box::new(triangles[i].clone())),
        }
    }
    for _ in 0..ROUNDS {
        checksum = checksum.rotate_left(3) ^ dynamic_area(&boxed);
    }
    println!("generic_dispatch checksum {checksum:016x}");
    eprintln!("static {:?}, dynamic {:?}", statically, start.elapsed() - statically);
    eprintln!("generic_dispatch: finished in {:?}", start.elapsed());
}
