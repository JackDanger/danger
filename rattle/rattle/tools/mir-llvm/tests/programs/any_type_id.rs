use std::any::Any;
fn main() {
    let x: Box<dyn Any> = Box::new(5usize);
    println!("usize is u64: {}", x.is::<u64>());
    println!("usize is usize: {}", x.is::<usize>());
    let y: Box<dyn Any> = Box::new(-5isize);
    println!("isize is i64: {}", y.downcast_ref::<i64>().is_some());
}
