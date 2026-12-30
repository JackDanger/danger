use std::any::Any;
use std::collections::HashMap;
use std::fmt::{Debug, Display};

trait Shape {
    fn area(&self) -> u64;
    fn name(&self) -> String {
        format!("shape of {}", self.area())
    }
    fn grow(&mut self, by: u64);
}

trait Tagged: Shape + Debug {
    fn tag(&self) -> u8;
}

macro_rules! shapes {
    ($($name:ident($($field:ty),*) = $tag:literal, $area:expr;)*) => {
        $(
            #[derive(Debug, Clone)]
            struct $name(u64 $(, $field)*);
            impl Shape for $name {
                fn area(&self) -> u64 {
                    let area: fn(u64) -> u64 = $area;
                    area(self.0)
                }
                fn grow(&mut self, by: u64) {
                    self.0 += by;
                }
            }
            impl Tagged for $name {
                fn tag(&self) -> u8 {
                    $tag
                }
            }
            impl Drop for $name {
                fn drop(&mut self) {
                    DROPPED.with(|d| d.set(d.get() * 31 + $tag + self.0));
                }
            }
        )*
    };
}

thread_local! {
    static DROPPED: std::cell::Cell<u64> = const { std::cell::Cell::new(1) };
}

shapes! {
    A() = 1, |x| x;
    B(u8) = 2, |x| x * 2;
    C(String) = 3, |x| x * 3;
    D(u16, u64) = 4, |x| x * x;
    E([u64; 9]) = 5, |x| x + 5;
    F(Vec<u8>) = 6, |x| x ^ 6;
    G(Option<String>) = 7, |x| x << 2;
}

fn shapes(by: u64) -> Vec<Box<dyn Tagged>> {
    vec![
        Box::new(A(by)),
        Box::new(B(by, 9)),
        Box::new(C(by, "see".into())),
        Box::new(D(by, 1, 2)),
        Box::new(E(by, [by; 9])),
        Box::new(F(by, vec![1, 2, 3])),
        Box::new(G(by, Some("gee".into()))),
    ]
}

fn main() {
    let mut all = shapes(4);
    for (index, shape) in all.iter_mut().enumerate() {
        shape.grow(index as u64);
        let whole: &dyn Tagged = &**shape;
        let part: &dyn Shape = whole;
        println!("{} {} {whole:?} {} {}", whole.tag(), part.name(), size_of_val(whole), align_of_val(part));
    }
    all.remove(2);
    drop(all);
    println!("dropped {:x}", DROPPED.with(|d| d.get()));

    let shown: Vec<Box<dyn Display>> = vec![
        Box::new(1u8), Box::new(-2i16), Box::new(3u32), Box::new(-4i64), Box::new('5'),
        Box::new("six"), Box::new(String::from("seven")), Box::new(8.5f64), Box::new(true),
    ];
    println!("{}", shown.iter().map(|s| format!("{s:>6}")).collect::<Vec<_>>().join("|"));

    let any: Vec<Box<dyn Any>> = vec![
        Box::new(1u8), Box::new(2u16), Box::new(3u32), Box::new("four"), Box::new(String::from("five")), Box::new([6u64; 6]),
    ];
    for value in &any {
        let text = value.downcast_ref::<&str>().map(|s| s.to_string());
        println!("{:?} {:?} {}", text, value.downcast_ref::<u16>(), size_of_val(&**value));
    }

    let base = 10u64;
    let word = String::from("word");
    let mut calls: HashMap<&str, Box<dyn Fn(u64) -> u64 + '_>> = HashMap::new();
    calls.insert("add", Box::new(move |x| x + base));
    calls.insert("sub", Box::new(move |x| x.wrapping_sub(base)));
    calls.insert("len", Box::new(|x| x * word.len() as u64));
    calls.insert("one", Box::new(|_| 1));
    calls.insert("sum", Box::new(|x| (0..x).sum()));
    calls.insert("shl", Box::new(move |x| x << (base % 7)));
    for name in ["add", "sub", "len", "one", "sum", "shl"] {
        println!("{name} {}", calls[name](21));
    }
}
