use std::fmt;

#[derive(Clone, Copy, PartialEq)]
struct Point {
    x: i64,
    y: i64,
}

enum Shape {
    Circle { center: Point, radius: i64 },
    Rectangle(Point, Point),
    Segment(Point, Point),
    Nothing,
}

trait Area {
    fn area(&self) -> i64;
    fn name(&self) -> &'static str;
}

impl Area for Shape {
    fn area(&self) -> i64 {
        match self {
            Shape::Circle { radius, .. } => 3 * radius * radius,
            Shape::Rectangle(a, b) => ((b.x - a.x) * (b.y - a.y)).abs(),
            Shape::Segment(..) | Shape::Nothing => 0,
        }
    }

    fn name(&self) -> &'static str {
        match self {
            Shape::Circle { .. } => "circle",
            Shape::Rectangle(..) => "rectangle",
            Shape::Segment(..) => "segment",
            Shape::Nothing => "nothing",
        }
    }
}

struct Square(i64);

impl Area for Square {
    fn area(&self) -> i64 {
        self.0 * self.0
    }

    fn name(&self) -> &'static str {
        "square"
    }
}

impl fmt::Display for Point {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "({}, {})", self.x, self.y)
    }
}

fn largest<T: Area>(items: &[T]) -> Option<&T> {
    let mut best: Option<&T> = None;
    for item in items {
        match best {
            Some(b) if b.area() >= item.area() => {}
            _ => best = Some(item),
        }
    }
    best
}

fn checked_ratio(a: i64, b: i64) -> Result<i64, String> {
    if b == 0 {
        Err(format!("cannot divide {} by zero", a))
    } else {
        Ok(a / b)
    }
}

fn main() {
    let origin = Point { x: 0, y: 0 };
    let corner = Point { x: 4, y: -3 };
    let shapes = vec![
        Shape::Circle { center: origin, radius: 2 },
        Shape::Rectangle(origin, corner),
        Shape::Segment(origin, corner),
        Shape::Nothing,
    ];
    for shape in &shapes {
        println!("{} has area {}", shape.name(), shape.area());
    }
    if let Some(best) = largest(&shapes) {
        println!("largest is {}", best.name());
    }
    let boxed: Vec<Box<dyn Area>> = vec![Box::new(Square(5)), Box::new(Shape::Circle { center: corner, radius: 1 }), Box::new(Square(-2))];
    let total: i64 = boxed.iter().map(|s| s.area()).sum();
    for s in &boxed {
        println!("dyn {} {}", s.name(), s.area());
    }
    println!("total {} from {} at {}", total, boxed.len(), corner);
    println!("same {} {}", origin == corner, origin == Point { x: 0, y: 0 });
    match checked_ratio(10, 3) {
        Ok(v) => println!("ratio {}", v),
        Err(e) => println!("error {}", e),
    }
    match checked_ratio(10, 0) {
        Ok(v) => println!("ratio {}", v),
        Err(e) => println!("error {}", e),
    }
    let wide: u128 = (u64::MAX as u128) * 3 + 7;
    let small: i8 = -100;
    println!("wide {} small {} cast {} {}", wide, small, small as u8, (wide >> 64) as u32);
}
