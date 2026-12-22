// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::f64::consts::PI;

trait Shape {
    fn name(&self) -> &str;
    fn area(&self) -> f64;
    fn perimeter(&self) -> f64;

    fn describe(&self) -> String {
        format!("{:<10} {:>8.2} {:>10.2}", self.name(), self.area(), self.perimeter())
    }
}

struct Circle {
    radius: f64,
}

struct Rectangle {
    width: f64,
    height: f64,
}

struct Triangle(f64, f64, f64);

impl Shape for Circle {
    fn name(&self) -> &str {
        "circle"
    }

    fn area(&self) -> f64 {
        PI * self.radius.powi(2)
    }

    fn perimeter(&self) -> f64 {
        2.0 * PI * self.radius
    }
}

impl Shape for Rectangle {
    fn name(&self) -> &str {
        if self.width == self.height { "square" } else { "rectangle" }
    }

    fn area(&self) -> f64 {
        self.width * self.height
    }

    fn perimeter(&self) -> f64 {
        2.0 * (self.width + self.height)
    }
}

impl Shape for Triangle {
    fn name(&self) -> &str {
        "triangle"
    }

    fn area(&self) -> f64 {
        let s = self.perimeter() / 2.0;
        (s * (s - self.0) * (s - self.1) * (s - self.2)).sqrt()
    }

    fn perimeter(&self) -> f64 {
        self.0 + self.1 + self.2
    }
}

fn main() {
    let mut shapes: Vec<Box<dyn Shape>> = vec![
        Box::new(Rectangle { width: 3.0, height: 4.5 }),
        Box::new(Circle { radius: 2.5 }),
        Box::new(Triangle(3.0, 4.0, 5.0)),
        Box::new(Rectangle { width: 2.0, height: 2.0 }),
    ];
    shapes.sort_by(|a, b| b.area().partial_cmp(&a.area()).unwrap());

    println!("   {:<10} {:>8} {:>10}", "shape", "area", "perimeter");
    for (i, shape) in shapes.iter().enumerate() {
        println!("{}. {}", i + 1, shape.describe());
    }

    let total: f64 = shapes.iter().map(|s| s.area()).sum();
    let average = total / shapes.len() as f64;
    let above = shapes.iter().filter(|s| s.area() > average).count();
    println!("Total area {total:.2}, with {above} shapes above the average of {average:.2}");
}
