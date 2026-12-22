// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::f64::consts::PI;

trait Shape {
    fn name(&self) -> &str;
    fn area(&self) -> f64;
    fn perimeter(&self) -> f64;

    fn describe(&self) -> String {
        format!("{:<10} area {:>7.2}  perimeter {:>6.2}", self.name(), self.area(), self.perimeter())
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
        if self.width == self.height {
            "square"
        } else {
            "rectangle"
        }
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
        let Triangle(a, b, c) = self;
        let s = self.perimeter() / 2.0;
        (s * (s - a) * (s - b) * (s - c)).sqrt()
    }
    fn perimeter(&self) -> f64 {
        self.0 + self.1 + self.2
    }
}

fn main() {
    let mut shapes: Vec<Box<dyn Shape>> = vec![
        Box::new(Circle { radius: 2.5 }),
        Box::new(Rectangle { width: 3.0, height: 7.5 }),
        Box::new(Triangle(5.0, 5.0, 6.0)),
        Box::new(Rectangle { width: 2.0, height: 2.0 }),
    ];

    shapes.sort_by(|a, b| a.area().partial_cmp(&b.area()).unwrap());
    for shape in &shapes {
        println!("{}", shape.describe());
    }

    let total: f64 = shapes.iter().map(|s| s.area()).sum();
    println!("Total area: {total:.3}");
    if let Some(largest) = shapes.last() {
        println!("The {} covers {:.1}% of it", largest.name(), largest.area() / total * 100.0);
    }
}
