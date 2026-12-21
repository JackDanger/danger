// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt;

const TAX_PERCENT: u32 = 8;

#[derive(Debug, Clone, Copy, PartialEq)]
enum Category {
    Food,
    Household,
}

struct Item {
    name: String,
    quantity: u32,
    cents: u32,
    category: Category,
}

impl Item {
    fn from_line(line: &str) -> Item {
        let fields: Vec<&str> = line.split(',').map(str::trim).collect();
        let price: f64 = fields[2].parse().expect("price should be a number");
        Item {
            name: fields[0].to_owned(),
            quantity: fields[1].parse().unwrap_or(1),
            cents: (price * 100.0).round() as u32,
            category: match fields[3] {
                "food" | "drink" => Category::Food,
                _ => Category::Household,
            },
        }
    }

    fn total(&self) -> u32 {
        self.quantity * self.cents
    }
}

impl fmt::Display for Item {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{:>2} x {:<15}{:>8}", self.quantity, self.name, money(self.total()))
    }
}

fn money(cents: u32) -> String {
    format!("{}.{:02}", cents / 100, cents % 100)
}

fn print_receipt(store: &str, lines: &[&str]) {
    println!("{}", store.to_uppercase());

    let items: Vec<Item> = lines.iter().map(|line| Item::from_line(line)).collect();
    for item in &items {
        println!("{item}");
    }

    let subtotal: u32 = items.iter().map(Item::total).sum();
    let taxable: u32 = items
        .iter()
        .filter(|item| item.category == Category::Household)
        .map(|item| item.total())
        .sum();
    let tax = taxable * TAX_PERCENT / 100;

    println!("{:<20}{:>8}", "Subtotal", money(subtotal));
    println!("{:<20}{:>8}", "Tax", money(tax));
    println!("{:<20}{:>8}", "Total", money(subtotal + tax));
    println!();
}

fn main() {
    let monday = vec![
        "apples, 6, 0.45, food",
        "orange juice, 2, 3.19, drink",
        "dish soap, 1, 2.75, household",
    ];
    let friday = vec![
        "rye bread, 1, 4.10, food",
        "light bulbs, 4, 1.99",
        "cheddar, 1, 5.60, food",
    ];

    print_receipt("Corner Market", &monday);
    print_receipt("Hilltop Grocer", &friday);
}
