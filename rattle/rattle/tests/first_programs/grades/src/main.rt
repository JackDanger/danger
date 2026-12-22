// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Grade {
    A,
    B,
    C,
    F,
}

#[derive(Debug)]
struct Student {
    name: String,
    scores: Vec<u32>,
}

impl Student {
    fn parse(line: &str) -> Option<Student> {
        let (name, rest) = line.split_once(':')?;
        let scores: Vec<u32> = rest.split(',').filter_map(|s| s.trim().parse().ok()).collect();
        if scores.is_empty() {
            return None;
        }
        Some(Student { name: name.trim().to_owned(), scores })
    }

    fn average(&self) -> f64 {
        self.scores.iter().sum::<u32>() as f64 / self.scores.len() as f64
    }

    fn grade(&self) -> Grade {
        match self.average().round() as u32 {
            90..=100 => Grade::A,
            80..=89 => Grade::B,
            65..=79 => Grade::C,
            _ => Grade::F,
        }
    }
}

const DATA: &str = "Priya: 93, 88, 97
Marek: 71, 64, 80
this line is broken
Odile: 85, 79, absent, 90
Kenji: 42, 58, 61
Wanda: 90, 91, 89";

fn main() {
    let mut students: Vec<Student> = DATA.lines().filter_map(Student::parse).collect();
    students.sort_by(|a, b| a.grade().cmp(&b.grade()).then_with(|| a.name.cmp(&b.name)));

    println!("{:<3}{:<8}{:>8}{:>6}  Grade", "#", "Name", "Average", "Best");
    println!("{}", "-".repeat(32));
    for (i, student) in students.iter().enumerate() {
        let best = student.scores.iter().max().unwrap();
        println!(
            "{:<3}{:<8}{:>8.1}{:>6}  {:?}",
            i + 1,
            student.name,
            student.average(),
            best,
            student.grade()
        );
    }

    let honors: Vec<&str> = students
        .iter()
        .filter(|s| s.grade() == Grade::A)
        .map(|s| s.name.as_str())
        .collect();
    println!("\nHonor roll: {}", honors.join(", "));

    if let Some(student) = students.iter().find(|s| s.grade() == Grade::F) {
        println!("Needs help: {:?}", student);
    }
}
