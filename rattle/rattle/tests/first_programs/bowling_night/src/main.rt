// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::num::ParseIntError;

#[derive(Debug, PartialEq)]
enum Frame {
    Strike,
    Spare(u32),
    Open(u32, u32),
}

impl Frame {
    fn mark(&self) -> String {
        match self {
            Frame::Strike => "X".to_string(),
            Frame::Spare(first) => format!("{first}/"),
            Frame::Open(first, second) => format!("{first}{second}").replace('0', "-"),
        }
    }
}

#[derive(Debug, Default)]
struct Scorecard {
    frames: Vec<Frame>,
    total: u32,
}

fn parse_rolls(text: &str) -> Result<Vec<u32>, ParseIntError> {
    let mut rolls = Vec::new();
    for word in text.split_whitespace() {
        rolls.push(word.parse()?);
    }
    Ok(rolls)
}

fn score(rolls: &[u32]) -> Scorecard {
    let mut card = Scorecard::default();
    let mut i = 0;
    for _ in 0..10 {
        let frame = match (rolls[i], rolls[i + 1]) {
            (10, _) => Frame::Strike,
            (a, b) if a + b == 10 => Frame::Spare(a),
            (a, b) => Frame::Open(a, b),
        };
        card.total += match frame {
            Frame::Strike => 10 + rolls[i + 1] + rolls[i + 2],
            Frame::Spare(_) => 10 + rolls[i + 2],
            Frame::Open(a, b) => a + b,
        };
        i += if frame == Frame::Strike { 1 } else { 2 };
        card.frames.push(frame);
    }
    card
}

fn main() {
    let sheets = [
        "Alley Cats: 10 7 3 9 0 10 0 8 8 2 0 6 10 10 10 8 1",
        "Turkeys: 10 10 10 10 10 10 10 10 10 10 10 10",
        "Gutter Gang: 3 4 five 2 0 0",
        "Slow Rollers: 1 4 4 5 6 4 5 5 10 0 1 7 3 6 4 10 2 8 6",
        "Pin Pushers: 8 1 10 6 2 7 3 4 4 9 0 10 5 3 2 6 9 1",
    ];

    let mut best = ("nobody", 0);
    for sheet in sheets {
        let (team, text) = sheet.split_once(':').expect("sheet should start with a team name");
        let rolls = match parse_rolls(text) {
            Ok(rolls) => rolls,
            Err(e) => {
                println!("Skipping {team}: {e}");
                continue;
            }
        };
        let pins: u32 = rolls.iter().sum();
        println!("{} knocked down {} pins", team.to_uppercase(), pins);

        let card = score(&rolls);
        for frame in &card.frames {
            print!("|{:^4}", frame.mark());
        }
        println!("| {:>3}", card.total);

        if card.total > best.1 {
            best = (team, card.total);
        }
    }
    println!("Winner: {} with {}", best.0, best.1);
}
