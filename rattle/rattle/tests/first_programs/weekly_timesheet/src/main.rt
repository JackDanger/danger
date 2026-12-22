// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::str::FromStr;

#[derive(Debug, Clone, Copy)]
struct Time {
    hour: u32,
    minute: u32,
}

impl Time {
    fn minutes(self) -> u32 {
        self.hour * 60 + self.minute
    }
}

impl FromStr for Time {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let colon = s.find(':').ok_or(format!("no colon in {s}"))?;
        let hour = s[..colon].parse::<u32>().map_err(|e| e.to_string())?;
        let minute = s[colon + 1..].parse::<u32>().map_err(|e| e.to_string())?;

        if hour > 23 || minute > 59 {
            return Err(format!("{s} is not a time of day"));
        }
        Ok(Time { hour, minute })
    }
}

#[derive(Debug)]
struct Shift {
    day: String,
    start: Time,
    end: Time,
}

impl Shift {
    fn parse(line: &str) -> Self {
        let mut parts = line.split_whitespace();
        let day = parts.next().unwrap().to_string();
        let start = parts.next().unwrap().parse().unwrap();
        let end = parts.next().unwrap().parse().unwrap();
        Self { day, start, end }
    }

    fn paid_minutes(&self) -> u32 {
        let worked = self.end.minutes() - self.start.minutes();
        let unpaid_break = match worked {
            0..=240 => 0,
            241..=480 => 30,
            _ => 45,
        };
        worked - unpaid_break
    }
}

fn hours_and_minutes(total: u32) -> (u32, u32) {
    (total / 60, total % 60)
}

fn main() {
    let hourly_rate = 18.5;
    let weeks = [
        "Mon 09:00 17:00\nTue 08:30 18:15\nThu 13:00 16:30",
        "Mon 09:15 17:00\nWed 10:00 14.30\nFri 09:00 12:00",
    ];

    for (number, week) in (1..).zip(weeks) {
        println!("Week {number}");
        let mut total = 0;

        for line in week.lines() {
            let shift = Shift::parse(line);
            let paid = shift.paid_minutes();
            let (hours, minutes) = hours_and_minutes(paid);
            println!("  {}: {hours}h {minutes:02}m", shift.day);
            total += paid;
        }

        let hours = f64::from(total) / 60.0;
        println!("  {hours:.1} hours, pay {:.2}", hours * hourly_rate);
    }
}
