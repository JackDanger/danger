// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

const GRAVITY: f64 = 1.62;
const MAX_THRUST: f64 = 4.0;
const TIME_STEP: f64 = 0.1;

#[derive(Debug)]
struct Lander {
    altitude: f64,
    speed: f64,
    fuel: f64,
}

trait Pilot {
    fn name(&self) -> String;

    /// How hard to burn, from 0.0 to 1.0.
    fn throttle(&mut self, _lander: &Lander) -> f64 {
        0.0
    }
}

struct Asleep;

impl Pilot for Asleep {
    fn name(&self) -> String {
        String::from("Asleep")
    }
}

struct Braker {
    start_height: f64,
    braking: bool,
}

impl Pilot for Braker {
    fn name(&self) -> String {
        format!("Brake at {} m", self.start_height)
    }

    fn throttle(&mut self, lander: &Lander) -> f64 {
        if !self.braking && lander.altitude < self.start_height {
            self.braking = true;
            println!("{}: ignition at {:.1} m/s", self.name(), lander.speed);
        }
        if self.braking { lander.speed - 1.0 } else { 0.0 }
    }
}

fn fly(pilot: &mut dyn Pilot) -> (Lander, f64) {
    let mut lander = Lander { altitude: 500.0, speed: 0.0, fuel: 30.0 };
    let mut ticks = 0;
    while lander.altitude > 0.0 {
        let wanted = pilot.throttle(&lander).clamp(0.0, 1.0) * TIME_STEP;
        let burned = wanted.min(lander.fuel);
        lander.fuel -= burned;
        lander.speed += GRAVITY * TIME_STEP - MAX_THRUST * burned;
        lander.altitude -= lander.speed * TIME_STEP;
        ticks += 1;
    }
    (lander, ticks as f64 * TIME_STEP)
}

fn main() {
    let mut pilots: Vec<Box<dyn Pilot>> = vec![Box::new(Asleep)];
    for start_height in [150.0, 200.0, 220.0, 400.0] {
        pilots.push(Box::new(Braker { start_height, braking: false }));
    }

    let mut results = Vec::new();
    for pilot in &mut pilots {
        let (lander, seconds) = fly(pilot.as_mut());
        results.push((pilot.name(), lander, seconds));
    }
    results.sort_by(|a, b| a.1.speed.partial_cmp(&b.1.speed).unwrap());

    println!("\n{:<16}{:>8}{:>8}{:>8}  Outcome", "Pilot", "Time", "Speed", "Fuel");
    println!("{}", "-".repeat(54));
    for (name, lander, seconds) in &results {
        let outcome = match lander.speed {
            s if s < 2.0 => "soft landing",
            s if s < 8.0 => "bent a leg",
            _ => "new crater",
        };
        println!("{name:<16}{seconds:>8.1}{:>8.2}{:>8.1}  {outcome}", lander.speed, lander.fuel);
    }
}
