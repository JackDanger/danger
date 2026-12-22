// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A bound for all lifetimes is on a trait at a type that another such bound leaves open.

#[derive(Drop)]
pub struct Weather {
    pub degrees: u8,
    pub wind: u8,
}

/// Remembers some of the samples that it is offered.
pub trait Record<S> {
    fn beaten_by(&self, sample: &S) -> bool;

    fn update(&mut self, sample: S);
}

/// Its sample of the weather may be a borrow.
pub trait Gauge<'w> {
    type Sample: Drop;

    fn sample(weather: &'w Weather) -> Self::Sample;
}

pub struct Strongest(pub u8);

impl Record<&u8> for Strongest {
    fn beaten_by(&self, sample: &&u8) -> bool {
        **sample > self.0
    }

    fn update(&mut self, sample: &u8) {
        self.0 = *sample;
    }
}

pub struct WindGauge;

impl<'w> Gauge<'w> for WindGauge {
    type Sample = &'w u8;

    fn sample(weather: &'w Weather) -> &'w u8 {
        &weather.wind
    }
}

pub fn new_wind_record(today: &Weather, strongest: &mut Strongest) -> bool {
    offer::<WindGauge, Strongest>(today, strongest)
}

fn offer<G, R>(weather: &Weather, record: &mut R) -> bool
where
    G: for<'w> Gauge<'w>,
    R: for<'w> Record<<G as Gauge<'w>>::Sample>,
{
    let sample = G::sample(weather);
    let beaten = record.beaten_by(&sample);
    if beaten {
        record.update(sample);
    }
    beaten
}

/// The weather lives only here, so the bounds are used at a lifetime that no caller can name.
pub fn offer_still_day<G, R>(degrees: u8, record: &mut R) -> bool
where
    G: for<'w> Gauge<'w>,
    R: for<'w> Record<<G as Gauge<'w>>::Sample>,
{
    let still = Weather { degrees, wind: 0 };
    offer::<G, R>(&still, record)
}
