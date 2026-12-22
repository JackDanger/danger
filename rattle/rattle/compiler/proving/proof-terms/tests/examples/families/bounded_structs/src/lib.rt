// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A struct with a bound may be named at a generic associated type, with that bound's witness.

#![dialect(Rust)]

pub trait Audible {
    fn loudness(&self) -> u32;
}

/// A sound that is heard through something soft.
pub struct Muffled<S: Audible> {
    sound: S,
    damping: u32,
}

impl<S: Audible> Audible for Muffled<S> {
    fn loudness(&self) -> u32 {
        let loudness = self.sound.loudness();
        if loudness > self.damping {
            loudness - self.damping
        } else {
            0
        }
    }
}

pub fn muffle<S: Audible>(sound: S, damping: u32) -> Muffled<S> {
    Muffled { sound, damping }
}

pub fn is_heard<S: Audible>(sound: S) -> bool {
    sound.loudness() > 0
}

pub trait Instrument {
    type Voice<'a>: Audible
    where
        Self: 'a;

    fn voice(&self) -> Self::Voice<'_>;

    /// How it sounds late at night.
    fn softly(&self) -> Muffled<Self::Voice<'_>> {
        muffle(self.voice(), 20)
    }
}

pub struct Chime {
    pub strength: u32,
}

impl Audible for &Chime {
    fn loudness(&self) -> u32 {
        self.strength
    }
}

pub struct Bell {
    pub chime: Chime,
}

impl Instrument for Bell {
    type Voice<'a> = &'a Chime;

    fn voice(&self) -> &Chime {
        &self.chime
    }
}

/// An instrument on loan sounds as it does for its owner.
pub struct OnLoan<I> {
    pub instrument: I,
    pub days_left: u8,
}

impl<I: Instrument> Instrument for OnLoan<I> {
    type Voice<'a> = I::Voice<'a>
    where
        Self: 'a;

    fn voice(&self) -> I::Voice<'_> {
        self.instrument.voice()
    }
}

pub fn wakes_the_house<I: Instrument>(instrument: &I) -> bool {
    is_heard(instrument.softly())
}

pub fn through_wall<'a, I: Instrument>(
    instrument: &'a I,
    wall: u32,
) -> Muffled<Muffled<I::Voice<'a>>> {
    muffle(instrument.softly(), wall)
}

pub fn own_bell(bell: &Bell) -> u32 {
    if wakes_the_house(bell) {
        through_wall(bell, 30).loudness()
    } else {
        bell.softly().loudness()
    }
}

pub fn borrowed_bell(loan: &OnLoan<Bell>) -> bool {
    let soft: Muffled<&Chime> = loan.softly();
    is_heard(soft) && wakes_the_house(loan) && is_heard(through_wall(loan, 30))
}
