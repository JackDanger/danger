// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `&mut` in an enum that is partly lent or moved ends before the join that forgets the variant.

/// What a kiln is doing.
#[derive(Drop)]
pub enum Kiln {
    Cold,
    Heating { degrees: u16, goal: u16 },
    Soaking { degrees: u16, minutes_left: u8 },
}

#[derive(Drop)]
struct Pair {
    left: u8,
    right: u8,
}

/// Lends the timer of a soaking kiln, once `clock` has reached `bell`. It may step over that forever.
#[partial]
pub fn timer_at_bell(kiln: Option<&mut Kiln>, mut clock: u8, bell: u8) -> Option<&mut u8>
    ensures { result ≡ None → elim kiln [ Some it ↦ it.new ≡ it.old | None ↦ ⊤ ] }
{
    let timer = match kiln {
        Some(Kiln::Soaking { minutes_left, .. }) => Some(minutes_left),
        _ => None,
    };
    while clock != bell {
        clock = clock.wrapping_add(2);
    }
    timer
}

/// Shows the heat that a kiln is climbing to, and leaves the kiln as it was.
pub fn goal_of(kiln: Option<&mut Kiln>) -> Option<&u16>
    ensures { elim kiln [ Some it ↦ it.new ≡ it.old | None ↦ ⊤ ] }
{
    match kiln {
        Some(&mut Kiln::Heating { ref goal, .. }) => Some(goal),
        Some(_) | None => None,
    }
}

fn lent_on_each_way(pair: Option<&mut Pair>, is_first: bool) -> Option<&mut u8>
    ensures { (it : _) → pair ≡ Some it → it.new.right ≡ it.old.right }
{
    Some(match pair {
        Some(Pair { left, .. }) if is_first => left,
        Some(Pair { left, .. }) => left,
        None => return None,
    })
}

fn lent_past_its_scope(pair: Option<&mut Pair>, is_wanted: bool)
    ensures { (it : _) → pair ≡ Some it → it.new.right ≡ it.old.right }
{
    let mut spare = 0;
    let chosen = match (pair, is_wanted) {
        (Some(Pair { left, .. }), true) => left,
        _ => &mut spare,
    };
    *chosen = 1;
}

fn used_again(pair: Option<&mut Pair>)
    ensures { (it : _) → pair ≡ Some it → it.new.right ≡ 2 }
{
    let mut spare = 0;
    let chosen = match pair {
        Some(Pair { left, .. }) => left,
        None => &mut spare,
    };
    *chosen = 1;
    if let Some(it) = pair {
        it.right = 2;
    }
}

#[partial]
fn left_behind(all: Option<(Vec<u8>, &mut u8, &mut u8)>, again: bool)
    ensures { (it : _) → all ≡ Some it → it.2.new ≡ it.2.old }
{
    if let Some((_, moved, _)) = all {
        *moved = 1;
    }
    while again {}
}

fn overwritten<'a>(first: (&'a mut u8, &'a mut u8), second: (&'a mut u8, &'a mut u8))
    ensures { first.1.new ≡ first.1.old }
{
    let mut held = (first, 0);
    let moved = held.0.0;
    *moved = 1;
    held.0 = second;
}

// A `&mut` also ends under an invariant that the type's value doesn't determine.

pub enum Output<'a> {
    Closed,
    Open {
        to: &'a mut u8,
        retries: u8,
        ghost is_few: { retries < 9 },
    },
}

impl<'a> core::marker::Model for Output<'a> {
    ghost Value = { ℕ × ℕ };
    ghost Closed = { (0, 0) };
    ghost Open = { λ to _. (to.old, to.new) };
}

impl<'a, level l> Drop<l> for Output<'a> {
    ghost dropped = { λ it. Lift {0, l} (it.1 ≡ it.0) };

    fn drop(&mut self);
}

/// A coat in hand, and the hook that was picked for it.
#[derive(Drop)]
enum Errand<'a, T> {
    Dry(&'a mut T, Box<T>),
    Wet(&'a mut T, Box<T>),
}

/// Each `Wet` arm has the rack back, though the errand is dropped only after the `match`.
pub fn hang<T: Drop>(rack: &mut (T, T), coat: T, is_wet: bool, is_closed: bool)
    ensures { is_wet ≡ true → is_closed ≡ true → rack.new ≡ rack.old }
{
    let coat = Box::new(coat);
    match if is_wet {
        Errand::Wet(&mut rack.1, coat)
    } else {
        Errand::Dry(&mut rack.0, coat)
    } {
        Errand::Dry(hook, coat) => *hook = *coat,
        Errand::Wet(..) if is_closed => {}
        Errand::Wet(..) => std::mem::swap(&mut rack.0, &mut rack.1),
    }
}
