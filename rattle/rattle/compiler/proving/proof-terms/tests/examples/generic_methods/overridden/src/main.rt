// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An override has its method's own bound, which the code that it passes on doesn't use.

trait Seats {
    type Guest;

    fn reserve(&self) -> Option<Self::Guest>;

    fn booked(&self) -> Option<Self::Guest>;

    /// It drops the reserve if there is a booking.
    fn seated(&self) -> Option<Self::Guest>
    where
        Self::Guest: Drop,
    {
        self.booked().or(self.reserve())
    }

    fn waiting(&self) -> Option<Self::Guest>
    where
        Self::Guest: Drop,
    {
        self.booked().and(self.reserve())
    }
}

#[derive(Drop)]
struct Ticket<Name> {
    name: Name,
    is_paid: bool,
}

#[derive_where(Drop)]
struct Table<'a, Name> {
    booked: Option<&'a Ticket<Name>>,
    reserve: Option<&'a Ticket<Name>>,
}

impl<'a, Name> Seats for Table<'a, Name> {
    type Guest = &'a Name;

    fn reserve(&self) -> Option<&'a Name> {
        self.reserve.map(|ticket| &ticket.name)
    }

    fn booked(&self) -> Option<&'a Name> {
        self.booked.map(|ticket| &ticket.name)
    }

    fn seated(&self) -> Option<&'a Name>
    where
        Self::Guest: Drop,
    {
        match self.booked {
            Some(ticket) if ticket.is_paid => Some(&ticket.name),
            _ => self.reserve.map(|ticket| &ticket.name),
        }
    }

    /// It has the bound without writing it.
    fn waiting(&self) -> Option<&'a Name> {
        match self.booked {
            Some(ticket) if ticket.is_paid => self.reserve.map(holder),
            _ => None,
        }
    }
}

fn holder<Name>(ticket: &Ticket<Name>) -> &Name {
    &ticket.name
}

fn main() -> u8 {
    let owing = Ticket {
        name: 7u8,
        is_paid: false,
    };
    let paid = Ticket {
        name: 3u8,
        is_paid: true,
    };
    let spare = Ticket {
        name: 5u8,
        is_paid: false,
    };

    let open = Table {
        booked: Some(&owing),
        reserve: Some(&spare),
    };
    let taken = Table {
        booked: Some(&paid),
        reserve: Some(&spare),
    };
    match (
        open.seated(),
        open.waiting(),
        taken.seated(),
        taken.waiting(),
    ) {
        (Some(5), None, Some(3), Some(5)) => 0,
        _ => 1,
    }
}
