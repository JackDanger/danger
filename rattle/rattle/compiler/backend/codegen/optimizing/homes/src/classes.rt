// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lays linked locals over one another, so that the copy between them is no code. A class is a set
//! of locals at fixed distances.

ghost { from Rattle.o3_homes.specs.Bounds use AreBelow, AreClasses, AreLinks };

use crate::rows::{Form, Link, Mention, Row, Way};

/// Where a local lies that is alone in its class, so that others may lie before it.
const MIDDLE: u64 = 1 << 40;

/// A try tests each pair of members, so a class has at most this many.
const MOST_MEMBERS: usize = 64;

/// In bytes.
const LONGEST: u64 = 1 << 30;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Anchor {
    Free,
    Result,
    /// It is a parameter that is only read and stays where it arrived, with fields of it.
    Parameter,
}

#[derive(Clone, Copy)]
pub(crate) struct Place {
    /// The row that stands for its class.
    pub(crate) class: usize,
    pub(crate) start: u64,
    /// The members of a class form a ring.
    pub(crate) next: usize,
}

#[derive(Clone, Copy)]
pub(crate) struct Class {
    pub(crate) members: usize,
    pub(crate) anchor: Anchor,
    pub(crate) low: u64,
    pub(crate) high: u64,
}

#[derive(Drop)]
pub(crate) struct Classes {
    pub(crate) places: Vec<Place>,
    /// By the row that stands for it.
    pub(crate) classes: Vec<Class>,
    /// The members of anchored classes.
    pub(crate) in_result: Vec<usize>,
    pub(crate) in_parameters: Vec<usize>,
}

/// A local, and where it would lie.
#[derive(Clone, Copy)]
struct Laid {
    row: usize,
    start: u64,
}

pub(crate) fn unite(rows: &[Row], links: &mut Vec<Link>) -> Classes
    requires { AreLinks links.old (length rows.now) }
    ensures classes { AreClasses result (length rows.now) }
    ensures links { AreLinks links.new (length rows.now) }
{
    let mut classes = alone(rows);
    links.sort_by_key(|link| u64::MAX - link.gain);
    for &link in links.as_slice() {
        if rows[link.whole].may_share() && rows[link.part].may_share() {
            classes.follow(rows, link);
        }
    }
    classes
}

/// Marks the links whose copies stay, and says whether there are any.
pub(crate) fn mark_missed(rows: &[Row], classes: &Classes, links: &mut Vec<Link>) -> bool
    requires {
        AreClasses classes.now (length rows.now) × AreLinks links.old (length rows.now)
    }
    ensures { AreLinks links.new (length rows.now) }
{
    let mut has_some = false;
    for index in 0..links.len() {
        let link = links[index];
        let are_in_memory = rows[link.whole].form == Form::Memory
            && rows[link.part].form == Form::Memory;
        if are_in_memory && link.weight > 0 && !classes.lines_up(link) {
            links[index] = Link {
                is_missed: true,
                ..link
            };
            has_some = true;
        }
    }
    has_some
}

fn alone(rows: &[Row]) -> Classes
    ensures { AreClasses result (length rows.now) }
{
    let (mut places, mut classes) = (Vec::new(), Vec::new());
    for row in 0..rows.len() {
        places.push(Place {
            class: row,
            start: MIDDLE,
            next: row,
        });
        classes.push(Class {
            members: 1,
            anchor: Anchor::Free,
            low: MIDDLE,
            high: MIDDLE.saturating_add(rows[row].room()),
        });
    }
    Classes {
        places,
        classes,
        in_result: Vec::new(),
        in_parameters: Vec::new(),
    }
}

/// Whether the mention's relative is `whole`, and `part` lies where it says.
fn is_in_place(mention: Mention, relative: usize, whole: u64, part: u64) -> bool {
    match mention.relative {
        Some(it) => it.row == relative && part == whole.wrapping_add(it.offset),
        None => false,
    }
}

/// Whether the statement that writes at this point reads the victim only as a field in its place.
fn is_read_in_place(victim: &Row, at: Laid, writer: Laid, written: u64) -> bool {
    let first = victim
        .reads
        .partition_point(|read| read.point < written.saturating_sub(1));
    for &read in &victim.reads[first..] {
        if read.point >= written {
            return true;
        }
        if !is_in_place(read, writer.row, writer.start, at.start) {
            return false;
        }
    }
    true
}

/// Anything may write storage that others reach, from where it is filled to where it ends.
fn are_live_together(storage: &Row, other: &Row) -> bool {
    let (Some(&first), Some(&end)) = (storage.live.first(), storage.live.last()) else {
        return false;
    };
    let before = other.live.partition_point(|&bound| bound <= first);
    before % 2 == 1 || matches!(other.live.get(before), Some(&next) if next < end)
}

/// Whether a write of one local spoils another that is needed, if they share bytes.
fn spoils(rows: &[Row], writer: Laid, victim: Laid) -> bool
    requires { (writer.row < length rows.now) × (victim.row < length rows.now) }
{
    let other = &rows[victim.row];
    if rows[writer.row].is_storage && are_live_together(&rows[writer.row], other) {
        return true;
    }
    for &write in &rows[writer.row].writes {
        if !is_in_place(write, victim.row, victim.start, writer.start)
            && (other.is_live(write.point) || !is_read_in_place(other, victim, writer, write.point))
        {
            return true;
        }
    }
    false
}

fn clash(rows: &[Row], first: Laid, second: Laid) -> bool
    requires { (first.row < length rows.now) × (second.row < length rows.now) }
{
    let overlap = first.start < second.start.saturating_add(rows[second.row].room())
        && second.start < first.start.saturating_add(rows[first.row].room());
    let is_reached = rows[first.row].is_storage || rows[second.row].is_storage;
    let is_askew = is_reached && first.start % 8 != second.start % 8;
    is_askew || overlap && (spoils(rows, first, second) || spoils(rows, second, first))
}

/// An argument may lie where the result goes, so a write there may spoil any of them.
fn spoil_arguments(rows: &[Row], in_result: &[usize], in_parameters: &[usize]) -> bool
    requires {
        AreBelow in_result.now (length rows.now) × AreBelow in_parameters.now (length rows.now)
    }
{
    for &writer in in_result {
        for &victim in in_parameters {
            if spoils(rows, nowhere(writer, 0), nowhere(victim, MIDDLE)) {
                return true;
            }
        }
    }
    false
}

/// No distance between two such starts puts a field in place.
fn nowhere(row: usize, start: u64) -> Laid
    ensures { result.row ≡ row }
{
    Laid { row, start }
}

impl Classes {
    fn lines_up(&self, link: Link) -> bool
        requires {
            AreClasses self.now (length self.now.places)
            × (link.whole < length self.now.places)
            × (link.part < length self.now.places)
        }
    {
        let (whole, part) = (self.places[link.whole], self.places[link.part]);
        match link.way {
            Way::Out | Way::In => {
                whole.class == part.class && part.start == whole.start.wrapping_add(link.offset)
            }
            Way::Received => self.classes[part.class].anchor != Anchor::Free,
            Way::Returned => {
                let class = self.classes[part.class];
                class.anchor == Anchor::Result && part.start == class.low
            }
        }
    }

    fn members(&self, class: usize) -> Vec<usize>
        requires {
            AreClasses self.now (length self.now.places)
            × (class < length self.now.places)
        }
        ensures { AreBelow result (length self.now.places) }
    {
        let mut members = Vec::new();
        let mut row = class;
        for _member in 0..self.classes[class].members {
            members.push(row);
            row = self.places[row].next;
        }
        members
    }

    fn follow(&mut self, rows: &[Row], link: Link)
        requires {
            AreClasses self.old (length rows.now)
            × (link.whole < length rows.now)
            × (link.part < length rows.now)
        }
        ensures { AreClasses self.new (length rows.now) }
    {
        match link.way {
            Way::Out | Way::In => self.join(rows, link),
            Way::Received => self.anchor(rows, link.part, Anchor::Parameter),
            Way::Returned => self.return_in_place(rows, link),
        }
    }

    /// The first member of the result's class lies at its start.
    fn return_in_place(&mut self, rows: &[Row], link: Link)
        requires { AreClasses self.old (length rows.now) × (link.part < length rows.now) }
        ensures { AreClasses self.new (length rows.now) }
    {
        if self.in_result.is_empty() {
            return self.anchor(rows, link.part, Anchor::Result);
        }
        let whole = self.in_result[0];
        self.join(rows, Link { whole, ..link });
    }

    /// Lays the class of this local so that the local fills the caller's place.
    fn anchor(&mut self, rows: &[Row], row: usize, anchor: Anchor)
        requires { AreClasses self.old (length rows.now) × (row < length rows.now) }
        ensures { AreClasses self.new (length rows.now) }
    {
        let place = self.places[row];
        let class = self.classes[place.class];
        let fits = place.start <= class.low
            && class.high <= place.start.saturating_add(rows[row].room());
        let suits = match anchor {
            Anchor::Result => !rows[row].is_parameter,
            _ => rows[row].writes.len() == 1 && class.members == 1,
        };
        if class.anchor != Anchor::Free || !fits || !suits {
            return;
        }

        let members = self.members(place.class);
        if !self.spoil_in_caller(rows, &members, anchor) && !is_any_reached(rows, &members) {
            self.classes[place.class].anchor = anchor;
            self.list_anchored(&[row], anchor);
            self.list_anchored(&members, anchor);
        }
    }

    fn spoil_in_caller(&self, rows: &[Row], members: &[usize], anchor: Anchor) -> bool
        requires { AreClasses self.now (length rows.now) × AreBelow members.now (length rows.now) }
    {
        match anchor {
            Anchor::Free => false,
            Anchor::Result => spoil_arguments(rows, members, &self.in_parameters),
            Anchor::Parameter => spoil_arguments(rows, &self.in_result, members),
        }
    }

    fn list_anchored(&mut self, members: &[usize], anchor: Anchor)
        requires {
            AreClasses self.old (length self.old.places)
            × AreBelow members.now (length self.old.places)
        }
        ensures { AreClasses self.new (length self.old.places) }
    {
        match anchor {
            Anchor::Free => {}
            Anchor::Result => self.in_result.extend_from_slice(members),
            Anchor::Parameter => self.in_parameters.extend_from_slice(members),
        }
    }

    /// Moves one class so that the link's part lies in its whole, if nothing clashes.
    fn join(&mut self, rows: &[Row], link: Link)
        requires {
            AreClasses self.old (length rows.now)
            × (link.whole < length rows.now)
            × (link.part < length rows.now)
        }
        ensures { AreClasses self.new (length rows.now) }
    {
        let (whole, part) = (self.places[link.whole], self.places[link.part]);
        let distance = whole
            .start
            .wrapping_add(link.offset)
            .wrapping_sub(part.start);
        if whole.class == part.class {
            return;
        }
        let is_callers = self.classes[whole.class].anchor == Anchor::Parameter
            || self.classes[part.class].anchor == Anchor::Parameter;
        let is_alone = self.classes[part.class].members == 1;
        if is_callers && !(is_alone && is_cut(link, &rows[link.whole], &rows[link.part])) {
            return;
        }
        if self.classes[part.class].anchor == Anchor::Free {
            self.try_move(rows, part.class, whole.class, distance);
        } else {
            self.try_move(rows, whole.class, part.class, distance.wrapping_neg());
        }
    }

    fn try_move(&mut self, rows: &[Row], moved: usize, into: usize, distance: u64)
        requires {
            AreClasses self.old (length rows.now)
            × (moved < length rows.now)
            × (into < length rows.now)
        }
        ensures { AreClasses self.new (length rows.now) }
    {
        let Some(united) = united(self.classes[moved], self.classes[into], distance) else {
            return;
        };
        let (movers, others) = (self.members(moved), self.members(into));
        if self.any_clash(rows, &movers, &others, distance)
            || has_parameter(rows, &movers)
            || (united.anchor != Anchor::Free && is_any_reached(rows, &movers))
            || (united.anchor == Anchor::Free && has_parameter(rows, &others))
            || self.spoil_in_caller(rows, &movers, united.anchor)
        {
            return;
        }

        self.move_members(&movers, into, distance);
        self.splice(moved, into);
        self.classes[moved].members = 0;
        self.classes[into] = united;
        self.list_anchored(&movers, united.anchor);
    }

    fn any_clash(&self, rows: &[Row], movers: &[usize], others: &[usize], distance: u64) -> bool
        requires {
            AreClasses self.now (length rows.now)
            × AreBelow movers.now (length rows.now)
            × AreBelow others.now (length rows.now)
        }
    {
        for &row in movers {
            let start = self.places[row].start.wrapping_add(distance);
            for &other in others {
                let there = Laid {
                    row: other,
                    start: self.places[other].start,
                };
                if clash(rows, Laid { row, start }, there) {
                    return true;
                }
            }
        }
        false
    }

    fn move_members(&mut self, movers: &[usize], into: usize, distance: u64)
        requires {
            AreClasses self.old (length self.old.places)
            × AreBelow movers.now (length self.old.places)
            × (into < length self.old.places)
        }
        ensures { AreClasses self.new (length self.old.places) }
    {
        for &row in movers {
            let place = self.places[row];
            self.places[row] = Place {
                class: into,
                start: place.start.wrapping_add(distance),
                next: place.next,
            };
        }
    }

    /// Makes one ring of two.
    fn splice(&mut self, first: usize, second: usize)
        requires {
            AreClasses self.old (length self.old.places)
            × (first < length self.old.places)
            × (second < length self.old.places)
        }
        ensures { AreClasses self.new (length self.old.places) }
    {
        let (one, other) = (self.places[first], self.places[second]);
        self.places[first] = Place {
            next: other.next,
            ..one
        };
        self.places[second] = Place {
            next: one.next,
            ..other
        };
    }
}

/// Nothing may be written where an argument is, so only a field that is taken once may lie there.
fn is_cut(link: Link, whole: &Row, part: &Row) -> bool {
    let is_field = link.way == Way::Out && part.cut.size < whole.cut.size;
    let end = link.offset.saturating_add(part.room());
    is_field && part.writes.len() == 1 && end <= whole.room()
}

/// Such storage lies in the frame.
fn is_any_reached(rows: &[Row], members: &[usize]) -> bool
    requires { AreBelow members.now (length rows.now) }
{
    for &row in members {
        if rows[row].is_storage {
            return true;
        }
    }
    false
}

/// A parameter lies where it arrived, or by itself.
fn has_parameter(rows: &[Row], members: &[usize]) -> bool
    requires { AreBelow members.now (length rows.now) }
{
    for &row in members {
        if rows[row].is_parameter {
            return true;
        }
    }
    false
}

/// The class that the two would make, if their sizes and anchors allow it.
fn united(moved: Class, into: Class, distance: u64) -> Option<Class> {
    let (low, high) = (
        moved.low.wrapping_add(distance).min(into.low),
        moved.high.wrapping_add(distance).max(into.high),
    );
    let members = moved.members.saturating_add(into.members);
    let fits = match into.anchor {
        Anchor::Free => high.wrapping_sub(low) <= LONGEST,
        Anchor::Result | Anchor::Parameter => low == into.low && high == into.high,
    };
    if moved.anchor != Anchor::Free || members > MOST_MEMBERS || !fits {
        return None;
    }
    Some(Class {
        members,
        anchor: into.anchor,
        low,
        high,
    })
}
