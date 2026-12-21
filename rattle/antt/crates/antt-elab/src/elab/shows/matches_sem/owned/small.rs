// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The crate's small enums, each to its owned twin.

use super::*;

pub(super) fn asked(by: Asked) -> m::Asked {
    m::Asked {
        rule: rule(by.rule),
        premise: premise(by.premise),
    }
}

pub(super) fn rule(x: Rule) -> m::Rule {
    match x {
        Rule::Root => m::Rule::Root,
        Rule::Column => m::Rule::Column,
        Rule::IndirectSlot => m::Rule::IndirectSlot,
        Rule::Split => m::Rule::Split,
        Rule::AbsurdSplit => m::Rule::AbsurdSplit,
        Rule::Opening => m::Rule::Opening,
        Rule::OneElement => m::Rule::OneElement,
        Rule::Record => m::Rule::Record,
        Rule::Refute => m::Rule::Refute,
        Rule::Field => m::Rule::Field,
        Rule::Binder => m::Rule::Binder,
        Rule::Heads => m::Rule::Heads,
        Rule::Leaf => m::Rule::Leaf,
        Rule::Lowering => m::Rule::Lowering,
        Rule::Search => m::Rule::Search,
        Rule::Reach => m::Rule::Reach,
        Rule::Ind => m::Rule::Ind,
        Rule::Rec => m::Rule::Rec,
        Rule::Call => m::Rule::Call,
        Rule::Mutual => m::Rule::Mutual,
        Rule::LocalElim => m::Rule::LocalElim,
        Rule::Statement => m::Rule::Statement,
        Rule::InsideACube => m::Rule::InsideACube,
        Rule::Face => m::Rule::Face,
        Rule::AbsurdSubtree => m::Rule::AbsurdSubtree,
    }
}

pub(super) fn premise(x: Premise) -> m::Premise {
    match x {
        Premise::Guard => m::Premise::Guard,
        Premise::TypeHead => m::Premise::TypeHead,
        Premise::GoalHead => m::Premise::GoalHead,
        Premise::ValueHead => m::Premise::ValueHead,
        Premise::GoalSort => m::Premise::GoalSort,
        Premise::EntrySort => m::Premise::EntrySort,
        Premise::Wall => m::Premise::Wall,
        Premise::Stays => m::Premise::Stays,
        Premise::LeftOut => m::Premise::LeftOut,
        Premise::Type => m::Premise::Type,
        Premise::OtherSide => m::Premise::OtherSide,
        Premise::Parameters => m::Premise::Parameters,
        Premise::Index => m::Premise::Index,
        Premise::Conversion => m::Premise::Conversion,
        Premise::Witness => m::Premise::Witness,
        Premise::Declared => m::Premise::Declared,
        Premise::Carrying => m::Premise::Carrying,
        Premise::Emission => m::Premise::Emission,
        Premise::Body => m::Premise::Body,
        Premise::Invariant => m::Premise::Invariant,
    }
}

pub(super) fn head_kind(x: HeadKind) -> m::HeadKind {
    match x {
        HeadKind::Data => m::HeadKind::Data,
        HeadKind::Record => m::HeadKind::Record,
        HeadKind::DeclaredRecord => m::HeadKind::DeclaredRecord,
        HeadKind::Pi => m::HeadKind::Pi,
        HeadKind::Ext => m::HeadKind::Ext,
        HeadKind::Universe => m::HeadKind::Universe,
        HeadKind::Subtype => m::HeadKind::Subtype,
        HeadKind::Former => m::HeadKind::Former,
        HeadKind::Stuck => m::HeadKind::Stuck,
    }
}

pub(super) fn value_kind(x: ValueKind) -> m::ValueKind {
    match x {
        ValueKind::Con => m::ValueKind::Con,
        ValueKind::PathCon => m::ValueKind::PathCon,
        ValueKind::Variable => m::ValueKind::Variable,
        ValueKind::Component => m::ValueKind::Component,
        ValueKind::Other => m::ValueKind::Other,
    }
}

pub(super) fn near(x: Near) -> m::Near {
    match x {
        Near::TheSidesAreOne => m::Near::SidesAreOne,
        Near::HeadsAtAnIndexedFamily => m::Near::HeadsAtAnIndexedFamily,
        Near::HeadsAtPathConstructors => m::Near::HeadsAtPathConstructors,
        Near::ACycleAtNoLiveVariable => m::Near::CycleAtNoLiveVariable,
        Near::TheSidesConvert => m::Near::SidesConvert,
    }
}

pub(super) fn closed_by(x: ClosedBy) -> m::ClosedBy {
    match x {
        ClosedBy::Index => m::ClosedBy::Index,
        ClosedBy::PathConstructor => m::ClosedBy::PathConstructor,
        ClosedBy::Mutual => m::ClosedBy::Mutual,
        ClosedBy::Host => m::ClosedBy::Host,
    }
}

pub(super) fn bar(x: Bar) -> m::Bar {
    match x {
        Bar::NoConstructor => m::Bar::NoConstructor,
        Bar::NoDataType => m::Bar::NoDataType,
        Bar::NoBelow {
            closed_by: by,
            in_every_clause,
        } => m::Bar::NoBelow {
            closed_by: closed_by(by),
            in_every_clause,
        },
    }
}

pub(super) fn invariant(x: Invariant) -> m::Invariant {
    match x {
        Invariant::Telescope => m::Invariant::Telescope,
        Invariant::NamesWhatHasLeft => m::Invariant::NamesWhatHasLeft,
        Invariant::Slots => m::Invariant::Slots,
        Invariant::Order => m::Invariant::Order,
    }
}

pub(super) fn client(x: Client) -> m::Client {
    match x {
        Client::Solution => m::Client::Solution,
        Client::LeftOut => m::Client::LeftOut,
        Client::Stays => m::Client::Stays,
        Client::Parameters => m::Client::Parameters,
    }
}

pub(super) fn descent(x: Descent) -> m::Descent {
    match x {
        Descent::Descends => m::Descent::Descends,
        Descent::Repeats => m::Descent::Repeats,
        Descent::Neither => m::Descent::Neither,
    }
}

pub(super) fn form(x: Form) -> m::Form {
    match x {
        Form::Clauses => m::Form::Clauses,
        Form::LocalElim => m::Form::LocalElim,
        Form::Statement => m::Form::Statement,
    }
}
