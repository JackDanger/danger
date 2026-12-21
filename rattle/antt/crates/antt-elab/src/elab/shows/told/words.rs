// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each finding of the core's in words.

use super::Teller;
use crate::elab::shows::error::{ElabError, ElabErrorKind as EK};
use crate::elab::shows::kcx::*;
use crate::elab::shows::unify::{self, AboutKind};
use antt_tree::Place;
use antt_tree::finding::parts::Former;
use antt_tree::finding::{BoundaryMismatch, Finding, Matter, TypeMismatch};

/// None: handed to the horizon.
pub(super) fn worded(t: &mut Teller<'_, '_, '_, '_>, it: &Finding) -> Option<ElabError> {
    Some(match &it.matter {
        Matter::TypeMismatch(TypeMismatch::ComparisonFailedAfterWaiting { pair, reason }) => {
            t.failed_late(&pair.sides, it.at, EK::TypeMismatch, reason);
            return None;
        }
        Matter::BoundaryMismatch(BoundaryMismatch::BoundaryConditionFailedAfterWaiting {
            pair,
            reason,
        }) => {
            t.failed_late(&pair.sides, it.at, EK::BoundaryMismatch, reason);
            return None;
        }
        Matter::BoundaryMismatch(its) if it.is_late() => {
            late_at_a_face(t, its, it.at);
            return None;
        }
        _ => super::said::worded(t, it),
    })
}

fn late_at_a_face(t: &mut Teller<'_, '_, '_, '_>, it: &BoundaryMismatch, at: Place) {
    use BoundaryMismatch as B;
    let former = |it| match it {
        Former::Com => unify::Former::Com,
        Former::ExtensionType => unify::Former::ExtType,
        Former::Hcom => unify::Former::Hcom,
        Former::PartialElement => unify::Former::Partial,
        Former::Subtype => unify::Former::Subtype,
        Former::System => unify::Former::System,
    };
    let formula = |t: &mut Teller<'_, '_, '_, '_>, it| {
        let (cx, it) = (t.cx(it), t.tm(it));
        t.el.cof_val(&cx, t.st, it)
    };
    let (kind, face, ty, got, want, reason) = match *it {
        B::DiffersFromTheBoundaryOfItsExtensionType {
            face,
            what,
            ty,
            got,
            want,
            ref reason,
            ..
        } => {
            let what = super::said::meets(what).into();
            (AboutKind::Ext { what }, face, Some(ty), got, want, reason)
        }
        B::DiffersFromTheFacesOfItsSubtype {
            face,
            ty,
            got,
            want,
            ref reason,
            ..
        } => (AboutKind::Sub, face, Some(ty), got, want, reason),
        B::PartsDisagree {
            former: of,
            face,
            earlier,
            ty,
            got,
            want,
            ref reason,
            ..
        } => {
            let (earlier, former) = (formula(t, earlier), former(of));
            (
                AboutKind::Overlap { earlier, former },
                face,
                ty,
                got,
                want,
                reason,
            )
        }
        B::TextDiffersBetweenAlternatives {
            face,
            earlier,
            ty,
            got,
            want,
            ref reason,
            ..
        } => {
            let (earlier, former) = (formula(t, earlier), unify::Former::Partial);
            (
                AboutKind::Overlap { earlier, former },
                face,
                Some(ty),
                got,
                want,
                reason,
            )
        }
        B::TubeDoesNotStartAtTheCap {
            former: of,
            face,
            start,
            ty,
            got,
            want,
            ref reason,
            ..
        } => {
            let (r, binder, former) = (t.val(start), None, former(of));
            (
                AboutKind::TubeCap { r, binder, former },
                face,
                Some(ty),
                got,
                want,
                reason,
            )
        }
        _ => unreachable!("it did not wait"),
    };
    let (mut cx, mut face_tm, mut kind) = (t.cx(face), t.tm(face), kind);
    let (mut told, mut unwritten, mut more) = (formula(t, face), Vec::new(), 0);
    match (it, &mut kind) {
        (
            B::PartsDisagree { earlier, .. } | B::TextDiffersBetweenAlternatives { earlier, .. },
            _,
        ) => {
            [_, told] = t.meeting(face, *earlier);
        }
        (B::DiffersFromTheBoundaryOfItsExtensionType { unwritten: n, .. }, _) => {
            unwritten = t.innermost(&cx, *n);
        }
        (_, AboutKind::TubeCap { binder, .. }) if let Some(j) = t.binder_of_a_tube(at) => {
            let name = t.el.name(j);
            cx = cx.bind_id(t.st, name, t.el.binder_id(j), Val::INTERVAL);
            let j = t.el.last_entry(&cx, t.st);
            (*binder, more) = (Some((j, name)), 1);
            face_tm = crate::elab::termmap::shifted(t.el.terms(), face_tm, 0, 1);
        }
        _ => {}
    }
    let under = t.assuming(&cx, face_tm);
    let mut there = |it| {
        let it = t.tm(it);
        under.k.eval(
            t.st,
            crate::elab::termmap::shifted(t.el.terms(), it, 0, more),
        )
    };
    let (ty, lhs, rhs) = (ty.map(&mut there), there(got), there(want));
    let about = unify::About {
        kind,
        face: told,
        ty: ty.unwrap_or(Val::NONE),
        got: lhs,
        want: rhs,
        unwritten: unwritten.into(),
    };
    let (problem, why) = (
        unify::Problem::Value { ty, lhs, rhs },
        t.why(reason, Some(got)),
    );
    t.has_failed(
        (under, problem),
        at,
        (EK::BoundaryMismatch, Some(about)),
        why,
    );
}

/// By its kind, code and place, and the limit that it met.
pub(crate) fn plainly(it: &Finding, more: &str) -> ElabError {
    use antt_tree::finding::{KernelKind, KernelRejected as K, Kind, Limit};
    let met = match &it.matter {
        Matter::Internal(antt_tree::finding::Internal::Invariant { what }) => {
            return ElabError::internal(super::span(it.at), *what);
        }
        Matter::KernelRejected(K::ElaborationMetALimit { met, .. }) => Some(*met),
        Matter::KernelRejected(K::RefusedByTheKernel { refused }) => refused.limit,
        _ => None,
    };
    let a_limit = [
        Kind::ResourceLimit,
        Kind::KernelRejected(KernelKind::ResourceLimit),
    ];
    let met = met.or(a_limit.contains(&it.kind()).then_some(Limit::Steps));
    let said = format!("this is refused ({}){more}", it.code());
    ElabError::new(kind(it.kind()), super::span(it.at), said)
        .limited_by(met.map(super::said::limit))
}

pub(crate) fn kind(of: antt_tree::finding::Kind) -> EK {
    use antt_tree::finding::{KernelKind, Kind};
    macro_rules! same {
        ($from:ident, $to:ty, $it:expr, [$($name:ident),*] $($more:tt)*) => {
            match $it { $($from::$name => <$to>::$name,)* $($more)* }
        };
    }
    same!(Kind, EK, of, [Parse, Layout, ResourceLimit, NoModule, Scope, ImplicitRequired, ImplicitNotDetermined, CannotInfer, ExpectedFunctionType, ExpectedRecord, ExpectedType, ConstructorOfWrongType, TypeMismatch, BoundaryMismatch, LevelTooLarge, NumeralTooLarge, NotStrictlyPositive, NotASignature, NestedRecursion, DependsOnUnadmitted, NotYetSupported, Unsupported, NotExactSplit, OverlappingClauses, MissingCases, NotStructural, ConstructorArity, ExpectedDataType, UnreachableClause, IndexEquationNotSolved, ClauseNotConfirmed, ScrutineeInCase, RewriteNoOccurrence, RewriteMotiveIllTyped, RewriteUndetermined, RewriteNeedsPath, RewriteIntoPretype, TacticRefused, NoProofFound, Internal]
        Kind::KernelRejected(its) => EK::KernelRejected(same!(KernelKind, antt_terms::ErrorKind, its, [MetaInKernel, UnboundVariable, UnknownDefinition, LevelArity, LevelScope, LevelTooLarge, DuplicateDefinition, ExpectedType, ExpectedFunction, ExpectedRecord, InvalidRecordType, FieldMismatch, UnknownField, CannotInfer, TypeMismatch, NotYetSupported, InvalidSignature, UnknownData, ExpectedDataType, ConstructorArity, IndexMismatch, InvalidLiteral, Internal, ResourceLimit, ExpectedDimension, ExpectedCofibration, NotKan, BoundaryMismatch, ExpectedPath, ExtBoundaryScope, AnnotationMismatch, CofibrationNotEntailed, IllSorted, InvalidSeal, ExpectedVType, ExpectedComposite])),
    )
}
