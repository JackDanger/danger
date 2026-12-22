// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a declaration's report is written as bytes for a later run of the same build ([`crate::wire`]). A type with private fields has its list in its own file.

use crate::elab::{DearCall, PhaseSteps, Spent};
use crate::report::*;
use crate::session::{
    AuxReport, DeclCounters, DeclMemory, DeclReport, DeclSteps, LargestTask, NotUsed, RecordFrom,
    RecordUse, Status, Toil,
};
use crate::wire;

wire!(struct DeclReport {
    name, kind, span, signature, status, steps, spent, block_use, memory, counters, goals, obligations, errors, depends_on_unadmitted, assumed, depends_on_holes, depends_on_refused,
    depends_on_axioms, notes, noted, auxiliary, reused, record, unfolding_help,
});
wire!(
    enum DeclKind {
        Definition,
        Data,
        Record,
        Lifted,
        Set,
        None,
    }
);
wire!(
    enum Signature {
        Admitted,
        HasHoles,
        Rejected,
    }
);
wire!(
    enum Status {
        Admitted,
        Axiom,
        HasHoles,
        Unsolved,
        Rejected,
        Skipped,
    }
);
wire!(struct DeclSteps { elaboration, kernel, generated, largest_task, toil, phases });
wire!(struct LargestTask { elaboration, kernel });
wire!(struct Toil { elaboration, kernel });
wire!(struct PhaseSteps(steps));
wire!(struct Spent { of, unfolded, solved_late, tactic_calls, own_work });
wire!(struct DearCall { tactic, at, steps, gave_the_term });
wire!(struct OwnRow { doing, whose, steps, term });
// (it is asked of the file that a report is of, which no copy makes)
wire!(never crate::elab::modules::BlockUse);
wire!(struct DeclMemory { elaboration_peak_bytes, kernel_peak_bytes, elaboration_peak_charged_bytes, kernel_peak_charged_bytes });
wire!(struct DeclCounters { metas_created, metas_solved, elab_micros, kernel_micros });
wire!(struct AuxReport { name, what, ty, body });
wire!(enum RecordUse { NotAsked, NotFound { given }, NotInstalled { from, why }, Dropped { from }, Installed { from } });
wire!(
    enum RecordFrom {
        CacheDirectory,
        ThisRun,
    }
);
wire!(enum NotUsed { Stale { read, name }, Declined(why) });
wire!(struct Goal {
    id, name, span, context, opened, opened_left_out, records, unfolding, cofibration, goal, boundary, probe, unreachable, normal_note, computed, by_shape, stated_lines, unfolded_lines,
    uses, projections, stated_from, shows, waiting, decides, met_before_a_stop, counted, left_blank, parts,
});
wire!(struct Projection { variable, labels });
wire!(struct Entry { name, kind, ty, ty_lines, value, value_lines, value_is_spare, in_scope, note });
wire!(
    enum EntryKind {
        Term,
        Dim,
        Cof,
        Prf,
        Def,
    }
);
wire!(struct Shown { glued, normal, cut, stated });
wire!(struct RecordInScope { variable, module, record, fields, left_out, paths, paths_are_whole, lent });
wire!(struct FieldLine { labels, ty, implicit });
wire!(struct crate::ast::ImplicitBinder { name, instance });
wire!(struct Face { face, term, lines, is_the_call });
wire!(struct Probe { fits, error, refusal, unchecked, owed });
wire!(struct Refusal { kind, span, related, expected, actual });
wire!(struct ByShape { lines, whole, out_of_scope, in_marks });
wire!(struct ShownHole { number, name, at });
wire!(struct Waiting { site, text });
wire!(struct Obligation { id, span, origin, ty, constraints, decided_by, note });
wire!(struct Origin { kind, head, binder, from, site, describe });
wire!(
    enum OriginKind {
        Placeholder,
        Implicit,
        ResultDetermined,
        Field,
        Level,
        Pruned,
        Projected,
        Refined,
        ConType,
    }
);
wire!(struct ConstraintRef { kind, lhs, rhs, cut, under, site, stuck, under_other_binders });
wire!(
    enum ConstraintKind {
        Value,
        Level,
        Universe,
    }
);
wire!(
    enum Stuck {
        NonPatternSpine,
        NonLinear,
        FlexFlex,
        Scope,
        Occurs,
        ScopeUnread,
        OccursUnread,
        UnderFace(face),
        UnfoldedSince,
        LevelNonUnitary,
        PruneIllTyped,
        TypeNotKnown,
        StuckElimination,
        NotInvertible,
        Hole,
        TermWaits,
        Deferred,
    }
);
wire!(struct Edit { edit, at, slot_type });
wire!(struct Note { at, kind, message });
wire!(
    enum NoteKind {
        Internal,
        LargeSolution,
        SolvedLate,
        ProbeNotJudged,
        ImplicitBinders,
        VariableLikeAConstructor,
        WaitingTerm,
        WaitedFor,
        WithItsBlock,
        NotChecked,
        PatternRead,
        NeverHolds,
        UnfoldsNothing,
        ElimOnATerm,
        WhichRunIsTold,
        NoTypesRecorded,
        SignatureNotAdmitted,
        UnfoldingHelp,
        Tactic,
        TacticReadByOthers,
        TacticChoseData,
        TacticIdleEntry,
        CasesNotChecked,
    }
);
wire!(struct UnfoldingHelp {
    outcome, added, shut, asks_still, leads_to, line, as_declared, of_an_abbreviation, runs, steps, refusal, with_use_lines, no_use_line, refused_alike, apart_at, of_a_mismatch,
    found_no_proof, under_what_is_shown, on_the_line,
});
wire!(
    enum HelpOutcome {
        Admitted,
        HolesLeft,
        StillRefused,
        MayNot,
        NotKnown(why),
    }
);
wire!(struct Asked { definition, mounted, declared_as, written_as, may_unfold, left_out, behind_package });
wire!(struct UseAs { declares, named, under });
wire!(enum LineName { Here(name), Behind { of, declared } });
wire!(enum crate::token::Rw {
    Data, Record, Where, Module, Mutual, Deriving, Package, Use, Mod, Pub, Unfoldable, Abbreviation, Axiom, Unfold, Open, Unfolding, Ruleset, Let, In, Do, Elim,
    As, Infix, Infixl, Infixr, Type, I, F, Coe, Fcoe, Tcoe, Hcom, Com, Lambda, Arrow, Times, Colon, Eq, MapsTo, Bar, LBrack,
    RBrack, Underscore, Rest, From,
});
