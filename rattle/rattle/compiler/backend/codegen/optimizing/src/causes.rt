// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Why the latest function fell back, in words.

use crate::{Declined, Tables};
use fallback::{Cause, Loss};
use o3_pipeline::Pass;
use refusal::{Outcome, Refusal};
use simplify::skipped::{Check, Room, Skip};

pub fn of_decline(declined: Declined, tables: &Tables) -> Cause {
    match declined {
        Declined::CannotStart => Cause {
            pass: "lowering",
            reason: "a type is too large, or nests too deeply",
        },
        Declined::Lowering(it) => Cause {
            pass: "lowering",
            reason: lowering(it),
        },
        Declined::Optimizing(o3_pipeline::Declined::Pass(pass)) => Cause {
            pass: name_of(pass),
            reason: ending_of(pass, tables.passes.refused_by(pass)),
        },
        Declined::Optimizing(o3_pipeline::Declined::Emit(it)) => emitting(it, tables),
        Declined::LargeCode => Cause {
            pass: "assembly",
            reason: "its code is too large",
        },
    }
}

/// For a function that was compiled. `None` if no pass left anything out.
pub fn of_plain_code(tables: &Tables) -> Option<(Loss, Cause)> {
    if let Some(pass) = tables.passes.refused_simplified() {
        let (loss, reason) = if tables.passes.is_scalar() {
            (Loss::PartlySimplified, "it refused the code with vectors")
        } else {
            (Loss::Unsimplified, "it refused what simplify had made")
        };
        let pass = name_of(pass);
        return Some((loss, Cause { pass, reason }));
    }
    if let Some(reason) = skipping(tables.passes.skipped().first) {
        let pass = name_of(Pass::Simplify);
        return Some((Loss::PartlySimplified, Cause { pass, reason }));
    }
    if let Some(cause) = joining(tables) {
        return Some((Loss::PartlySimplified, cause));
    }
    if tables.refused_plan {
        let cause = Cause {
            pass: "lowering",
            reason: "it refused the plan for large values",
        };
        return Some((Loss::PlainFrame, cause));
    }
    let cause = Cause {
        pass: "emission",
        reason: framing(tables.emitter.refused)?,
    };
    Some((Loss::PlainFrame, cause))
}

fn joining(tables: &Tables) -> Option<Cause> {
    if tables.passes.refused_pairs() {
        Some(Cause {
            pass: name_of(Pass::Select),
            reason: "the check refused vectors of 32 bytes, or had no room",
        })
    } else if tables.passes.refused_tails() {
        Some(Cause {
            pass: name_of(Pass::CheckAllocation),
            reason: "it refused shared ends of blocks, or had no room",
        })
    } else {
        None
    }
}

fn framing(refused: o3_emit::Refused) -> Option<&'static str> {
    if refused.late_frame {
        Some("the check refused a frame that is made late")
    } else if refused.pushes {
        Some("the check refused saves by pushes")
    } else if refused.base {
        Some("the check refused a base register for the frame")
    } else {
        None
    }
}

fn skipping(skip: Skip) -> Option<&'static str> {
    Some(match skip {
        Skip::Nothing => return None,
        Skip::TooLargeToGrow => "it is too large for its loops to be copied",
        Skip::NoRoom { table } => match table {
            Room::Liveness => "the table of live registers has no room",
            Room::Ssa => "a table of the SSA build has no room",
            Room::Equations => "the table of a check's equations has no room",
            Room::Function => "the function that a step builds has no room",
        },
        Skip::Refused { check } => match check {
            Check::WellFormed => "compiler bug: a step wrote ill-formed code",
            Check::Ssa => "the check of SSA form refused a step",
            Check::Rename => "the check of renamed registers refused a step",
            Check::Reshape => "the check of copied blocks refused a step",
            Check::Hoist => "the check of hoisted lines refused a step",
            Check::Carried => "the check of moved loads refused a step",
            Check::Sunk => "the check of sunk lines refused a step",
            Check::Packed => "the check of packed lines refused a step",
            Check::Merged => "the check of shared words refused a step",
            Check::Idle => "the check of idle loops refused a step",
            Check::Versions => "the check of versioned loops refused a step",
        },
    })
}

fn lowering(declined: to_mid::Declined) -> &'static str {
    use to_mid::Declined;

    match declined {
        Declined::Generic => "shared code doesn't cover this use of a generic type or of a witness",
        Declined::Vector => "it has a less common operation on vectors",
        Declined::Long => "it has a less common operation on 128-bit integers",
        Declined::Operator => "it has a less common operator or atomic",
        Declined::TooLarge => "it or one of its types is too large",
        Declined::LargeFrame => "its frame is too large",
        Declined::ManyOpen => "it has too many values or variables of generic types",
        Declined::ManyWords => "it takes or passes too many words in a call",
        Declined::Storage => "it assigns a pointer to its storage, or resumes inside storage",
        Declined::Borrow => "a borrowed value of a generic type may have moved",
        Declined::IllTyped => "its MIR is ill typed",
    }
}

fn name_of(pass: Pass) -> &'static str {
    match pass {
        Pass::Lower => "loading",
        Pass::Simplify => "simplify",
        Pass::Expand => "expand",
        Pass::Select => "instruction selection",
        Pass::Allocate => "register allocation",
        Pass::CheckAllocation => "the check of register allocation",
    }
}

/// This check tells a full table apart.
fn ending_of(pass: Pass, outcome: Outcome) -> &'static str {
    if let Pass::CheckAllocation = pass
        && let Outcome::Refused {
            why: Refusal::SearchRefused,
            ..
        } = outcome
    {
        return "compiler bug: it refused the allocation";
    }
    ending(outcome)
}

fn ending(outcome: Outcome) -> &'static str {
    match outcome {
        Outcome::Ok => "it gave no reason",
        Outcome::Refused { why, .. } => match why {
            Refusal::TooLarge | Refusal::Full { .. } => "a table has no room",
            Refusal::FrameTooLarge => "its frame is too large",
            Refusal::Internal => "compiler bug: the pass before gave ill-formed code",
            Refusal::SearchRefused => "a check refused what the search found, or had no room",
        },
    }
}

fn emitting(declined: o3_emit::Declined, tables: &Tables) -> Cause {
    use o3_emit::Declined;

    match declined {
        Declined::LayOut => Cause {
            pass: "layout",
            reason: ending(tables.emitter.laying),
        },
        Declined::Convention => Cause {
            pass: "emission",
            reason: "a signature doesn't suit the calling convention",
        },
        Declined::Scan => Cause {
            pass: "emission",
            reason: "the code writes a reserved register, or calls what has to be in line",
        },
        Declined::Assemble => Cause {
            pass: "assembly",
            reason: "a table has no room, or an instruction has no encoding",
        },
    }
}
