// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bundles that only ever hold one constant that is cheap to set. Such a bundle has no use for
//! a slot: where it has no register, it is set again before each read, and not where it is made.

ghost { from Rattle.register_alloc.specs.Input use Shaped };
ghost { from Rattle.register_alloc.specs.Ranges use Ranged, Same };

use crate::names::Names;
use crate::vregs::{Content, VRegs};
use low_func::rows;
use low_func::target::{FuncOf, Machine};
use wide_low::Inst;

fn content_of<M: Machine>(inst: &Inst<M::Op>) -> Content {
    if let Inst::Op { op } = *inst {
        if let Some(constant) = M::constant(op) {
            if M::setting(constant).is_some() {
                return Content::Constant {
                    value: constant.value,
                };
            }
        }
    }
    Content::Varied
}

/// A move within a bundle writes nothing new.
fn note_inst<M: Machine>(names: &Names, vs: &mut VRegs, inst: &Inst<M::Op>, nth: u32)
    requires { Ranged vs.old }
    ensures { Ranged vs.new × Same vs.old vs.new }
{
    if let Inst::Move { dst, src } = *inst {
        if vs.are_bundled(dst, src) {
            return;
        }
    }
    let span = names.span(nth);
    for k in span.reads as u32..span.all() {
        let vreg = names.at(span, k);
        if vreg.id < vs.count {
            let row = &mut vs.contents[vs.bundle(vreg).id as usize];
            *row = match *row {
                Content::Unwritten => content_of::<M>(inst),
                Content::Constant { .. } | Content::Varied => Content::Varied,
            };
        }
    }
}

pub fn fill<M: Machine>(f: &FuncOf<M>, names: &Names, vs: &mut VRegs)
    requires { Shaped f.now × Ranged vs.old }
    ensures { Ranged vs.new × Same vs.old vs.new }
{
    for k in 0..f.ninsts {
        note_inst::<M>(names, vs, rows::inst(f, k), k as u32);
    }
}
