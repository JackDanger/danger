// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The entry, calls and returns: words move to and from the places that the signatures name.

ghost { from Rattle.ids.specs.Rows use rows };
ghost { from Rattle.mid.specs.Grown use Sized as MidSized };
ghost { from Rattle.mid.specs.Shape use Shaped };
ghost { from Rattle.mid.types use Term as MidTerm };
ghost {
  from Rattle.select_base.specs.Steps use
    AtsOk, CallSelected, CalleesOk, EachAt, Emitting, EndsHere, EntrySelected, ResultsOk,
    ReturnSelected, RowsOk, SendsAll, SignatureFound, SigsCover, SigsOk, TakesAll, Travels
};
ghost { from Rattle.select_base.specs.Views use Did, Fine, Ready as Ready_, out, source };

use crate::chip::{Chip, Selects};
use crate::cx::CxOf;
use ids::{FnId, Run, Signature, Signatures};
use ids_func::stack_words;
use low_func::build;
use machine::Reg;
use refusal::Refusal;
use wide_low::Inst;

/// A call that passes more words than this on the stack is refused.
pub const MAX_STACK_WORDS: u32 = 65536;

/// The most words that any call passes on the stack, rounded up to an even number.
pub fn outgoing<S: Chip>(f: &mid::Func, sigs: &Signatures) -> u32
    requires { MidSized f.now × Shaped f.now × CalleesOk S-Chip.chip sigs.now f.now }
    ensures { result ≤ 65536 }
{
    let mut most = 0;
    for b in 0..f.nblocks {
        let insts = f.blocks[b].insts;
        for row in insts.first..insts.first + insts.len {
            if let mid::Inst::Call { callee, .. } = f.insts[row as usize] {
                let words = stack_words(sigs, sigs.of[callee.id as usize].params);
                if words > most {
                    most = words;
                }
            }
        }
    }
    most + most % 2
}

/// Each operand of `words` goes to its row of `ats`.
fn send_all<S: Selects>(cx: &mut CxOf<S>, sigs: &Signatures, ats: Run, words: Run)
    requires ready_ats_rows_travels {
        Ready_ S-Chip.chip cx.old
        × AtsOk sigs.now ats
        × RowsOk cx.old words
        × (Fine cx.old → EachAt (Travels S-Chip.chip) (rows sigs.now.ats ats))
    }
    ensures {
        Emitting S-Chip.chip cx.old cx.new (λ c c' code. SendsAll S-Chip.chip sigs.now c c' code ats words)
    }
{
    if ats.len != words.len {
        return cx.refuse(Refusal::Internal);
    }
    for k in 0..ats.len {
        let at = sigs.ats[(ats.first + k) as usize];
        let word = cx.f.operands[(words.first + k) as usize];
        S::send(cx, at, word);
    }
}

/// Each live register of `regs` gets the word at its row of `ats`.
fn receive_all<S: Selects>(cx: &mut CxOf<S>, sigs: &Signatures, ats: Run, regs: Run)
    requires ready {
        Ready_ S-Chip.chip cx.old
        × AtsOk sigs.now ats
        × ResultsOk cx.old regs
        × (Fine cx.old → EachAt (Travels S-Chip.chip) (rows sigs.now.ats ats))
    }
    ensures {
        Emitting S-Chip.chip cx.old cx.new (λ c c' code. TakesAll S-Chip.chip sigs.now c c' code ats regs)
    }
{
    if ats.len != regs.len {
        return cx.refuse(Refusal::Internal);
    }
    for k in 0..ats.len {
        let at = sigs.ats[(ats.first + k) as usize];
        let to = cx.f.results[(regs.first + k) as usize];
        if !cx.s.dies(cx.block, to) {
            S::receive(cx, at, to);
        }
    }
}

/// The signature of `id`. Refuses one whose places are not distinct, or whose results travel on the
/// stack.
fn signature<S: Chip>(cx: &mut CxOf<S>, sigs: &Signatures, id: FnId) -> Signature
    requires ready_sigs { Ready_ S-Chip.chip cx.old × SigsOk S-Chip.chip sigs.now id }
    ensures {
        Did S-Chip.chip cx.old cx.new []
        × AtsOk sigs.now result.params
        × AtsOk sigs.now result.results
        × (Fine cx.new → SignatureFound S-Chip.chip sigs.now id result)
    }
{
    let found = sigs.of[id.id as usize];
    if !S::are_distinct(sigs, found.params, MAX_STACK_WORDS)
        || !S::are_distinct(sigs, found.results, 0)
    {
        cx.refuse(Refusal::Internal);
    }
    found
}

pub fn call<S: Selects>(cx: &mut CxOf<S>, sigs: &Signatures, callee: FnId, args: Run, results: Run)
    requires ready_sigs_rows_results {
        Ready_ S-Chip.chip cx.old
        × SigsOk S-Chip.chip sigs.now callee
        × RowsOk cx.old args
        × ResultsOk cx.old results
    }
    ensures { CallSelected S-Chip.chip sigs.now cx.old cx.new callee args results }
{
    let places = signature(cx, sigs, callee);
    send_all(cx, sigs, places.params, args);
    build::push(cx.out, Inst::Call { callee });
    receive_all(cx, sigs, places.results, results);
}

pub fn enter<S: Selects>(cx: &mut CxOf<S>, sigs: &Signatures)
    requires ready_sigs {
        Ready_ S-Chip.chip cx.old × SigsCover S-Chip.chip sigs.now (source cx.old) (out cx.old).id
    }
    ensures { EntrySelected S-Chip.chip sigs.now cx.old cx.new }
{
    let kept = S::kept();
    for k in 0..kept.len() {
        let n = cx.kept + k as u32;
        cx.move_gpr(Reg { n }, Reg { n: kept[k] });
    }
    let id = cx.out.id;
    let ats = signature(cx, sigs, id).params;
    let params = cx.f.params;
    receive_all(cx, sigs, ats, params);
}

pub fn leave<S: Selects>(cx: &mut CxOf<S>, sigs: &Signatures, values: Run)
    requires ready_ends_sigs {
        Ready_ S-Chip.chip cx.old
        × EndsHere cx.old (MidTerm.Return values)
        × SigsCover S-Chip.chip sigs.now (source cx.old) (out cx.old).id
    }
    ensures { ReturnSelected S-Chip.chip sigs.now cx.old cx.new values }
{
    let id = cx.out.id;
    let ats = signature(cx, sigs, id).results;
    send_all(cx, sigs, ats, values);
    let kept = S::kept();
    for k in 0..kept.len() {
        let n = cx.kept + k as u32;
        cx.move_gpr(Reg { n: kept[k] }, Reg { n });
    }
}
