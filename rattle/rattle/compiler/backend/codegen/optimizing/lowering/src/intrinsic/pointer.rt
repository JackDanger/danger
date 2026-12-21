// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Intrinsics on addresses, and hints.

ghost { from Rattle.mir.specs.Meaning use intrinsic_of };
ghost { from Rattle.to_mid.specs.Internal.Builtins.Acting use Performs };
ghost {
  from Rattle.to_mid.specs.Internal.Builtins.Intrinsics use CombinesFirst, is_on_addresses, takes
};
ghost { from Rattle.to_mid.specs.Internal.Existing use CallsFor, Has, HasWords, IsSound, Makes };
ghost { from Rattle.to_mid.specs.Internal.Temporaries use count, is_earlier };
ghost { from native.List use get_elem? as get_elem__ };
ghost { from std.Option use some };

use crate::builder::{Builder, Word, number};
use crate::call::words;
use crate::intrinsic::nth;
use machine::Size;
use mid::{BinOp, UnOp};
use mir::Intrinsic;
use o3_graph::Target;

pub(crate) fn operate<level l>(out: &mut Builder, intrinsic: &Intrinsic<'_>, words: &[Word]) -> Word
where
    l >= 1,
    logic l
    requires exist { HasWords out.old words.now × IsSound out.old }
    requires given { takes intrinsic.now (length words.now) ≡ true }
    requires kind { is_on_addresses intrinsic.now ≡ true }
    ensures value {
        Performs out.old out.new (λ _ _. Unit) (intrinsic_of intrinsic.now) words.now result
    }
    ensures exists { CallsFor out.old out.new result }
{
    match *intrinsic {
        // Nothing reads the line's result, so all that is left of it is the hint.
        Intrinsic::Prefetch => {
            let address = given(out, words, 0);
            out.unary(UnOp::Prefetch, Size::S64, address);
            number(0)
        }
        Intrinsic::SpinLoop => {
            words::call_for_effect(out, Target::Pause, &[]);
            number(0)
        }
        Intrinsic::Addr => given(out, words, 0),
        Intrinsic::ExposeProvenance => given(out, words, 0),
        // The thread synchronizes here, so no access may move across.
        Intrinsic::WithExposedProvenance => {
            words::call_for_effect(out, Target::Opaque, &[]);
            given(out, words, 0)
        }
        Intrinsic::WithAddr => given(out, words, 1),
        Intrinsic::Offset => combine(out, BinOp::Add, words),
        Intrinsic::Distance => combine(out, BinOp::Sub, words),
        _ => unreachable!(),
    }
}

fn given(out: &Builder, words: &[Word], index: usize) -> Word
    requires exist { HasWords out.now words.now }
    requires given { index < length words.now }
    ensures found { get_elem__ words.now index ≡ some result }
    ensures there { is_earlier (count out.now) result ≡ true }
    ensures exists { Has out.now result }
{
    nth(words, index)
}

fn combine(out: &mut Builder, op: BinOp, words: &[Word]) -> Word
    requires exist { HasWords out.old words.now }
    requires given { 2 ≤ length words.now }
    ensures value { CombinesFirst out.old out.new op words.now result }
    ensures exists { Makes out.old out.new result }
{
    let left = given(out, words, 0);
    let right = given(out, words, 1);
    out.whole(op, left, right)
}
