// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the table knows of a global, beyond the kernel's item.

use crate::bytes::{bytes_enum, bytes_struct};
use crate::ids::{Con, Item, Level, Sort};

#[derive(Clone, PartialEq, Debug)]
pub struct Row {
    /// as declared, without its module: in a named block `X.f`, of a field `R.f`
    pub name: String,
    pub kind: Kind,
    pub kernel: Kernel,
    /// those of its blocks first
    pub level_names: Vec<String>,
    /// parameter k is at least this level, which is over earlier parameters
    pub level_bounds: Vec<(u32, Level)>,
    /// the leading Π binders of the declared type, its blocks' parameters first; `Some` for an implicit one
    pub telescope: Vec<Option<Implicit>>,
    /// per place of `telescope`; may be shorter. A constructor's: its fields, then its type's parameters
    pub determined: Vec<Option<How>>,
    /// the blocks that it was declared in, outermost first
    pub blocks: Vec<Block>,
    /// of a `ruleset`: its members as written
    pub set: Vec<Member>,
    /// whoever can name it may unfold it; else its own module and those below it alone
    pub unfoldable: bool,
    /// not marked `pub`
    pub private: bool,
    pub axiom: bool,
    /// an `abbrev` whose name may head a pattern
    pub pattern: bool,
    pub instance: bool,
    /// of a field with an `open` line under it: the names listed; empty for `*`
    pub lends: Vec<Listed>,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Kind {
    Def,
    Sort,
    Con {
        sort: Item,
    },
    Record,
    /// the projection function `R.f`
    Field {
        record: Item,
        index: u32,
        fixity: Option<Fixity>,
        public: bool,
        /// an `open` line stands under it; whether that is `pub`
        opened: Option<bool>,
    },
    Lifted,
    Set,
    Tactic,
}

/// What a row stands for in the kernel.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kernel {
    Def(u32),
    /// a constant of type `A [ψ ↦ u]`; a mention is the reference itself, of type `A`
    Sealed(u32),
    /// what `unfolding K = (f, g)` declares
    Symbol(u32),
    Sort(Sort),
    Con(Con),
    Record(u32),
    /// the definition `R.f`
    Field(u32),
    Set,
    /// the number finds its code
    Tactic(u32),
    /// it had holes or was refused: what names it is refused for that
    Unadmitted,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Implicit {
    pub name: String,
    /// `⦃x⦄`
    pub instance: bool,
}

/// How an implicit place is determined (s4 §4.11). `None` in a row: it is not, or the place is explicit or an instance.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum How {
    /// By a later explicit argument's type. Bit k: the place k + 1 later tells it exactly.
    ByArguments(u64),
    ByResult,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Block {
    pub file: u32,
    /// its number in the file; from [`Block::NAMED`] on of a named block, and `u32::MAX` for the `module` line
    pub number: u32,
    pub levels: u32,
    pub params: u32,
}

impl Block {
    pub const NAMED: u32 = 1 << 31;

    /// How many levels and parameters `use` lines may give to a name of these blocks: those up to the end of one of them, the fewest
    /// first, and those of the `module` line at least.
    pub fn lines_may_give(all: impl Iterator<Item = Block>) -> impl Iterator<Item = (u32, u32)> {
        let mut all = all.peekable();
        let none = all.peek().is_none_or(|b| b.number != u32::MAX);
        let sums = all.scan((0, 0), |sum, b| {
            *sum = (sum.0 + b.levels, sum.1 + b.params);
            Some(*sum)
        });
        none.then_some((0, 0)).into_iter().chain(sums)
    }

    /// The levels and parameters as far as the last block that a line can apply: a named one, or the `module` line's.
    pub fn to_the_last_named(all: &[Block]) -> (u32, u32) {
        let last = all.iter().rposition(|b| b.number >= Block::NAMED);
        let upto = all[..last.map_or(0, |it| it + 1)].iter();
        upto.fold((0, 0), |sum, b| (sum.0 + b.levels, sum.1 + b.params))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fixity {
    /// 0 none, 1 left, 2 right
    pub assoc: u8,
    pub level: u32,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Listed {
    pub name: String,
    /// the labels that lead to it from the opened field
    pub way: Vec<String>,
    pub fixity: Option<Fixity>,
}

#[derive(Clone, PartialEq, Debug)]
pub struct Member {
    pub member: Item,
    /// marked `←`
    pub back: bool,
    pub passes: Vec<Pass>,
}

/// The arguments that a `use` line gives to the parameters of a module. A name that came through several such lines has one for each, the
/// nearest first.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Pass {
    Levels(Vec<Option<Level>>),
    /// the row of the definition whose body lists them: `λ params. D {levels} terms`
    Terms(Item),
    Same,
}

/// The definitions derived for a sort (s6 §6.7), by id. `None` or absent: not derived.
#[derive(Clone, PartialEq, Debug, Default)]
pub struct Derived {
    /// constructor, `Y.ap_c`
    pub ap: Vec<(u32, u32)>,
    /// for each constructor that `ap` has: (dependent place d, `Y.tail_c_d`)
    pub tails: Vec<(u32, Vec<(u32, u32)>)>,
    /// `Y.NoConfusion`
    pub no_confusion: Option<u32>,
    pub diag: Option<u32>,
    /// `Y.no_confusion`
    pub no_confusion_fn: Option<u32>,
    /// `Y.Below`
    pub below_ty: Option<u32>,
    pub below: Option<u32>,
    /// `Y.rec_below`
    pub rec: Option<u32>,
    /// `Y.@belows`, of the first sort of a block
    pub belows: Option<u32>,
    /// `Y.set_by_fields`
    pub is_set: Option<u32>,
    /// `Y.discrete_by_fields`
    pub discrete: Option<u32>,
    pub level_names: Vec<String>,
    /// the name of the one more level that most of them take
    pub kappa: String,
}

impl Row {
    pub fn block_params(&self) -> u32 {
        self.blocks.iter().map(|b| b.params).sum()
    }

    pub fn lines_may_give(&self) -> impl Iterator<Item = (u32, u32)> {
        Block::lines_may_give(self.blocks.iter().copied())
    }

    /// How many leading levels and context entries a use inside `mine` is applied to silently (s4 §4.12). `None`: no block is shared.
    pub fn shared_with(&self, mine: &[Block]) -> Option<(u32, u32)> {
        let same = |(a, b): &(&Block, &Block)| (a.file, a.number) == (b.file, b.number);
        let shared = self.blocks.iter().zip(mine).take_while(same);
        let sum = shared.fold((0, 0, 0), |s, (b, _)| {
            (s.0 + 1, s.1 + b.levels, s.2 + b.params)
        });
        (sum.0 > 0).then_some((sum.1, sum.2))
    }
}

bytes_struct!(Row {
    name,
    kind,
    kernel,
    level_names,
    level_bounds,
    telescope,
    determined,
    blocks,
    set,
    unfoldable,
    private,
    axiom,
    pattern,
    instance,
    lends
});
bytes_enum!(Kind {
    0 Def, 1 Sort, 2 Con { sort }, 3 Record, 4 Field { record, index, fixity, public, opened }, 5 Lifted, 6 Set, 7 Tactic
});
bytes_enum!(Kernel {
    0 Def(a), 1 Sealed(a), 2 Sort(a), 3 Con(a), 4 Record(a), 5 Field(a), 6 Set, 7 Tactic(a), 8 Unadmitted, 9 Symbol(a)
});
bytes_struct!(Implicit { name, instance });
bytes_enum!(How { 0 ByArguments(a), 1 ByResult });
bytes_struct!(Block {
    file,
    number,
    levels,
    params
});
bytes_struct!(Fixity { assoc, level });
bytes_struct!(Listed { name, way, fixity });
bytes_struct!(Member {
    member,
    back,
    passes
});
bytes_enum!(Pass { 0 Levels(a), 1 Terms(a), 2 Same });
bytes_struct!(Derived {
    ap,
    tails,
    no_confusion,
    diag,
    no_confusion_fn,
    below_ty,
    below,
    rec,
    belows,
    is_set,
    discrete,
    level_names,
    kappa
});
