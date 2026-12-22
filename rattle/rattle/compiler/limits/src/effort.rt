// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How much work the compiler does before it gives up.

use crate::{
    CompilationConfig, GOAL_TYPES_PER_LEVEL, INFERRED_NODES_PER_LEVEL, TYPE_NODES_PER_LEVEL,
};

/// Each stops work that may never end, or may grow exponentially. A crate that reaches one is refused,
/// so crates may differ in them. The one exception that we know of is the limit on implied bounds, which
/// can silently change how a `for<'a>` bound is stated. An interpreted program that reaches one is cut
/// off, or is refused memory or stack. Any value is valid.
#[derive(Clone, Copy)]
pub struct EffortConfig {
    search_depth: u32,
    /// How deeply macros' calls may nest, and how many rounds that expand one a crate gets.
    pub max_macro_depth: usize,
    /// The steps of matching and the bytes of output that one item's macros may take.
    pub max_macro_steps: usize,
    /// The bytes that the items which macros write in one crate may take.
    pub max_expanded_bytes: usize,
    /// The bounds that a trait may imply: itself, and each supertrait once for every way to reach it.
    /// One with no argument, open type or lifetime bound counts once, except in a `dyn` or a returned
    /// `impl Trait`.
    /// It also limits each walk over an item's bounds that writes a contract, which counts those of
    /// associated types too.
    pub max_implied_bounds: usize,
    /// How many impls in a row can each need the next one's supertraits to find its own.
    pub max_nested_solvers: u32,
    /// How deeply telling impls apart by their bounds may nest.
    pub max_nested_screenings: u32,
    /// The ways to choose among the `|`s of a pattern that has a guard. Each gets a copy of the guard.
    pub max_guarded_alternatives: usize,
    /// The types that are checked in one foreign signature, with those of its structs' fields.
    pub max_foreign_types: usize,
    /// The bytes of MIR that a static's value may copy from its own variables.
    pub max_copied_static_bytes: usize,
    /// The steps that the interpreter may take to compute a constant.
    pub max_constant_steps: u64,
    /// The steps that it may take to run a program.
    pub max_interpreted_steps: u64,
    /// How deep an interpreted thread's calls can go.
    pub max_interpreted_call_depth: usize,
    /// The largest block of memory that the interpreter makes.
    pub max_interpreted_block_bytes: u64,
    /// The parts of one value that the interpreter may hold at any depth, or write out when it stores
    /// repeats.
    pub max_interpreted_elements: u64,
}

impl Default for EffortConfig {
    fn default() -> Self {
        EffortConfig {
            search_depth: crate::DEFAULT_SEARCH_DEPTH.max(crate::DEFAULT_TYPE_DEPTH),
            max_macro_depth: crate::DEFAULT_MACRO_DEPTH,
            max_macro_steps: crate::DEFAULT_MACRO_STEPS,
            max_expanded_bytes: crate::DEFAULT_EXPANDED_BYTES,
            max_implied_bounds: crate::DEFAULT_IMPLIED_BOUNDS,
            max_nested_solvers: crate::DEFAULT_NESTED_SOLVERS,
            max_nested_screenings: crate::DEFAULT_NESTED_SCREENINGS,
            max_guarded_alternatives: crate::DEFAULT_GUARDED_ALTERNATIVES,
            max_foreign_types: crate::DEFAULT_FOREIGN_TYPES,
            max_copied_static_bytes: crate::DEFAULT_COPIED_STATIC_BYTES,
            max_constant_steps: crate::DEFAULT_CONSTANT_STEPS,
            max_interpreted_steps: crate::DEFAULT_INTERPRETED_STEPS,
            max_interpreted_call_depth: crate::DEFAULT_INTERPRETED_CALL_DEPTH,
            max_interpreted_block_bytes: crate::DEFAULT_INTERPRETED_BLOCK_BYTES,
            max_interpreted_elements: crate::DEFAULT_INTERPRETED_ELEMENTS,
        }
    }
}

impl EffortConfig {
    /// Raises the depth to that of types, so that a search can follow a type all the way down.
    pub fn with_search_depth(self, depth: u32, limits: CompilationConfig) -> Self {
        EffortConfig {
            search_depth: depth.max(limits.max_type_depth()),
            ..self
        }
    }

    /// How far a search that may not end goes, such as for a bound that needs itself, or through `Deref`.
    #[inline]
    pub fn search_depth(&self) -> u32 {
        self.search_depth
    }

    /// The most types that the trait solver may make for one goal, which bounds its work.
    #[inline]
    pub fn max_goal_types(&self) -> u32 {
        self.search_depth.saturating_mul(GOAL_TYPES_PER_LEVEL)
    }

    /// The most nodes in a type or a bound, when it is written out in full, but for the witnesses in it.
    #[inline]
    pub fn max_type_size(&self) -> u32 {
        self.search_depth.saturating_mul(TYPE_NODES_PER_LEVEL)
    }

    /// The same with those, and for any type in a body. Some passes visit each of its nodes.
    #[inline]
    pub fn max_inferred_size(&self) -> u32 {
        self.search_depth.saturating_mul(INFERRED_NODES_PER_LEVEL)
    }
}

/// One of the fields of [`EffortConfig`], apart from the last two. `HeldTypes` is the
/// `max_held_types` of a [`CompilationConfig`], and `LevelOffset` is fixed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    SearchDepth,
    MacroDepth,
    MacroSteps,
    ExpandedBytes,
    ImpliedBounds,
    NestedSolvers,
    NestedScreenings,
    GuardedAlternatives,
    ForeignTypes,
    CopiedStaticBytes,
    ConstantSteps,
    InterpretedSteps,
    InterpretedCallDepth,
    InterpretedBlockBytes,
    InterpretedElements,
    HeldTypes,
    LevelOffset,
}

impl Limit {
    /// The error for reaching it, which names the option that raises it.
    pub fn message(self) -> &'static str {
        match self {
            Limit::LevelOffset => "a level here has too much added to it",
            Limit::SearchDepth =>
                "a type or a bound here is circular, or too large or deep for `--search-depth`",
            Limit::MacroDepth =>
                "macros here nest more deeply, or take more rounds to expand, than `--max-macro-depth` allows",
            Limit::MacroSteps =>
                "expanding this item's macros takes more steps than `--max-macro-steps` allows",
            Limit::ExpandedBytes =>
                "this crate's macros write more than `--max-expanded-bytes` allows",
            Limit::ImpliedBounds =>
                "this implies more bounds than `--max-implied-bounds` allows, counting each way to reach one",
            Limit::NestedSolvers =>
                "impls here need each other's supertraits in a circle, or in a longer chain than `--max-nested-solvers` allows",
            Limit::NestedScreenings =>
                "telling impls apart by their bounds goes deeper here than `--max-nested-screenings` allows",
            Limit::GuardedAlternatives =>
                "this pattern has a guard, and more alternatives than `--max-guarded-alternatives` allows",
            Limit::ForeignTypes =>
                "the values that cross to C here contain more types than `--max-foreign-types` allows",
            Limit::CopiedStaticBytes =>
                "this value copies more of its variables than `--max-copied-static-bytes` allows; `[value; length]` stores the value once",
            Limit::ConstantSteps =>
                "computing this takes more steps than `--max-constant-steps` allows",
            Limit::InterpretedSteps =>
                "interpreting this takes more steps than `--max-interpreted-steps` allows",
            Limit::InterpretedCallDepth =>
                "interpreting this nests calls more deeply than `--max-interpreted-call-depth` allows",
            Limit::InterpretedBlockBytes =>
                "interpreting this asks for a larger block of memory than `--max-interpreted-block-bytes` allows",
            Limit::InterpretedElements =>
                "interpreting this needs more room for the parts of one value than `--max-interpreted-elements` allows",
            Limit::HeldTypes =>
                "interpreting this needs a type that is made from more types than `--max-type-depth` allows",
        }
    }
}
