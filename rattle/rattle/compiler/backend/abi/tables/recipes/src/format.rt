// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where things are in a table and in a recipe. See `model/src/Format.antt`.

ghost { from Rattle.recipes.specs.Graphs use scalar_number };
ghost { from RattleLanguage.Options use is_some };
ghost { from std.Option use some };

use mir::{Format, IntTy, Ty};

// ## Tables, in bytes from their address

/// Its recipe or one of the heads below, with its nesting depth in the top 16 bits.
pub const HEAD: i32 = 0;

pub const ARGUMENTS: i32 = 24;

/// A scalar or a type with no parameters. Such a type's table follows its recipe, in one definition.
/// The recipe's header has the head's position, and the word after the head has the
/// same in bytes. Neither is aligned.
pub const CONSTANT_HEAD: u16 = 0;

/// The arguments of these two are an element type and a const.
pub const ARRAY_HEAD: u16 = 1;

pub const SIMD_HEAD: u16 = 2;

pub const MAYBE_UNINIT_HEAD: u16 = 3;

pub const CONST_HEAD: u16 = 4;

/// The descriptor for a method that is given the wrong number of generic arguments, as a generic one
/// is in a vtable. Its code overflows, as any call may.
pub const UNCALLABLE_HEAD: i32 = 7;

/// A const's number.
pub const CONST_VALUE: i32 = ARGUMENTS;

/// A descriptor's code.
pub const CODE: i32 = -8;

/// A descriptor's or a scope's slot 0. The others go down from it. A plain function's slots go up
/// from its `Symbol::Shortcut`.
pub const FIRST_SLOT: i32 = -16;

/// A vtable's witness. Its methods go down from `FIRST_METHOD`, and its parts up from `FIRST_PART`.
pub const WITNESS: i32 = ARGUMENTS;

pub const FIRST_METHOD: i32 = -8;

pub const FIRST_PART: i32 = 32;

// ## A type's layout

pub const SIZE: i32 = -8;

/// Zero until the type is laid out. A const or a witness lacks it. The next six are within it.
pub const INFO: i32 = -16;

/// These four are bytes.
pub const ALIGN_LOG: i32 = INFO;

pub const TAG_SIZE: i32 = INFO + 1;

pub const NICHE_SIZE: i32 = INFO + 2;

pub const FLAGS: i32 = INFO + 3;

/// These two have 16 bits. A scalar's depth is 1, and the fields are those of all variants.
pub const LAYOUT_DEPTH: i32 = INFO + 4;

pub const FIELD_COUNT: i32 = INFO + 6;

pub const UNINHABITED: u8 = 1;

/// `()` counts as one.
pub const SCALAR: u8 = 2;

/// It has tag words, as every type does that has a `repr` tag, or doesn't have exactly one variant.
pub const ENUM: u8 = 4;

/// Its tag is in front, and some variant's discriminant isn't its index.
pub const EXPLICIT: u8 = 8;

/// It is `EXPLICIT`, and a variant that has values has a negative discriminant.
pub const SIGNED: u8 = 16;

/// If the type has a tag, this is the tag's offset even if it has no niche.
pub const NICHE_OFFSET: i32 = -24;

pub const NICHE_START: i32 = -32;

pub const NICHE_COUNT: i32 = -40;

/// How many words every type has below its address.
pub const LAYOUT_WORDS: usize = 5;

/// The offsets of a named type's fields go down from here, by variant and then by number.
///
/// An enum's two tag words come next. The first is the tag of the lowest tagged variant. The second
/// has 16 bits each for that variant, for how many are tagged from it on, and for the variant that
/// any other tag means. With the tag in front, those are 0, 0, the variant count and `NO_VARIANT`.
/// With no tag they are 0, 0, 0 and the variant that is present, or 0.
pub const FIRST_OFFSET: i32 = -48;

/// So a type has fewer variants than this, and at most this many fields.
pub const NO_VARIANT: u16 = 0xFFFF;

// ## Recipes
//
// A recipe is a list of 2-byte units. A position counts units from its start. A number takes four,
// from the lowest. So does a distance, which counts bytes from its own start.
//
// Each starts with its kind, its argument count and how many words its tables have below their
// address. After the rest of its header, its pieces come in any order.
//
// - A function's or a scope's header goes on with the distance to its thunk, or zero, and the
//   position of its steps. Their `END` is followed by the operand that goes in slot 0, which no step
//   may write and which can't be an offset.
// - An impl's goes on with its counts of parts, methods and constants, the position of each part's
//   steps and then of each method's, and five units for each constant. A part's `END` is followed
//   by its operand. A method's is followed by an `APPLY` of its function, with no destination.
// - A type's goes on as `TYPE_HEADER` says.

pub const FUNCTION_KIND: u16 = 0;

/// A function with no parameters. Its word count is 1, and its distance is to its constant descriptor,
/// which is only its code.
pub const PLAIN_KIND: u16 = 1;

/// Its arguments are the opened witness and, unless the function is plain, the enclosing table.
pub const SCOPE_KIND: u16 = 2;

pub const TYPE_KIND: u16 = 3;

pub const IMPL_KIND: u16 = 4;

/// How many units a type's header has before its variants. After the first three, they are:
/// - 3: the position of the steps for all its fields, or of its table if it has no parameters
/// - 4 and 5: its counts of variants, and of fields in all of them
/// - 6: the size of its `repr` tag, or 0
/// - 7: log2 of its `repr` alignment
/// - 8: 1 if it hides its niche, plus 2 if some discriminant isn't its variant's index
/// - 9: 0, or the position of its valid range: its integer's size, and the first and last numbers
///
/// Then each variant has a position. Then each field has the position of its steps, and its operand.
/// A constant has no slots, so its steps fill those of a table in the cache that has no arguments.
///
/// At a variant's position are the index of its first field among all, its count of fields, and
/// their numbers in their order in memory. If some discriminant isn't its variant's index, those are
/// followed by this one's, as a number in two's complement.
pub const TYPE_HEADER: usize = 10;

/// A constant's first unit. The others are a distance, an argument and an index, or an argument.
pub const IN_STATIC: u16 = 0;

pub const FORWARDED: u16 = 1;

pub const CONST_PARAMETER: u16 = 2;

// An operand is four times an index, plus one of these.
pub const ARGUMENT: u16 = 0;

/// It counts the words below the table's address. So a function's slot `i` has the index `1 + i`,
/// even in a plain one.
pub const SLOT: u16 = 1;

pub const REGISTER: u16 = 2;

/// The index is `scalar_index`, or `FIRST_CONSTANT` plus how many whole words of the recipe come
/// before the distance to a type's recipe.
pub const CONSTANT: u16 = 3;

pub const REGISTERS: usize = 32;

pub const FIRST_CONSTANT: usize = 32;

/// A step is `opcode + 16 * count`, a destination, `a`, `b` and `count` items. A destination is a slot
/// or a register. A slot gets one value, but a register can be used again. Unused units are 0.
///
/// A type or an impl has only the steps up to `ARGUMENT_OF`.
pub mod step {
    /// This one is a single unit.
    pub const END: u16 = 0;

    /// The type, witness or descriptor for the recipe at a distance, which takes `a`, `b` and two
    /// items. The other items are its arguments.
    pub const APPLY: u16 = 1;

    /// The witness `a`, with the items as more arguments.
    pub const APPLY_WITNESS: u16 = 2;

    /// The type with the head `a`, and the items as its arguments.
    pub const BUILT_IN: u16 = 3;

    /// The const whose number is the four items.
    pub const NUMBER: u16 = 4;

    /// Part `b` of the witness `a`.
    pub const PART: u16 = 5;

    /// Argument `b` of the table `a`, which is how a scope reaches its function's.
    pub const ARGUMENT_OF: u16 = 6;

    /// The descriptor for method `b` of the witness `a`, with the items as more arguments.
    pub const METHOD: u16 = 7;

    /// The address of constant `b` of the witness `a`.
    pub const CONSTANT: u16 = 8;

    /// The vtable of the witness `a`.
    pub const VTABLE: u16 = 9;

    /// Lays out each item, and aborts if one has no layout. It has no destination.
    pub const LAY_OUT: u16 = 10;

    /// The items are a path of fields in the type `a`, each as a variant and a number. An array's
    /// fields are its elements. This lays out `a`, and gives the path's offset, or 0 if it can't.
    pub const OFFSET: u16 = 12;

    /// The same, but it gives the laid-out type at the path's end. If it can't, it gives `a` if that is a
    /// constant, and otherwise a table whose `INFO` is zero.
    pub const FIELD_TYPE: u16 = 13;

    /// Like `APPLY` for a function, but its arguments follow a distance to other code, which the
    /// descriptor gets if it is new.
    pub const APPLY_WITH_CODE: u16 = 14;
}

/// A scalar's place among the runtime's tables.
pub fn scalar_index(ty: Ty) -> u16
    requires { is_some (scalar_number ty) ≡ true }
    ensures { scalar_number ty ≡ some result }
{
    match ty {
        Ty::Unit => 0,
        Ty::Bool => 1,
        Ty::RawPointer => 2,
        Ty::NonNull => 3,
        Ty::Int(IntTy::U8) => 4,
        Ty::Int(IntTy::U16) => 5,
        Ty::Int(IntTy::U32) => 6,
        Ty::Int(IntTy::U64) | Ty::Usize => 7,
        Ty::Int(IntTy::I8) => 8,
        Ty::Int(IntTy::I16) => 9,
        Ty::Int(IntTy::I32) => 10,
        Ty::Int(IntTy::I64) | Ty::Isize => 11,
        Ty::Float(Format::Binary32) => 12,
        Ty::Float(Format::Binary64) => 13,
        Ty::MaybeNan(Format::Binary32) => 14,
        Ty::MaybeNan(Format::Binary64) => 15,
        Ty::Int(IntTy::U128) => 16,
        Ty::Int(IntTy::I128) => 17,
        Ty::Term(_) => unreachable!(),
    }
}

/// The numbers of the routines that compiled code calls.
pub mod routine {
    pub const START: u8 = 0;

    pub const METHOD: u8 = 1;

    pub const CONSTANT: u8 = 2;

    pub const ENTER_SCOPE: u8 = 3;

    pub const READ_VARIANT: u8 = 254;

    pub const WRITE_TAG: u8 = 255;
}
