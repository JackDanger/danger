// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `#[derive(Pack)]`. A struct is its fields in order, and an enum has its variant's number first.
//!
//! An enum can have 40 variants of 5 fields each. Its functions end with a call of `identity`, which
//! joins the arms of the `match` so that their proof has one goal.

macro_rules! Pack {
    derive() ($(#[$attribute:meta])* pub struct $name:ident $(<$life:lifetime>)? {
        $($(#[$doc:meta])* pub $field:ident: $ty:ty,)+
    }) => {
        impl<'a> $crate::pack::Pack<'a> for $name $(<$life>)? {
            #[inline(always)]
            fn write(&self, out: &mut $crate::bytes::Writer) {
                $($crate::pack::Pack::write(&self.$field, out);)+
            }

            #[inline(always)]
            fn read(input: &mut $crate::bytes::Reader<'a>) -> Self {
                $name { $($field: $crate::pack::Pack::read(input)),+ }
            }

            #[inline(always)]
            fn check(
                input: &mut $crate::bytes::Reader<'a>,
                pending: &mut $crate::pending::Pending<'a>,
            ) -> bool {
                let so_far = true;
                $(let so_far = $crate::pack::check_after::<$ty>(so_far, input, pending);)+
                so_far
            }
        }
    };
    derive() ($(#[$attribute:meta])* pub enum $name:ident $(<$life:lifetime>)? {
        $($(#[$doc:meta])* $variant:ident $(($($ty:ty),+))?,)+
    }) => {
        $crate::derive::pack_enum! {
            [$name $($life)?]
            [0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23
             24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39]
            []
            $($variant ($($($ty,)+)?))+
        }
    };
}

/// Gives each variant the next number and names its fields, and then writes the impl.
macro_rules! pack_enum {
    ($item:tt [$tag:tt $($tags:tt)*] [$($done:tt)*]
        $variant:ident ($($a:ty, $($b:ty, $($c:ty, $($d:ty, $($e:ty,)?)?)?)?)?) $($rest:tt)*
    ) => {
        $crate::derive::pack_enum! {
            $item
            [$($tags)*]
            [$($done)* [$tag $variant $((a $a, $(b $b, $(c $c, $(d $d, $(e $e,)?)?)?)?))?]]
            $($rest)*
        }
    };
    ([$name:ident $($life:lifetime)?] $unused:tt
        [$([$tag:tt $variant:ident $(($($field:ident $ty:ty,)+))?])+]
    ) => {
        impl<'a> $crate::pack::Pack<'a> for $name $(<$life>)? {
            #[inline(always)]
            fn write(&self, out: &mut $crate::bytes::Writer) {
                match self {
                    $($name::$variant $(($($field),+))? => {
                        out.write_byte($tag);
                        $($($crate::pack::Pack::write($field, out);)+)?
                    })+
                }
                std::convert::identity(())
            }

            #[inline(always)]
            fn read(input: &mut $crate::bytes::Reader<'a>) -> Self {
                let value = match input.read_byte() {
                    $($tag => $name::$variant $(($(<$ty as $crate::pack::Pack<'a>>::read(input)),+))?,)+
                    _ => unreachable!(),
                };
                std::convert::identity(value)
            }

            #[inline(always)]
            fn check(
                input: &mut $crate::bytes::Reader<'a>,
                pending: &mut $crate::pending::Pending<'a>,
            ) -> bool {
                let Some(tag) = input.take_byte() else {
                    return false;
                };
                let is_accepted = match tag {
                    $($tag => {
                        let so_far = true;
                        $($(let so_far = $crate::pack::check_after::<$ty>(so_far, input, pending);)+)?
                        so_far
                    })+
                    _ => false,
                };
                std::convert::identity(is_accepted)
            }
        }
    };
}

pub(crate) use Pack;
pub(crate) use pack_enum;
