#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that each limit on the compiler's work can be raised, that its error names its option, and
# that raising it further changes nothing. It runs no code that the compiler emits.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/src/lib.rt")
logic=(--logic-hashes "$(realpath -s "$LOGIC_HASHES")")
work=$1
shift
while (($#)); do
    logic+=(--logic "$1=$(realpath -s "$2")")
    shift 2
done
mkdir -p "$work"
cd "$work"
"$rattle" interface --crate-name core --library-crates core --output core.rti --codegen-output core.rtc "$core"
"$rattle" mir --crate-name core --library-crates core --output core.rtm "$core"
"$rattle" logic --crate-name app --threads 8 --output logic "${logic[@]}"
logic+=(--checked-logic logic)

# each COUNT TEXT, which names This number and the Last one
each() { seq "$1" | awk -v text="$2" '{ it = text; gsub(/This/, $1, it); gsub(/Last/, $1 - 1, it); print it }'; }

# These take OUTPUT OPTION...
crate=app
mir() {
    "$rattle" mir --crate-name "$crate" --output "$@" --interface core.rti --codegen-interface core.rtc app.rt
}
theorem() {
    "$rattle" contracts --crate-name app --threads 8 --output contracts "${@:2}" "${logic[@]}" app.rt &&
        "$rattle" theorem --crate-name app --threads 8 --output "$@" "${logic[@]}" --contracts contracts app.rt
}
interpret() {
    mir app.rtm "${@:2}" && "$rattle" interpret --crate-name "$crate" --output "$@" core.rtm app.rtm &&
        grep -qx 'returned 7' "$1" || { cat "$1" >&2; return 1; }
}

# refuses STEP NAMED OPTION...
refuses() {
    ! "$1" refused "${@:3}" 2> errors && grep -qF -- "\`$2\`" errors ||
        { echo "$1 ${*:3} should name $2"; cut -c -200 errors; exit 1; }
}

# needs STEP OPTION ENOUGH OPTION...: the crate on the input needs more than the default.
needs() {
    cat > app.rt
    refuses "$1" "$2" "${@:4}"
    refuses "$1" "$2" "${@:4}" "$2" 0
    "$1" enough "${@:4}" "$2" "$3"
    "$1" most "${@:4}" "$2" 4294967295
    cmp enough most
}

needs mir --max-macro-depth 201 << END
macro_rules! m0 { () => { 7 }; }
$(each 200 'macro_rules! mThis { () => { mLast!() }; }')
fn seven() -> u8 { m200!() }
END
refuses mir --max-macro-depth --max-macro-depth 200

# Each round of expansion defines the macro for the next.
needs mir --max-macro-depth 200 << END
macro_rules! m0 { (\$name:ident) => { macro_rules! \$name { (\$next:ident) => { m0!(\$next); }; } }; }
$(each 200 'mLast!(mThis);' | tac)
END

needs mir --max-macro-steps 20000000 << END
macro_rules! double {
    ([] \$(\$it:tt)*) => { 7 };
    ([x \$(\$left:tt)*] \$(\$it:tt)*) => { double!([\$(\$left)*] \$(\$it)* \$(\$it)*) };
}
fn seven() -> u8 { double!([$(each 20 x)] a) }
END

needs mir --max-expanded-bytes 2000000000 << END
macro_rules! nothing { () => {}; }
$(seq 270000 | sed 's/.*/nothing!();/')
END

# The default allocator is expanded last, and counts too.
echo '#[macro_export] macro_rules! default_allocator { () => {}; }' > std.rt
"$rattle" interface --crate-name std --library-crates core,std --output std.rti --codegen-output std.rtc \
    --interface core.rti --codegen-interface core.rtc std.rt
echo 'fn main() {}' > app.rt
refuses mir --max-expanded-bytes --interface std.rti --codegen-interface std.rtc --max-expanded-bytes 0

supertraits="trait T0 { fn seven(&self) -> u8; } $(each 1100 'pub trait TThis: TLast {}')"
needs mir --max-implied-bounds 1101 << END
$supertraits
fn seven<T: T1100>(it: &T) -> u8 { it.seven() }
END

# Only the crate that has the trait needs the option.
echo "pub $supertraits" > below.rt
"$rattle" interface --crate-name below --output below.rti --codegen-output below.rtc --interface core.rti \
    --codegen-interface core.rtc --max-implied-bounds 1101 below.rt
echo 'use below::{T0, T1100}; fn seven<T: T1100>(it: &T) -> u8 { it.seven() }' > app.rt
mir above --interface below.rti --codegen-interface below.rtc --max-implied-bounds 0

# The bounds of associated types count only in a contract. antt can't check one past the default.
cat > app.rt << END
pub trait T0 {}
$(each 2 'pub trait TThis { type A: TLast; type B: TLast; }')
pub fn bounded<T: T2>() {}
END
refuses theorem --max-implied-bounds --max-implied-bounds 6
theorem enough --max-implied-bounds 7
theorem most
cmp enough most

# They also count in another crate's impl, whose lifetime a contract names.
cat app.rt - > below.rt << END
pub trait Lend { fn lend(&self) -> &u8; }
pub struct Over<T>(T, u8);
impl<T: T2> Lend for Over<T> { fn lend(&self) -> &u8 { &self.1 } }
impl T0 for u8 {}
$(each 2 'impl TThis for u8 { type A = u8; type B = u8; }')
pub trait Has { type Lender: Lend; }
END
"$rattle" interface --crate-name below --output below.rti --codegen-output below.rtc below.rt
"$rattle" contracts --crate-name below --threads 8 --output below.contracts "${logic[@]}" below.rt
below=(--interface below.rti --codegen-interface below.rtc --contracts below.contracts)
echo 'pub struct Own; impl below::Has for Own { type Lender = below::Over<u8>; }' > app.rt
refuses theorem --max-implied-bounds --max-implied-bounds 6 "${below[@]}"
theorem enough --max-implied-bounds 7 "${below[@]}"

# So do the impls that a body passes on, and those that an inherited total default rests on.
cat > app.rt << END
pub trait Has {}
pub struct Over<T>(T);
impl Has for u8 {}
impl<T: Has> Has for Over<T> {}
pub fn take<T: Has>() {}
pub fn pass() { take::<Over<Over<Over<u8>>>>() }
END
refuses theorem --max-implied-bounds --max-implied-bounds 3
theorem enough --max-implied-bounds 4
theorem most
cmp enough most

cat > app.rt << END
#![total]
pub trait Below { fn below(&self) -> u8; }
pub trait Above: Below { fn above(&self) -> u8 { self.below() } }
pub struct Over<T>(T);
impl Below for u8 { fn below(&self) -> u8 { 7 } }
impl<T: Below> Below for Over<T> { fn below(&self) -> u8 { 7 } }
impl Above for Over<Over<u8>> {}
END
refuses theorem --max-implied-bounds --max-implied-bounds 3
theorem enough --max-implied-bounds 4
theorem most
cmp enough most

needs mir --max-nested-solvers 20 << END
trait Has { type Part; }
trait More: Has {}
struct Over<T>(T);
impl<T: More<Part = u8>> Has for Over<T> { type Part = u8; }
impl Has for u8 { type Part = u8; }
impl More for u8 {}
type L0 = u8;
$(each 20 'type LThis = Over<LLast>; impl More for LThis {}')
END

# Two impls of each trait fit one type, and each rests on the trait below.
needs mir --max-nested-screenings 4 << END
pub struct Pair<A, B>(pub A, pub B);
pub trait T0 {}
pub type No0 = u8;
$(each 3 'pub trait TThis {} pub type NoThis = Pair<NoLast, NoLast>;
    impl<A: TLast> TThis for Pair<A, NoLast> {} impl<B: TLast> TThis for Pair<NoLast, B> {}' | xargs)
pub trait Seven { fn seven(&self) -> u8 { 7 } }
impl<A: T3> Seven for (A, u8) {}
impl<B: Copy> Seven for (No3, B) {}
END
refuses mir --max-nested-screenings --max-nested-screenings 3

# A crate that chooses between such impls needs the option too.
mv app.rt below.rt
"$rattle" interface --crate-name below --output below.rti --codegen-output below.rtc --interface core.rti \
    --codegen-interface core.rtc --max-nested-screenings 4 below.rt
needs mir --max-nested-screenings 4 --interface below.rti --codegen-interface below.rtc << END
use below::Seven;
fn seven(it: &(below::No3, u8)) -> u8 { it.seven() }
END

echo 'struct Needs<T: below::Seven>(T); struct Has<T: Copy>(T);
impl Has<u8> { fn take(_it: &Needs<(below::No3, u8)>) {} }' > app.rt
refuses mir --max-nested-screenings --interface below.rti --codegen-interface below.rtc

# A constant's borrow lasts forever only if no part of the value has a cell. Each type counts once.
cat > app.rt << END
trait Base {} trait Sub: Base {} impl Base for u8 {} impl Sub for u8 {}
struct Own<U: Base>(U);
struct S0<T, U: Sub>(T, Own<U>);
$(each 24 'struct SThis<T, U: Sub>(Option<SLast<[T; 0], U>>, Option<SLast<[T; 0], U>>);')
struct Wide($(each 2000 '[u8; This],' | xargs) Option<S24<u8, u8>>);
const fn all() -> Option<Wide> { None }
const ALL: &Option<Wide> = &all();
END
mir enough
sed -i 's/0], U>>);/1], U>>);/' app.rt
refuses mir --search-depth

# Reading a constant stays fast with arrays of many lengths.
cat > app.rt << END
$(each 500 'struct CThis(u8);')
struct C($(each 500 'CThis,' | xargs));
struct B($(each 1000 'Option<[C; This]>,' | xargs));
struct A($(each 1000 'Option<[B; This]>,' | xargs));
const NONE: Option<A> = None;
fn none() -> &'static Option<A> { &NONE }
END
(ulimit -t 10 && mir enough)

needs mir --max-guarded-alternatives 301 << END
fn pick(pair: (u16, u8)) -> u8 { match pair { $(each 300 '(This, x) |') (0, x) if x > 0 => x, _ => 0 } }
END

needs mir --max-foreign-types 1000000 << END
#[repr(C)] struct S0<T>(T);
$(each 15 '#[repr(C)] struct SThis<T>(SLast<T>, SLast<T>);')
unsafe extern "C" { fn take(it: S15<u8>); }
END

copies=$(each 15 'it,' | xargs)
needs mir --max-copied-static-bytes 1000000000 << END
static COPIES: u8 = { let it = (1u8, 2u8); $(each 6 "let it = [it, $copies];") 7 };
END

count='const fn count(to: u64) -> u8 { let mut n = 0; while n < to { n += 1; } 7 }'
needs mir --max-constant-steps 100000000 <<< "$count static SEVEN: u8 = count(2000000);"
needs interpret --max-interpreted-steps 1000000000 <<< "$count fn main() -> u8 { count(20000000) }"

echo "static SIZE: usize = core::mem::size_of::<$(each 200 '[') u8 $(each 200 '; 1]')>();" > app.rt
refuses mir --max-type-depth

# in_both OPTION ENOUGH: the input has a const fn, which a constant or main calls.
in_both() {
    local seven
    seven=$(cat)
    needs mir "$@" <<< "$seven static SEVEN: u8 = seven();"
    needs interpret "$@" <<< "$seven fn main() -> u8 { seven() }"
}

in_both --max-interpreted-call-depth 200000 << END
const fn down(left: u64) -> u8 { if left == 0 { 7 } else { down(left - 1) } }
const fn seven() -> u8 { down(150000) }
END

in_both --max-interpreted-elements 20000000 <<< 'const fn seven() -> u8 { let mut all = [0; 17000000]; all[0] = 7; all[0] }'

# It could go on after it is refused the block.
crate=os in_both --max-interpreted-block-bytes 2147483648 --library-crates os << END
#[intrinsic = "map_pages"]
fn map_pages(size: usize) -> *mut u8;
#[intrinsic = "addr"]
fn addr<T>(pointer: *const T) -> usize;
const fn seven() -> u8 { if addr(map_pages(1 << 31)) == 0 { 0 } else { 7 } }
END
