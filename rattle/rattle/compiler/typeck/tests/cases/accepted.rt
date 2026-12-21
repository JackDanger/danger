// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every function here type checks.

#[derive(Clone, Copy)]
struct Point { x: u8, pub y: u64 }

#[derive(Clone, Copy)]
struct Pair(u8, pub bool);

#[derive(Clone, Copy)]
enum Shape { Empty, Circle(u8), Square { side: u8 } }

trait Area { fn area(&self) -> u8; }

trait Grow { fn grow(&mut self); }

trait Source { type Item; fn next(&self) -> Self::Item; }

trait Large { fn size(self) -> u64; }

trait Small { fn size(&self) -> u8; }

impl Area for Point { fn area(&self) -> u8 { self.x } }

impl Grow for Point { fn grow(&mut self) { self.x += 1; } }

impl Source for Point { type Item = u64; fn next(&self) -> u64 { self.y } }

impl Large for Point { fn size(self) -> u64 { 0 } }

impl Small for Point { fn size(&self) -> u8 { 0 } }

const LIMIT: u8 = 9;

fn apply<F: FnOnce(&Point) -> R, R>(f: F, point: Point) -> R { f(&point) }

fn first<S: Source>(source: &S) -> S::Item { source.next() }

fn same<T>(value: T) -> T { value }

fn bump(value: &mut u8) -> &mut u8 { value }

fn literals_are_inferred_later() -> u64 { let small = 1; let wide = small + 5000000000; wide }

fn floats(x: f32) -> f32 { let half = 0.5; -half * x + 1e-3 }

fn casts(x: u8) -> i64 { x as i64 + 5000000000 as i64 + true as i64 + (1u64 << x) as i64 }

fn associated_types(point: Point) -> u64 { first(&point) + 1 }

fn receivers_choose(point: Point, lent: &Point) -> (u64, u8) { (point.size(), lent.size()) }

fn closures_learn_from_bounds(point: Point) -> u8 { apply(|p| p.x + p.area(), point) }

fn closures_are_called(x: u8) -> u8 { let add = |y| x + y; let lent = &add; lent(add(1)) }

fn pointers_to_functions(mut x: u8) -> u8 { let f: fn(&mut u8) -> &mut u8 = bump; let g = same::<u8>; g(*f(&mut x)) }

fn derefs(boxed: &Box<Box<Point>>) -> u8 { let point: &Point = boxed; point.x + boxed.x + boxed.area() }

fn slices(mut array: [u8; 4]) -> u8 {
    let all: &mut [u8] = &mut array;
    all[0] = 1;
    let seen: &[u8] = all;
    seen[seen.len() - 1] + array.split_at(1).0[0]
}

fn objects(mut point: Point) -> u8 {
    let changing: &mut dyn Grow = &mut point;
    changing.grow();
    let seen: &dyn Area = &point;
    seen.area()
}

fn binding_modes(shape: &mut Shape, pair: &(Pair, u8)) -> u8 {
    let (Pair(a, _), ..) = pair;
    match shape {
        Shape::Circle(n) | Shape::Square { side: n } if *n > *a => { *n = 0; 1 }
        Shape::Circle(0 | 2..=4 | LIMIT) => 2,
        Shape::Empty => return 3,
        _ => 4,
    }
}

fn questions(a: Option<u8>, b: Result<u8, bool>) -> Result<Option<u8>, bool> {
    let add = |x: u8| Some(a? + x);
    Ok(add(b?))
}

fn jumps(shape: Shape) -> u8 {
    let Shape::Circle(radius) = shape else { return 0 };
    let found = 'search: loop { while radius > 1 { break 'search radius; } };
    if found > 2 { return 1 } else { loop {} };
}

fn raw(value: &mut u8) -> u8 { let pointer: *mut u8 = value; let constant: *const u8 = pointer; unsafe { *constant } }

fn measure(f: &dyn Fn(&Point) -> u8, point: Point) -> u8 { f(&point) }

fn closures_learn_from_dyn(point: Point) -> u8 { measure(&|p| p.x, point) }

fn set(place: &mut u8, value: u8) { *place = value; }

fn reborrows_have_two_phases(place: &mut u8) { set(place, *place) }

fn closures_take_any_lifetime(mut x: u8) -> u8 { let read = |r: &u8| *r; x = read(&x); x += 1; read(&x) }

// Each result's type shows which method was chosen.

trait Choice { type Chosen; fn choose(self) -> Self::Chosen; }

impl Choice for &Point { type Chosen = u8; fn choose(self) -> u8 { 0 } }

impl Choice for &Pair { type Chosen = u8; fn choose(self) -> u8 { 0 } }

impl Choice for &[u8] { type Chosen = u8; fn choose(self) -> u8 { 0 } }

impl Choice for &mut [u8] { type Chosen = u16; fn choose(self) -> u16 { 0 } }

impl Point { fn choose(&self) -> bool { true } }

impl Pair { fn choose(&mut self) -> bool { true } }

fn inherent_methods_come_first(point: &Point) -> bool { point.choose() }

fn shared_borrows_come_first(pair: Pair) -> u8 { pair.choose() }

fn slices_are_taken_as_they_are(bytes: &mut [u8]) -> u16 { bytes.choose() }

fn an_impl_needs_its_bounds(x: &mut u8) -> u8 { x.clone() }

fn slices_coerce_through_references<'a>(bytes: &&'a [u8]) -> &'a [u8] { bytes }

trait Produce { type Made: Copy; fn produce(&self) -> Self::Made; }

trait Refine: Produce {}

trait Conditions<A: Refine, B> where B: Copy, A::Made: Produce<Made = u8> {
    fn by_method(&self, a: &A) -> A::Made { a.produce() }

    fn by_path(&self, a: &A) -> u8 { A::produce(a).produce() }

    fn by_copy(&self, b: &B) -> [B; 2] { [*b; 2] }
}

trait OnlyU16 {}
impl OnlyU16 for u16 {}
struct Bounded<U: OnlyU16>(U);

trait Width { type Of; }
impl Width for u16 { type Of = bool; }
impl Width for i32 { type Of = u8; }
fn width<T: Width>(_: &T) -> Option<T::Of> { None }

fn decided_by_a_structs_bound() -> Option<bool> { let n = 0; let _b = Bounded(n); width(&n) }

fn pointer_to_address(p: *const u8) -> usize { p as usize }

fn same_u16<T: OnlyU16>(x: &T) -> &T { x }
fn expected_type_decides_a_parameter(b: &Box<u16>) -> &u16 { same_u16(b) }

// An earlier branch's type decides nothing in a later one.
trait OnlyUnique {}
impl OnlyUnique for &mut u8 {}
fn only_unique<T: OnlyUnique>(x: T) -> T { x }
fn passes_on<T>(x: T) -> T { x }
fn later_branches(flag: bool, shared: &u8, unique: &mut u8) {
    let _a = if flag { shared } else { only_unique(&mut *unique) };
    let _b = match flag { true => shared, false => only_unique(&mut *unique) };
    let _c = passes_on(if flag { shared } else { only_unique(&mut *unique) });
}

// The expected type doesn't decide what only a receiver has, but it does pass through an associated
// type and through `&`.
trait OnlyTwice {}
impl OnlyTwice for &&u8 {}
struct Fallback<T>(Option<T>);
impl<T: OnlyTwice> Fallback<T> { fn or<F: FnOnce() -> T>(self, f: F) -> T { f() } }
fn not_by_a_receiver(twice: &&u8) { let _r: &u8 = Fallback(None).or(|| twice); }
trait Takes { type Taken; fn take(self, x: Self::Taken); }
impl<'a> Takes for &'a u16 { type Taken = &'a u16; fn take(self, _x: &'a u16) {} }
fn by_an_associated_type(a: &u16, b: &Box<u16>) { a.take(same_u16(b)); }
trait OnlyOnce {}
impl OnlyOnce for &u8 {}
struct Passer;
impl Passer { fn pass<T: OnlyOnce>(&self, x: T) -> T { x } }
fn behind_a_borrow(passer: &Passer, twice: &&u8) {
    let _a: &&u8 = &passer.pass(twice);
    let _b: &&u8 = &{ passer.pass(twice) };
}

// A later element weakens the earlier ones, as a later branch does.
fn weakened_elements(slice: &[u8], unique: &mut u8) {
    let _slices = [&[1], slice, &[2, 3]];
    let _shared = [unique, &1];
}

// Each level of a projection is worked out once.
trait Next { type N: Next; }
fn far_along<X: Next>(_x: &<<<<<<<<<<<<<<<<<<<<<<<<X as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N as Next>::N) {}

// A path passes over an inherent member whose impl's bound fails.
struct Wrapper<T>(T);
struct Uncopied;
impl<T: Copy> Wrapper<T> { fn which() -> u8 { 1 } }
trait Which { fn which() -> bool; }
impl<T> Which for Wrapper<T> { fn which() -> bool { true } }
fn past_a_failed_impl() -> (u8, bool) { (Wrapper::<u8>::which(), Wrapper::<Uncopied>::which()) }
