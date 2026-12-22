// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

//! Each function has the one error that its comment names.

#[derive(Clone, Copy)]
struct Point { x: u8 }

trait Area { fn area(&self); }

impl Area for Point { fn area(&self) {} }

fn measure<T: Area>(_it: &T) {}

// MismatchedTypes
fn case_0(x: u8) -> u64 { x }

// MismatchedTypes
fn case_1(x: &u8) -> &mut u8 { x }

// MismatchedTypes
fn case_2(x: bool) -> u8 { if x { 1 } }

// MismatchedTypes
fn case_3(x: Option<u8>) -> u8 { x? }

// MismatchedTypes
fn case_4(x: Option<u8>) { let Some(_) = x else {}; }

// AnnotationNeeded
fn case_5() { let _x = None; }

// UnsatisfiedBound
fn case_6() { measure(&1u8) }

// LiteralOutOfRange
fn case_7() -> u8 { 256 }

// LiteralOutOfRange
fn case_8() -> f32 { 1e39 }

// WrongOperand
fn case_9(x: u8) -> u8 { -x }

// WrongOperand
fn case_10(x: f64) -> f64 { !x }

// InvalidCast
fn case_11(x: u8) -> bool { x as bool }

// NotAPlace
fn case_12() { 1 = 2; }

// CannotDereference
fn case_13(x: u8) -> u8 { *x }

// CannotIndex
fn case_14(x: u8) -> u8 { x[0] }

// NotCallable
fn case_15(x: u8) { x() }

// WrongArgumentCount
fn case_16() { measure::<Point>() }

// NoSuchMethod
fn case_17(x: u8) { x.area() }

// NoSuchField
fn case_18(x: Point) -> u8 { x.z }

// MissingFields
fn case_19() -> Point { Point {} }

// RepeatedField
fn case_20() -> Point { Point { x: 1, x: 2 } }

// InconsistentBindings
fn case_21(x: Option<u8>) { let (Some(_y) | None) = x; }

// RepeatedBinding
fn case_22() { let (_x, _x) = (1, 2); }

// OutsideLoop
fn case_23() { loop { let _f = || break; } }

// BreakWithValue
fn case_24() { while true { break 1; } }

// AwaitOutsideAsync
fn case_25() { async {}.await }

// NeedsUnsafe
fn case_26(x: *const u8) -> u8 { *x }

// Unresolved
fn forged() -> core::ptr::NonNull<u8> { core::ptr::NonNull {} }

// Unresolved
fn opened(pointer: core::ptr::NonNull<u8>) { let core::ptr::NonNull {} = pointer; }

// Unresolved
fn forged_nan() -> core::num::MaybeNan<f64> { core::num::MaybeNan::<f64> }

// MismatchedTypes
fn whole_nan() -> core::num::MaybeNan<f64> { 1 }

// MismatchedTypes
fn suffixed_nan() -> core::num::MaybeNan<f64> { 1.0f64 }

// MismatchedTypes
fn inferred_nan() -> core::num::MaybeNan<f64> { let x = 1.0; x }

// LiteralOutOfRange
fn infinite_nan() -> core::num::MaybeNan<f32> { 1e39 }

// UnsatisfiedBound
fn case_27(x: &mut u8) { let _both = [x; 2]; }

// MismatchedTypes
fn case_28(x: *const !) -> u8 { unsafe { let _ = *x; } }

mod hidden { pub struct Secret(u8); }

// Unresolved
fn case_31(secret: &hidden::Secret) { let hidden::Secret(..) = secret; }

// NotAPlace
fn case_32(mut point: Point) { (point as Point) = point; }

impl Area for () { fn area(&self) {} }

fn weigh<T: Area + Copy>(_it: T) {}

// UnsatisfiedBound
fn case_33() { weigh(return); }

// NoSuchField
async fn field_of_future() -> u8 { field_of_future().x }

trait Holds<A: Area, B> {
    // UnsatisfiedBound
    fn case_34(&self, b: &B) { measure(b) }
}

trait Unmet {}
struct NeedsUnmet<U: Unmet>(U);

// UnsatisfiedBound
fn unmet_by_a_written_type() { let _x: Option<NeedsUnmet<u8>> = None; }

// InvalidCast
fn pointer_to_float(p: *const u8) -> f32 { p as f32 }

trait Lends {}

impl<'a, 'b> core::ops::DerefUnsized<'a> for &'b dyn Lends {
    type Ref = &'b dyn Lends;
    fn deref(&'a self) -> &'b dyn Lends { *self }
}

// NotCallable
fn lends_itself(it: &dyn Lends) { it() }

// Each call doubles the first variable's type, and the goals that it is `Drop`.
fn tie<T: Drop>(_pair: *const (T, T), _part: *const T) {}
fn any_pointer<T>() -> *const T { loop {} }

// MismatchedTypes
fn doubles_late() {
    let a0 = any_pointer(); let a1 = any_pointer(); let a2 = any_pointer(); let a3 = any_pointer(); let a4 = any_pointer(); let a5 = any_pointer(); let a6 = any_pointer(); let a7 = any_pointer(); let a8 = any_pointer(); let a9 = any_pointer(); let a10 = any_pointer(); let a11 = any_pointer(); let a12 = any_pointer(); let a13 = any_pointer(); let a14 = any_pointer(); let a15 = any_pointer(); let a16 = any_pointer(); let a17 = any_pointer(); let a18 = any_pointer(); let a19 = any_pointer(); let a20 = any_pointer(); let a21 = any_pointer(); let a22 = any_pointer(); let a23 = any_pointer(); let a24 = any_pointer(); let a25 = any_pointer(); let a26 = any_pointer(); let a27 = any_pointer(); let a28 = any_pointer(); let a29 = any_pointer(); let a30 = any_pointer(); let a31 = any_pointer();
    let _byte: u8 = a0;
    tie(a0, a1); tie(a1, a2); tie(a2, a3); tie(a3, a4); tie(a4, a5); tie(a5, a6); tie(a6, a7); tie(a7, a8); tie(a8, a9); tie(a9, a10); tie(a10, a11); tie(a11, a12); tie(a12, a13); tie(a13, a14); tie(a14, a15); tie(a15, a16); tie(a16, a17); tie(a17, a18); tie(a18, a19); tie(a19, a20); tie(a20, a21); tie(a21, a22); tie(a22, a23); tie(a23, a24); tie(a24, a25); tie(a25, a26); tie(a26, a27); tie(a27, a28); tie(a28, a29); tie(a29, a30); tie(a30, a31);
}
