// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A wrapper has a marker only if it meets all that its field's impl asks.

trait Gives {
    type Out;
}

impl Gives for bool {
    type Out = *mut u8;
}

struct Given<T: Gives>(T::Out);

unsafe impl<T: Gives<Out = u8>> Send for Given<T> {}

struct ByBinding(Given<bool>);

trait Lends<'a> {
    type Out;
}

impl Lends<'static> for bool {
    type Out = *mut u8;
}

struct Lent<'a, T: Lends<'a, Out = *mut u8>>(*mut &'a T);

unsafe impl<'a, T: for<'b> Lends<'b, Out = *mut u8>> Send for Lent<'a, T> {}

struct ByBinder(Lent<'static, bool>);

fn send<T: Send>(value: &T) {}

fn by_binding(value: &ByBinding) {
    send(value);
}

fn by_binder(value: &ByBinder) {
    send(value);
}

// This one is fine, since the type has the binding too.
struct Named<T: Gives<Out = U>, U>(*mut (T, U));

unsafe impl<T: Gives<Out = U>, U> Send for Named<T, U> {}

struct ByOwnBinding(Named<bool, *mut u8>);

fn by_own_binding(value: &ByOwnBinding) {
    send(value);
}

// A static's type has to be `Sync` at the lifetimes that it writes.
struct Pointer<T>(*mut T);

unsafe impl Sync for Pointer<fn(&'static u8)> {}

static GENERAL: Option<Pointer<for<'a> fn(&'a u8)>> = None;

static FINE: Option<Pointer<fn(&'static u8)>> = None;

// An associated type has the markers that it is declared with, and no others.
trait Keys {
    type Sent: Send;
    type Plain;
}

trait MoreKeys: Keys {
    type Own;
}

impl Keys for u8 {
    type Sent = u8;
    type Plain = *mut u8;
}

impl MoreKeys for u8 {
    type Own = *mut u8;
}

struct HoldsSent<K: MoreKeys>(K::Sent);
struct HoldsPlain<K: MoreKeys>(K::Plain);
struct HoldsOwn<K: MoreKeys>(K::Own);

struct BySent(HoldsSent<u8>);
struct ByPlain(HoldsPlain<u8>);
struct ByOwn(HoldsOwn<u8>);

fn by_associated_types(fine: &BySent, plain: &ByPlain, own: &ByOwn) {
    send(fine);
    send(plain);
    send(own);
}
