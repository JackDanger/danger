// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each of these would check if an impl were taken to hold at every lifetime.

struct Token<'a>(*mut &'a u8);

impl Copy for Token<'static> {}

impl Clone for Token<'static> {
    fn clone(&self) -> Self {
        loop {}
    }
}

#[derive(Clone, Copy)]
struct Derived<'a>(Token<'a>);

struct Written<'a>(Option<Token<'a>>);

impl Copy for Written<'_> {}

impl Clone for Written<'_> {
    fn clone(&self) -> Self {
        loop {}
    }
}

#[derive(Drop)]
struct Dropped<'a>(Token<'a>);

fn lose(token: Token<'_>) {}

trait Lasts<'a> {}

impl<'a> Lasts<'a> for Token<'a> {}

struct Sendable<T>(*mut T);

unsafe impl<T: Lasts<'static>> Send for Sendable<T> {}

struct Sent<'a>(Sendable<Token<'a>>);

fn send<T: Send>(value: &T) {}

fn send_short(sent: &Sent<'_>) {
    send(sent);
}

// No type in this call has a lifetime, but the impl's bound does.
fn send_generic<'a, T: Lasts<'a>>(sendable: &Sendable<T>) {
    send(sendable);
}

trait Gives {
    type Out;
}

impl<'a> Gives for Token<'a> {
    type Out = &'a u8;
}

struct Tied<T, U>(*mut (T, U));

impl<U, T: Gives<Out = U>> Copy for Tied<T, U> {}

impl<U, T: Gives<Out = U>> Clone for Tied<T, U> {
    fn clone(&self) -> Self {
        loop {}
    }
}

#[derive(Clone, Copy)]
struct Untied<'a, 'b>(Tied<Token<'a>, &'b u8>);

// These are fine.

#[derive(Clone, Copy)]
struct Forever(Token<'static>);

fn lose_forever(token: Token<'static>, forever: Forever) {}
