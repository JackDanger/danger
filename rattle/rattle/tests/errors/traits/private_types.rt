// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

struct Private;

trait Own {
    type Out;
}

pub struct Public<T>(T);

pub trait Gives {
    type Out;
}

pub trait Lends {
    type Out<'a>;
}

// These are accepted, since each header is private too.

impl Gives for Public<Private> {
    type Out = Private;
}

impl Own for u8 {
    type Out = Private;
}

// These aren't.

impl Gives for u8 {
    type Out = Public<Private>;
}

impl Lends for u8 {
    type Out<'a> = &'a Private;
}
