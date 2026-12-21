// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program that is proved to end, though it calls through a `dyn` and drops one that is in a field.

trait Gauge {
    fn read(&self) -> u8;
    fn reset(&mut self);
}

#[derive(Drop)]
#[total]
struct Dial(u8);

impl Gauge for Dial {
    #[total]
    fn read(&self) -> u8 {
        self.0
    }

    #[total]
    fn reset(&mut self) {
        self.0 = 0;
    }
}

struct Panel {
    gauge: Box<dyn Gauge + Drop>,
}

fn read(gauge: &dyn Gauge) -> u8
    requires { CallsNeverPanic gauge.now }
    total_if { CallsEnd this-call gauge.now }
    panics_only_if { ⊥ }
{
    gauge.read()
}

#[never_panics]
fn reset(gauge: &mut dyn Gauge)
    requires { CallsNeverPanic gauge.old }
{
    gauge.reset()
}

#[total]
fn install() -> Panel
    ensures { DropEnds this-call result.gauge }
{
    Panel { gauge: Box::new(Dial(3)) }
}

#[total]
fn remove(panel: Panel)
    requires { DropEnds this-call panel.gauge }
{
    let Panel { gauge: _gauge } = panel;
}

#[total]
fn main() -> u8
    ensures { result ≡ 3 }
{
    let dial = Dial(1);
    read(&dial);
    remove(install());
    3
}
