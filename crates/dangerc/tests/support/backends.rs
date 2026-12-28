//! The back ends and targets that a test with a Rattle toolchain compares, and how it runs a build.

#![allow(dead_code)]

use std::path::Path;
use std::process::Command;

/// Those of `all` that the environment variable `name` lists, or all of them without it.
pub fn chosen<'a>(name: &str, all: &[&'a str]) -> Vec<&'a str> {
    let wanted = std::env::var(name).ok();
    all.iter().copied().filter(|it| wanted.as_ref().is_none_or(|w| w.split(',').any(|w| w == *it))).collect()
}

/// `program`, built for `target`, under qemu unless this machine runs it.
pub fn start(program: &Path, target: &str) -> Command {
    let arch = target.replace('-', "_");
    if arch == std::env::consts::ARCH {
        return Command::new(program);
    }
    let mut run = Command::new(format!("qemu-{arch}"));
    run.arg(program);
    run
}
