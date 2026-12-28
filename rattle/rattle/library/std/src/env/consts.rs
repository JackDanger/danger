// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

#[cfg(target_arch = "x86_64")]
pub const ARCH: &str = "x86_64";
#[cfg(target_arch = "aarch64")]
pub const ARCH: &str = "aarch64";
#[cfg(target_arch = "riscv64")]
pub const ARCH: &str = "riscv64";
pub const FAMILY: &str = "unix";
#[cfg(target_os = "linux")]
pub const OS: &str = "linux";
#[cfg(target_os = "macos")]
pub const OS: &str = "macos";
#[cfg(target_os = "linux")]
pub const DLL_EXTENSION: &str = "so";
#[cfg(target_os = "macos")]
pub const DLL_EXTENSION: &str = "dylib";
pub const DLL_PREFIX: &str = "lib";
#[cfg(target_os = "linux")]
pub const DLL_SUFFIX: &str = ".so";
#[cfg(target_os = "macos")]
pub const DLL_SUFFIX: &str = ".dylib";
pub const EXE_EXTENSION: &str = "";
pub const EXE_SUFFIX: &str = "";
