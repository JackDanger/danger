# Native installation

The [Bash installer](../install.sh) downloads one checksummed archive from
[GitHub Releases](https://github.com/JackDanger/danger/releases), checks it
against the pinned manifest, runs the included native counter and prints a command you can use immediately.
Try `danger demo` to check both the safe and broken counter. Use `danger
--version` to confirm the release and host architecture.

On macOS and Linux, the default install links into an existing writable
`~/.local/bin` on your PATH when the name is available. Otherwise it
prints the exact command to update the current shell and records it in
your Bash or Zsh profile. On Windows x64, run the installer in Git Bash.

The CLI, checker runtime, examples, and compiled demo are included. Checking or
building your own programs requires a native linker and Rust. If Rust is missing
on macOS or Linux, the installer invokes rustup with its minimal stable profile.
Set `DANGER_NO_RUSTUP=1` to opt out and `DANGER_NO_PATH=1` to skip profile
edits. The CLI archives use the rustc backend. The separate Rattle and LLVM
tools require their own [backend setup](backends.md).

## Development checkout

Install [stable Rust](https://rustup.rs) and a native linker. Open a new
terminal and check that `rustc -V` and `cargo -V` work. Run from the checkout
root. The launcher builds the CLI on first use. No release installer, SSH,
Bazel, or separate Rattle checkout is needed for these commands.

| Host | Linker setup | Launcher |
|---|---|---|
| Apple silicon or Intel Mac | `xcode-select --install` | `./danger` |
| Linux on x86-64 or Arm64 | Debian/Ubuntu users can run `sudo apt install build-essential`. On Fedora use `sudo dnf install gcc`. | `./danger` |
| Windows x64 | Visual Studio Build Tools with Desktop development with C++ and a Windows SDK, plus the MSVC Rust toolchain | `.\danger.cmd` in PowerShell or cmd |
| Other x86-64 Rust hosts | A linker for your native Rust target | Replace `./danger` with `cargo run --locked --release -p dangerc --` |
