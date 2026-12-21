# Native installation

The [Bash installer](../install.sh) downloads one checksummed archive from
[GitHub Releases](https://github.com/JackDanger/danger/releases), checks it
against the pinned manifest, runs the included native counter and prints a
command you can use immediately. Use `danger --version` to confirm the
release and architecture.

Run `danger demo` to see two workers read the same count and overwrite each
other’s update. The table highlights the four steps involved. Run
`danger demo --trace` for the complete schedule. Both commands check the
atomic and deliberately broken counters in both step modes. They succeed
when the atomic version passes and the broken version loses an update.
Redirecting output or setting `NO_COLOR=1` disables terminal colors.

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

## Homebrew

The [Homebrew workflow](https://github.com/JackDanger/danger/actions/workflows/homebrew.yml)
tests each release before publishing to the [JackDanger tap](https://github.com/JackDanger/homebrew-tap).
The [formula](https://github.com/JackDanger/homebrew-tap/blob/main/Formula/danger.rb) selects the archive for your CPU and operating system.

On macOS or Linux, add the tap once. On Homebrew versions that require
explicit trust, review the formula and trust just that formula.

```sh
brew tap jackdanger/tap
brew trust --formula jackdanger/tap/danger
brew install danger
danger demo
```

The formula installs the native CLI, runtime and examples, with Rust as a
dependency. If you also used the shell installer, `command -v danger` shows
which installation your shell finds first. Run `"$(brew --prefix danger)/bin/danger" --version`
to inspect the Homebrew copy directly.

### Publishing the formula

The release workflow builds the archives. After a successful release,
the Homebrew workflow tests the generated formula in a temporary tap
and uploads it as the `homebrew-formula` artifact. The final step updates
only `Formula/danger.rb`. The `FORMULA_PR_TOKEN` secret in `JackDanger/danger`
needs access to **JackDanger/homebrew-tap** with Contents read and write.
To retry publication for the latest release after correcting permissions,
run `gh workflow run homebrew.yml --ref main -f preview=false`. The default
manual run previews the formula without publishing.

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
