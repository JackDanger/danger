# Install Danger

## macOS and Linux

On Apple Silicon, Intel Macs, and x86-64 or ARM64 Linux with glibc, run

```sh
curl -fsSL https://raw.githubusercontent.com/JackDanger/danger/main/install.sh | bash
```

The [installer](../install.sh) downloads the matching archive from [GitHub Releases](https://github.com/JackDanger/danger/releases), verifies the archive against a pinned checksum manifest, runs a native counter and activates the version under `~/.danger`. Rerun the same command to update.

If `~/.local/bin` is writable and already on your `PATH`, the installer can link Danger there. Otherwise it prints the command for this shell and updates your Bash, Zsh or Fish profile for future sessions. The installer also prints a directly runnable demo command.

For custom programs you need Cargo, rustc and a native linker. If Rust is missing, the installer starts rustup with a minimal stable profile. Set `DANGER_NO_RUSTUP=1` to skip that step, `DANGER_NO_PATH=1` to skip profile and link changes, or `DANGER_PREFIX` to choose another directory. `install.sh --archive FILE --sums SHA256SUMS` installs a release archive that you downloaded, without the network. For example, to install only Danger under a temporary prefix, run

```sh
prefix=$(mktemp -d)
curl -fsSL https://raw.githubusercontent.com/JackDanger/danger/main/install.sh |
  DANGER_PREFIX="$prefix" DANGER_NO_RUSTUP=1 DANGER_NO_PATH=1 bash
"$prefix/bin/danger" demo
```

## Windows x64

In PowerShell, use the [native installer](../install.ps1). It needs `tar.exe`. It uses your user directory and creates a `danger.cmd` launcher, so it needs no symlink privileges.

```powershell
Invoke-RestMethod https://raw.githubusercontent.com/JackDanger/danger/main/install.ps1 | Invoke-Expression
danger demo
```

The installer adds the launcher to your user and current PowerShell `PATH`. To avoid those changes, set `$env:DANGER_NO_PATH = '1'` before installation. If you downloaded the script, you can also run `.\install.ps1 -Prefix 'C:\Tools\Danger' -NoPath`. Git Bash users can run the Bash installer. For custom builds install the MSVC Rust toolchain and C++ build tools described below.

## Verify the install

```sh
danger --version
danger demo
danger doctor
danger build --help
```

The demo runs two precompiled model checkers without Rust, a network connection or a writable compiler cache. It succeeds when the atomic counter passes and the deliberately broken one loses an update. `danger demo --trace` shows the complete schedule. `danger demo --source` prints the program used to build the checkers. Redirect output or set `NO_COLOR=1` to disable color.

The standard archive includes the CLI, local checker runtime, examples and compiled demo. Checking, proving and building a `.dg` or `.rs` file needs only Cargo and rustc. `danger build` and `danger fast` in a Cargo package need the prebuilt toolchain, unless you pass `--backend rustc` to `build`. On Apple Silicon macOS and Linux x86-64:

```sh
danger toolchain install
sudo apt install clang-19 lld-19 llvm-19   # Linux only: Debian 12, Ubuntu 24.04 or later
danger doctor --backend llvm               # says what is missing
```

Older Debian and Ubuntu releases get clang 19 from [apt.llvm.org](https://apt.llvm.org). See [Backends](backends.md) for more.

## Shell completion

Homebrew installs Bash, Zsh and Fish completion files. For other installations, run the line for your shell or add it to the corresponding profile. The generated scripts complete commands, example names and flags without running your project or contacting a compiler host.

| Shell | Enable for the current session |
|---|---|
| Bash | `source <(danger completions bash)` |
| Zsh | Run `autoload -Uz compinit && compinit` first, then `source <(danger completions zsh)` |
| Fish | `danger completions fish \| source` |
| PowerShell | `danger completions powershell \| Out-String \| Invoke-Expression` |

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

The formula installs the native CLI, runtime, precompiled demo, examples, and
Bash/Zsh/Fish completions with **no Homebrew dependencies**. It does not install Homebrew's `rust` formula and will not
shadow an existing `rustup` toolchain; custom `.dg` models and Rust builds use
`cargo` and `rustc` from your `PATH`.

If you previously installed with `install.sh`, `command -v -a danger` shows
whether `~/.local/bin/danger` or `~/.danger/bin/danger` shadows Homebrew's copy
(`danger doctor` warns about this too). Remove the shell install with
`rm -rf ~/.danger ~/.local/bin/danger` to use Homebrew exclusively, or run
`"$(brew --prefix danger)/bin/danger" --version` to inspect the Homebrew copy directly.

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
root. The launcher builds the CLI on first use, which takes minutes, and again when the source changed. No release installer, SSH,
Bazel, or separate Rattle checkout is needed for these commands.

| Host | Linker setup | Launcher |
|---|---|---|
| Apple Silicon or Intel Mac | `xcode-select --install` | `./danger` |
| Linux on x86-64 or ARM64 | Debian/Ubuntu users can run `sudo apt install build-essential`. On Fedora use `sudo dnf install gcc`. | `./danger` |
| Windows x64 | Visual Studio Build Tools with Desktop development with C++ and a Windows SDK, plus the MSVC Rust toolchain | `.\danger.cmd` in PowerShell or cmd |
| Other x86-64 Rust hosts | A linker for your native Rust target | Replace `./danger` with `cargo run --locked --release -p dangerc --` |
