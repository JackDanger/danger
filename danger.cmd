@echo off
setlocal
where cargo >nul 2>&1 || goto missing
where rustc >nul 2>&1 || goto missing
set "CARGO_TARGET_DIR=%~dp0target"
cargo build --quiet --locked --release --manifest-path "%~dp0Cargo.toml" -p dangerc
if errorlevel 1 exit /b 1
"%CARGO_TARGET_DIR%\release\danger.exe" %*
exit /b %errorlevel%

:missing
echo Install stable Rust from https://rustup.rs and reopen your terminal. See README.md for linker setup. 1>&2
exit /b 1
