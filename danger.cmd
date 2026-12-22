@echo off
setlocal
where cargo >nul 2>&1 || goto missing
where rustc >nul 2>&1 || goto missing
pushd "%~dp0" || exit /b 1
cargo build --quiet --locked --release --target-dir "%~dp0target" -p dangerc
set "build_status=%errorlevel%"
popd
if not "%build_status%"=="0" exit /b %build_status%
"%~dp0target\release\danger.exe" %*
exit /b %errorlevel%

:missing
echo Install stable Rust from https://rustup.rs and reopen your terminal. See README.md for linker setup. 1>&2
exit /b 1
