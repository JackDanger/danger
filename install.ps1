# Native Windows installation. The release archive contains the executable,
# checker runtime, examples, and two precompiled demo checkers.
param(
    [string]$Prefix = $(if ($env:DANGER_PREFIX) { $env:DANGER_PREFIX } else { Join-Path $HOME '.danger' }),
    [string]$Version = '0.1.28',
    [string]$Archive,
    [string]$Sums,
    [switch]$NoPath
)

& {
    $ErrorActionPreference = 'Stop'
    if ($env:OS -ne 'Windows_NT') { throw 'On macOS and Linux, use install.sh.' }
    if (-not [Environment]::Is64BitOperatingSystem) { throw 'Danger requires 64-bit Windows.' }
    if ($Version -notmatch '^\d+\.\d+\.\d+(-[0-9A-Za-z.]+)?$') { throw 'Invalid version.' }
    if ([bool]$Archive -ne [bool]$Sums) { throw 'Supply both -Archive and -Sums.' }
    $File = "danger-$Version-x86_64-pc-windows-msvc.tar.gz"
    $Base = "https://github.com/JackDanger/danger/releases/download/v$Version"
    $PrefixPath = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($Prefix)
    $Versions = Join-Path $PrefixPath 'versions'
    $Destination = Join-Path $Versions $Version
    $Bin = Join-Path $PrefixPath 'bin'
    $Temp = Join-Path $PrefixPath ('.install-' + [Guid]::NewGuid().ToString('N'))
    $null = New-Item -ItemType Directory -Force -Path $Versions, $Bin
    $null = New-Item -ItemType Directory -Path $Temp
    try {
        $Tarball = Join-Path $Temp $File
        $Manifest = Join-Path $Temp 'SHA256SUMS'
        if ($Archive) {
            if ((Split-Path $Archive -Leaf) -ne $File) { throw "Expected $File" }
            Copy-Item -LiteralPath $Archive -Destination $Tarball
            Copy-Item -LiteralPath $Sums -Destination $Manifest
        } else {
            Write-Host "Downloading Danger $Version for Windows x64..."
            $ProgressPreference = 'SilentlyContinue'
            Invoke-WebRequest -UseBasicParsing -Uri "$Base/SHA256SUMS" -OutFile $Manifest
            if ($Version -eq '0.1.27' -and (Get-FileHash -Algorithm SHA256 -LiteralPath $Manifest).Hash -ne '750748f2be9e32da9f57707d51aea3dcee041f8713cef77b0759d0d8883401ae') {
                throw 'Unexpected checksum manifest.'
            }
            if ($Version -eq '0.1.28' -and (Get-FileHash -Algorithm SHA256 -LiteralPath $Manifest).Hash -ne '88bfd7514dc911281f1aa8308228658466efd5a0f6b35b9c57eccb85059579fa') {
                throw 'Unexpected checksum manifest.'
            }
            Invoke-WebRequest -UseBasicParsing -Uri "$Base/$File" -OutFile $Tarball
        }
        $Pattern = '^([a-fA-F0-9]{64})\s+\*?' + [Regex]::Escape($File) + '$'
        $Expected = @(Get-Content -LiteralPath $Manifest | ForEach-Object {
            if ($_ -match $Pattern) { $Matches[1] }
        })
        if ($Expected.Count -ne 1 -or (Get-FileHash -Algorithm SHA256 -LiteralPath $Tarball).Hash -ne $Expected[0]) {
            throw "Checksum mismatch for $File"
        }
        if (-not (Test-Path -LiteralPath $Destination)) {
            & tar.exe -xzf $Tarball -C $Temp
            if ($LASTEXITCODE -ne 0) { throw "Cannot extract $File with tar.exe" }
            $Stage = Join-Path $Temp "danger-$Version"
            if (-not (Test-Path -LiteralPath "$Stage\bin\danger.exe") -or
                -not (Test-Path -LiteralPath "$Stage\lib\danger\crates\danger-rt\Cargo.toml")) {
                throw 'Missing CLI or runtime.'
            }
            Move-Item -LiteralPath $Stage -Destination $Destination
        }
        $Exe = Join-Path $Destination 'bin\danger.exe'
        $Identity = & $Exe --version
        if ($LASTEXITCODE -ne 0 -or $Identity -notlike "Danger $Version *") { throw "Incomplete installation in $Destination" }
        $Counter = & "$Destination\lib\danger\counter.exe"
        if ($LASTEXITCODE -ne 0 -or "$Counter" -notmatch 'observed 4000000') { throw 'The native counter self-test failed.' }

        # A relative wrapper works without administrator or symlink privileges.
        $Wrapper = "@echo off`r`n`"%~dp0..\versions\$Version\bin\danger.exe`" %*`r`n"
        Set-Content -LiteralPath "$Temp\danger.cmd" -Value $Wrapper -Encoding Ascii -NoNewline
        Move-Item -LiteralPath "$Temp\danger.cmd" -Destination "$Bin\danger.cmd" -Force
        Write-Host "Installed $Identity in $Bin"
        if ($NoPath -or $env:DANGER_NO_PATH -eq '1') {
            $Escaped = $Bin.Replace("'", "''")
            Write-Host "Try the lost-update demo with & '$Escaped\danger.cmd' demo"
        } else {
            $UserPath = [Environment]::GetEnvironmentVariable('Path', 'User')
            if ($UserPath -split ';' -notcontains $Bin) {
                [Environment]::SetEnvironmentVariable('Path', "$Bin;$UserPath", 'User')
            }
            if ($env:Path -split ';' -notcontains $Bin) { $env:Path = "$Bin;$env:Path" }
            Write-Host 'Try danger demo or run danger doctor to check your Rust setup.'
        }
        if (-not (Get-Command rustc -ErrorAction SilentlyContinue) -or -not (Get-Command cargo -ErrorAction SilentlyContinue)) {
            Write-Host 'The demo is ready. For custom programs install Rust from https://rustup.rs and the Visual Studio C++ Build Tools.'
        }
    } finally {
        Remove-Item -LiteralPath $Temp -Recurse -Force
    }
}
