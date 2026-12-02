$ErrorActionPreference = 'Stop'
$root = Join-Path (Split-Path -Parent $PSScriptRoot) 'lean-verification'
$lean = Join-Path $root 'lean-4.36.0-windows/bin/lean.exe'
$mathlib = Join-Path $root 'mathlib4'
$paths = @(Join-Path $mathlib '.lake/build/lib/lean')
$paths += Get-ChildItem -Directory -LiteralPath (Join-Path $mathlib '.lake/packages') |
    ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' } |
    Where-Object { Test-Path -LiteralPath $_ }
$oldPath = $env:LEAN_PATH
try {
    $env:LEAN_PATH = $paths -join [IO.Path]::PathSeparator
    & $lean --version
    if ($LASTEXITCODE) { throw 'Lean version lookup failed' }
    Get-Content -LiteralPath (Join-Path $mathlib 'lean-toolchain')
    & git -C $mathlib describe --tags --exact-match HEAD
    if ($LASTEXITCODE) { throw 'Mathlib tag lookup failed' }
    & git -C $mathlib rev-parse HEAD
    if ($LASTEXITCODE) { throw 'Mathlib revision lookup failed' }
    $proof = Join-Path $PSScriptRoot 'ResetPath.lean'
    Write-Output "Command: & '$lean' '$proof'"
    & $lean $proof
    $code = $LASTEXITCODE
    Write-Output "Lean exit code = $code"
} finally {
    $env:LEAN_PATH = $oldPath
}
exit $code
