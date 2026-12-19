[CmdletBinding()]
param(
    [switch]$ScalarOnly
)

Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'

$repoRoot = Split-Path -Parent $PSScriptRoot
$srcFile = Join-Path $PSScriptRoot 'fdrcert_avx512.c'
$artifactsDir = Join-Path $repoRoot 'artifacts\build'
New-Item -ItemType Directory -Force -Path $artifactsDir | Out-Null

$outDll = Join-Path $artifactsDir 'fdrcert_avx512.dll'
$tmpDll = Join-Path $artifactsDir 'fdrcert_avx512.new.dll'
$objDir = Join-Path $PSScriptRoot 'build_obj'
New-Item -ItemType Directory -Force -Path $objDir | Out-Null

$vcvarsCandidates = @(
    'C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat',
    'C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat',
    'C:\Program Files\Microsoft Visual Studio\2022\Professional\VC\Auxiliary\Build\vcvars64.bat',
    'C:\Program Files\Microsoft Visual Studio\2022\Enterprise\VC\Auxiliary\Build\vcvars64.bat'
)
$vcvars = $vcvarsCandidates | Where-Object { Test-Path $_ } | Select-Object -First 1
if (-not $vcvars) {
    throw "MSVC vcvars64.bat not found in standard Visual Studio 2022 locations."
}

$archFlag = if ($ScalarOnly) { '' } else { '/arch:AVX512' }
$compileCmd = "`"$vcvars`" >nul && cl /nologo /O2 $archFlag /fp:precise /std:c11 /W3 /LD /Fo:`"$objDir\\`" `"$srcFile`" /Fe:`"$tmpDll`" /link /BREPRO /IMPLIB:`"$objDir\fdrcert_avx512.lib`""

Write-Host "Building FDRCert C11 native DLL ($($ScalarOnly ? 'scalar-only' : 'AVX-512F + scalar fallback'))..."
& cmd.exe /d /c $compileCmd
if ($LASTEXITCODE -ne 0) {
    throw "MSVC cl.exe build failed with exit code $LASTEXITCODE"
}

Move-Item -Force -Path $tmpDll -Destination $outDll
Remove-Item -Recurse -Force -ErrorAction SilentlyContinue $objDir

$hash = (Get-FileHash -Algorithm SHA256 -Path $outDll).Hash.ToLowerInvariant()
Write-Host "Built $outDll (sha256=$hash)"
