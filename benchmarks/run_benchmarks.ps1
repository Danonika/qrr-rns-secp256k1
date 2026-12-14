param(
    [string]$OutDir = "benchmarks"
)

$ErrorActionPreference = "Stop"

$csc = "C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe"
if (-not (Test-Path $csc)) {
    throw "csc.exe not found at $csc"
}

$exePath = Join-Path $OutDir "QrrBtnBenchmark.exe"
$srcPath = Join-Path $OutDir "QrrBtnBenchmark.cs"

Write-Host "Compiling $srcPath with $csc ..."
& $csc /nologo /optimize+ /r:System.Numerics.dll /out:$exePath $srcPath
if ($LASTEXITCODE -ne 0) {
    throw "C# compilation failed with exit code $LASTEXITCODE"
}

Write-Host "Running $exePath $OutDir ..."
& $exePath $OutDir
if ($LASTEXITCODE -ne 0) {
    throw "Benchmark execution failed with exit code $LASTEXITCODE"
}

Write-Host "Benchmarks completed cleanly."
