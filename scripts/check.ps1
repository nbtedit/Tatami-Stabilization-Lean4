param([switch]$FetchCache)
$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath (Split-Path -Parent $PSScriptRoot)
try {
  if ($FetchCache) {
    & lake exe cache get
    if ($LASTEXITCODE -ne 0) { throw "Mathlib cache download failed" }
  }
  & lake build
  if ($LASTEXITCODE -ne 0) { throw "Lake build failed" }
  & lake env lean Solution.lean
  if ($LASTEXITCODE -ne 0) { throw "Lean verification failed" }
} finally {
  Pop-Location
}

