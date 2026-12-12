#requires -Version 7.4
# Rebuild, export the main theorem and its dependencies, then check the same
# stream twice. PowerShell 7.4+ preserves the native export bytes on stdout.
$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath (Split-Path -Parent $PSScriptRoot)
try {
  & lake build
  if ($LASTEXITCODE -ne 0) { throw 'Lake build failed' }
  $prefix = & lean --print-prefix
  if ($LASTEXITCODE -ne 0) { throw 'Cannot locate the pinned Lean toolchain' }
  $bin = Join-Path $prefix 'bin'
  $file = '.lake/conjecture3.ndjson'
  $config = '.lake/nanoda.json'
  & lake env (Join-Path $bin 'leanexport') Tatami.Final -- Tatami.conjecture3 > $file
  if ($LASTEXITCODE -ne 0) { throw 'Theorem export failed' }

  & (Join-Path $bin 'con-ron') --verified --jobs=2 $file
  if ($LASTEXITCODE -ne 0) { throw 'con-ron rejected the export' }

  @{
    export_file_path = $file
    permitted_axioms = @('propext', 'Classical.choice', 'Quot.sound')
    unpermitted_axiom_hard_error = $true
    nat_extension = $true
    string_extension = $true
    pp_declars = @('Tatami.conjecture3')
    pp_to_stdout = $true
    print_success_message = $true
  } | ConvertTo-Json | Set-Content -LiteralPath $config -Encoding utf8NoBOM
  $report = & (Join-Path $bin 'nanoda_bin') $config
  if ($LASTEXITCODE -ne 0) { throw 'Nanoda rejected the export' }
  $report
  if (-not ($report -match '^theorem Tatami\.conjecture3 : Tatami\.Conjecture3\b')) {
    throw 'Expected theorem not found in the checked export'
  }
} finally {
  Pop-Location
}
