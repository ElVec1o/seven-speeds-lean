# Record of the clean rebuild of 9 December 2026

GitHub Actions run https://github.com/ElVec1o/seven-speeds-lean/actions/runs/48101831850 (commit eb6f074, conclusion: success).

- `ledger.tsv`: one line per compiled module: name, SHA-256 of source, SHA-256 of olean, seconds, peak memory (KB),
  job, run id, attempt, architecture. 2,445 modules of `lean/modules.txt` and the 6 negative controls.
- `axioms.txt`: `#print axioms` output for the four main theorems.
- `*Neg*.log`: logs of the negative controls.

All modules were compiled from source in that run (about 48 hours summed over parallel jobs). Mathlib was taken
prebuilt and was not rebuilt.
