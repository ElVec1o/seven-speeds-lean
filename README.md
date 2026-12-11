# Seven speeds with loneliness at most 1/8: a Lean 4 proof of the classification

Lean 4 sources and a short paper. Author: Vico Bonfioli (GitHub: ElVec1o). Licence: CC-BY-4.0.
Not peer reviewed.

## Statement

For positive integer speeds v = (v_1, ..., v_7), repetitions allowed, let ML(v) be the supremum over real t of
the minimum over i of the distance from t v_i to the nearest integer. Then ML(v) <= 1/8 if and only if v is, up to
order, a positive integer multiple of

    (1,2,3,4,5,6,7),  (1,2,3,4,5,7,12)  or  (1,4,5,6,7,11,13),

and in that case ML(v) = 1/8.

In Lean (`lean/LRSpectrumFull/Sext7/Final7b.lean`, namespace `LRSpectrumFull.Sext7`):
`theoremA7_unconditional`, `theoremA7prim_unconditional`, `theoremA7_iff_unconditional`,
`ML_shapes7_eq_unconditional`. `ML` is defined in `lean/LRSpectrumFull/MaxLoneliness.lean`, the distance to the
nearest integer in `lean/LRSpectrumFull/NearestInteger.lean`, the shapes in `lean/LRSpectrumFull/Sext7/TierA.lean`.

## Priority

The classification of seven positive integer speeds with ML <= 1/8 was announced earlier by L. Marshall
([ai-math-results](https://github.com/LeeMarshall1113/ai-math-results), `results/lonely-runner-tight-6-7`,
29 October 2026, computer-assisted, unrefereed), and also appears in the
[1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures) repository (November 2026);
the full seven-speed classification below 1/7 appears in Yi, Gill, Kim and Bu
([arXiv:2610.40694](https://arxiv.org/abs/2610.40694), v3, Theorem 15.9 and Corollary 15.10). A computer-assisted proof
draft of the six- and seven-speed equality cases also appears in
[Alswek123/lonely-runner-two-replacements](https://github.com/Alswek123/lonely-runner-two-replacements), folder
`equality` (26 November 2026, prepared with OpenAI Codex, awaiting external review). As far as we found on 8 December 2026, none of these has a
complete formal proof; the contribution of this repository is a Lean 4 proof of the statement and of its converse.
**We claim no priority for the mathematical statement.**

Also used or related:

- The test on the grid of denominator 6p and the argument that lifts its answer to the integers are the device of
  1337isnot1337 (folder `results/tight-eight-speeds`), applied here to seven speeds. It is theirs.
- The two-direction (coalescing and transfer) lemma follows Yi, Gill and Bu, arXiv:2610.40694v1.
- The six-speed lonely runner bound is due to Barajas and Serra; it is proved again here in Lean.
- Reduction to finitely many primes through a bound on the speeds follows the line of Rosenfeld, and of
  Malikiosis, Santos and Schymura.
- The two non-consecutive sets are in Goddyn and Wong's work on tight instances.

## What has been checked, and what has not

- The theorems were built in the author's development tree; the printed axioms are `propext`, `Classical.choice`,
  `Quot.sound`.
- **Full clean rebuild, 9 December 2026: passed.** All 2,445 modules of the closure and the six negative-control
  modules were compiled from source on GitHub Actions, with only prebuilt Mathlib besides them (Mathlib was not
  rebuilt). The four main theorems printed exactly `propext`, `Classical.choice`, `Quot.sound`.
  [Run](https://github.com/ElVec1o/seven-speeds-lean/actions/runs/48101831850); record in `build-record/`.
- The `lake` project in `lean/` and `scripts/build_serial.sh` were tried on the first three modules of the list only
  (on a copy, with an existing Mathlib build), not on the whole closure. `lake exe cache get` was not tried from
  this project.
- No `sorry`, no `native_decide`, no added `axiom` in the shipped files (text scan with comments removed).
- Statements were compared with the paper by an AI session that had not written the code. No human referee has read
  the paper or the sources.

## Layout

| path | content |
|---|---|
| `paper/` | manuscript, TeX and PDF |
| `lean/` | Lake project: Lean v4.30.0, Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f` |
| `lean/modules.txt` | the 2,445 modules of the import closure of `Sext7.Final7b`, in dependency order |
| `lean/negative_controls.txt` | six modules proving that damaged certificates are rejected (not in the closure) |
| `lean/reused_in_check.txt` | the modules reused, not recompiled, in the partial clean check |
| `scripts/build_serial.sh` | one-module-at-a-time build |
| `.github/workflows/`, `scripts/ci/` | the parallel clean rebuild on GitHub Actions |
| `build-record/` | module ledger, axiom lines and negative-control logs of the clean rebuild |

`SHA256SUMS` lists every file; check with `shasum -a 256 -c SHA256SUMS`.

Most modules are generated finite certificates (`lean/LRSpectrumFull/Sext6/K7B/P<p>/`). The generator is not
included; the soundness theorems do not rely on it. The directory name `Sext6` and some auxiliary modules come from
earlier work on smaller cases; those modules contain some statements formulated as hypotheses (`Prop`s), which the
four main theorems do not assume.

## Build

    cd lean
    lake exe cache get              # prebuilt Mathlib
    cd ..
    scripts/build_serial.sh         # about 31 hours; resumable
    scripts/build_serial.sh lean/negative_controls.txt

**Do not run a bare `lake build`.** Single modules need up to about 8 GB of memory and Lake would run one process
per core. On the development machine (Apple silicon, 10 cores, 24 GB) the certificates took about 30.7 hours of
summed wall time. The last line of a successful run is `BUILD PASS`; the axiom lines of the four theorems are saved
in `out/Final7b.log`.

## AI disclosure

An AI system (Claude, Anthropic) produced the Lean code, the certificate generator, the computations, the written
arguments and the text; the questions and research directions came from the author.

## Citation and licence

CC-BY-4.0, author Vico Bonfioli. Any reuse of this repository or of part of it, including the Lean code and
adaptations or ports of it, requires attribution in the form given in [`NOTICE.md`](NOTICE.md):

> Vico Bonfioli, *Seven speeds with loneliness at most 1/8: a Lean 4 proof of the classification*, Zenodo, https://doi.org/10.5281/zenodo.24980247. Source: https://github.com/ElVec1o/seven-speeds-lean.

Anyone who uses or reproves a result stated here is asked to cite it in the same form.
