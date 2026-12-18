# Lean 4 Formalization (`BlockComplexity` & Isolated `Companion`)

Lean 4.35.0 (`Mathlib v4.35.0`) formalization for *"The Block Complexity of Algebraic Numbers Is
Effectively Superlinear"* (Dave Goel, v1.04, 23 pp.; Zenodo Concept DOI `10.5281/zenodo.25066953`,
v1.04 DOI `10.5281/zenodo.25067226`, Hexagon `2612.01123`).

## Scope

- **Sixteen standalone unconditional Palomar Comparator targets** (`RegistryChallenge.lean` /
  `RegistrySolution.lean` / `comparator.json`, 239-line pure Mathlib challenge, zero external
  hypotheses, `"definition_names": []`):
  - Base-`b` stammering, periodic approximants, primitive Subspace point, and hyperplane exclusion
    (`complexity_certificate`, `periodic_approximation`, `period_hyperplane_exclusion`,
    `primitive_stammer_point`);
  - Rational Liouville and resultant/Mahler-measure polynomial separation (`rational_separation`,
    `polynomial_separation` — **Lemma 2.3**);
  - Complete trace descent and height box (`common_height_box`, `trace_descent` — **Lemma 2.4**);
  - Morse–Hedlund, low-complexity rationality, irrational complexity, and uniform logarithmic
    threshold inversion (`morse_hedlund`, `rational_of_low_complexity`, `irrational_complexity`,
    `uniform_complexity_transfer`);
  - Continued-fraction palindromes, quadratic prefix approximation, and algebraic stammer
    denominator bound (`CF.palindrome_simultaneous`, `CF.periodic_quadratic_prefix`,
    `CF.actual_palindrome`, `CF.algebraic_stammer_denominator`).
- **Isolated `UNREFEREED` companion** (`Companion.lean` + `4` `Companion/*.lean`, NEVER imported by
  `BlockComplexity.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`): explicit named
  `Prop` interfaces (`AnnouncedEffectiveSubspace`, `AnnouncedRidout`, `AnnouncedRoth`, zero Lean
  axioms) deriving `rational_subspace_transfer` (**Lemma 2.5**), `ridout_run`, and `runs_excluded`
  (**Theorem 1.3(1)**).
- **Not formalized in Lean:** Full effective stammering, superlinear complexity, Subspace-driven
  run-exclusion, and continued-fraction thresholds (**full Theorems 1.1, 1.2, 1.3(2), 1.4**, and
  **Proposition 6.1**).

## How to Verify

From `lean/`:

```bash
bash scripts/check.sh          # builds library, solution & companion; runs hygiene & CLAIM_MAP audit
lake env lean PrintAxioms.lean # prints types & standard-only axiom reports for all 16 targets
bash scripts/kernel_replay.sh  # replays all olean modules & 6 export checkers
```

See [WHAT_TO_READ.md](WHAT_TO_READ.md), [CLAIM_MAP.tsv](CLAIM_MAP.tsv), [PROOF_STEPS.tsv](PROOF_STEPS.tsv), [AUDIT.md](AUDIT.md), and [AUDIT_NOTES.md](AUDIT_NOTES.md) for full details.
