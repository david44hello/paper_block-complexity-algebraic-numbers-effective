# Unconditional Base-b Stammering, Trace Descent, Continued Fractions, and Logarithmic Inversion — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.04 (December 10, 2026)  
**Paper:** *The Block Complexity of Algebraic Numbers Is Effectively Superlinear* (23 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25066953 (v1.04: https://doi.org/10.5281/zenodo.25067226)  
**Hexagon:** https://hexagonmath.org/2612.01123

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of the unconditional base-`b`
approximation, trace-descent, polynomial-separation, continued-fraction, and logarithmic-inversion
engines of *The Block Complexity of Algebraic Numbers Is Effectively Superlinear* (`v1.04`), built
across `17` unconditional modules under `lean/BlockComplexity/` plus root `lean/BlockComplexity.lean`
and `lean/RegistrySolution.lean`, together with an isolated `UNREFEREED` companion
(`lean/Companion.lean` and `4` `lean/Companion/*` modules; `24` zero-sorry proof modules total
across `26` `.lean` files):

- **Sixteen standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 239
  lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, 16 deliberate
  statement-side `sorry` placeholders):**
  1. **Base-`b` stammering & hyperplane exclusion (Theorem 1.1 / §3 core):**
     `BlockComplexity.complexity_certificate`, `BlockComplexity.periodic_approximation`,
     `BlockComplexity.period_hyperplane_exclusion`, and `BlockComplexity.primitive_stammer_point`.
  2. **Rational & polynomial separation (Lemma 2.3):** `BlockComplexity.rational_separation` and
     `BlockComplexity.polynomial_separation`.
  3. **Trace descent & height box (Lemma 2.4 complete):** `BlockComplexity.common_height_box` and
     `BlockComplexity.trace_descent`.
  4. **Morse–Hedlund & logarithmic threshold inversion (Theorem 1.2 core):**
     `BlockComplexity.morse_hedlund`, `BlockComplexity.rational_of_low_complexity`,
     `BlockComplexity.irrational_complexity`, and `BlockComplexity.uniform_complexity_transfer`.
  5. **Continued-fraction palindromes & algebraic stammering (Theorem 1.4 / §5 core):**
     `BlockComplexity.CF.palindrome_simultaneous`, `BlockComplexity.CF.periodic_quadratic_prefix`,
     `BlockComplexity.CF.actual_palindrome`, and `BlockComplexity.CF.algebraic_stammer_denominator`.

- **Isolated `UNREFEREED` companion (`lean/Companion.lean` + `4` `lean/Companion/*` modules; NEVER
  imported by `BlockComplexity.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):**
  - Restates the **UNREFEREED** December 7, 2026 Subspace, Ridout, and Roth statements as explicit
    named `Prop` interfaces (zero Lean axioms) and proves `BlockCompanion.rational_subspace_transfer`
    (**Lemma 2.5**), `BlockCompanion.ridout_run`, and `BlockCompanion.runs_excluded`
    (**Theorem 1.3(1)**).

All `24` proof modules build with **zero `sorry`, zero custom Lean axioms, and zero `native_decide`**,
depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
`lean/RegistryChallenge.lean` is statement-side Comparator scaffolding containing sixteen deliberate
`sorry` placeholders.

**Not formalized in Lean:** Full effective stammering, superlinear block-complexity, Subspace-driven
run-exclusion, and continued-fraction Subspace thresholds (**full Theorems 1.1, 1.2, 1.3(2), 1.4**,
and **Proposition 6.1**).

## What is in this repository

- `lean/` — Lean 4.35.0 library (`BlockComplexity/`), isolated conditional companion (`Companion/`),
  standalone Palomar challenge and solution (`RegistryChallenge.lean`, `RegistrySolution.lean`),
  `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, claim maps (`CLAIM_MAP.tsv`,
  `PROOF_STEPS.tsv`), audit files (`AUDIT.md`, `AUDIT_NOTES.md`), proof guide (`WHAT_TO_READ.md`),
  and verification scripts (`scripts/`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
