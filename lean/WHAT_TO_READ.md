# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v1.04`
manuscript (*The Block Complexity of Algebraic Numbers Is Effectively Superlinear*, Dave Goel,
December 10, 2026, 23 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All `16` declarations in `comparator.json` are **100% unconditional**, checked with exact
definition matching (`"definition_names": []`), and depend strictly on Mathlib and Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`BlockComplexity.complexity_certificate`** (**Theorem 1.1 / Section 3 base-`b` stammering
   certificate**, proved in `BlockComplexity/Certificates.lean`):
   - Produces a repeated length-`n` block (`r + s ≤ complexity (digits x b) n`, `Stammers`), a
     reduced periodic approximant `p / q` with `q ∣ b^r (b^s - 1)`, `q < b^(r+s)`,
     `|x - p/q| ≤ b^(-(r+s+n))`, the `p`-adic prime-divisor saving, and the Liouville length bound.
2. **`BlockComplexity.periodic_approximation`** (**Section 3 periodic radix approximant**, proved in
   `BlockComplexity/Radix.lean`):
   - Computes the exact periodic continuation value `B / D` and distance `≤ b^(-(r+s+t))`.
3. **`BlockComplexity.rational_separation`** (**Lemma 2.3 rational Liouville separation**, proved in
   `BlockComplexity/Liouville.lean`):
   - Proves `1 ≤ d * (2 * weight f)^d * q^d * |x - p/q|` for a real root `x` of an irreducible
     integral polynomial `f` of degree `d ≥ 2`.
4. **`BlockComplexity.period_hyperplane_exclusion`** (**Section 3 long-period hyperplane exclusion**,
   proved in `BlockComplexity/Hyperplane.lean`):
   - Rules out any nonzero integral normal bounded by `Z` annihilating `(b^(r+s), b^r, B)` whenever
     `b^s > 4 d (2 * weight f)^d Z^(d+1)`.
5. **`BlockComplexity.common_height_box`** &
6. **`BlockComplexity.trace_descent`** (**Lemma 2.4 complete**, `lem:trace`, lines `328–330`, proved
   in `BlockComplexity/TraceBox.lean` and `BlockComplexity/TraceDescent.lean`):
   - Common integer denominator + conjugate height box for normalized number-field tuples, and a
     nonzero primitive integral normal `z` annihilating every rational vector in `ker(y)` with
     `max |z_i| ≤ [K : ℚ] * mulHeight y`.
7. **`BlockComplexity.morse_hedlund`**,
8. **`BlockComplexity.rational_of_low_complexity`**, &
9. **`BlockComplexity.irrational_complexity`** (**Section 1 / Theorem 1.2 classical complexity base**,
   proved in `BlockComplexity/Hedlund.lean` and `BlockComplexity/Irrational.lean`):
   - Morse–Hedlund eventual periodicity (`p(n) ≤ n`), explicit rational representation of
     low-complexity digit streams, and `n + 1 ≤ complexity (digits x b) n` for every irrational `x`.
10. **`BlockComplexity.CF.palindrome_simultaneous`** &
11. **`BlockComplexity.CF.actual_palindrome`** (**Section 5 / Theorem 1.4 palindromic continued
    fractions**, proved in `BlockComplexity/Continuants.lean` and `BlockComplexity/Gauss.lean`):
    - Simultaneous approximation `|q x - p| ≤ 1/q`, `|q x^2 - p'| ≤ 3/q`, `|p' q - p^2| = 1` for
      abstract palindromic words and actual Gauss-map continued-fraction digits.
12. **`BlockComplexity.CF.periodic_quadratic_prefix`** (**Section 5 quadratic cylinder approximant**,
    proved in `BlockComplexity/Cylinders.lean`):
    - Produces a quadratic approximant `β` in the same cylinder for any stammer prefix `W U V` with
      coefficients bounded by `4 q(W) q(W U)` and distance `≤ q(W U V)^(-2)`.
13. **`BlockComplexity.uniform_complexity_transfer`** (**Section 3 / Theorem 1.2 logarithmic
    threshold inversion**, proved in `BlockComplexity/Inversion.lean`):
    - Uniformly inverts a sixth-power threshold `K C^6 (1 + log C)^7 + B ≤ log n → C n < p_j(n)`
      into `(2K)^(-1/6) n (log n)^(1/6) / (log log n)^(7/6) < p_j(n)` for
      `log n ≥ max(e^7, (1290240 K)^2, 2B)`.
14. **`BlockComplexity.primitive_stammer_point`** (**Section 3 primitive Subspace point**, proved in
    `BlockComplexity/SubspacePoint.lean`):
    - Produces a primitive 3-coordinate tuple `(q b^s, q, P)` whose combined archimedean and
      `b`-adic product is at most `b^(-t)`.
15. **`BlockComplexity.polynomial_separation`** (**Lemma 2.3 resultant/Mahler separation**, proved in
    `BlockComplexity/PolynomialSeparation.lean`):
    - Proves `1 ≤ (weight f)^(deg g) * (weight g)^(deg f - 1) * ‖g.aeval z‖` for irreducible `f` and
      nonzero `g` of smaller degree.
16. **`BlockComplexity.CF.algebraic_stammer_denominator`** (**Section 5 / Theorem 1.4 algebraic
    continued-fraction stammer bound**, proved in `BlockComplexity/AlgebraicCF.lean`):
    - Combines quadratic cylinder approximation and polynomial separation to bound
      `q(W U V)^2 ≤ (weight f)^2 * (12 q(W) q(W U))^d` for algebraic irrationals of degree `d ≥ 3`.

## 2. Isolated `UNREFEREED` Companion (`Companion/`)

`Companion.lean` and the `4` modules under `Companion/` are **NEVER imported** by
`BlockComplexity.lean`, `BlockComplexity/*`, `RegistryChallenge.lean`, or `RegistrySolution.lean`.
They declare zero Lean axioms; instead they restate the **UNREFEREED** December 7, 2026 Subspace,
Ridout, and Roth statements as explicit named `Prop` interfaces and prove:
- `BlockCompanion.rational_subspace_transfer` (**Lemma 2.5** rational hyperplane transfer);
- `BlockCompanion.ridout_run` & `BlockCompanion.runs_excluded` (**Theorem 1.3(1)** explicit
  logarithmic run-exclusion threshold for every base `b ≥ 2`).

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`:
- Full effective stammering, superlinear block-complexity, Subspace-driven run-exclusion, and
  continued-fraction Subspace thresholds (**full Theorems 1.1, 1.2, 1.3(2), 1.4**,
  **Proposition 6.1**, and the Galois-conjugate frame assembly behind them).

## 4. Verification

Independently verified in a cold Lean 4.35.0 environment on commit `9cd15f13` (with all `26`
`.lean` files, `comparator.json`, `CLAIM_MAP.tsv`, `PROOF_STEPS.tsv`, `AUDIT.md`, scripts, and
manifests unchanged in this receipt commit):

- **Cold `scripts/check.sh`:** `Build completed successfully (4001 jobs)`, `0` errors across all
  `24` zero-sorry proof modules (`19` distinct mapped declarations across `7` mapped / `2` unmapped
  rows matching `AUDIT.md`).
- **Axiom Audit (`PrintAxioms.lean` `16/16` & full-library probe `42/42`):** All `42/42` public
  theorems (including isolated `Companion/*`) depend strictly on
  `[propext, Classical.choice, Quot.sound]` (`0` custom axioms, `0` `native_decide`).
- **Whole-Library Kernel Replay (`scripts/kernel_replay.sh`, `64,778` declaration records,
  `119/119` safe names, `SHA-256 3fc30d2f...`):** `leanchecker` `.olean` replay accepted `21`
  modules (`2` declaration-free parents, `23` inventoried, `263 s`, `3.3 GB` RSS); all `6/6`
  bundled export checkers accepted (`leanchecker --from-export`,
  `leanchecker-paranoid --from-export`, `lean4lean --import` `64,775` decls, bundled `nanoda`
  `66,994` decls, `con-leche --verified` `64,778` decls, `con-ron --verified` `64,778` decls), plus
  7th kernel standalone `nanoda 0.4.32` (`66,994` decls, `0` errors), strictly on
  `propext, Quot.sound, Classical.choice`.
- **Sandboxed `bwrap` `lake comparator` (`4/4` PASS, all `16` targets, `"definition_names": []`):**
  (i) standard (`Your solution is okay!`, `3,947` jobs), (ii) external standalone `nanoda 0.4.32`
  (`Your solution is okay!`), (iii) `--paranoid` (all `6/6` bundled kernels accepted on
  `64,674`/`64,677` decls: `Your solution is okay!`), and (iv) negative-control mutation in
  `BlockComplexity.irrational_complexity` (`n+1` -> `n+2`) rejected (`exit 1`).
