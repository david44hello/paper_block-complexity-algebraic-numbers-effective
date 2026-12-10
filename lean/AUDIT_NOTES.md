# Audit Notes (Paper B v1.04)

## Frozen Manuscript Reference

All theorem numbers, labels, and line ranges in `CLAIM_MAP.tsv` refer to the frozen `v1.04`
LaTeX source of *The Block Complexity of Algebraic Numbers Is Effectively Superlinear* (Dave Goel,
December 10, 2026, 23 pp.; Zenodo Concept DOI `10.5281/zenodo.25066953`, v1.04 DOI
`10.5281/zenodo.25067226`, Hexagon `2612.01123`):

| File | MD5 |
| --- | --- |
| `block_complexity_algebraic_numbers_v1.04.tex` | `9bcfded6e250f813c542fd71e19372a3` |
| `block_complexity_algebraic_numbers_v1.04.pdf` | `68c0bbadb512a0244a53430e6451b890` |

## External Inputs & Scope Caveats

1. **100% Unconditional Palomar Comparator Slate (16 targets, ZERO custom Lean axioms, ZERO external hypotheses in Comparator):**
   All `16` standalone Palomar Comparator targets in `lean/RegistryChallenge.lean` (`239` lines,
   pure Mathlib, `"definition_names": []`) and all `17` modules under `lean/BlockComplexity/` plus
   root `lean/BlockComplexity.lean` and `lean/RegistrySolution.lean` (`19` unconditional zero-sorry
   proof modules) are **100% unconditional**, depending strictly on Mathlib and Lean's three
   standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **Isolated `UNREFEREED` Companion (`Companion.lean` + `4` `Companion/*.lean` modules):**
   - **NEVER imported** by `BlockComplexity.lean`, `BlockComplexity/*`, `RegistryChallenge.lean`,
     or `RegistrySolution.lean` (verified disconnected from the Comparator import graph).
   - Declares ZERO Lean axioms; instead defines explicit named `Prop` interfaces
     (`AnnouncedEffectiveSubspace`, `AnnouncedRidout`, `AnnouncedRoth`) restating the
     **UNREFEREED** statements-only December 7, 2026 inequalities, and proves
     `BlockCompanion.rational_subspace_transfer` (Lemma 2.5), `BlockCompanion.ridout_run`, and
     `BlockCompanion.runs_excluded` (Theorem 1.3(1)) taking explicit proof arguments of those
     propositions.
3. **Honest Partial Scope Boundary:**
   The global effective stammering, superlinear block-complexity, Subspace-driven run-exclusion,
   and continued-fraction Subspace thresholds (**full Theorems 1.1, 1.2, 1.3(2), 1.4**,
   **Proposition 6.1**, and the Galois-conjugate frame assembly behind them) are NOT formalized
   unconditionally in Lean and are recorded honestly in `CLAIM_MAP.tsv`.
4. **Kernel & Comparator Hygiene:**
   - All `26` `.lean` files use Lean 4.35 `module` mode (`module` + `public import` + `@[expose] public section`).
   - Zero `sorry`, `admit`, `native_decide`, custom Lean postulates, or bare `import Mathlib` in
     `BlockComplexity/`, `Companion/`, or `RegistrySolution.lean`.
   - `RegistryChallenge.lean` contains strictly the `16` deliberate statement-side `sorry`
     placeholders (`239` lines, lines `75, 87, 95, 106, 116, 127, 135, 143, 149, 166, 174, 189, 200, 215, 223, 236`).
   - `AUDIT.md` is generated directly by `python3 scripts/audit.py --markdown > AUDIT.md`.
