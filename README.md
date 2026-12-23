# The Block Complexity of Algebraic Numbers Is Effectively Superlinear

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**First public version:** December 10, 2026, 18:52 UTC  
**Preprint:** [Zenodo (`v5`): 10.5281/zenodo.25552385](https://doi.org/10.5281/zenodo.25552385) · [Zenodo (latest version): 10.5281/zenodo.25066953](https://doi.org/10.5281/zenodo.25066953) · [Hexagon: 2612.01123](https://hexagonmath.org/2612.01123) · [MathPreprints: QOOPF.DYDMM](https://mathpreprints.org/QOOPF.DYDMM)  
**Lean 4 source (`v2`, unchanged):** https://github.com/david44hello/paper_block-complexity-algebraic-numbers-effective/tree/v2/lean  
**Cryptographic Timestamps:** https://github.com/david44hello/paper_block-complexity-algebraic-numbers-effective/tree/main/timestamps

[Read the v5 paper](paper/block_complexity_algebraic_numbers_v5.pdf) · [v5 LaTeX source](paper/block_complexity_algebraic_numbers_v5.tex)

## Abstract

We prove that the block complexity of the base-b expansion of a real algebraic irrational number of degree d is effectively superlinear. Building on the effective Subspace and Ridout Theorems announced by Alpöge and an anonymous collaborator in December 2026, we show that for every C ≥ 1 the number of distinct blocks of n digits exceeds Cn for every n beyond an explicit bound, and in fact exceeds c(d) n (log n)^(1/6) / (log log n)^(7/6) for every n beyond an explicit threshold independent of b. This answers a question of Konyagin recorded by Bugeaud in 2008. We also give explicit bounds for stammering prefixes and runs of equal digits (settling Bennett and Bugeaud's open problem on the effective exponent v_b^eff for quadratic irrationals), and for palindromic and stammering prefixes of continued fractions when d ≥ 3. Previously these results were known only in ineffective form, apart from weaker explicit bounds.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_block-complexity-algebraic-numbers-effective/tree/v2/lean (checked with `lake comparator` using `nanoda 0.4.32`). Sixteen auxiliary statements are proved (fifteen unconditional structural results covering base-b stammering certificates, Lemma 2.3(3)–(4) separation bounds, Lemma 2.4 height-box and trace descent, Morse–Hedlund and irrational complexity, and continued-fraction palindrome and stammering lemmas, plus the logarithmic complexity transfer of Theorem 1.2(2), which takes as an explicit hypothesis a uniform sixth-power threshold estimate argued in Proposition 6.1(3) and not proved in Lean), alongside an isolated conditional companion for Theorem 1.3(1) and rational hyperplane descent taking the announced Subspace and Ridout statements as explicit theorem inputs (not formalized in Lean, and not custom Lean axioms); the full effective Theorems 1.1, 1.2, 1.3(2), and 1.4, Lemma 2.5, Proposition 6.1, and Galois-conjugate frame assembly are not formalized as stated. See [`lean/`](lean/) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope and verification instructions.

## Contents

- [`paper/block_complexity_algebraic_numbers_v5.pdf`](paper/block_complexity_algebraic_numbers_v5.pdf) — Preprint PDF (`v5`, 24 pages).
- [`paper/block_complexity_algebraic_numbers_v5.tex`](paper/block_complexity_algebraic_numbers_v5.tex) — Single-file LaTeX source for `v5`.
- [`lean/`](lean/) — Lean 4 formalization (`BlockComplexity` + isolated `Companion`, preserved byte-for-byte from `v2`).
- [`SHA256SUMS`](SHA256SUMS) — Root SHA-256 manifest.

## License

- **Manuscript and LaTeX source (`paper/`):** All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (44 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 23:23:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980993** (`2026-12-20 23:48:41 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (44 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 23:46:58 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980994** (`2026-12-20 23:57:25 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:55:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981282** (`2026-12-23 07:00:14 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
