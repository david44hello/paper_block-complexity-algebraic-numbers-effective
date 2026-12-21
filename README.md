# The Block Complexity of Algebraic Numbers Is Effectively Superlinear

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (First version: December 9, 2026; This version: December 20, 2026)  
**Preprint:** [Zenodo (`v4`): 10.5281/zenodo.25466678](https://doi.org/10.5281/zenodo.25466678) · [Zenodo (`v3`): 10.5281/zenodo.25466063](https://doi.org/10.5281/zenodo.25466063) · [Zenodo (latest version): 10.5281/zenodo.25066953](https://doi.org/10.5281/zenodo.25066953) · [Hexagon: 2612.01123](https://hexagonmath.org/2612.01123)  
**Lean 4 formalization (`v2`, unchanged):** https://github.com/david44hello/paper_block-complexity-algebraic-numbers-effective/tree/v2/lean  
**Cryptographic Timestamps:** https://github.com/david44hello/paper_block-complexity-algebraic-numbers-effective/tree/main/timestamps

[Read the v4 paper](paper/block_complexity_algebraic_numbers_v4.pdf) · [v4 LaTeX source](paper/block_complexity_algebraic_numbers_v4.tex)

## Abstract

We prove that the block complexity of the base-b expansion of a real algebraic irrational number of degree d is effectively superlinear. Building on the effective Subspace and Ridout Theorems announced by Alpöge and an anonymous collaborator in December 2026, we show that for every C ≥ 1 the number of distinct blocks of n digits exceeds Cn for every n beyond an explicit bound, and in fact exceeds c(d) n (log n)^(1/6) / (log log n)^(7/6) for every n beyond an explicit threshold independent of b. This answers a question of Konyagin recorded by Bugeaud in 2008. We also give explicit bounds for stammering prefixes and runs of equal digits (settling Bennett and Bugeaud's open problem on the effective exponent v_b^eff for quadratic irrationals), and for palindromic and stammering prefixes of continued fractions when d ≥ 3. Previously these results were known only in ineffective form, apart from weaker explicit bounds. Selected results of this paper are formalized in Lean.

## Lean 4 Formalization

Selected structural lemmas of this paper are formalized in [`lean/`](lean/) in Lean 4 with zero custom axioms and checked with `lake comparator` and `nanoda 0.4.32`: 16 unconditional Comparator targets covering base-b stammering certificates, Lemma 2.3 separation, Lemma 2.4 height-box and trace descent, Morse–Hedlund and irrational complexity, continued-fraction palindrome and stammering structural lemmas, and the logarithmic complexity transfer of Theorem 1.2(2), plus an isolated conditional companion for Ridout/Subspace interfaces; the full effective Theorems 1.1–1.4, Proposition 6.1, and Galois-conjugate frame assembly remain outside the Lean formalization. See the documentation inside [`lean/`](lean/) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope and verification instructions.

## Contents

- [`paper/block_complexity_algebraic_numbers_v4.pdf`](paper/block_complexity_algebraic_numbers_v4.pdf) — Preprint PDF (`v4`, 24 pages).
- [`paper/block_complexity_algebraic_numbers_v4.tex`](paper/block_complexity_algebraic_numbers_v4.tex) — Single-file LaTeX source for `v4`.
- [`lean/`](lean/) — Lean 4 formalization (`BlockComplexity` + isolated `Companion`, preserved byte-for-byte from `v2` / `v2.01`).
- [`SHA256SUMS`](SHA256SUMS) — Root SHA-256 manifest.

## License

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (44 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 23:23:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980993** (`2026-12-20 23:48:41 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (44 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 23:46:58 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980994** (`2026-12-20 23:57:25 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
