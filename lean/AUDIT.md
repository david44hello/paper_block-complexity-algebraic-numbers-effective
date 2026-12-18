# Kernel axiom audit

Lean reported dependencies for 19 distinct declarations in 7 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BlockCompanion.rational_subspace_transfer` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockCompanion.ridout_run` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockCompanion.runs_excluded` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockComplexity.CF.actual_palindrome` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockComplexity.CF.algebraic_stammer_denominator` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockComplexity.CF.palindrome_simultaneous` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockComplexity.CF.periodic_quadratic_prefix` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockComplexity.common_height_box` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockComplexity.complexity_certificate` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockComplexity.irrational_complexity` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockComplexity.morse_hedlund` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockComplexity.period_hyperplane_exclusion` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockComplexity.periodic_approximation` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockComplexity.polynomial_separation` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockComplexity.primitive_stammer_point` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockComplexity.rational_of_low_complexity` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockComplexity.rational_separation` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockComplexity.trace_descent` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BlockComplexity.uniform_complexity_transfer` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
