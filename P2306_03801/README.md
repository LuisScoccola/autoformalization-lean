# Stable Vectorization of Multiparameter Persistent Homology using Signed Barcodes as Measures

David Loiseaux, Luis Scoccola, Mathieu Carrière, Magnus Bakke Botnan, and Steve Oudot. [arXiv:2306.03801v2](https://arxiv.org/abs/2306.03801v2).

Build with `lake build P2306_03801`.

<!-- BEGIN GENERATED: scope -->

The formalization covers Sections 2 and 3 and Appendix A. It does not cover the numerical experiments of Section 4 and Appendices C and D.

<!-- END GENERATED: scope -->

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem 1 (1.) (Hilbert measure stability) | [`theorem1_hilbert`](Stability.lean#L429) | 0 | **proved** |
| Theorem 1 (2.) (Euler measure stability) | [`theorem1_euler`](Stability.lean#L442) | 0 | **proved** |
| Lemma 1 (Euler measure formula) | [`lemma1`](Simplicial.lean#L240) | 0 | **proved** |
| Proposition 3 (Hilbert decomposition signed measure) | [`proposition3`](HilbertMeasure.lean#L424) | 0 | **proved** |
| Theorem 2 (convolution stability) | [`theorem2`](Convolution.lean#L125) | 0 | **proved** |
| Theorem 3 (sliced Wasserstein stability) | [`theorem3_stability`](Sliced.lean#L424) | 0 | **proved** |
| Theorem 3 (sliced Wasserstein kernel, corrected) | [`theorem3_kernel`](Sliced.lean#L572) | 0 | **proved** |

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed. A **partial** result covers
only the stated portion of the source result and is not counted as proved in the index.

<!-- END GENERATED: main -->

## Source gaps

<!-- BEGIN GENERATED: gaps -->

| Severity | Where | Kind | Lean | Status | Note |
|:---|:---|:---|:---|:---|:---|
| high | — | error | [`theorem3_kernel`](Sliced.lean#L563) | formalized | The source claims `‖Φ(μ) - Φ(ν)‖ ≤ 2 SW^α(μ, ν)`. The proof shows `‖Φ(μ) - Φ(ν)‖² = 2 - 2 k_SW^α(μ, ν) ≤ 2 SW^α(μ, ν)`, with the square that the source omits. `theorem3_printed_counterexample` refutes the printed bound. |
| medium | — | proof gap | [`proposition4`](Convolution.lean#L248) | formalized | The proof computes `‖K‖₂² = 1 / (π^{n/2} det(Σ)^{1/2})`, but the value is `1 / (2^n π^{n/2} det(Σ)^{1/2})`. The same factor `2^n` is missing from `⟨K_y, K_z⟩`. The best constant is `2^{n/2}` times smaller, so the printed constant remains valid. |

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free.

<!-- END GENERATED: gaps -->

## Changes from the source

<!-- BEGIN GENERATED: changes -->

| Where | Lean | Change |
|:---|:---|:---|
| — | [`theorem3_kernel`](Sliced.lean#L563) | Bounds the squared Hilbert space norm instead of the norm. |

<!-- END GENERATED: changes -->

## Proof status

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
|  | [Basic.lean](Basic.lean) | 113 | 0 | 21 | 0 | 0 | 114 (<code>IsKernelFunction._proof_1</code>) | 134 (<code>IsKernelFunction._proof_1</code>) | — | — |
|  | [Convolution.lean](Convolution.lean) | 448 | 12 | 1 | 0 | 0 | 1,080 (<code>proposition4</code>) | 25,269 (<code>proposition4</code>) | [<code>gaussian_quadratic_integral</code>](Convolution.lean#L207) | — |
|  | [HilbertMeasure.lean](HilbertMeasure.lean) | 437 | 24 | 0 | 0 | 0 | 271 (<code>P2208_00300.rankAt.eq_1</code>) | 7,131 (<code>rank_interval_sum</code>) | [<code>example4</code>](HilbertMeasure.lean#L230) | — |
|  | [PointMeasures.lean](PointMeasures.lean) | 349 | 10 | 0 | 0 | 0 | 222 (<code>atom_matrix</code>) | 5,159 (<code>atom_matrix</code>) | [<code>assignment_lower</code>](PointMeasures.lean#L193) | — |
|  | [Simplicial.lean](Simplicial.lean) | 267 | 7 | 0 | 0 | 0 | 1,029 (<code>shortComplex_finrank._proof_1_1</code>) | 7,467 (<code>euler_characteristic</code>) | [<code>lemma2</code>](Simplicial.lean#L108) | — |
|  | [Sliced.lean](Sliced.lean) | 733 | 31 | 0 | 0 | 0 | 409 (<code>jordan_dirac_sub</code>) | 11,711 (<code>theorem3_printed_counterexample</code>) | [<code>real_abs_cnd</code>](Sliced.lean#L352) | — |
|  | [Stability.lean](Stability.lean) | 470 | 20 | 0 | 0 | 0 | 877 (<code>diff_grid_natural</code>) | 6,380 (<code>filtration_interpolation</code>) | [<code>finite_kernel_displacement</code>](Stability.lean#L201) | — |
|  | [P2306_03801.lean](../P2306_03801.lean) | 7 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **2,824** | **104** | **22** | **0** | **0** | **1,080** (<code>proposition4</code>) | **25,269** (<code>proposition4</code>) | | |

The shared **Prefix** is the chapter/section; append **File** to recover the filename. The root
module appears last.

- **Lines** includes blank lines and comments.
- **Statements** counts `theorem`, `lemma` and `instance` commands, including private ones.
- **Defs** counts `def`, `abbrev` and `opaque`; **Types** counts `inductive`, `structure` and
  `class`. Generated declarations, constructors and fields are not counted.
- **`sorry`s** counts explicit tokens outside comments, strings and quoted identifiers.
- **Max statement DAG (statement)** is the size of the largest elaborated theorem type;
  **Max proof DAG (proof)** the largest theorem body (hash-consed expression DAG), each with
  the declaration's name. Both include compiler-generated theorems.
- **Max proof dependency footprint** shows the highest absolute proof/vocabulary DAG ratio among
  sorry-free user-written theorems in the file, excluding projections, Lean-recognized
  automatic declarations and names absent from their reported source location. Each cell links to the selected theorem.
  This measures the chosen proof's dependency footprint, not mathematical value or shortest-proof
  complexity. Both sides recursively include dependencies
  from the work, Mathlib and Lean, counting each declaration once per side. The numerator
  expands proof bodies, dependency types and definitions; the denominator expands the statement
  and its vocabulary (including definition bodies, but excluding theorem proofs). Inductive
  constructors and recursor rules count too. Expression DAG sizes are summed per declaration;
  axioms contribute their types but no proof bodies. The name links to the Lean statement.
- **Theorems with `sorry`** lists declarations (of any kind) whose own term contains `sorryAx`.

Generated by [`scripts/update_stats.py`](../scripts/update_stats.py).

<!-- END GENERATED: stats -->
