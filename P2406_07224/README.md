# Differentiability and Optimization of Multiparameter Persistent Homology

Luis Scoccola, Siddharth Setlur, David Loiseaux, Mathieu Carrière and Steve Oudot. [arXiv:2406.07224](https://arxiv.org/abs/2406.07224).

Build with `lake build P2406_07224`.

<!-- BEGIN GENERATED: scope -->

The formalization covers Sections 2–3 and Appendices A, C, D and E. Filtrations, homology and the Hilbert decomposition signed measure come from the `Persistence`, `P2112_11901` and `P2306_03801` libraries. The rank decomposition signed measure (Definition A.3), the semialgebraic and o-minimal versions, the convergence result Proposition B.2 (Davis et al. 2020) and the experiments are not stated.

<!-- END GENERATED: scope -->

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem 1.1 (semilinearity and intrinsic Clarke Jacobian pullback) | [`theorem1_1`](Descriptors.lean#L299) | 0 | **partial**: proves the intrinsic Clarke Jacobian pullback, but not stochastic subgradient convergence. Lean: proved |
| Theorem 1.2 (Hilbert decomposition and landscape determined on grids) | [`theorem1_2`](Landscape.lean#L608) | 0 | **proved** |
| Theorem 3.19 (determined on grids implies semilinear) | [`theorem3_19`](Descriptors.lean#L134) | 0 | **proved** |
| Corollary 3.13 (cells are open convex semilinear) | [`corollary3_13`](Cells.lean#L277) | 0 | **proved** |
| Proposition D.5 (sorted Hilbert decomposition) | [`propositionD_5`](Hilbert.lean#L379) | 0 | **proved** |
| Proposition D.8 (evaluated landscape) | [`propositionD_8`](Landscape.lean#L600) | 0 | **proved** |
| Proposition E.3 (Lipschitz Hilbert decomposition) | [`propositionE_3`](Stability.lean#L624) | 0 | **proved** |
| Proposition E.4 (locally Lipschitz objectives) | [`propositionE_4`](Stability.lean#L779) | 0 | **proved** |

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
| low | — | imprecise | [`IsSemilinearSet`](Basic.lean#L27) | formalized | The paper defines a semilinear set as a finite union of sets `{P = 0}` and `{P > 0}` with `deg P ≤ 1`. Under that reading the open quadrant `{x > 0, y > 0}` of `ℝ²` is not semilinear, but the proofs of Lemmas 3.5 and 3.9 use finite intersections of such sets. |
| low | Proposition 3.20 | imprecise | [`proposition3_20`](Descriptors.lean#L173) | formalized | The paper speaks of the Clarke differential of `α&#124;cell(f)`, but `cell(f)` is not open in `(ℝⁿ)^K` in general, and the paper does not define the Clarke differential of a function on a non-open set. |
| low | Proposition 3.15 | typo | [`proposition3_15`](Descriptors.lean#L89) | formalized | The proof writes `ord_h = h` where `ord_f = h` is meant. |
| low | Theorem 1.1 | typo | [`theorem1_1`](Descriptors.lean#L293) | formalized | Proposition B.2 writes the loss as `L := Φ ∘ E ∘ α`, where `E ∘ α ∘ Φ` is meant. |

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free.

<!-- END GENERATED: gaps -->

## Changes from the source

<!-- BEGIN GENERATED: changes -->

| Where | Lean | Change |
|:---|:---|:---|
| — | [`IsSemilinearSet`](Basic.lean#L27) | Allows finite intersections as well as finite unions. |
| Proposition 3.20 | [`proposition3_20`](Descriptors.lean#L173) | States a factorization through the linear bijection instead of a formula for Clarke differentials. |
| — | [`proposition3_20_jacobian`](Descriptors.lean#L255) | Use the intrinsic cell space, where the cell is open, to state the pullback. |
| Theorem 1.1 | [`theorem1_1`](Descriptors.lean#L293) | Proposition B.2 and the convergence conclusion are not stated. The Jacobian is intrinsic to the cell, which need not be open in the ambient space of all filters. |
| Example 3.23 | [`example3_23`](Stability.lean#L1171) | Requires a positive Lipschitz constant `L`. The bound at `L = 0` would fail for a nonzero constant `ψ` and different total masses because `0 · ∞ = 0`. |

<!-- END GENERATED: changes -->

## Proof status

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
|  | [Basic.lean](Basic.lean) | 267 | 3 | 46 | 3 | 0 | 135 (<code>cstar._proof_2</code>) | 1,029 (<code>sub_le_add_of_nonneg</code>) | [<code>sub_le_add_of_nonneg</code>](Basic.lean#L230) | — |
|  | [Cells.lean](Cells.lean) | 287 | 23 | 0 | 0 | 0 | 226 (<code>corollary3_13</code>) | 2,503 (<code>lemma3_12</code>) | [<code>rank_eq_of_comparisons</code>](Cells.lean#L35) | — |
|  | [Descriptors.lean](Descriptors.lean) | 311 | 14 | 5 | 0 | 0 | 1,083 (<code>theorem1_1</code>) | 7,039 (<code>clarkeJacobian_pullback</code>) | [<code>proposition3_20</code>](Descriptors.lean#L181) | — |
|  | [Hilbert.lean](Hilbert.lean) | 431 | 23 | 0 | 0 | 0 | 743 (<code>diff_at_gen_val</code>) | 6,639 (<code>propositionD_5</code>) | [<code>propositionD_5</code>](Hilbert.lean#L379) | — |
|  | [Landscape.lean](Landscape.lean) | 613 | 22 | 0 | 0 | 0 | 743 (<code>diff_at_gen_val</code>) | 12,056 (<code>homRank_congr</code>) | [<code>sl_grid_landscape</code>](Landscape.lean#L565) | — |
|  | [Stability.lean](Stability.lean) | 1,210 | 40 | 1 | 0 | 0 | 842 (<code>chain_inclusion</code>) | 10,663 (<code>oriented_homology_iso</code>) | [<code>lemmaE_1</code>](Stability.lean#L446) | — |
|  | [P2406_07224.lean](../P2406_07224.lean) | 6 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **3,125** | **125** | **52** | **3** | **0** | **1,083** (<code>theorem1_1</code>) | **12,056** (<code>homRank_congr</code>) | | |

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
