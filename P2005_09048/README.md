# Stable and Consistent Density-Based Clustering via Multiparameter Persistence

Alexander Rolle and Luis Scoccola. [arXiv:2005.09048](https://arxiv.org/abs/2005.09048).

Build with `lake build P2005_09048`.

<!-- BEGIN GENERATED: scope -->

The formalization covers Sections 2–6 and Appendix A, including the probabilistic consistency results. Hierarchical clusterings are functions `ℝⁿ → Clustering X`, and parameters that the paper orders in reverse are negated. Corollary 40 (Gromov–Hausdorff–Wasserstein) is not stated because Mathlib has no Wasserstein distance. Algorithm 2, Theorem 113 (cited), Lemmas 99, 100, 102, 105, 106, 113–117 and 123, Proposition 71 and Remark 127 are not stated.

<!-- END GENERATED: scope -->

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem 38 (kernel linkage is uniformly continuous) | [`theorem38`](Stability.lean#L442) | 0 | **proved** |
| Corollary 39 (degree-Rips is 2-Lipschitz) | [`corollary39`](Stability.lean#L562) | 0 | **proved** |
| Proposition 44 (robust single-linkage discontinuity) | [`proposition44`](Stability.lean#L1096) | 0 | **proved** |
| Proposition 45 (sensitivity to the robust single-linkage parameter) | [`proposition45`](Stability.lean#L1277) | 0 | **proved** |
| Proposition 46 (plug-in discontinuity in the input space) | [`proposition46`](Stability.lean#L1411) | 0 | **proved** |
| Proposition 47 (plug-in discontinuity in the parameters) | [`proposition47`](Stability.lean#L1506) | 0 | **proved** |
| Theorem 58 (λ-linkage is consistent) | [`theorem58`](Consistency.lean#L1798) | 0 | **proved** |
| Theorem 67 (barcodes of hierarchical clusterings) | [`theorem67_exists`](Structure.lean#L324) | 0 | **proved** |
| Proposition 69 (bottleneck stability) | [`proposition69_dist`](Structure.lean#L1270) | 0 | **proved** |
| Theorem 84 (stability of persistence-based flattening) | [`theorem84`](Flattening.lean#L2274) | 0 | **proved** |
| Theorem 108 (γ-linkage is consistent) | [`theorem108`](Consistency.lean#L1668) | 0 | **proved** |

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
| high | Lemma 96 | missing hypothesis | [`lemma96`](Consistency.lean#L263) | formalized | Definition 25 only asks `∫₀^∞ K < ∞`, which does not make `v_s = ∫_{ℝ^d} K(‖x‖/s) dx` finite: `K(r) = (1 + r)⁻²` in `d = 2` has `v_s = ∞`. |
| high | Theorem 108 | missing hypothesis | [`theorem108`](Consistency.lean#L1658) | formalized | The proof normalizes by `v_s` through Lemma 96, so it needs the hypothesis `hK` of `lemma96`. Theorem 58 is an instance with the uniform kernel. |
| high | Theorem 108 | missing hypothesis | [`theorem108`](Consistency.lean#L1658) | formalized | In dimension `0` the statement fails: See `theorem108_dim0_counterexample`. |
| high | Theorem 58 | missing hypothesis | [`theorem58`](Consistency.lean#L1789) | formalized | In dimension `0` the statement fails: See `theorem58_dim0_counterexample`. |
| low | — | imprecise | [`comap`](Defs.lean#L97) | formalized | The paper calls `{ψ⁻¹(Cᵢ)}` a clustering, but a preimage can be empty when `ψ` is not surjective. The paper applies `ψ^*` only to the surjective projections of a correspondence. |
| low | Lemma 88 | imprecise | [`lemma88`](Stability.lean#L84) | formalized | The paper defines `K⁻¹` on `ℝ_{>0}`, so antitonicity is stated on `(0, ∞)`. |

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free.

<!-- END GENERATED: gaps -->

## Changes from the source

<!-- BEGIN GENERATED: changes -->

| Where | Lean | Change |
|:---|:---|:---|
| Lemma 96 | [`lemma96`](Consistency.lean#L263) | Requires a finite Euclidean kernel integral in dimension `d`. |
| Theorem 108 | [`theorem108`](Consistency.lean#L1658) | Requires positive dimension and a finite Euclidean kernel integral in that dimension. |
| Theorem 58 | [`theorem58`](Consistency.lean#L1789) | Requires positive dimension. |
| — | [`comap`](Defs.lean#L97) | Discards empty preimages. This has no effect when `ψ` is surjective. |

<!-- END GENERATED: changes -->

## Proof status

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
|  | [Clustering.lean](Clustering.lean) | 338 | 28 | 0 | 0 | 0 | 178 (<code>dI.eq_1</code>) | 2,653 (<code>bound_of_density_shift</code>) | [<code>theta_le_time</code>](Clustering.lean#L23) | — |
|  | [Consistency.lean](Consistency.lean) | 1,805 | 55 | 1 | 0 | 0 | 777 (<code>consistency_empirical_approx</code>) | 20,874 (<code>consistency_empirical_approx</code>) | [<code>lemma107</code>](Consistency.lean#L430) | — |
|  | [Defs.lean](Defs.lean) | 588 | 2 | 93 | 6 | 0 | 243 (<code>FilteredGraph.mk.injEq</code>) | 1,102 (<code>uniformKernel_integral</code>) | [<code>uniformKernel_integral</code>](Defs.lean#L200) | — |
|  | [Flattening.lean](Flattening.lean) | 2,383 | 94 | 0 | 0 | 0 | 478 (<code>flMatchMap</code>) | 15,117 (<code>flBarcode</code>) | [<code>flThread</code>](Flattening.lean#L1303) | — |
|  | [Stability.lean](Stability.lean) | 1,874 | 66 | 1 | 0 | 0 | 362 (<code>stability_general_le</code>) | 130,907 (<code>stability_rsl_gap</code>) | [<code>corollary39</code>](Stability.lean#L562) | — |
|  | [Structure.lean](Structure.lean) | 2,867 | 63 | 0 | 0 | 0 | 600 (<code>alg_barcode._proof_1_11</code>) | 36,093 (<code>alg_barcode</code>) | [<code>thread_at_node</code>](Structure.lean#L235) | — |
|  | [P2005_09048.lean](../P2005_09048.lean) | 6 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **9,861** | **308** | **95** | **6** | **0** | **777** (<code>consistency_empirical_approx</code>) | **130,907** (<code>stability_rsl_gap</code>) | | |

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
