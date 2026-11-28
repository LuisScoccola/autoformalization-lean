# Approximate and discrete Euclidean vector bundles

Luis Scoccola and Jose A. Perea. [arXiv:2104.07563](https://arxiv.org/abs/2104.07563).

Build with `lake build P2104_07563`.

<!-- BEGIN GENERATED: scope -->

The formalization covers Sections 3–4, the discrete notions of Section 5, the map `sw₁` of Section 6 and the matrix lemmas of Appendix A. Covers are finite and frames live in a finite ambient space, in place of countable covers and the infinite Grassmannian. Mathlib has no Stiefel–Whitney or Euler classes, Pin groups, systoles, reach, nerve lemma or the result of Niyogi, Smale and Weinberger, so Proposition 5.7, Theorem 5.15, Theorem 6.6, Propositions 6.8, 6.10 and 6.13 and the maps `eu` and `sw₂` are not stated. Section 7 (experiments) is not covered.

<!-- END GENERATED: scope -->

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem 4.21 (stability of the classifying map) | [`theorem4_21`](Cocycles.lean#L1163) | 0 | **proved** |
| Theorem 4.27 (approximate cocycles are close to exact ones) | [`theorem4_27`](Cocycles.lean#L1437) | 0 | **proved** |
| Lemma 4.13 (Procrustes witnesses form an approximate cocycle) | [`lemma4_13`](Cocycles.lean#L666) | 0 | **proved** |
| Lemma 5.10 (averaging identity and discrete cocycle from samples) | [`lemma5_10`](Discrete.lean#L327) | 0 | **proved** |
| Theorem C, sw1 part (stability of the first Stiefel–Whitney class) | [`theoremC_sw1`](Discrete.lean#L489) | 0 | **proved** |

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
| high | Lemma 4.10 | error | [`lemma4_10`](Cocycles.lean#L431) | formalized | The printed coefficient `√2` is false. Exact witnesses `Φ_iᵗ Φ_j` of frames on a one-point base, with `Φ = id` and `Ψ` given by rotations with cosine `4/5`, have `d_T ≤ 1` and `d_Z > √2` (`lemma4_10_counterexample`). The printed proof bounds `‖Φ_iᵗ Φ_j - Ψ_iᵗ Ψ_j‖` by `√2 ‖Φ_i - Ψ_i‖` alone, which ignores the change in `Φ_j`. |
| medium | — | proof gap | [`lemmaA_9`](Appendix.lean#L449) | formalized | The last step of the printed proof reads `‖X - id‖ ≤ ‖X - id‖`, a tautology, so the bound that the proof needs is not shown. |
| low | Lemma 4.20 | imprecise | [`lemma4_20`](Cocycles.lean#L1031) | formalized | The source states `‖mu(Ω)_jk - nu(Ω)_jk‖ < 2ε`; its proof bounds `‖mu(Ω)_jk - (Θ · nu(Ω))_jk‖` instead. |
| low | Lemma 4.12 | typo | [`lemma4_12`](Cocycles.lean#L600) | formalized | The source says "`Φ` and `Ψ` are `ε`-approximate cocycles"; it means local trivializations. |
| low | Lemma 4.30 | typo | [`lemma4_30`](Cocycles.lean#L1556) | formalized | The source assumes `ε > r(Ω)`, where the bound is trivial; the intended hypothesis is `ε < r(Ω)`. |
| low | Lemma 5.10 | typo | [`lemma5_10_frames`](Discrete.lean#L209) | formalized | The source writes `Gr(n, d)` for `Gr(d, n)`. |

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free.

<!-- END GENERATED: gaps -->

## Changes from the source

<!-- BEGIN GENERATED: changes -->

| Where | Lean | Change |
|:---|:---|:---|
| Lemma 4.10 | [`lemma4_10`](Cocycles.lean#L431) | Uses coefficient `2` instead of `√2`. |
| Lemma 4.20 | [`lemma4_20`](Cocycles.lean#L1031) | Bounds the distance `d_Ȟ` between the two classes rather than the norm between their representatives. |
| Lemma 4.30 | [`lemma4_30`](Cocycles.lean#L1556) | Uses truncated subtraction, so the bound holds without a hypothesis comparing `ε` and `r(Ω)`. |
| Lemma 5.10 | [`lemma5_10`](Discrete.lean#L324) | Realize the Čech complex by barycentric vectors with weights that vanish outside the open stars. Compare the classifying maps after inclusion into complementary blocks of a common finite thickened Grassmannian, rather than in the original ambient dimension. The discrete cocycle uses symmetric witnesses as in Construction 4.8. |

<!-- END GENERATED: changes -->

## Proof status

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
|  | [Appendix.lean](Appendix.lean) | 953 | 59 | 0 | 0 | 0 | 335 (<code>polar_sqrt_eq</code>) | 11,892 (<code>lemmaA_3_exists</code>) | [<code>lemmaA_3_exists</code>](Appendix.lean#L192) | — |
|  | [Basic.lean](Basic.lean) | 239 | 0 | 37 | 3 | 0 | 267 (<code>Cochain.mk.inj</code>) | 497 (<code>Cochain.mk.injEq</code>) | — | — |
|  | [Cocycles.lean](Cocycles.lean) | 1,584 | 93 | 0 | 0 | 0 | 368 (<code>commonWitness_blockHomotopy</code>) | 11,168 (<code>lemma4_10_counterexample</code>) | [<code>projected_polar_frame</code>](Cocycles.lean#L1320) | — |
|  | [Discrete.lean](Discrete.lean) | 520 | 25 | 6 | 0 | 0 | 1,079 (<code>lemma5_10</code>) | 13,338 (<code>lemma5_10</code>) | [<code>polar_edge</code>](Discrete.lean#L69) | — |
|  | [P2104_07563.lean](../P2104_07563.lean) | 4 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **3,300** | **177** | **43** | **3** | **0** | **1,079** (<code>lemma5_10</code>) | **13,338** (<code>lemma5_10</code>) | | |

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
