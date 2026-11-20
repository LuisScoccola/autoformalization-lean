# Counts and end-curves in two-parameter persistence

Thomas Brüstle, Steve Oudot, Luis Scoccola, and Hugh Thomas. [arXiv:2505.13412v2](https://arxiv.org/abs/2505.13412v2).

Build with `lake build P2505_13412`.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem A (equivalent counts) | `theoremA` | 10 | open (contains `sorry`) |
| Theorem B (slice monotonicity) | `theoremB` | 1 | open (contains `sorry`) |
| Corollary C (dimension and spread bounds) | `corollaryC` | 1 | open (contains `sorry`) |
| Theorem D (Betti tables from end-curves) | `theoremD` | 3 | open (contains `sorry`) |
| Corollary E (generator bound) | `corollaryE` | 3 | open (contains `sorry`) |
| Corollary E (simplicial homology bound) | `corollaryE_simplicial` | 5 | open (contains `sorry`) |
| Theorem F (boundary component decomposition) | `theoremF` | 9 | open (contains `sorry`) |
| Corollary G (classification of finite spread sums) | `corollaryG` | 10 | open (contains `sorry`) |

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed.

<!-- END GENERATED: main -->

## Source gaps

<!-- BEGIN GENERATED: gaps -->

| Severity | Where | Kind | Lean | Status | Note |
|:---|:---|:---|:---|:---|:---|
| high | Lemma 8.3 | error | [`lemma8_3`](Algorithms.lean#L45) | open (`sorry`) | The dual dense matrix has at most q² entries, not O(pq) in general. |
| high | Proposition 8.1 | error | [`proposition8_1`](Algorithms.lean#L51) | open (`sorry`) | The dense death presentation has a quadratic bound in q. |
| high | Lemma 8.3 | error | [`dense_bound_counterexample`](Algorithms.lean#L64) | open (`sorry`) | The modules k[x,y]/(x,y)^n have linear input and quadratic output. |
| high | Lemma 5.2 | error | [`square_j_multiplicity`](Betti.lean#L112) | open (`sorry`) | The equalizer counts more than type j. Use the intersection of the incoming images modulo the diagonal image. |
| high | — | error | [`cycleGradeTrace`](BoundaryCycles.lean#L58) | formalized | Every additional pair of switches records one additional occurrence of the grade. |
| high | Lemma 6.13 | error | [`lemma6_13`](BoundaryCycles.lean#L66) | open (`sorry`) | The repaired construction retains run lengths and has an inverse up to rotation. |
| high | Construction 6.3 | error | [`boundaryQuiver`](BoundaryQuiver.lean#L55) | formalized | Use vertical shifts in the vertical chains of Figure 4. |
| high | Construction 6.3 | error | [`boundary_admissibility_counterexample`](BoundaryQuiver.lean#L112) | open (`sorry`) | A death fork with a diagonal map at its east end need not satisfy the first incoming relation. |
| high | — | error | [`path_zeroPair`](StringWords.lean#L98) | open (`sorry`) | The action is covariant from the source occurrence to the target occurrence. |
| high | Theorem 2.2 | error | [`band_iso_iff`](StringWords.lean#L177) | open (`sorry`) | Reversing the primitive period inverts its Laurent operator. |
| high | Construction 6.3 | missing hypothesis | [`boundaryArrows_zero`](BoundaryQuiver.lean#L99) | open (`sorry`) | All four compositions involving diagonal arrows must vanish. |
| high | Lemma 4.15 | missing hypothesis | [`lemma4_15`](Slices.lean#L89) | open (`sorry`) | For the finite-support count, the pullback must have finite support. |
| low | Lemma 5.5 | typo | [`lemma5_5`](Betti.lean#L154) | open (`sorry`) | The death square is translated by one diagonal step. |

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free.

<!-- END GENERATED: gaps -->

## Changes to the source

<!-- BEGIN GENERATED: changes -->

_No changes recorded yet._

<!-- END GENERATED: changes -->

## Lean status

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
|  | [Algorithms.lean](Algorithms.lean) | 72 | 4 | 3 | 0 | 4 | 586 (<code>lemma8_2</code>) | 1,745 (<code>gradeDual._proof_6</code>) | — | <code>dense_bound_counterexample</code>, <code>lemma8_2</code>, <code>lemma8_3</code>, <code>proposition8_1</code> |
|  | [Basic.lean](Basic.lean) | 105 | 5 | 28 | 0 | 0 | 223 (<code>incoming._proof_2</code>) | 446 (<code>deathX._proof_1</code>) | [<code>cubeStep_nonneg</code>](Basic.lean#L95) | — |
|  | [Betti.lean](Betti.lean) | 195 | 15 | 23 | 3 | 12 | 685 (<code>lemmaB_8</code>) | 755 (<code>lemmaB_8</code>) | [<code>southwest_le_northwest</code>](Betti.lean#L24) | <code>SquareKind.convex</code>, <code>corollaryE</code>, <code>dots_are_dots</code>, <code>koszulD1_comp_D2</code>, <code>koszul_eq_minimal_generators</code>, <code>lemma5_1</code>, <code>lemma5_2</code>, <code>lemma5_5</code>, <code>lemmaB_7</code>, <code>lemmaB_8</code>, <code>square_j_multiplicity</code>, <code>theoremD</code> |
|  | [Boundary.lean](Boundary.lean) | 106 | 5 | 11 | 3 | 3 | 1,344 (<code>BoundaryMap.mk.inj</code>) | 3,016 (<code>BoundaryMap.mk.injEq</code>) | [<code>incoming_natural</code>](Boundary.lean#L74) | <code>boundaryIso</code>, <code>closedDeath_ephemeral</code>, <code>closedDeath_pfd</code> |
|  | [BoundaryCycles.lean](BoundaryCycles.lean) | 106 | 7 | 13 | 2 | 5 | 139 (<code>ClosedGradeCurve.mk.injEq</code>) | 373 (<code>ClosedGradeCurve.mk.injEq</code>) | — | <code>band_component</code>, <code>cycle_preferred</code>, <code>lemma6_13</code>, <code>preferred_follows</code>, <code>proposition6_14</code> |
|  | [BoundaryDecomposition.lean](BoundaryDecomposition.lean) | 84 | 8 | 6 | 1 | 8 | 180 (<code>spread_boundary_component</code>) | 249 (<code>spread_boundary_component</code>) | — | <code>corollaryG</code>, <code>lemmaA_2</code>, <code>lemmaA_5</code>, <code>proposition6_15</code>, <code>proposition6_16</code>, <code>spread_boundary_component</code>, <code>spread_boundary_injective</code>, <code>theoremF</code> |
|  | [BoundaryQuiver.lean](BoundaryQuiver.lean) | 130 | 7 | 11 | 3 | 7 | 3,063 (<code>BoundaryArrows.mk.injEq</code>) | 5,076 (<code>BoundaryArrows.mk.injEq</code>) | — | <code>boundaryArrows_exists</code>, <code>boundaryArrows_zero</code>, <code>boundaryQuiver_isString</code>, <code>boundaryRep_finite</code>, <code>boundary_admissibility_counterexample</code>, <code>boundary_admissible</code>, <code>lemma6_4</code> |
|  | [Counts.lean](Counts.lean) | 207 | 17 | 20 | 2 | 14 | 519 (<code>corollary4_8</code>) | 1,782 (<code>countSignedBarcode._proof_1</code>) | — | <code>compressed_decomposition</code>, <code>corollary4_5</code>, <code>corollary4_6</code>, <code>corollary4_7</code>, <code>corollary4_8</code>, <code>dimHom_additive</code>, <code>hom_bases</code>, <code>proposition3_13</code>, <code>proposition3_18</code>, <code>proposition4_3</code>, <code>spreadRank_additive</code>, <code>theorem4_4</code>, <code>theoremA</code>, <code>zeroExtension_exists</code> |
|  | [CurveData.lean](CurveData.lean) | 62 | 3 | 8 | 3 | 2 | 154 (<code>CurveDecomposition.mk.sizeOf_spec</code>) | 318 (<code>CurveFamily.multiplicity_finite</code>) | [<code>CurveFamily.multiplicity_finite</code>](CurveData.lean#L40) | <code>curve_indecomposable</code>, <code>spread_ephemeral_iff</code> |
|  | [EndCurves.lean](EndCurves.lean) | 69 | 6 | 7 | 0 | 5 | 100 (<code>corollary3_5</code>) | 150 (<code>corollary3_5</code>) | — | <code>curveDecomposition_finite</code>, <code>endObjects_ephemeral</code>, <code>endObjects_finite</code>, <code>extendedCount_finite</code>, <code>theorem3_4</code> |
|  | [EphemeralWords.lean](EphemeralWords.lean) | 68 | 7 | 5 | 0 | 6 | 163 (<code>gridArrow_zero</code>) | 235 (<code>gridArrow_zero</code>) | [<code>GridArrow.step_nonneg</code>](EphemeralWords.lean#L17) | <code>gridArrow_zero</code>, <code>gridQuiverIso_lift</code>, <code>gridQuiver_curveSum</code>, <code>gridQuiver_isString</code>, <code>gridQuiver_no_cycle</code>, <code>gridWord_curve</code> |
|  | [Examples.lean](Examples.lean) | 39 | 2 | 4 | 0 | 2 | 149 (<code>figure9</code>) | 689 (<code>nonmonotoneSupport._proof_1</code>) | — | <code>figure10</code>, <code>figure9</code> |
|  | [Invariants.lean](Invariants.lean) | 126 | 6 | 14 | 2 | 6 | 468 (<code>limitToColimit_eq</code>) | 541 (<code>limitToColimit_eq</code>) | — | <code>corollary3_11</code>, <code>lemmaB_1</code>, <code>lemmaB_2</code>, <code>limitToColimit_eq</code>, <code>proposition3_10</code>, <code>spreadRank_segment</code> |
|  | [Simplicial.lean](Simplicial.lean) | 65 | 3 | 7 | 1 | 3 | 309 (<code>FiniteBifiltration.erase._proof_2</code>) | 1,183 (<code>FiniteBifiltration.erase._proof_1</code>) | — | <code>FiniteBifiltration.diff_squared</code>, <code>FiniteBifiltration.homology_pfd</code>, <code>corollaryE_simplicial</code> |
|  | [Slices.lean](Slices.lean) | 129 | 15 | 9 | 0 | 15 | 926 (<code>lemma4_12</code>) | 1,119 (<code>lemma4_12</code>) | — | <code>contiguous_refinement</code>, <code>corollaryC</code>, <code>count1_eq_barcode</code>, <code>lemma4_10</code>, <code>lemma4_11</code>, <code>lemma4_12</code>, <code>lemma4_14</code>, <code>lemma4_15</code>, <code>lemma4_16</code>, <code>lemma4_2</code>, <code>lemma4_9</code>, <code>lemmaB_5</code>, <code>proposition4_1</code>, <code>theoremB</code>, <code>theoremB_6</code> |
|  | [StringQuiver.lean](StringQuiver.lean) | 97 | 1 | 10 | 5 | 0 | 564 (<code>BoundQuiver.sum_ι_cast_assoc</code>) | 1,215 (<code>BoundQuiver.sum._proof_5</code>) | [<code>BoundQuiver.sum_ι_cast</code>](StringQuiver.lean#L52) | — |
|  | [StringWords.lean](StringWords.lean) | 184 | 8 | 19 | 5 | 8 | 291 (<code>BoundQuiver.PathWord.mk.injEq</code>) | 898 (<code>BoundQuiver.PathWord.mk.injEq</code>) | — | <code>BoundQuiver.atomic_indecomposable</code>, <code>BoundQuiver.band_iso_iff</code>, <code>BoundQuiver.cycle_zeroPair</code>, <code>BoundQuiver.path_zeroPair</code>, <code>BoundQuiver.string_classification</code>, <code>BoundQuiver.string_classification_unique</code>, <code>BoundQuiver.string_iso_iff</code>, <code>BoundQuiver.string_not_band</code> |
|  | [P2505_13412.lean](../P2505_13412.lean) | 17 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **1,861** | **119** | **198** | **30** | **100** | **3,063** (<code>BoundaryArrows.mk.injEq</code>) | **5,076** (<code>BoundaryArrows.mk.injEq</code>) | | |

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
