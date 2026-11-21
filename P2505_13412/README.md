# Counts and end-curves in two-parameter persistence

Thomas Brüstle, Steve Oudot, Luis Scoccola, and Hugh Thomas. [arXiv:2505.13412v2](https://arxiv.org/abs/2505.13412v2).

Build with `lake build P2505_13412`.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem A (equivalent counts) | `theoremA` | 1 | open |
| Theorem B (slice monotonicity) | `theoremB` | 1 | open |
| Corollary C (dimension and spread bounds) | `corollaryC` | 1 | open |
| Theorem D (Betti tables from end-curves) | `theoremD` | 1 | open |
| Corollary E (generator bound) | `corollaryE` | 1 | open |
| Corollary E (simplicial homology bound) | `corollaryE_simplicial` | 1 | open |
| Theorem F (boundary component decomposition) | `theoremF` | 1 | open |
| Corollary G (classification of finite spread sums) | `corollaryG` | 1 | open |

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed.

<!-- END GENERATED: main -->

## Source gaps

<!-- BEGIN GENERATED: gaps -->

| Severity | Where | Kind | Lean | Status | Note |
|:---|:---|:---|:---|:---|:---|
| high | Lemma 8.3 | error | [`lemma8_3`](Algorithms.lean#L540) | formalized | The dual dense matrix has at most q² entries, not O(pq) in general. |
| high | Proposition 8.1 | error | [`proposition8_1`](Algorithms.lean#L917) | formalized | The dense death presentation has a quadratic bound in q. |
| high | Lemma 8.3 | error | [`dense_bound_counterexample`](Algorithms.lean#L1322) | formalized | The modules k[x,y]/(x,y)^n have linear input and quadratic output. |
| high | Lemma 5.2 | error | [`square_j_multiplicity`](Betti.lean#L1326) | formalized | The equalizer counts more than type j. Use the intersection of the incoming images modulo the diagonal image. |
| high | — | error | [`cycleGradeTrace`](BoundaryCycles.lean#L174) | formalized | Every additional pair of switches records one additional occurrence of the grade. |
| high | Lemma 6.13 | error | [`lemma6_13`](BoundaryCycles.lean#L1610) | formalized | The repaired construction retains run lengths and has an inverse up to rotation. |
| high | Construction 6.3 | error | [`boundaryQuiver`](BoundaryQuiver.lean#L55) | formalized | Use vertical shifts in the vertical chains of Figure 4. |
| high | Construction 6.3 | error | [`boundary_admissibility_counterexample`](BoundaryQuiver.lean#L351) | formalized | A death fork with a diagonal map at its east end need not satisfy the first incoming relation. |
| high | — | error | [`path_zeroPair`](StringWords.lean#L188) | formalized | The action is covariant from the source occurrence to the target occurrence. |
| high | Theorem 2.2 | error | [`band_iso_iff`](StringWords.lean#L4013) | formalized | Reversing the primitive period inverts its Laurent operator. |
| high | Construction 6.3 | missing hypothesis | [`boundaryArrows_zero`](BoundaryQuiver.lean#L227) | formalized | All four compositions involving diagonal arrows must vanish. |
| high | Lemma 4.15 | missing hypothesis | [`lemma4_15`](Slices.lean#L1227) | formalized | For the finite-support count, the pullback must have finite support. |
| low | Lemma 5.5 | typo | [`lemma5_5`](Betti.lean#L1668) | formalized | The death square is translated by one diagonal step. |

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
|  | [Algorithms.lean](Algorithms.lean) | 1,390 | 54 | 3 | 0 | 0 | 1,189 (<code>dual_koszul_ranks</code>) | 16,460 (<code>death_dual_birth</code>) | [<code>extend_to_two</code>](Algorithms.lean#L949) | — |
|  | [BandRealization.lean](BandRealization.lean) | 1,291 | 101 | 25 | 2 | 0 | 2,849 (<code>BandComparisons.mk.injEq</code>) | 69,820 (<code>port_table</code>) | [<code>coordY</code>](BandRealization.lean#L418) | — |
|  | [Basic.lean](Basic.lean) | 105 | 5 | 28 | 0 | 0 | 223 (<code>incoming._proof_2</code>) | 446 (<code>deathX._proof_1</code>) | [<code>cubeStep_nonneg</code>](Basic.lean#L95) | — |
|  | [Betti.lean](Betti.lean) | 2,543 | 80 | 23 | 3 | 0 | 4,072 (<code>dot_diagonal_quotient_rank._proof_1_2</code>) | 34,814 (<code>square_has_retract</code>) | [<code>lemma5_1</code>](Betti.lean#L1222) | — |
|  | [Boundary.lean](Boundary.lean) | 150 | 5 | 11 | 3 | 0 | 1,344 (<code>BoundaryMap.mk.inj</code>) | 4,055 (<code>boundaryIso</code>) | [<code>closedDeath_pfd</code>](Boundary.lean#L44) | — |
|  | [BoundaryCycles.lean](BoundaryCycles.lean) | 1,745 | 73 | 14 | 2 | 0 | 229 (<code>encode_grade_runs</code>) | 46,738 (<code>preferred_follows</code>) | [<code>listRotates_symm</code>](BoundaryCycles.lean#L655) | — |
|  | [BoundaryDecomposition.lean](BoundaryDecomposition.lean) | 2,192 | 76 | 17 | 3 | 0 | 1,754 (<code>boundary_birth_correction</code>) | 16,933 (<code>boundary_interacts_pair</code>) | [<code>spread_finite_of_mono</code>](BoundaryDecomposition.lean#L2093) | — |
|  | [BoundaryQuiver.lean](BoundaryQuiver.lean) | 837 | 28 | 11 | 3 | 0 | 18,843 (<code>lemma6_4._proof_1_3</code>) | 18,574 (<code>boundaryQuiver_isString</code>) | [<code>boundary_support_pfd</code>](BoundaryQuiver.lean#L332) | — |
|  | [Counts.lean](Counts.lean) | 2,269 | 89 | 20 | 2 | 0 | 1,295 (<code>spread_radical_selector._proof_1_1</code>) | 15,225 (<code>proposition3_18</code>) | [<code>compressed_decomposition</code>](Counts.lean#L1092) | — |
|  | [CurveData.lean](CurveData.lean) | 165 | 4 | 8 | 3 | 0 | 197 (<code>curve_end_scalar</code>) | 3,880 (<code>curve_end_scalar</code>) | [<code>curve_indecomposable</code>](CurveData.lean#L129) | — |
|  | [EndCurves.lean](EndCurves.lean) | 341 | 16 | 7 | 0 | 0 | 1,403 (<code>curve_sigma_component</code>) | 5,445 (<code>extendedCount_finite</code>) | [<code>curve_decomposition_locallyFinite</code>](EndCurves.lean#L88) | — |
|  | [EphemeralWords.lean](EphemeralWords.lean) | 526 | 23 | 5 | 0 | 0 | 354 (<code>grid_occurrences_map_single</code>) | 7,444 (<code>gridWord_curve</code>) | [<code>gridQuiver_no_cycle</code>](EphemeralWords.lean#L159) | — |
|  | [Examples.lean](Examples.lean) | 270 | 8 | 4 | 0 | 0 | 198 (<code>xyImageDimension</code>) | 13,434 (<code>figure10</code>) | [<code>indicatorRank</code>](Examples.lean#L19) | — |
|  | [Invariants.lean](Invariants.lean) | 276 | 15 | 14 | 2 | 0 | 468 (<code>limitToColimit_eq</code>) | 3,883 (<code>spreadRank_segment</code>) | [<code>limitToColimit_eq</code>](Invariants.lean#L211) | — |
|  | [Simplicial.lean](Simplicial.lean) | 230 | 5 | 7 | 1 | 0 | 1,291 (<code>corollaryE_simplicial._proof_1_1</code>) | 7,238 (<code>FiniteBifiltration.diff_squared</code>) | [<code>FiniteBifiltration.homology_pfd</code>](Simplicial.lean#L148) | — |
|  | [Slices.lean](Slices.lean) | 2,630 | 110 | 9 | 0 | 0 | 1,289 (<code>rank_kernel_square._proof_1_1</code>) | 14,403 (<code>interval_split</code>) | [<code>grid_zero_cut</code>](Slices.lean#L2017) | — |
|  | [StringQuiver.lean](StringQuiver.lean) | 97 | 1 | 10 | 5 | 0 | 564 (<code>BoundQuiver.sum_ι_cast_assoc</code>) | 1,215 (<code>BoundQuiver.sum._proof_5</code>) | [<code>BoundQuiver.sum_ι_cast</code>](StringQuiver.lean#L52) | — |
|  | [StringWords.lean](StringWords.lean) | 4,033 | 140 | 19 | 5 | 1 | 1,149 (<code>BoundQuiver.occurrence_relabel_apply_single</code>) | 16,964 (<code>BoundQuiver.pfd_sum_cancel</code>) | [<code>BoundQuiver.finite_relation_minimal</code>](StringWords.lean#L1785) | <code>BoundQuiver.string_classification</code> |
|  | [P2505_13412.lean](../P2505_13412.lean) | 17 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **21,107** | **833** | **235** | **34** | **1** | **18,843** (<code>lemma6_4._proof_1_3</code>) | **69,820** (<code>port_table</code>) | | |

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
