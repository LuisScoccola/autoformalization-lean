# Multi-Parameter Persistence Modules are Generically Indecomposable

Ulrich Bauer and Luis Scoccola. [arXiv:2211.15306](https://arxiv.org/abs/2211.15306v3).

Build with `lake build P2211_15306`.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem A (density) | [`theoremA`](Density.lean#L457) | 0 | **proved** |
| Theorem B (openness) | [`theoremB`](Openness.lean#L762) | 0 | **proved** |
| Corollary 1.1 (generic near-indecomposability) | [`corollary1_1`](Corollaries.lean#L117) | 0 | **proved** |
| Corollary 1.2 (structural stability) | [`corollary1_2`](Corollaries.lean#L226) | 0 | **proved** |
| Corollary 1.3 (closures of finite sums) | [`corollary1_3`](Corollaries.lean#L304) | 0 | **proved** |
| Corollary 1.4 (nowhere density) | [`corollary1_4`](Corollaries.lean#L511) | 0 | **proved** |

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
| high | Remark 1.5 | error | [`finiteModuleSpace_image_meagre`](Appendix.lean#L1015) | formalized | In a Baire ambient space, finitely presented indecomposables cannot form a residual subset of the closure of the finitely presented modules. |
| high | Corollary 3.7 | error | [`corollary3_7_glue`](Gluing.lean#L518) | formalized | The printed uniqueness conclusion only fixes the interior and exterior. |

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free.

<!-- END GENERATED: gaps -->

## Changes from the source

<!-- BEGIN GENERATED: changes -->

| Where | Lean | Change |
|:---|:---|:---|
| Corollary 3.7 | [`corollary3_7_glue`](Gluing.lean#L518) | Requires the glued functor to agree with the replacement on the expanded rectangle. |

<!-- END GENERATED: changes -->

## Proof status

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
|  | [Appendix.lean](Appendix.lean) | 1,035 | 39 | 23 | 2 | 0 | 1,429 (<code>wildLanFree._proof_5</code>) | 20,230 (<code>wildFunctor._proof_17</code>) | [<code>wildFreeCover</code>](Appendix.lean#L458) | — |
|  | [Corollaries.lean](Corollaries.lean) | 553 | 26 | 2 | 0 | 0 | 537 (<code>corSupport</code>) | 10,120 (<code>corTransient</code>) | [<code>remark1_5</code>](Corollaries.lean#L520) | — |
|  | [Decomposition.lean](Decomposition.lean) | 927 | 29 | 0 | 1 | 0 | 1,486 (<code>exchange_index</code>) | 35,484 (<code>theorem2_1_exists</code>) | [<code>idempotent_diagonal</code>](Decomposition.lean#L155) | — |
|  | [Density.lean](Density.lean) | 470 | 19 | 0 | 0 | 0 | 615 (<code>density_tack</code>) | 9,695 (<code>density_tack</code>) | [<code>indecomposable_approximation</code>](Density.lean#L396) | — |
|  | [Gadget.lean](Gadget.lean) | 247 | 13 | 4 | 0 | 0 | 348 (<code>gadget_line_image</code>) | 23,889 (<code>gadgetMatrix_integral</code>) | [<code>lemma3_12</code>](Gadget.lean#L224) | — |
|  | [Gluing.lean](Gluing.lean) | 1,365 | 49 | 13 | 1 | 0 | 1,486 (<code>glue_exchange_index</code>) | 19,095 (<code>glue_fp_of_floor</code>) | [<code>glue_pfd_of_retract</code>](Gluing.lean#L268) | — |
|  | [Grids.lean](Grids.lean) | 427 | 20 | 11 | 1 | 0 | 652 (<code>grid_counit</code>) | 13,555 (<code>finite_grid_presentation</code>) | [<code>finite_grid_presentation</code>](Grids.lean#L251) | — |
|  | [Interleavings.lean](Interleavings.lean) | 430 | 20 | 3 | 0 | 0 | 672 (<code>shrink_round_trip</code>) | 4,768 (<code>finitelyPresented_interleaving_attainment</code>) | [<code>exists_small_right_step</code>](Interleavings.lean#L149) | — |
|  | [LocalChanges.lean](LocalChanges.lean) | 174 | 6 | 3 | 0 | 0 | 423 (<code>exterior_components</code>) | 5,086 (<code>lemma3_11</code>) | [<code>diagonal_induction</code>](LocalChanges.lean#L68) | — |
|  | [Matching.lean](Matching.lean) | 218 | 12 | 2 | 1 | 0 | 1,480 (<code>matching_round_trip</code>) | 4,065 (<code>matching_round_trip</code>) | [<code>matching_nonzero_finite</code>](Matching.lean#L117) | — |
|  | [Openness.lean](Openness.lean) | 775 | 25 | 4 | 0 | 0 | 1,496 (<code>coprod_component_unit</code>) | 23,716 (<code>opNeighbor</code>) | [<code>coprod_component_unit</code>](Openness.lean#L353) | — |
|  | [Tacking.lean](Tacking.lean) | 3,025 | 64 | 5 | 0 | 0 | 1,118 (<code>tack_rail</code>) | 30,448 (<code>lemma3_20</code>) | [<code>tack_rail_pfd</code>](Tacking.lean#L2690) | — |
|  | [Topology.lean](Topology.lean) | 50 | 2 | 7 | 0 | 0 | 93 (<code>quotientInterleavingDist._proof_1</code>) | 426 (<code>instEMetricSpaceFiniteModuleSpace._proof_4</code>) | [<code>edist_moduleClass</code>](Topology.lean#L41) | — |
|  | [P2211_15306.lean](../P2211_15306.lean) | 13 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **9,709** | **324** | **77** | **6** | **0** | **1,496** (<code>coprod_component_unit</code>) | **35,484** (<code>theorem2_1_exists</code>) | | |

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
