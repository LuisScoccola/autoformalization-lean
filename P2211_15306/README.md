# Multi-Parameter Persistence Modules are Generically Indecomposable

Ulrich Bauer and Luis Scoccola. [arXiv:2211.15306](https://arxiv.org/abs/2211.15306v3).

Build with `lake build P2211_15306`.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem A (density) | `theoremA` | 4 | open (contains `sorry`) |
| Theorem B (openness) | `theoremB` | 4 | open (contains `sorry`) |
| Corollary 1.1 (generic near-indecomposability) | `corollary1_1` | 4 | open (contains `sorry`) |
| Corollary 1.2 (structural stability) | `corollary1_2` | 1 | open (contains `sorry`) |
| Corollary 1.3 (closures of finite sums) | `corollary1_3` | 4 | open (contains `sorry`) |
| Corollary 1.4 (nowhere density) | `corollary1_4` | 4 | open (contains `sorry`) |

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed.

<!-- END GENERATED: main -->

## Source gaps

<!-- BEGIN GENERATED: gaps -->

| Severity | Where | Kind | Lean | Status | Note |
|:---|:---|:---|:---|:---|:---|
| high | Remark 1.5 | error | [`finiteModuleSpace_image_meagre`](Appendix.lean#L71) | open (`sorry`) | In a Baire ambient space, finitely presented indecomposables cannot form a residual subset of the closure of the finitely presented modules. |
| high | Corollary 3.7 | error | [`corollary3_7_glue`](Gluing.lean#L87) | open (`sorry`) | The printed uniqueness conclusion only fixes the interior and exterior. The corrected statement fixes the expanded rectangle. |

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free.

<!-- END GENERATED: gaps -->

## Changes from the source

<!-- BEGIN GENERATED: changes -->

_No changes recorded yet._

<!-- END GENERATED: changes -->

## Proof status

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
|  | [Appendix.lean](Appendix.lean) | 84 | 10 | 4 | 0 | 10 | 475 (<code>wild_representation</code>) | 540 (<code>wild_representation</code>) | — | <code>finiteModuleSpace_image_meagre</code>, <code>finitelyPresented_indecomposable_not_residual</code>, <code>indecomposable_iInter</code>, <code>indecomposable_residual</code>, <code>largeFiber_dense</code>, <code>largeFiber_iInter_empty</code>, <code>largeFiber_open</code>, <code>lemmaA_1</code>, <code>lemmaA_2</code>, <code>wild_representation</code> |
|  | [Corollaries.lean](Corollaries.lean) | 67 | 8 | 2 | 0 | 8 | 190 (<code>familySums_interior_dimension</code>) | 290 (<code>familySums._proof_1</code>) | — | <code>corollary1_1</code>, <code>corollary1_2</code>, <code>corollary1_3</code>, <code>corollary1_3_dense</code>, <code>corollary1_4</code>, <code>familySums_interior_dimension</code>, <code>lemma5_1</code>, <code>remark1_5</code> |
|  | [Decomposition.lean](Decomposition.lean) | 50 | 6 | 0 | 1 | 6 | 604 (<code>IndecomposableDecomposition.mk.injEq</code>) | 1,504 (<code>IndecomposableDecomposition.mk.injEq</code>) | — | <code>finitelyPresented_coproduct</code>, <code>finitelyPresented_summands</code>, <code>lemma2_3</code>, <code>lemma2_5</code>, <code>theorem2_1_exists</code>, <code>theorem2_1_unique</code> |
|  | [Density.lean](Density.lean) | 42 | 5 | 0 | 0 | 5 | 174 (<code>gridExtension_summands</code>) | 245 (<code>gridExtension_summands</code>) | — | <code>gridExtension_summands</code>, <code>indecomposable_approximation</code>, <code>regularGrid_approximation</code>, <code>regularGrid_refine</code>, <code>theoremA</code> |
|  | [Gadget.lean](Gadget.lean) | 55 | 5 | 4 | 0 | 4 | 215 (<code>gadget._proof_2</code>) | 527 (<code>gadget._proof_2</code>) | — | <code>gadgetMatrix_comp</code>, <code>gadgetMatrix_self</code>, <code>gadget_end</code>, <code>lemma3_12</code> |
|  | [Gluing.lean](Gluing.lean) | 128 | 8 | 13 | 1 | 8 | 543 (<code>corollary3_7_indecomposable</code>) | 624 (<code>corollary3_7_indecomposable</code>) | — | <code>corollary3_6</code>, <code>corollary3_7_counterexample</code>, <code>corollary3_7_finitelyPresented</code>, <code>corollary3_7_glue</code>, <code>corollary3_7_indecomposable</code>, <code>glue_hom</code>, <code>lemma3_3</code>, <code>lemma3_4</code> |
|  | [Grids.lean](Grids.lean) | 119 | 13 | 11 | 1 | 13 | 534 (<code>restrictExtend_iso</code>) | 606 (<code>restrictExtend_iso</code>) | — | <code>countableGrid_floor</code>, <code>extend_below_zero</code>, <code>extend_floor_iso</code>, <code>extend_fullyFaithful</code>, <code>finiteGrid_hasFloors</code>, <code>finitelyPresented_pfd</code>, <code>gridExtension_refine</code>, <code>lemma2_1</code>, <code>lemma2_2</code>, <code>lemma2_4_extend</code>, <code>lemma2_4_restrict</code>, <code>regularGrid_floor</code>, <code>restrictExtend_iso</code> |
|  | [Interleavings.lean](Interleavings.lean) | 61 | 7 | 3 | 0 | 7 | 134 (<code>trivial_iff_interleaved_zero</code>) | 202 (<code>trivial_iff_interleaved_zero</code>) | — | <code>exists_interleaving_lt</code>, <code>finitelyPresented_interleavingDist_zero</code>, <code>finitelyPresented_interleaving_attainment</code>, <code>interleavingDist_congr</code>, <code>interleavingDist_dissimilarity</code>, <code>lemma3_2</code>, <code>trivial_iff_interleaved_zero</code> |
|  | [LocalChanges.lean](LocalChanges.lean) | 34 | 2 | 3 | 0 | 2 | 131 (<code>lemma3_9</code>) | 201 (<code>lemma3_9</code>) | — | <code>lemma3_11</code>, <code>lemma3_9</code> |
|  | [Matching.lean](Matching.lean) | 56 | 5 | 2 | 1 | 5 | 1,066 (<code>Matching.mk.injEq</code>) | 2,869 (<code>Matching.mk.injEq</code>) | — | <code>bottleneckDist_zero</code>, <code>exists_matching_lt</code>, <code>interleavingDist_le_bottleneckDist</code>, <code>matching_finite</code>, <code>strictlyTrivial_iff_dist_zero</code> |
|  | [Openness.lean](Openness.lean) | 83 | 8 | 4 | 0 | 8 | 252 (<code>lemma4_2</code>) | 547 (<code>translateGrid._proof_2</code>) | — | <code>boundedMesh_refinement</code>, <code>lemma4_2</code>, <code>lemma4_3</code>, <code>lemma4_3_strict</code>, <code>nearlyIndecomposable_neighbor</code>, <code>sampled_unit_isIso</code>, <code>shift_restrictExtend</code>, <code>theoremB</code> |
|  | [Tacking.lean](Tacking.lean) | 119 | 7 | 5 | 0 | 6 | 440 (<code>lemma3_20</code>) | 1,327 (<code>gadgetEmbedding._proof_3</code>) | [<code>le_add_gridAxis</code>](Tacking.lean#L15) | <code>example3_17</code>, <code>lemma3_1</code>, <code>lemma3_15</code>, <code>lemma3_18</code>, <code>lemma3_19</code>, <code>lemma3_20</code> |
|  | [Topology.lean](Topology.lean) | 50 | 2 | 7 | 0 | 0 | 93 (<code>quotientInterleavingDist._proof_1</code>) | 426 (<code>instEMetricSpaceFiniteModuleSpace._proof_4</code>) | — | — |
|  | [P2211_15306.lean](../P2211_15306.lean) | 13 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **961** | **86** | **58** | **4** | **82** | **1,066** (<code>Matching.mk.injEq</code>) | **2,869** (<code>Matching.mk.injEq</code>) | | |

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
