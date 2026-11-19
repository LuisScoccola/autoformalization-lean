# On the stability of multigraded Betti numbers and Hilbert functions

Steve Oudot and Luis Scoccola. [arXiv:2112.11901](https://arxiv.org/abs/2112.11901).

Build with `lake build P2112_11901`.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem 1.1 (signed bottleneck stability) | `theorem1_1` | 1 | open (contains `sorry`) |
| Proposition 1.2 (persistent Schanuel for resolutions) | `proposition1_2` | 1 | open (contains `sorry`) |
| Proposition 1.3 (universality) | `proposition1_3` | 1 | open (contains `sorry`) |
| Proposition 1.4 (triangle inequality obstruction) | `proposition1_4` | 1 | open (contains `sorry`) |
| Theorem 1.5 (signed 1-Wasserstein stability) | `theorem1_5` | 1 | open (contains `sorry`) |
| Proposition 6.11 (Kantorovich norm) | `proposition6_11` | 1 | open (contains `sorry`) |
| Theorem 8.4 (relative stability) | `theorem8_4` | 3 | open (contains `sorry`) |

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed.

<!-- END GENERATED: main -->

## Source gaps

<!-- BEGIN GENERATED: gaps -->

| Severity | Where | Kind | Lean | Status | Note |
|:---|:---|:---|:---|:---|:---|
| high | Remark 7.4 | error | [`remark7_4_printed_sign_counterexample`](Algorithms.lean#L112) | open (`sorry`) | The printed kernel `(-1, 1)` reverses the correct sign in odd dimensions. The singleton grid with value one is a counterexample. |
| high | — | error | [`hilbertBottleneck_not_t1`](BarcodeTopology.lean#L38) | open (`sorry`) | In one parameter the final Hilbert topology generated from bottleneck balls is not T1. Subdivision gives barcodes with Hilbert function of the ray born at zero that converge to the barcode of the ray born at two, even using balls as a subbasis. |
| high | Corollary 8.3 | error | [`corollary8_3_one_parameter_counterexample`](CWApplications.lean#L83) | open (`sorry`) | One vertex born at zero or one refutes the printed bottleneck bound in dimension one. Results used: singular homology of the empty space and of a point, and the single-generator Betti barcode. |
| high | — | error | [`powerCost_printed_factor_counterexample`](PowerCosts.lean#L53) | open (`sorry`) | The printed comparison lacks the coordinate factor `n^(1/p)`. Two opposite corners of the unit square refute it at `p = 1`. |
| high | Lemma 6.7 | error | [`lemma6_7_full_vector_cut_counterexample`](PresentationDistance.lean#L75) | open (`sorry`) | Full label equality does not detect all coordinate crossings. The labels `(2t, 0)` and `(1, 1)` cross in their first coordinates. |
| high | Corollary 8.3 | missing hypothesis | [`corollary8_3_bottleneck`](CWApplications.lean#L72) | open (`sorry`) | The printed bound requires `n ≥ 2`. Results used: Theorem 1.1 and the interleaving of sublevel inclusions. |
| medium | Theorem 8.4 | proof gap | [`theorem8_4`](Relative.lean#L134) | open (`sorry`) | Shift-exactness need not preserve relative projectives. The proof transports the exact structure in the induction instead. Results used: relative persistent Schanuel, the relative version of Corollary 3.2, and the assumed stability of projective barcodes. |

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free.

<!-- END GENERATED: gaps -->

## Statement changes

<!-- BEGIN GENERATED: changes -->

_No changes recorded yet._

<!-- END GENERATED: changes -->

## Proof statistics

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
|  | [Algorithms.lean](Algorithms.lean) | 120 | 9 | 12 | 0 | 8 | 183 (<code>proposition7_3</code>) | 257 (<code>proposition7_3</code>) | — | <code>gridCutoff_spec</code>, <code>gridMap_comp</code>, <code>gridMap_id</code>, <code>lemma7_2</code>, <code>proposition7_1</code>, <code>proposition7_3</code>, <code>remark7_4</code>, <code>remark7_4_printed_sign_counterexample</code> |
|  | [BarcodeTopology.lean](BarcodeTopology.lean) | 57 | 4 | 7 | 0 | 4 | 79 (<code>signedHilbert_in_image</code>) | 151 (<code>signedHilbert_in_image</code>) | — | <code>hilbertBottleneck_not_t1</code>, <code>hilbertWasserstein_t2</code>, <code>hilbertWasserstein_topology_eq</code>, <code>signedHilbert_in_image</code> |
|  | [Basic.lean](Basic.lean) | 135 | 6 | 29 | 3 | 0 | 1,030 (<code>AsymInterleaving.mk.inj</code>) | 2,197 (<code>AsymInterleaving.mk.injEq</code>) | — | — |
|  | [Betti.lean](Betti.lean) | 115 | 12 | 5 | 0 | 8 | 299 (<code>minimalResolution_chainIso</code>) | 368 (<code>minimalResolution_chainIso</code>) | [<code>minimalResolution_rank_le</code>](Betti.lean#L45) | <code>alternatingSum_iso_freeBarcode</code>, <code>bettiBarcode_eq</code>, <code>finiteFree_of_finitelyPresented_projective</code>, <code>finiteResolution_terminal</code>, <code>free_isProjective_of_finite</code>, <code>layerBarcode_count_eq_betti</code>, <code>minimalResolution_chainIso</code>, <code>signedHilbert_resolutionBarcode</code> |
|  | [Bottleneck.lean](Bottleneck.lean) | 33 | 3 | 0 | 0 | 3 | 135 (<code>theorem1_1</code>) | 200 (<code>theorem1_1</code>) | — | <code>freeBarcode_interleaved_of_bijection</code>, <code>remark3_3</code>, <code>theorem1_1</code> |
|  | [CWApplications.lean](CWApplications.lean) | 104 | 7 | 7 | 0 | 6 | 317 (<code>corollary8_3_one_parameter_counterexample</code>) | 526 (<code>sublevelSpace._proof_11</code>) | [<code>cellSublevel_mono</code>](CWApplications.lean#L23) | <code>cellular_presentation_stability</code>, <code>corollary8_3_bottleneck</code>, <code>corollary8_3_one_parameter_counterexample</code>, <code>corollary8_3_wasserstein</code>, <code>sublevelHomology_finitelyPresented</code>, <code>sublevelHomology_interleaved</code> |
|  | [Examples.lean](Examples.lean) | 60 | 5 | 4 | 0 | 4 | 235 (<code>example5_4</code>) | 388 (<code>rayQuotient._proof_1</code>) | [<code>diagonal_mul_mono</code>](Examples.lean#L28) | <code>example5_4</code>, <code>rayQuotient_betti</code>, <code>remark9_equal_betti_pos_distance</code>, <code>remark9_sharp_one</code> |
|  | [FreeCoefficients.lean](FreeCoefficients.lean) | 32 | 2 | 0 | 1 | 2 | 840 (<code>FreeInterleavingCoefficients.mk.inj</code>) | 1,468 (<code>FreeInterleavingCoefficients.mk.injEq</code>) | — | <code>free_interleaving_coefficients</code>, <code>free_pointwiseFinite_iff</code> |
|  | [FreeMatching.lean](FreeMatching.lean) | 42 | 3 | 1 | 0 | 3 | 175 (<code>free_interleaving_hall</code>) | 239 (<code>free_interleaving_hall</code>) | — | <code>free_interleaving_hall</code>, <code>free_one_matching</code>, <code>theorem2_2</code> |
|  | [Hilbert.lean](Hilbert.lean) | 45 | 4 | 2 | 0 | 4 | 90 (<code>corollary6_3</code>) | 161 (<code>corollary6_3</code>) | — | <code>corollary6_3</code>, <code>lemma5_1</code>, <code>proposition5_2</code>, <code>reduced_eq_iff_signedHilbert_eq</code> |
|  | [HilbertMetric.lean](HilbertMetric.lean) | 44 | 3 | 4 | 0 | 3 | 113 (<code>corollary8_2</code>) | 178 (<code>corollary8_2</code>) | — | <code>corollary8_2</code>, <code>hilbertDist_eq</code>, <code>hilbertDist_isExtendedMetric</code> |
|  | [Interleaving.lean](Interleaving.lean) | 47 | 6 | 0 | 0 | 6 | 196 (<code>asymInterleaving_biproduct</code>) | 270 (<code>asymInterleaving_biproduct</code>) | — | <code>asymInterleaving_biproduct</code>, <code>asymInterleaving_shift</code>, <code>asymInterleaving_trans</code>, <code>interleaved_mono</code>, <code>interleaved_of_iso</code>, <code>interleavingDist_triangle</code> |
|  | [Intervals.lean](Intervals.lean) | 73 | 3 | 9 | 1 | 3 | 238 (<code>intervalMap_comp</code>) | 433 (<code>GradeInterval.mk.injEq</code>) | — | <code>intervalBarcode_unique</code>, <code>intervalMap_comp</code>, <code>intervalMap_id</code> |
|  | [OneParameter.lean](OneParameter.lean) | 56 | 3 | 5 | 1 | 3 | 87 (<code>oneParameter_interval_decomposition</code>) | 155 (<code>oneParameter_interval_decomposition</code>) | — | <code>HalfOpenBar.exists_interval</code>, <code>oneParameter_interval_decomposition</code>, <code>oneParameter_presentation_isometry</code> |
|  | [PowerCosts.lean](PowerCosts.lean) | 93 | 6 | 6 | 0 | 6 | 292 (<code>powerCost_uniform_bound</code>) | 360 (<code>powerCost_uniform_bound</code>) | — | <code>interleavingDist_le_presentationDistPower</code>, <code>powerCost_le_bottleneck</code>, <code>powerCost_module_bound</code>, <code>powerCost_printed_factor_counterexample</code>, <code>powerCost_uniform_bound</code>, <code>signedWassersteinPower_triangle_iff</code> |
|  | [PresentationDistance.lean](PresentationDistance.lean) | 123 | 7 | 13 | 2 | 6 | 168 (<code>Labels.column_supported</code>) | 246 (<code>Labels.column_supported</code>) | [<code>Labels.column_supported</code>](PresentationDistance.lean#L25) | <code>GridFunction.regrade_exact</code>, <code>lemma6_7</code>, <code>lemma6_7_full_vector_cut_counterexample</code>, <code>lemma6_9</code>, <code>presentationDist_eq_chain</code>, <code>presentationDist_isExtendedPseudodistance</code> |
|  | [Relative.lean](Relative.lean) | 144 | 5 | 15 | 3 | 4 | 950 (<code>RelativeStructure.mk.injEq</code>) | 2,137 (<code>RelativeResolution.mk.injEq</code>) | [<code>shiftMap_comp_eq_zero</code>](Relative.lean#L29) | <code>relative_lemma3_1</code>, <code>relative_proposition1_2</code>, <code>relative_shift_structure</code>, <code>theorem8_4</code> |
|  | [Schanuel.lean](Schanuel.lean) | 70 | 3 | 3 | 2 | 3 | 432 (<code>ProjectiveResolution.mk.injEq</code>) | 1,195 (<code>ProjectiveStep.mk.injEq</code>) | — | <code>corollary3_2</code>, <code>lemma3_1</code>, <code>proposition1_2</code> |
|  | [Syzygy.lean](Syzygy.lean) | 53 | 4 | 2 | 2 | 4 | 137 (<code>RealGrid.Controls.constant</code>) | 173 (<code>grid_resolution_extends</code>) | — | <code>finitelyPresented_grid</code>, <code>grid_resolution_extends</code>, <code>minimalResolution_exists</code>, <code>theorem2_1</code> |
|  | [SyzygyGrid.lean](SyzygyGrid.lean) | 33 | 3 | 3 | 0 | 1 | 117 (<code>grid_free_resolution</code>) | 193 (<code>grid_free_resolution</code>) | — | <code>grid_free_resolution</code> |
|  | [Transport.lean](Transport.lean) | 53 | 5 | 5 | 0 | 3 | 70 (<code>proposition6_11</code>) | 142 (<code>proposition6_11</code>) | — | <code>proposition6_11</code>, <code>signedBarcodeMeasure_jordan</code>, <code>wasserstein_eq_transportCost</code> |
|  | [Universality.lean](Universality.lean) | 64 | 3 | 6 | 0 | 3 | 186 (<code>example4_1</code>) | 251 (<code>example4_1</code>) | — | <code>example4_1</code>, <code>proposition1_3</code>, <code>proposition1_4</code> |
|  | [WassersteinMatching.lean](WassersteinMatching.lean) | 81 | 10 | 3 | 0 | 9 | 133 (<code>wasserstein_eq_assignment</code>) | 205 (<code>wasserstein_eq_assignment</code>) | [<code>signedWasserstein_balanced</code>](WassersteinMatching.lean#L40) | <code>bottleneck_eq_edge_cost</code>, <code>bottleneck_le_iff_bijectionWithin</code>, <code>proposition6_2_pseudodistance</code>, <code>proposition6_2_reduce</code>, <code>proposition6_2_zero</code>, <code>signedBottleneck_eq_zero_iff</code>, <code>signedBottleneck_le_signedWasserstein</code>, <code>signedWasserstein_lt_top_iff</code>, <code>wasserstein_eq_assignment</code> |
|  | [WassersteinStability.lean](WassersteinStability.lean) | 78 | 7 | 2 | 0 | 7 | 965 (<code>regrade_kernel_basis</code>) | 1,074 (<code>regrade_kernel_basis</code>) | — | <code>kernel_free_two</code>, <code>lemma6_10</code>, <code>regrade_kernel_basis</code>, <code>regrade_presents</code>, <code>theorem1_5</code>, <code>wasserstein_one_compatible</code>, <code>wasserstein_two_compatible</code> |
|  | [P2112_11901.lean](../P2112_11901.lean) | 24 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **1,779** | **123** | **143** | **15** | **103** | **1,030** (<code>AsymInterleaving.mk.inj</code>) | **2,197** (<code>AsymInterleaving.mk.injEq</code>) | | |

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

See [README verification](../README.md#verify-formalization-status) for regeneration and closure checks.
