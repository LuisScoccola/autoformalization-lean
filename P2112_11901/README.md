# On the stability of multigraded Betti numbers and Hilbert functions

Steve Oudot and Luis Scoccola. [arXiv:2112.11901](https://arxiv.org/abs/2112.11901).

Build with `lake build P2112_11901`.

The computational formalization covers the Hilbert inversion formulas, the bottleneck
threshold test, and the Wasserstein assignment formula. It does not verify the algorithm
runtime bounds in Section 7, including the cited Lesnick–Wright bigraded Betti algorithm.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem 1.1 (signed bottleneck stability) | `theorem1_1` | 0 | **proved** |
| Proposition 1.2 (persistent Schanuel for resolutions) | `proposition1_2` | 0 | **proved** |
| Proposition 1.3 (universality) | `proposition1_3` | 0 | **proved** |
| Proposition 1.4 (triangle inequality obstruction) | `proposition1_4` | 0 | **proved** |
| Theorem 1.5 (signed 1-Wasserstein stability) | `theorem1_5` | 0 | **proved** |
| Proposition 6.11 (Kantorovich norm) | `proposition6_11` | 0 | **proved** |
| Theorem 8.4 (relative stability) | `theorem8_4` | 0 | **proved** |

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed.

<!-- END GENERATED: main -->

## Source gaps

<!-- BEGIN GENERATED: gaps -->

| Severity | Where | Kind | Lean | Status | Note |
|:---|:---|:---|:---|:---|:---|
| high | Remark 7.4 | error | [`remark7_4_printed_sign_counterexample`](Algorithms.lean#L529) | formalized | The printed kernel `(-1, 1)` reverses the correct sign in odd dimensions. The singleton grid with value one is a counterexample. |
| high | — | error | [`hilbertBottleneck_not_t1`](BarcodeTopology.lean#L301) | formalized | In one parameter the final Hilbert topology generated from bottleneck balls is not T1. Subdivision gives barcodes with Hilbert function of the ray born at zero that converge to the barcode of the ray born at two, even using balls as a subbasis. |
| high | Corollary 8.3 | error | [`corollary8_3_one_parameter_counterexample`](CWApplications.lean#L699) | formalized | One vertex born at zero or one refutes the printed bottleneck bound in dimension one. Results used: singular homology of the empty space and of a point, and the single-generator Betti barcode. |
| high | — | error | [`powerCost_printed_factor_counterexample`](PowerCosts.lean#L255) | formalized | The printed comparison lacks the coordinate factor `n^(1/p)`. Two opposite corners of the unit square refute it at `p = 1`. |
| high | Lemma 6.7 | error | [`lemma6_7_full_vector_cut_counterexample`](PresentationDistance.lean#L181) | formalized | Full label equality does not detect all coordinate crossings. The labels `(2t, 0)` and `(1, 1)` cross in their first coordinates. |
| high | Corollary 8.3 | missing hypothesis | [`corollary8_3_bottleneck`](CWApplications.lean#L523) | open (`sorry`) | The printed bound requires `n ≥ 2`. Results used: Theorem 1.1 and the interleaving of sublevel inclusions. |
| medium | Corollary 8.3 | proof gap | [`sublevelHomology_finitelyPresented`](CWApplications.lean#L208) | open (`sorry`) | The formalization lacks the excision computation of relative homology for consecutive CW skeleta. Degree zero and reduction to pointwise finite dimension are proved. Results used: the finite cellular chain complexes and the grid of grades of the cells. |
| medium | Corollary 8.3 | proof gap | [`cellular_presentation_stability`](CWApplications.lean#L476) | open (`sorry`) | The formalization lacks a cellular-to-singular comparison natural under sublevel inclusions and the across-degree count of row and column charges. Source: arXiv:2106.13589, Theorem 1.9(i), p=1. Results used: compatible cellular boundary matrices and the across-degree Betti stability of presentations. |
| medium | Theorem 8.4 | proof gap | [`theorem8_4`](Relative.lean#L918) | formalized | Shift-exactness need not preserve relative projectives. The proof transports the exact structure in the induction instead. Results used: relative persistent Schanuel, the relative version of Corollary 3.2, and the assumed stability of projective barcodes. |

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
|  | [Algorithms.lean](Algorithms.lean) | 540 | 19 | 12 | 0 | 0 | 219 (<code>gridMap_laws</code>) | 4,166 (<code>lemma7_2</code>) | [<code>lemma7_2</code>](Algorithms.lean#L148) | — |
|  | [BarcodeTopology.lean](BarcodeTopology.lean) | 427 | 17 | 7 | 0 | 0 | 565 (<code>delay_betti._proof_1_8</code>) | 9,442 (<code>delay_betti</code>) | [<code>signedHilbert_betti</code>](BarcodeTopology.lean#L18) | — |
|  | [Basic.lean](Basic.lean) | 135 | 6 | 29 | 3 | 0 | 1,030 (<code>AsymInterleaving.mk.inj</code>) | 2,197 (<code>AsymInterleaving.mk.injEq</code>) | — | — |
|  | [Betti.lean](Betti.lean) | 390 | 20 | 5 | 0 | 0 | 520 (<code>isIso_of_minCover_lifts</code>) | 6,246 (<code>signedHilbert_resolutionBarcode</code>) | [<code>minimalResolution_rank_le</code>](Betti.lean#L57) | — |
|  | [Bottleneck.lean](Bottleneck.lean) | 122 | 7 | 0 | 0 | 0 | 490 (<code>free_shift_indexMap</code>) | 2,871 (<code>freeBarcode_interleaved_of_bijection</code>) | [<code>betti_free_interleaved</code>](Bottleneck.lean#L66) | — |
|  | [CWApplications.lean](CWApplications.lean) | 746 | 28 | 7 | 0 | 2 | 317 (<code>corollary8_3_one_parameter_counterexample</code>) | 15,055 (<code>cell_interpolation_bound</code>) | [<code>finitelyPresented_of_grid</code>](CWApplications.lean#L141) | <code>cellular_presentation_stability</code>, <code>sublevelHomology_finitelyPresented</code> |
|  | [Examples.lean](Examples.lean) | 706 | 30 | 4 | 0 | 0 | 1,660 (<code>ray_round_trip</code>) | 11,474 (<code>family_exact</code>) | [<code>minCover_of_active</code>](Examples.lean#L95) | — |
|  | [FreeCoefficients.lean](FreeCoefficients.lean) | 91 | 3 | 0 | 1 | 0 | 840 (<code>FreeInterleavingCoefficients.mk.inj</code>) | 4,022 (<code>exists_evaluatedCoefficients</code>) | [<code>free_pointwiseFinite_iff</code>](FreeCoefficients.lean#L20) | — |
|  | [FreeMatching.lean](FreeMatching.lean) | 171 | 10 | 1 | 0 | 0 | 362 (<code>exists_column_ne_zero</code>) | 4,047 (<code>free_hall_of_radius</code>) | [<code>free_matching_of_radius</code>](FreeMatching.lean#L112) | — |
|  | [Hilbert.lean](Hilbert.lean) | 148 | 6 | 2 | 0 | 0 | 129 (<code>reduced_eq_iff_signedHilbert_eq._proof_1_4</code>) | 3,603 (<code>reduced_eq_iff_signedHilbert_eq._proof_1_4</code>) | [<code>proposition5_2</code>](Hilbert.lean#L113) | — |
|  | [HilbertMetric.lean](HilbertMetric.lean) | 61 | 5 | 4 | 0 | 0 | 113 (<code>corollary8_2</code>) | 604 (<code>hilbertDist_isExtendedMetric</code>) | [<code>hilbertPoint_representative_barcode</code>](HilbertMetric.lean#L27) | — |
|  | [Interleaving.lean](Interleaving.lean) | 242 | 15 | 0 | 0 | 0 | 713 (<code>biproduct_round_trip</code>) | 2,774 (<code>biproduct_round_trip</code>) | [<code>asymInterleaving_biproduct</code>](Interleaving.lean#L186) | — |
|  | [Intervals.lean](Intervals.lean) | 290 | 7 | 9 | 1 | 0 | 352 (<code>intervalMap_coe</code>) | 10,894 (<code>intervalMultiplicity_le</code>) | [<code>intervalMultiplicity_le</code>](Intervals.lean#L109) | — |
|  | [OneParameter.lean](OneParameter.lean) | 1,624 | 51 | 5 | 1 | 0 | 466 (<code>relation_coeff</code>) | 14,256 (<code>diagonal_presents</code>) | [<code>bar_sums_iso_reindex</code>](OneParameter.lean#L1153) | — |
|  | [PowerCosts.lean](PowerCosts.lean) | 533 | 25 | 6 | 0 | 0 | 943 (<code>power_free_desc</code>) | 8,501 (<code>power_presentation_interleaved</code>) | [<code>powerCost_module_bound</code>](PowerCosts.lean#L498) | — |
|  | [PresentationDistance.lean](PresentationDistance.lean) | 459 | 17 | 13 | 2 | 0 | 174 (<code>lineComparison_endpoints</code>) | 8,357 (<code>lemma6_7</code>) | [<code>finiteRealInterpolation</code>](PresentationDistance.lean#L396) | — |
|  | [Relative.lean](Relative.lean) | 948 | 45 | 15 | 3 | 0 | 1,186 (<code>relPullbacksInterleave</code>) | 15,652 (<code>relFreeSumIso</code>) | [<code>relUnshiftedInterleaved</code>](Relative.lean#L832) | — |
|  | [Schanuel.lean](Schanuel.lean) | 592 | 30 | 3 | 2 | 0 | 1,186 (<code>pullbacks_interleave</code>) | 10,027 (<code>pullbacks_interleave</code>) | [<code>projective_biprod</code>](Schanuel.lean#L255) | — |
|  | [Syzygy.lean](Syzygy.lean) | 344 | 13 | 2 | 2 | 0 | 765 (<code>exact_of_eval</code>) | 8,895 (<code>grid_resolution_extends</code>) | [<code>theorem2_1</code>](Syzygy.lean#L338) | — |
|  | [SyzygyGrid.lean](SyzygyGrid.lean) | 598 | 15 | 3 | 0 | 0 | 992 (<code>grid_kernel_data</code>) | 17,212 (<code>grid_convex_cuts</code>) | [<code>grid_free_resolution</code>](SyzygyGrid.lean#L593) | — |
|  | [Transport.lean](Transport.lean) | 416 | 23 | 5 | 0 | 0 | 269 (<code>lifted_cost_bound</code>) | 3,446 (<code>lifted_cost_bound</code>) | [<code>bistochastic_cost_bound</code>](Transport.lean#L224) | — |
|  | [Universality.lean](Universality.lean) | 813 | 25 | 6 | 0 | 0 | 730 (<code>morphism_of_supported</code>) | 16,535 (<code>short_cokernel</code>) | [<code>proposition1_4</code>](Universality.lean#L788) | — |
|  | [WassersteinMatching.lean](WassersteinMatching.lean) | 389 | 33 | 3 | 0 | 0 | 156 (<code>bottleneck_eq_iInf_sup</code>) | 3,603 (<code>crossed_eq_iff_reduce_eq._proof_1_4</code>) | [<code>finite_iInf_attained</code>](WassersteinMatching.lean#L21) | — |
|  | [WassersteinStability.lean](WassersteinStability.lean) | 710 | 37 | 2 | 0 | 0 | 1,401 (<code>kernelFreeSmall._abel_1_3</code>) | 15,924 (<code>kernelFreeSmall</code>) | [<code>kernel_free_two</code>](WassersteinStability.lean#L273) | — |
|  | [P2112_11901.lean](../P2112_11901.lean) | 24 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **11,519** | **487** | **143** | **15** | **2** | **1,660** (<code>ray_round_trip</code>) | **17,212** (<code>grid_convex_cuts</code>) | | |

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
