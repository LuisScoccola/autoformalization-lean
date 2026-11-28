# Counts and end-curves in two-parameter persistence

Thomas Brüstle, Steve Oudot, Luis Scoccola, and Hugh Thomas. [arXiv:2505.13412v2](https://arxiv.org/abs/2505.13412v2).

Build with `lake build P2505_13412`.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem A (equivalent counts) | [`theoremA`](Counts.lean#L2222) | 0 | **proved** |
| Theorem B (slice monotonicity) | [`theoremB`](Slices.lean#L1647) | 0 | **proved** |
| Corollary C (dimension and spread bounds) | [`corollaryC`](Slices.lean#L2570) | 0 | **proved** |
| Theorem D (Betti tables from end-curves) | [`theoremD`](Betti.lean#L2053) | 0 | **proved** |
| Corollary E (generator bound) | [`corollaryE`](Betti.lean#L2484) | 0 | **proved** |
| Corollary E (simplicial homology bound) | [`corollaryE_simplicial`](Simplicial.lean#L208) | 0 | **proved** |
| Theorem F (boundary component decomposition) | [`theoremF`](BoundaryDecomposition.lean#L797) | 0 | **proved** |
| Corollary G (classification of finite spread sums) | [`corollaryG`](BoundaryDecomposition.lean#L2185) | 0 | **proved** |
| Proposition 8.1 (corrected presentation sizes and birth write count) | [`proposition8_1`](Algorithms.lean#L956) | 0 | **partial**: the birth construction has a unit-cost write bound; the cubic death runtime is not formalized. Lean: proved |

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
| high | Lemma 8.3 | error | [`lemma8_3`](Algorithms.lean#L574) | formalized | The dual dense matrix has at most q² entries, not O(pq) in general. |
| high | Proposition 8.1 | error | [`proposition8_1`](Algorithms.lean#L951) | formalized | The dense death presentation has a quadratic bound in q. |
| high | Lemma 8.3 | error | [`dense_bound_counterexample`](Algorithms.lean#L1360) | formalized | The modules k[x,y]/(x,y)^n have linear input and quadratic output. |
| high | Lemma 5.2 | error | [`square_j_multiplicity`](Betti.lean#L1326) | formalized | The equalizer counts more than type j. |
| high | — | error | [`cycleGradeTrace`](BoundaryCycles.lean#L174) | formalized | Every additional pair of switches records one additional occurrence of the grade. |
| high | Lemma 6.13 | error | [`lemma6_13`](BoundaryCycles.lean#L1610) | formalized | The repaired construction retains run lengths and has an inverse up to rotation. |
| high | Construction 6.3 | error | [`boundaryQuiver`](BoundaryQuiver.lean#L55) | formalized | Use vertical shifts in the vertical chains of Figure 4. |
| high | Construction 6.3 | error | [`boundary_admissibility_counterexample`](BoundaryQuiver.lean#L351) | formalized | A death fork with a diagonal map at its east end need not satisfy the first incoming relation. |
| high | — | error | [`path_zeroPair`](StringWordCore.lean#L188) | formalized | The action is covariant from the source occurrence to the target occurrence. |
| high | Theorem 2.2 | error | [`band_iso_iff`](StringWordCore.lean#L4008) | formalized | The stated criterion does not distinguish rotation from reversal of the period. |
| high | Construction 6.3 | missing hypothesis | [`boundaryArrows_zero`](BoundaryQuiver.lean#L227) | formalized | All four compositions involving diagonal arrows must vanish. |
| high | Lemma 4.15 | missing hypothesis | [`lemma4_15`](Slices.lean#L1227) | formalized | For the finite-support count, the pullback must have finite support. |
| low | Lemma 5.5 | typo | [`lemma5_5`](Betti.lean#L1672) | formalized | The death square is translated by one diagonal step. |

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free.

<!-- END GENERATED: gaps -->

## Changes to the source

<!-- BEGIN GENERATED: changes -->

| Where | Lean | Change |
|:---|:---|:---|
| — | [`proposition8_1_birth_writes`](Algorithms.lean#L519) | Count the dense birth construction in a unit-cost random-access model. Each index specifies one write. The branch, address arithmetic, input access, grade addition, and index equality test take bounded work. The bound counts these instructions for nonzero generator count, not bit operations on grades or field elements. |
| Proposition 8.1 | [`proposition8_1`](Algorithms.lean#L951) | `proposition8_1_birth_writes` bounds the birth construction in a unit-cost model. The cubic death runtime is not stated. This proof uses existence of resolution completion and minimization, not an implementation with a cost bound. |
| Lemma 5.2 | [`square_j_multiplicity`](Betti.lean#L1326) | Counts type j by taking the intersection of the incoming images modulo the diagonal image. |
| Theorem 2.2 | [`band_iso_iff`](StringWordCore.lean#L4008) | Tests similarity to the inverse Laurent operator when the primitive periods agree by reversal and rotation. |

<!-- END GENERATED: changes -->

## Lean status

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
|  | [Algorithms.lean](Algorithms.lean) | 1,428 | 56 | 5 | 0 | 0 | 1,189 (<code>dual_koszul_ranks</code>) | 16,460 (<code>death_dual_birth</code>) | [<code>extend_to_two</code>](Algorithms.lean#L987) | — |
|  | [BandRealization.lean](BandRealization.lean) | 1,291 | 101 | 25 | 2 | 0 | 2,849 (<code>BandComparisons.mk.injEq</code>) | 69,820 (<code>port_table</code>) | [<code>coordY</code>](BandRealization.lean#L418) | — |
|  | [Basic.lean](Basic.lean) | 105 | 5 | 28 | 0 | 0 | 223 (<code>incoming._proof_2</code>) | 446 (<code>deathX._proof_1</code>) | [<code>cubeStep_nonneg</code>](Basic.lean#L95) | — |
|  | [Betti.lean](Betti.lean) | 2,547 | 80 | 23 | 3 | 0 | 4,072 (<code>dot_diagonal_quotient_rank._proof_1_2</code>) | 34,814 (<code>square_has_retract</code>) | [<code>lemma5_1</code>](Betti.lean#L1222) | — |
|  | [Boundary.lean](Boundary.lean) | 150 | 5 | 11 | 3 | 0 | 1,344 (<code>BoundaryMap.mk.inj</code>) | 4,055 (<code>boundaryIso</code>) | [<code>closedDeath_pfd</code>](Boundary.lean#L44) | — |
|  | [BoundaryCycles.lean](BoundaryCycles.lean) | 1,745 | 73 | 14 | 2 | 0 | 229 (<code>encode_grade_runs</code>) | 46,738 (<code>preferred_follows</code>) | [<code>listRotates_symm</code>](BoundaryCycles.lean#L655) | — |
|  | [BoundaryDecomposition.lean](BoundaryDecomposition.lean) | 2,192 | 76 | 17 | 3 | 0 | 1,754 (<code>boundary_birth_correction</code>) | 16,933 (<code>boundary_interacts_pair</code>) | [<code>spread_finite_of_mono</code>](BoundaryDecomposition.lean#L2093) | — |
|  | [BoundaryQuiver.lean](BoundaryQuiver.lean) | 837 | 28 | 11 | 3 | 0 | 18,843 (<code>lemma6_4._proof_1_3</code>) | 18,574 (<code>boundaryQuiver_isString</code>) | [<code>boundary_support_pfd</code>](BoundaryQuiver.lean#L332) | — |
|  | [Counts.lean](Counts.lean) | 2,269 | 89 | 20 | 2 | 0 | 1,295 (<code>spread_radical_selector._proof_1_1</code>) | 15,225 (<code>proposition3_18</code>) | [<code>count_curve_decomposition</code>](Counts.lean#L2209) | — |
|  | [CurveData.lean](CurveData.lean) | 165 | 4 | 8 | 3 | 0 | 197 (<code>curve_end_scalar</code>) | 3,880 (<code>curve_end_scalar</code>) | [<code>curve_indecomposable</code>](CurveData.lean#L129) | — |
|  | [EndCurves.lean](EndCurves.lean) | 341 | 16 | 7 | 0 | 0 | 1,403 (<code>curve_sigma_component</code>) | 5,445 (<code>extendedCount_finite</code>) | [<code>curve_decomposition_locallyFinite</code>](EndCurves.lean#L88) | — |
|  | [EphemeralWords.lean](EphemeralWords.lean) | 526 | 23 | 5 | 0 | 0 | 354 (<code>grid_occurrences_map_single</code>) | 7,444 (<code>gridWord_curve</code>) | [<code>gridQuiver_no_cycle</code>](EphemeralWords.lean#L159) | — |
|  | [Examples.lean](Examples.lean) | 270 | 8 | 4 | 0 | 0 | 198 (<code>xyImageDimension</code>) | 13,434 (<code>figure10</code>) | [<code>indicatorRank</code>](Examples.lean#L19) | — |
|  | [Invariants.lean](Invariants.lean) | 276 | 15 | 14 | 2 | 0 | 468 (<code>limitToColimit_eq</code>) | 3,883 (<code>spreadRank_segment</code>) | [<code>limitToColimit_eq</code>](Invariants.lean#L211) | — |
|  | [Simplicial.lean](Simplicial.lean) | 230 | 5 | 7 | 1 | 0 | 1,291 (<code>corollaryE_simplicial._proof_1_1</code>) | 7,238 (<code>FiniteBifiltration.diff_squared</code>) | [<code>corollaryE_simplicial</code>](Simplicial.lean#L208) | — |
|  | [Slices.lean](Slices.lean) | 2,630 | 110 | 9 | 0 | 0 | 1,289 (<code>rank_kernel_square._proof_1_1</code>) | 14,403 (<code>interval_split</code>) | [<code>grid_zero_cut</code>](Slices.lean#L2017) | — |
|  | [StringClassification.lean](StringClassification.lean) | 67 | 2 | 0 | 0 | 0 | 63 (<code>BoundQuiver.string_classification</code>) | 4,733 (<code>BoundQuiver.string_classification_from_tracks</code>) | [<code>BoundQuiver.string_classification</code>](StringClassification.lean#L63) | — |
|  | [StringClassification/AtomicAssembly.lean](StringClassification/AtomicAssembly.lean) | 77 | 2 | 2 | 1 | 0 | 700 (<code>BoundQuiver.AtomicAssembly.mk.inj</code>) | 3,393 (<code>BoundQuiver.AtomicAssembly.sumMap_isIso</code>) | [<code>BoundQuiver.AtomicAssembly.classifies</code>](StringClassification/AtomicAssembly.lean#L66) | — |
|  | [StringClassification/BandSection.lean](StringClassification/BandSection.lean) | 205 | 11 | 4 | 0 | 0 | 823 (<code>P7BandSection.exists_periodic_section</code>) | 7,890 (<code>P7BandSection.exists_linear_cycle_lift</code>) | [<code>P7BandSection.lift_linearMap</code>](StringClassification/BandSection.lean#L83) | — |
|  | [StringClassification/ComponentAssembly.lean](StringClassification/ComponentAssembly.lean) | 101 | 4 | 5 | 2 | 0 | 439 (<code>BoundQuiver.ComponentAssembly.classifies_of_complements</code>) | 1,150 (<code>BoundQuiver.ComponentAssembly.mk.injEq</code>) | [<code>BoundQuiver.ComponentAssembly.classifies</code>](StringClassification/ComponentAssembly.lean#L74) | — |
|  | [StringClassification/CutCodeSyntax.lean](StringClassification/CutCodeSyntax.lean) | 511 | 18 | 14 | 4 | 0 | 922 (<code>BoundQuiver.Branches.mk.injEq</code>) | 3,870 (<code>BoundQuiver.letter_signs_of_isString</code>) | [<code>BoundQuiver.CutTree.covers</code>](StringClassification/CutCodeSyntax.lean#L37) | — |
|  | [StringClassification/CutFiltration.lean](StringClassification/CutFiltration.lean) | 545 | 35 | 9 | 1 | 0 | 278 (<code>BoundQuiver.stableCut_lo_transport</code>) | 5,379 (<code>BoundQuiver.CutCode.separate_step</code>) | [<code>BoundQuiver.stableCut_lo_transport</code>](StringClassification/CutFiltration.lean#L31) | — |
|  | [StringClassification/CutPairedBasis.lean](StringClassification/CutPairedBasis.lean) | 82 | 4 | 0 | 0 | 0 | 581 (<code>BoundQuiver.complement_from_quotient_section</code>) | 2,805 (<code>BoundQuiver.complement_from_quotient_section</code>) | [<code>BoundQuiver.Rep.paired_complements_span</code>](StringClassification/CutPairedBasis.lean#L19) | — |
|  | [StringClassification/CutPeriodData.lean](StringClassification/CutPeriodData.lean) | 177 | 11 | 14 | 0 | 0 | 1,045 (<code>BoundQuiver.period_kernel</code>) | 2,179 (<code>BoundQuiver.period_kernel</code>) | [<code>BoundQuiver.periodLeft_bound</code>](StringClassification/CutPeriodData.lean#L115) | — |
|  | [StringClassification/CutPeriodLifts.lean](StringClassification/CutPeriodLifts.lean) | 151 | 6 | 13 | 1 | 0 | 1,659 (<code>BoundQuiver.SectionAdvance.mk.inj</code>) | 5,819 (<code>BoundQuiver.periodStep_compatible</code>) | [<code>BoundQuiver.periodWrap_compatible</code>](StringClassification/CutPeriodLifts.lean#L124) | — |
|  | [StringClassification/CutRawEdges.lean](StringClassification/CutRawEdges.lean) | 339 | 28 | 15 | 1 | 0 | 381 (<code>BoundQuiver.FullTrack.arrive_site</code>) | 1,268 (<code>BoundQuiver.Rep.backward_prefix_lo</code>) | [<code>BoundQuiver.SiteStep.backward_cut</code>](StringClassification/CutRawEdges.lean#L68) | — |
|  | [StringClassification/CutSections.lean](StringClassification/CutSections.lean) | 363 | 13 | 14 | 1 | 0 | 1,436 (<code>BoundQuiver.SectionArrow.mk.injEq</code>) | 4,039 (<code>BoundQuiver.sectionMap_comap_lo</code>) | [<code>BoundQuiver.Rep.paired_arrow_cut_equalities</code>](StringClassification/CutSections.lean#L284) | — |
|  | [StringClassification/CutSiteLinear.lean](StringClassification/CutSiteLinear.lean) | 113 | 5 | 6 | 1 | 0 | 2,011 (<code>BoundQuiver.QuotientEdge.mk.inj</code>) | 3,840 (<code>BoundQuiver.QuotientEdge.mk.injEq</code>) | [<code>BoundQuiver.CutSite.inactive</code>](StringClassification/CutSiteLinear.lean#L90) | — |
|  | [StringClassification/CutSites.lean](StringClassification/CutSites.lean) | 288 | 22 | 11 | 2 | 0 | 265 (<code>BoundQuiver.Rep.paired_forbidden</code>) | 3,023 (<code>BoundQuiver.Rep.paired_forbidden</code>) | [<code>BoundQuiver.Rep.paired_forbidden</code>](StringClassification/CutSites.lean#L45) | — |
|  | [StringClassification/CutTrackIndexAdapter.lean](StringClassification/CutTrackIndexAdapter.lean) | 85 | 2 | 2 | 0 | 0 | 400 (<code>BoundQuiver.liveCutSiteEquiv._proof_7</code>) | 1,147 (<code>BoundQuiver.liveCutSiteEquiv._proof_7</code>) | [<code>BoundQuiver.liveCutSiteEquiv_cuts</code>](StringClassification/CutTrackIndexAdapter.lean#L55) | — |
|  | [StringClassification/CutTrackWord.lean](StringClassification/CutTrackWord.lean) | 344 | 14 | 12 | 1 | 0 | 481 (<code>BoundQuiver.CutSite.nonzero_forbids_pair</code>) | 3,059 (<code>BoundQuiver.SiteStep.follows</code>) | [<code>BoundQuiver.CutSite.nonzero_forbids_pair</code>](StringClassification/CutTrackWord.lean#L151) | — |
|  | [StringClassification/CycleCoefficients.lean](StringClassification/CycleCoefficients.lean) | 338 | 19 | 4 | 2 | 0 | 2,785 (<code>BoundQuiver.CycleWord.PeriodBandLifts.mk.inj</code>) | 10,483 (<code>BoundQuiver.CycleWord.periodBandLifts_of_sections</code>) | [<code>BoundQuiver.CycleWord.next_val_of_ne_last</code>](StringClassification/CycleCoefficients.lean#L34) | — |
|  | [StringClassification/FinalAssemblyGlue.lean](StringClassification/FinalAssemblyGlue.lean) | 134 | 2 | 6 | 3 | 0 | 1,263 (<code>BoundQuiver.TrackAssemblyIndex.CyclePieces.mk.inj</code>) | 4,147 (<code>BoundQuiver.TrackAssemblyIndex.CyclePieces.mk.injEq</code>) | [<code>BoundQuiver.TrackAssemblyIndex.classifies_of_shape_lifts</code>](StringClassification/FinalAssemblyGlue.lean#L119) | — |
|  | [StringClassification/FinalCutAssemblyGlue.lean](StringClassification/FinalCutAssemblyGlue.lean) | 33 | 1 | 1 | 0 | 0 | 265 (<code>BoundQuiver.string_classification_of_cut_track_lifts</code>) | 793 (<code>BoundQuiver.string_classification_of_cut_track_lifts</code>) | [<code>BoundQuiver.string_classification_of_cut_track_lifts</code>](StringClassification/FinalCutAssemblyGlue.lean#L16) | — |
|  | [StringClassification/LaurentSplit.lean](StringClassification/LaurentSplit.lean) | 117 | 4 | 1 | 0 | 0 | 526 (<code>BoundQuiver.LaurentSpace.exists_indecomposable_decomposition</code>) | 25,517 (<code>BoundQuiver.LaurentSpace.exists_indecomposable_decomposition</code>) | [<code>BoundQuiver.LaurentSpace.exists_indecomposable_decomposition</code>](StringClassification/LaurentSplit.lean#L44) | — |
|  | [StringClassification/OccurrenceLifts.lean](StringClassification/OccurrenceLifts.lean) | 156 | 7 | 5 | 1 | 0 | 1,067 (<code>BoundQuiver.OccurrenceLifts.mk.injEq</code>) | 2,766 (<code>BoundQuiver.OccurrenceLifts.comm</code>) | [<code>BoundQuiver.OccurrenceLifts.comm</code>](StringClassification/OccurrenceLifts.lean#L35) | — |
|  | [StringClassification/PairedCutComplements.lean](StringClassification/PairedCutComplements.lean) | 84 | 3 | 1 | 0 | 0 | 433 (<code>BoundQuiver.ComponentAssembly.classifies_of_paired_complements</code>) | 1,998 (<code>BoundQuiver.Rep.liveCutPair_complements</code>) | [<code>BoundQuiver.Rep.liveCutPair_complements</code>](StringClassification/PairedCutComplements.lean#L32) | — |
|  | [StringClassification/PathCoefficients.lean](StringClassification/PathCoefficients.lean) | 136 | 9 | 4 | 2 | 0 | 1,714 (<code>BoundQuiver.PathCoefficients.mk.injEq</code>) | 4,309 (<code>BoundQuiver.PathCoefficients.Site.mk.injEq</code>) | [<code>BoundQuiver.PathCoefficients.Site.basisLifts_injective</code>](StringClassification/PathCoefficients.lean#L102) | — |
|  | [StringClassification/PeriodKernel.lean](StringClassification/PeriodKernel.lean) | 353 | 37 | 4 | 0 | 0 | 1,139 (<code>P7PeriodPath.pairedLower_le_eventuallyZero</code>) | 3,938 (<code>P7PeriodPath.map_restrictWrap_comap</code>) | [<code>P7PeriodPath.pullFrom_le_upper</code>](StringClassification/PeriodKernel.lean#L130) | — |
|  | [StringClassification/PeriodPath.lean](StringClassification/PeriodPath.lean) | 185 | 18 | 8 | 1 | 0 | 1,692 (<code>P7PeriodPath.exists_periodic_quotient_lifts</code>) | 3,556 (<code>P7PeriodPath.exists_periodic_lifts</code>) | [<code>P7PeriodPath.exists_periodic_lifts</code>](StringClassification/PeriodPath.lean#L141) | — |
|  | [StringClassification/PeriodPrefix.lean](StringClassification/PeriodPrefix.lean) | 99 | 9 | 0 | 0 | 0 | 477 (<code>P7PeriodPath.iSup_left_prefix_eq</code>) | 1,884 (<code>P7PeriodPath.pullFrom_prefix._proof_1_1</code>) | [<code>P7PeriodPath.pullFrom_prefix</code>](StringClassification/PeriodPrefix.lean#L17) | — |
|  | [StringClassification/PeriodPull.lean](StringClassification/PeriodPull.lean) | 165 | 12 | 6 | 0 | 0 | 444 (<code>P7PeriodPath.mem_pullFrom_zero</code>) | 3,149 (<code>P7PeriodPath.mem_pullFrom_zero</code>) | [<code>P7PeriodPath.pullFrom_castSucc</code>](StringClassification/PeriodPull.lean#L50) | — |
|  | [StringClassification/PeriodRangeTransfer.lean](StringClassification/PeriodRangeTransfer.lean) | 56 | 1 | 0 | 0 | 0 | 891 (<code>BoundQuiver.CycleWord.PeriodBandLifts.occurrence_ranges_cutComplement</code>) | 3,770 (<code>BoundQuiver.CycleWord.PeriodBandLifts.occurrence_ranges_cutComplement</code>) | [<code>BoundQuiver.CycleWord.PeriodBandLifts.occurrence_ranges_cutComplement</code>](StringClassification/PeriodRangeTransfer.lean#L16) | — |
|  | [StringClassification/PeriodicWord.lean](StringClassification/PeriodicWord.lean) | 389 | 38 | 11 | 1 | 0 | 316 (<code>BoundQuiver.PathWord.primitiveCycle._proof_8</code>) | 990 (<code>BoundQuiver.PathWord.primitiveCycle._proof_1</code>) | [<code>BoundQuiver.PathWord.positions_univ_of_vertex_period</code>](StringClassification/PeriodicWord.lean#L22) | — |
|  | [StringClassification/PointwiseAssembly.lean](StringClassification/PointwiseAssembly.lean) | 193 | 10 | 3 | 0 | 0 | 820 (<code>BoundQuiver.AtomicAssembly.ofOccurrenceLifts._proof_5</code>) | 3,636 (<code>dfinsupp_lsum_range</code>) | [<code>iSupIndep_sigma_group</code>](StringClassification/PointwiseAssembly.lean#L14) | — |
|  | [StringClassification/RootedCycle.lean](StringClassification/RootedCycle.lean) | 125 | 8 | 2 | 0 | 0 | 2,333 (<code>BoundQuiver.PrimitiveCycle.periodRelations_of_ambient</code>) | 4,852 (<code>BoundQuiver.PrimitiveCycle.periodRelations_of_ambient</code>) | [<code>BoundQuiver.PrimitiveCycle.no_path_hit_of_no_cycle_hit</code>](StringClassification/RootedCycle.lean#L27) | — |
|  | [StringClassification/RootedPeriodRangeTransfer.lean](StringClassification/RootedPeriodRangeTransfer.lean) | 38 | 2 | 0 | 0 | 0 | 1,262 (<code>BoundQuiver.PrimitiveCycle.occurrence_ranges_cutComplement_subtype</code>) | 1,511 (<code>BoundQuiver.PrimitiveCycle.occurrence_ranges_cutComplement_subtype</code>) | [<code>BoundQuiver.PrimitiveCycle.occurrence_ranges_cutComplement_subtype</code>](StringClassification/RootedPeriodRangeTransfer.lean#L22) | — |
|  | [StringClassification/StringSectionLift.lean](StringClassification/StringSectionLift.lean) | 298 | 7 | 3 | 1 | 0 | 681 (<code>P7StringSectionLift.Edge.mk.inj</code>) | 4,605 (<code>P7StringSectionLift.lift_quotient_path</code>) | [<code>P7StringSectionLift.Edge.pull</code>](StringClassification/StringSectionLift.lean#L178) | — |
|  | [StringClassification/Track.lean](StringClassification/Track.lean) | 112 | 12 | 5 | 1 | 0 | 131 (<code>P7Track.Track.mk.injEq</code>) | 1,616 (<code>P7Track.Track.valid_extend_left._proof_1_1</code>) | [<code>P7Track.Track.valid_extend_left</code>](StringClassification/Track.lean#L97) | — |
|  | [StringClassification/TrackAssemblyIndex.lean](StringClassification/TrackAssemblyIndex.lean) | 195 | 14 | 12 | 3 | 0 | 319 (<code>BoundQuiver.TrackAssemblyIndex.toAssembly_occurrence_site</code>) | 1,823 (<code>BoundQuiver.TrackAssemblyIndex.mk.injEq</code>) | [<code>BoundQuiver.TrackAssemblyIndex.pathPositions_site</code>](StringClassification/TrackAssemblyIndex.lean#L96) | — |
|  | [StringClassification/TrackComponents.lean](StringClassification/TrackComponents.lean) | 223 | 19 | 2 | 0 | 0 | 165 (<code>P7Track.Track.exists_project_injective_period_of_repeat._proof_1_4</code>) | 2,059 (<code>P7Track.Track.at_ne_flip_of_valid._proof_1_2</code>) | [<code>P7Track.Track.exists_project_injective_period_of_repeat</code>](StringClassification/TrackComponents.lean#L192) | — |
|  | [StringClassification/TrackCycleRelations.lean](StringClassification/TrackCycleRelations.lean) | 90 | 6 | 1 | 0 | 0 | 807 (<code>BoundQuiver.cyclePeriodRawHit</code>) | 3,004 (<code>BoundQuiver.cyclePeriodRelations</code>) | [<code>BoundQuiver.cyclePeriodEmbedding_injective</code>](StringClassification/TrackCycleRelations.lean#L50) | — |
|  | [StringClassification/TrackPathLifts.lean](StringClassification/TrackPathLifts.lean) | 277 | 9 | 11 | 1 | 0 | 1,781 (<code>BoundQuiver.pathCoefficients._proof_4</code>) | 8,735 (<code>BoundQuiver.path_lift</code>) | [<code>BoundQuiver.pathPieces_nonempty</code>](StringClassification/TrackPathLifts.lean#L271) | — |
|  | [StringClassification/TrackPeriodBridge.lean](StringClassification/TrackPeriodBridge.lean) | 76 | 3 | 0 | 0 | 0 | 301 (<code>P7Track.Track.letter_period_iff_at_period</code>) | 906 (<code>P7Track.Track.letter_period_iff_at_period</code>) | [<code>P7Track.periodic_of_prepend</code>](StringClassification/TrackPeriodBridge.lean#L9) | — |
|  | [StringClassification/TrackPeriodPath.lean](StringClassification/TrackPeriodPath.lean) | 39 | 4 | 0 | 0 | 0 | 100 (<code>BoundQuiver.PrimitiveCycle.isLeast_positive_track_return</code>) | 270 (<code>BoundQuiver.PrimitiveCycle.isLeast_positive_track_return</code>) | [<code>BoundQuiver.PrimitiveCycle.isLeast_positive_track_return</code>](StringClassification/TrackPeriodPath.lean#L30) | — |
|  | [StringClassification/TrackPeriodRangeTransfer.lean](StringClassification/TrackPeriodRangeTransfer.lean) | 42 | 1 | 1 | 0 | 0 | 1,755 (<code>BoundQuiver.period_piece_complement</code>) | 2,817 (<code>BoundQuiver.period_piece_complement</code>) | [<code>BoundQuiver.period_piece_complement</code>](StringClassification/TrackPeriodRangeTransfer.lean#L18) | — |
|  | [StringClassification/TrackWordPeriod.lean](StringClassification/TrackWordPeriod.lean) | 88 | 7 | 1 | 0 | 0 | 189 (<code>BoundQuiver.SiteState.period_projections_injective</code>) | 939 (<code>BoundQuiver.FullTrack.letter_period_iff_at_period</code>) | [<code>BoundQuiver.FullTrack.period_positions</code>](StringClassification/TrackWordPeriod.lean#L42) | — |
|  | [StringQuiver.lean](StringQuiver.lean) | 97 | 1 | 10 | 5 | 0 | 564 (<code>BoundQuiver.sum_ι_cast_assoc</code>) | 1,215 (<code>BoundQuiver.sum._proof_5</code>) | [<code>BoundQuiver.sum_ι_cast</code>](StringQuiver.lean#L52) | — |
|  | [StringWordCore.lean](StringWordCore.lean) | 4,032 | 139 | 19 | 5 | 0 | 1,149 (<code>BoundQuiver.occurrence_relabel_apply_single</code>) | 16,964 (<code>BoundQuiver.pfd_sum_cancel</code>) | [<code>BoundQuiver.finite_relation_minimal</code>](StringWordCore.lean#L1780) | — |
|  | [StringWords.lean](StringWords.lean) | 2 | 0 | 0 | 0 | 0 | — | — | — | — |
|  | [P2505_13412.lean](../P2505_13412.lean) | 17 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **28,639** | **1,273** | **450** | **65** | **0** | **18,843** (<code>lemma6_4._proof_1_3</code>) | **69,820** (<code>port_table</code>) | | |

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
