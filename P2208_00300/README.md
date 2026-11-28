# On the bottleneck stability of rank decompositions of multi-parameter persistence modules

Magnus Bakke Botnan, Steffen Oppermann, Steve Oudot, and Luis Scoccola. [arXiv:2208.00300](https://arxiv.org/abs/2208.00300v3).

Build with `lake build P2208_00300`.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Result A (Prop. 3.1, rectangle instability) | [`proposition3_1`](Instability.lean#L1303) | 0 | **proved** |
| Result B (Thm. 6.1, signed bottleneck stability) | [`theorem6_1`](RankStability.lean#L318) | 0 | **proved** |
| Result C (Prop. 4.3, hook matching) | [`proposition4_3`](HookMatching.lean#L1804) | 0 | **proved** |
| Result D (Thm. 5.18, rank global dimension) | [`theorem5_18`](RankDimension.lean#L2451) | 0 | **proved** |
| Result E (Prop. 5.28, size upper bound) | [`proposition5_28_upper`](SizeBounds.lean#L1541) | 0 | **proved** |
| Result E (Prop. 5.28, size lower bound) | [`proposition5_28_lower`](SizeExamples.lean#L1224) | 0 | **proved** |
| Result F (Prop. 6.7, universality comparison) | [`proposition6_7`](Universality.lean#L466) | 0 | **proved** |
| Result F (Prop. 6.8, triangle inequality collapse) | [`proposition6_8`](Universality.lean#L887) | 0 | **proved** |
| Result G (Thm. 7.2, finite-grid limit dimension) | [`theorem7_2`](LimitExact.lean#L1885) | 0 | **proved** |
| Result G (Cor. 7.3, infinite limit dimension) | [`corollary7_3`](LimitExact.lean#L2264) | 0 | **proved** |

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
| high | Lemma 4.6 | error | [`lemma4_6_counterexample`](HookDistance.lean#L1073) | formalized | Three overlapping squares over `𝔽₂` interleave with the middle square at radius one. Each square is significant, but the hook round trip has rank two and cannot factor through a single hook. |
| high | Proposition 3.1 | error | [`instabilityPair_dist`](Instability.lean#L427) | formalized | The printed `ε/2`-interleaving assertion is false. The mesh is the exact distance. |
| high | Lemma 5.26 | error | [`lemma5_26`](SizeExamples.lean#L1182) | formalized | A closed death boundary need not give a finitely presented module. |
| high | Example 6.2 | error | [`example6_2`](StabilityExamples.lean#L1760) | formalized | The coefficient in Theorem 6.1 gives nine, not three. The stated one-matching can be verified directly. |
| high | — | missing hypothesis | [`lemmaA_1`](RelativeStability.lean#L138) | formalized | Admissibility of the two shifted deflations follows from shift exactness. The lifts use unshifted projectives. |
| medium | Theorem 7.2 | proof gap | [`theorem7_2`](LimitExact.lean#L1882) | formalized | Omit the empty upset in the incidence algebra and use a bound of one for injectives, since some injectives are themselves limit projective. |
| medium | Theorem 5.16 | proof gap | [`theorem5_16`](RankDimension.lean#L2042) | formalized | The coordinate `(a,0)` used in the printed argument need not be a comparable pair. The obstruction bound uses `(a,a)` when the first coordinate fails and `(0,b)` when the second coordinate fails. |
| medium | Theorem 2.7 | proof gap | [`theorem2_7_grid_extension`](RealRankExact.lean#L1028) | formalized | The coordinate product need not be the smallest join-and-meet sublattice containing the labels. Use any coordinate product controlling the module. Results used: finite-grid rank projective resolutions. |
| medium | Lemma 5.23 | proof gap | [`lemma5_23`](SizeBounds.lean#L748) | formalized | The printed bound on `(2α)^i` fails. Use the sum of powers of `α` for the exponent of four before bounding the total size. |
| medium | Example 2.8 | proof gap | [`example2_8`](SizeExamples.lean#L2228) | formalized | The printed cases on one coordinate do not establish hook lifting. Choose a minimal complement grade below the death. |

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free.

<!-- END GENERATED: gaps -->

## Lean changes

<!-- BEGIN GENERATED: changes -->

| Where | Lean | Change |
|:---|:---|:---|
| Lemma 5.26 | [`lemma5_26`](SizeExamples.lean#L1182) | Uses a right-open upper boundary. |

<!-- END GENERATED: changes -->

## Proof statistics

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
|  | [BettiExt.lean](BettiExt.lean) | 259 | 9 | 0 | 0 | 0 | 793 (<code>exact_pre_epi_post_mono</code>) | 9,681 (<code>ordinary_resolution_ext</code>) | [<code>ordinary_term_projective</code>](BettiExt.lean#L153) | — |
|  | [FiniteExact.lean](FiniteExact.lean) | 1,433 | 66 | 3 | 0 | 0 | 11,908 (<code>exists_ordinary_dual_functor._proof_1_1</code>) | 17,879 (<code>lemma2_4_injective</code>) | [<code>pfd_of_mono</code>](FiniteExact.lean#L260) | — |
|  | [HookDistance.lean](HookDistance.lean) | 1,084 | 53 | 12 | 1 | 0 | 894 (<code>hd_component_round</code>) | 11,837 (<code>hd_transfer_hooks</code>) | [<code>lemma4_5</code>](HookDistance.lean#L665) | — |
|  | [HookMatching.lean](HookMatching.lean) | 1,856 | 54 | 7 | 0 | 0 | 4,152 (<code>block_round_trip</code>) | 33,154 (<code>ordered_hall_injection</code>) | [<code>triangular_factor_card</code>](HookMatching.lean#L356) | — |
|  | [IncidenceQuotient.lean](IncidenceQuotient.lean) | 1,975 | 54 | 11 | 0 | 0 | 1,535 (<code>quotient_exact_rows</code>) | 35,382 (<code>incidence_diagram_product</code>) | [<code>incidence_ordinary_resolution</code>](IncidenceQuotient.lean#L1583) | — |
|  | [Instability.lean](Instability.lean) | 1,310 | 58 | 8 | 0 | 0 | 377 (<code>instability_split</code>) | 13,076 (<code>instability_finite_deaths_fp</code>) | [<code>instability_last_match</code>](Instability.lean#L823) | — |
|  | [Intervals.lean](Intervals.lean) | 105 | 4 | 14 | 4 | 0 | 108 (<code>Hook.mk.sizeOf_spec</code>) | 308 (<code>IndexedBarcode.IsDecomposition._proof_1</code>) | [<code>OpenRectangle.birth_mem</code>](Intervals.lean#L50) | — |
|  | [LatticeResolution.lean](LatticeResolution.lean) | 1,938 | 50 | 7 | 1 | 0 | 2,650 (<code>UpsetResolution.mk.injEq</code>) | 23,706 (<code>proposition5_1</code>) | [<code>pfdOfIso</code>](LatticeResolution.lean#L1801) | — |
|  | [LimitExact.lean](LimitExact.lean) | 2,342 | 83 | 15 | 0 | 0 | 1,855 (<code>limitFloorDimension._proof_1_2</code>) | 15,026 (<code>upsetSum_end</code>) | [<code>limitPFDMono</code>](LimitExact.lean#L61) | — |
|  | [Rank.lean](Rank.lean) | 673 | 22 | 6 | 0 | 0 | 1,023 (<code>rank_make_signed._proof_1_5</code>) | 8,745 (<code>rank_decompositions_exist</code>) | [<code>rank_triangular_zero</code>](Rank.lean#L134) | — |
|  | [RankDimension.lean](RankDimension.lean) | 2,473 | 87 | 14 | 0 | 0 | 1,673 (<code>hookKernel_obj_normalized</code>) | 22,262 (<code>lemma5_10</code>) | [<code>rankDimension_pfd_of_mono</code>](RankDimension.lean#L1296) | — |
|  | [RankStability.lean](RankStability.lean) | 445 | 26 | 4 | 0 | 0 | 399 (<code>rangeFinrank_eq</code>) | 6,445 (<code>rankAt_biproduct</code>) | [<code>rankExactBarcode_decomposesRank</code>](RankStability.lean#L263) | — |
|  | [RealRankExact.lean](RealRankExact.lean) | 1,097 | 47 | 6 | 0 | 0 | 1,166 (<code>theorem2_7_grid_extension</code>) | 7,275 (<code>CoverMinimal.minimal</code>) | [<code>realFP_grid</code>](RealRankExact.lean#L29) | — |
|  | [RelativeStability.lean](RelativeStability.lean) | 532 | 28 | 2 | 0 | 0 | 1,186 (<code>pfdPullbacksInterleave</code>) | 10,548 (<code>pfdPullbacksInterleave</code>) | [<code>pfdShift_structure</code>](RelativeStability.lean#L236) | — |
|  | [SizeBounds.lean](SizeBounds.lean) | 1,555 | 43 | 5 | 0 | 0 | 2,236 (<code>restricted_minimal_resolution._proof_1_5</code>) | 20,792 (<code>presentation_size_le_ordinarySize</code>) | [<code>hook_finitelyPresented</code>](SizeBounds.lean#L1338) | — |
|  | [SizeExamples.lean](SizeExamples.lean) | 2,256 | 57 | 10 | 0 | 0 | 1,203 (<code>staircase_hook_differential</code>) | 12,665 (<code>band_rectangle_bound</code>) | [<code>band_ordinary_bound</code>](SizeExamples.lean#L976) | — |
|  | [StabilityExamples.lean](StabilityExamples.lean) | 2,027 | 65 | 5 | 0 | 0 | 1,025 (<code>sharp_round</code>) | 34,479 (<code>sharp_matrix_data</code>) | [<code>example_zero_projective</code>](StabilityExamples.lean#L508) | — |
|  | [Universality.lean](Universality.lean) | 918 | 41 | 18 | 1 | 0 | 494 (<code>matching_transport</code>) | 5,021 (<code>grade_endpoint_subdivision</code>) | [<code>proposition6_8</code>](Universality.lean#L887) | — |
|  | [P2208_00300.lean](../P2208_00300.lean) | 18 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **24,296** | **847** | **147** | **7** | **0** | **11,908** (<code>exists_ordinary_dual_functor._proof_1_1</code>) | **35,382** (<code>incidence_diagram_product</code>) | | |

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
