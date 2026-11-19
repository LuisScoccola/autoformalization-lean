# On the bottleneck stability of rank decompositions of multi-parameter persistence modules

Magnus Bakke Botnan, Steffen Oppermann, Steve Oudot, and Luis Scoccola. [arXiv:2208.00300](https://arxiv.org/abs/2208.00300v3).

Build with `lake build P2208_00300`.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Result A (Prop. 3.1, rectangle instability) | `proposition3_1` | 3 | open (contains `sorry`) |
| Result B (Thm. 6.1, signed bottleneck stability) | `theorem6_1` | 3 | open (contains `sorry`) |
| Result C (Prop. 4.3, hook matching) | `proposition4_3` | 1 | open (contains `sorry`) |
| Result D (Thm. 5.18, rank global dimension) | `theorem5_18` | 2 | open (contains `sorry`) |
| Result E (Prop. 5.28, size upper bound) | `proposition5_28_upper` | 3 | open (contains `sorry`) |
| Result E (Prop. 5.28, size lower bound) | `proposition5_28_lower` | 3 | open (contains `sorry`) |
| Result F (Prop. 6.7, universality comparison) | `proposition6_7` | 4 | open (contains `sorry`) |
| Result F (Prop. 6.8, triangle inequality collapse) | `proposition6_8` | 4 | open (contains `sorry`) |
| Result G (Thm. 7.2, finite-grid limit dimension) | `theorem7_2` | 1 | open (contains `sorry`) |
| Result G (Cor. 7.3, infinite limit dimension) | `corollary7_3` | 1 | open (contains `sorry`) |

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed.

<!-- END GENERATED: main -->

## Source gaps

<!-- BEGIN GENERATED: gaps -->

| Severity | Where | Kind | Lean | Status | Note |
|:---|:---|:---|:---|:---|:---|
| high | Lemma 4.6 | error | [`lemma4_6_counterexample`](HookDistance.lean#L103) | open (`sorry`) | Three overlapping squares over `𝔽₂` interleave with the middle square at radius one. Each square is significant, but the hook round trip has rank two and cannot factor through a single hook. |
| high | Proposition 3.1 | error | [`instabilityPair_dist`](Instability.lean#L72) | open (`sorry`) | The printed `ε/2`-interleaving assertion is false. The mesh is the exact distance. |
| high | Lemma 5.26 | error | [`lemma5_26`](SizeExamples.lean#L53) | open (`sorry`) | Use a right-open upper boundary. A closed death boundary need not give a finitely presented module. |
| high | Example 6.2 | error | [`example6_2`](StabilityExamples.lean#L67) | open (`sorry`) | The coefficient in Theorem 6.1 gives nine, not three. The stated one-matching can be verified directly. |
| high | — | missing hypothesis | [`lemmaA_1`](RelativeStability.lean#L15) | open (`sorry`) | Admissibility of the two shifted deflations follows from shift exactness. The lifts use unshifted projectives. |
| medium | Theorem 7.2 | proof gap | [`theorem7_2`](LimitExact.lean#L118) | open (`sorry`) | Omit the empty upset in the incidence algebra and use a bound of one for injectives, since some injectives are themselves limit projective. |
| medium | Theorem 5.16 | proof gap | [`theorem5_16`](RankDimension.lean#L124) | open (`sorry`) | The coordinate `(a,0)` used in the printed argument need not be a comparable pair. The obstruction bound uses `(a,a)` when the first coordinate fails and `(0,b)` when the second coordinate fails. |
| medium | Theorem 2.7 | proof gap | [`theorem2_7_grid_extension`](RealRankExact.lean#L76) | open (`sorry`) | The coordinate product need not be the smallest join-and-meet sublattice containing the labels. Use any coordinate product controlling the module. Results used: finite-grid rank projective resolutions. |
| medium | Lemma 5.23 | proof gap | [`lemma5_23`](SizeBounds.lean#L62) | open (`sorry`) | The printed bound on `(2α)^i` fails. Use the sum of powers of `α` for the exponent of four before bounding the total size. |
| medium | Example 2.8 | proof gap | [`example2_8`](SizeExamples.lean#L91) | open (`sorry`) | The printed cases on one coordinate do not establish hook lifting. Choose a minimal complement grade below the death. |

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free.

<!-- END GENERATED: gaps -->

## Lean changes

<!-- BEGIN GENERATED: changes -->

_No changes recorded yet._

<!-- END GENERATED: changes -->

## Proof statistics

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
|  | [BettiExt.lean](BettiExt.lean) | 23 | 1 | 0 | 0 | 1 | 305 (<code>lemma5_20</code>) | 377 (<code>lemma5_20</code>) | — | <code>lemma5_20</code> |
|  | [FiniteExact.lean](FiniteExact.lean) | 193 | 11 | 20 | 4 | 8 | 648 (<code>FiniteRelativeResolution.mk.injEq</code>) | 2,154 (<code>FiniteRelativeResolution.mk.injEq</code>) | [<code>ConvexSupport.value_coe_eq_zero</code>](FiniteExact.lean#L29) | <code>lemma2_4_injective</code>, <code>lemma2_4_projective</code>, <code>lemma2_5_injective</code>, <code>lemma2_5_projective</code>, <code>rankExact_iff_hook_lifting</code>, <code>theorem2_7_finite_projectives</code>, <code>theorem2_7_finite_resolution</code>, <code>theorem2_7_finite_structure</code> |
|  | [HookDistance.lean](HookDistance.lean) | 114 | 8 | 12 | 1 | 8 | 390 (<code>lemma4_6_counterexample</code>) | 1,298 (<code>transferDiagonal._proof_3</code>) | — | <code>lemma4_4_attainment</code>, <code>lemma4_4_hook</code>, <code>lemma4_4_hook_zero</code>, <code>lemma4_4_rectangle</code>, <code>lemma4_4_rectangle_zero</code>, <code>lemma4_5</code>, <code>lemma4_5_converse_counterexample</code>, <code>lemma4_6_counterexample</code> |
|  | [HookMatching.lean](HookMatching.lean) | 86 | 5 | 7 | 0 | 5 | 948 (<code>theorem4_1</code>) | 1,015 (<code>theorem4_1</code>) | — | <code>hook_bottleneck_le</code>, <code>lemma4_2</code>, <code>proposition4_3</code>, <code>significant_iff_not_interleaved_zero</code>, <code>theorem4_1</code> |
|  | [IncidenceQuotient.lean](IncidenceQuotient.lean) | 134 | 9 | 11 | 0 | 9 | 1,063 (<code>lemma5_6</code>) | 1,132 (<code>lemma5_6</code>) | — | <code>lemma2_1_finite</code>, <code>lemma5_5_basis</code>, <code>lemma5_5_ideal</code>, <code>lemma5_6</code>, <code>lemma5_7</code>, <code>lemma5_8</code>, <code>lemma5_8_sharp</code>, <code>quotient_diagram_equivalence</code>, <code>quotient_reflection</code> |
|  | [Instability.lean](Instability.lean) | 104 | 5 | 8 | 0 | 4 | 240 (<code>instabilityPair._proof_5</code>) | 1,048 (<code>instabilityHook._proof_2</code>) | [<code>instabilityLabel_pos</code>](Instability.lean#L57) | <code>instabilityPair_dist</code>, <code>instabilityPair_signed</code>, <code>proposition3_1</code>, <code>remark3_2</code> |
|  | [Intervals.lean](Intervals.lean) | 105 | 4 | 14 | 4 | 0 | 108 (<code>Hook.mk.sizeOf_spec</code>) | 308 (<code>IndexedBarcode.IsDecomposition._proof_1</code>) | [<code>OpenRectangle.birth_mem</code>](Intervals.lean#L50) | — |
|  | [LatticeResolution.lean](LatticeResolution.lean) | 100 | 8 | 7 | 1 | 8 | 2,650 (<code>UpsetResolution.mk.injEq</code>) | 5,075 (<code>UpsetResolution.mk.injEq</code>) | — | <code>corollary5_3</code>, <code>corollary5_3_sharp</code>, <code>lemma5_12</code>, <code>lemma5_13</code>, <code>proposition5_1</code>, <code>proposition5_14</code>, <code>proposition5_15</code>, <code>proposition5_1_shortest</code> |
|  | [LimitExact.lean](LimitExact.lean) | 151 | 16 | 16 | 0 | 12 | 523 (<code>upsetHom_projective_equivalence</code>) | 596 (<code>upsetHom_projective_equivalence</code>) | — | <code>corollary7_3</code>, <code>lemma7_1</code>, <code>limitExact_finite</code>, <code>limitExact_finite_minimal</code>, <code>limitExact_finite_projective</code>, <code>remark7_4</code>, <code>theorem7_2</code>, <code>upsetHom_projective_equivalence</code>, <code>upsetInclusion_comp</code>, <code>upsetInclusion_id</code>, <code>upsetPointMap_naturality</code>, <code>upsetSum_end</code> |
|  | [Rank.lean](Rank.lean) | 60 | 4 | 7 | 0 | 3 | 105 (<code>proposition2_9</code>) | 138 (<code>interval_rank_eq</code>) | [<code>proposition2_9</code>](Rank.lean#L54) | <code>interval_rank_eq</code>, <code>theorem2_3_hooks</code>, <code>theorem2_3_rectangles</code> |
|  | [RankDimension.lean](RankDimension.lean) | 155 | 10 | 14 | 0 | 8 | 471 (<code>hookKernelMap._proof_3</code>) | 3,014 (<code>hookKernel._proof_6</code>) | — | <code>hookKernel_obj</code>, <code>hookKernel_projective_equivalence</code>, <code>lemma5_10</code>, <code>lemma5_11</code>, <code>proposition5_17</code>, <code>rankStructure_globalDimensionLE</code>, <code>theorem5_16</code>, <code>theorem5_18</code> |
|  | [RankStability.lean](RankStability.lean) | 69 | 6 | 4 | 0 | 6 | 150 (<code>theorem6_1</code>) | 215 (<code>theorem6_1</code>) | — | <code>rankBettiLayer_eq</code>, <code>rankBettiLayer_existsUnique</code>, <code>rankExactBarcode_decomposesRank</code>, <code>rankExactBarcode_existsUnique</code>, <code>theorem6_1</code>, <code>theorem6_1_one</code> |
|  | [RealRankExact.lean](RealRankExact.lean) | 103 | 9 | 6 | 0 | 7 | 1,166 (<code>theorem2_7_grid_extension</code>) | 1,235 (<code>theorem2_7_grid_extension</code>) | — | <code>CoverMinimal.minimal</code>, <code>presentation_coordinate_grid</code>, <code>rankStructure_shiftExact</code>, <code>theorem2_7_grid_extension</code>, <code>theorem2_7_real_projectives</code>, <code>theorem2_7_real_resolution</code>, <code>theorem2_7_real_structure</code> |
|  | [RelativeStability.lean](RelativeStability.lean) | 38 | 2 | 2 | 0 | 2 | 305 (<code>lemmaA_1</code>) | 377 (<code>lemmaA_1</code>) | — | <code>lemmaA_1</code>, <code>proposition2_9_pfd</code> |
|  | [SizeBounds.lean](SizeBounds.lean) | 108 | 12 | 5 | 0 | 12 | 324 (<code>lemma5_19</code>) | 393 (<code>lemma5_19</code>) | — | <code>lemma5_19</code>, <code>lemma5_21</code>, <code>lemma5_22</code>, <code>lemma5_23</code>, <code>lemma5_23_exponent_counterexample</code>, <code>lemma5_23_total</code>, <code>lemma5_24</code>, <code>lemma5_27</code>, <code>lemma5_27_hook</code>, <code>proposition5_28_upper</code>, <code>rankBettiLayer_syzygy</code>, <code>rankSize_eq_sum</code> |
|  | [SizeExamples.lean](SizeExamples.lean) | 105 | 6 | 10 | 0 | 6 | 472 (<code>lemma5_25</code>) | 1,097 (<code>staircaseHook._proof_1</code>) | — | <code>example2_8</code>, <code>example5_29</code>, <code>lemma5_25</code>, <code>lemma5_26</code>, <code>lemma5_26_closed_counterexample</code>, <code>proposition5_28_lower</code> |
|  | [StabilityExamples.lean](StabilityExamples.lean) | 85 | 4 | 5 | 0 | 4 | 414 (<code>hook_matching_sharp</code>) | 5,511 (<code>sharpDiagonal._proof_1</code>) | — | <code>example6_2</code>, <code>hook_matching_sharp</code>, <code>remark6_3</code>, <code>theorem6_1_two_lower_bound</code> |
|  | [Universality.lean](Universality.lean) | 109 | 6 | 18 | 1 | 6 | 255 (<code>ModuleBarcode.module._proof_1</code>) | 564 (<code>ModuleBarcode.module._proof_1</code>) | — | <code>interleavingDist_le_moduleBottleneck</code>, <code>interval_indecomposable</code>, <code>proposition6_6</code>, <code>proposition6_7</code>, <code>proposition6_8</code>, <code>signedModuleBottleneck_interval</code> |
|  | [P2208_00300.lean](../P2208_00300.lean) | 18 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **1,860** | **126** | **166** | **11** | **109** | **2,650** (<code>UpsetResolution.mk.injEq</code>) | **5,511** (<code>sharpDiagonal._proof_1</code>) | | |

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
