# L. N. Scoccola, *Locally Persistent Categories and Metric Properties of Interleaving Distances*

PhD thesis, Western University (advisor: J. Daniel Christensen).
Source: [`ScoccolaPhd.pdf`](ScoccolaPhd.pdf). Build: `lake build ScoccolaPhd` from the project root.

<!-- BEGIN GENERATED: scope -->

The formalization covers Chapters 2 through 6.

<!-- END GENERATED: scope -->

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem A (4.2.2) | [`LPFunctor.quotientInterleavingDist_le_of_acyclic`](Chapter4Section1QuotientDistances.lean#L223) | 0 | **proved** |
| Theorem B (4.1.4) | [`quotientInterleavingDist_eq_inf_quotientInterleaved`](Chapter4Section1QuotientDistances.lean#L129) | 0 | **proved** |
| Theorem B (4.1.4 with Lemma 4.1.5) | [`quotientInterleavingDist_eq_inf_acyclicCover_of_powered`](Chapter4Section3CompletenessObservable.lean#L1004) | 0 | **proved** |
| Theorem C (4.3.3) | [`quotientInterleavingDist_complete`](Chapter4Section3CompletenessObservable.lean#L593) | 0 | **proved** |
| Theorem C (4.3.3 with Prop. 3.2.15 and Lemma 4.1.5) | [`quotientInterleavingDist_complete_of_powered`](Chapter4Section3CompletenessObservable.lean#L1016) | 0 | **proved** |
| Prop. 3.2.12 (weighted pullbacks) | [`exists_weightedPullback`](Chapter3Section2PowersLimits.lean#L237) | 0 | **proved** |
| Prop. 3.2.15 (weighted sequential limits) | [`hasWeightedSeqLimits_of_powered`](Chapter3Section2PowersLimits.lean#L454) | 0 | **proved** |
| Prop. 3.2.19 (terminal midpoints) | [`hasTerminalMidpoints_of_powered`](Chapter3Section2PowersLimits.lean#L667) | 0 | **proved** |
| Theorem D (4.4.2) | [`interleavingDist_intrinsic`](Chapter4Section1QuotientDistances.lean#L566) | 0 | **proved** |
| Theorem D (4.4.2 with Prop. 3.2.19) | [`interleavingDist_intrinsic_of_powered`](Chapter4Section3CompletenessObservable.lean#L1036) | 0 | **proved** |
| Theorem E (Theorem 6.1.7) | [`homotopyInterleavingDist_persistent`](Chapter6Section1DissimilarityFiltrations.lean#L416) | 0 | **proved** |
| Theorem F (Proposition 6.2.21, uniform continuity) | [`gromovHausdorff_universal`](Chapter6Section2MetricSpaces.lean#L1131) | 0 | **proved** |
| Theorem F (Proposition 6.2.21, Lipschitz bound) | [`gromovHausdorff_universal_lipschitz`](Chapter6Section2MetricSpaces.lean#L1187) | 0 | **proved** |
| Theorem G (Proposition 5.1.11, levelwise acyclicity) | [`exists_levelwise_functor`](Chapter5Section1ChangeOfEnrichment.lean#L1581) | 0 | **partial**: does not state the Lipschitz bounds. Lean: proved |
| Theorem H (Theorem 6.5.1, kernel density filtration) | [`kdf_uniformContinuous`](Chapter6Section5ClusteringDiagrams.lean#L984) | 0 | **partial**: states an intermediate bound for truncated filtrations on bounded weighted spaces, not the full Gromov–Hausdorff–Prokhorov bound. Lean: proved |
| Theorem I (Theorem 6.7.2, right-continuous q-tame persistent sets) | [`rtSet_geodesic_complete`](Chapter6Section7PersistentSetMetric.lean#L493) | 0 | **partial**: covers the right-continuous subcategory. Lean: proved |

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed. A **partial** result covers
only the stated portion of the source result and is not counted as proved in the index.

<!-- END GENERATED: main -->

## Per-file statistics

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
| **Chapter2Section1** | [Metric.lean](Chapter2Section1Metric.lean) | 1,737 | 59 | 31 | 2 | 0 | 198 (<code>exists_path_of_retract</code>) | 5,553 (<code>glue_isPathOn</code>) | [<code>isCompactEP_iff_complete_and_totallyBounded</code>](Chapter2Section1Metric.lean#L114) | — |
| **Chapter2Section4** | [EnrichedPersistent.lean](Chapter2Section4EnrichedPersistent.lean) | 1,494 | 33 | 45 | 13 | 0 | 767 (<code>HomotopicalAlgebra.AttachCells.flatten._proof_6</code>) | 20,031 (<code>isLeftKanExtension_yoneda</code>) | [<code>exists_modelStructure_chainComplex</code>](Chapter2Section4EnrichedPersistent.lean#L913) | — |
| **Chapter3Section1** | [LPCategories.lean](Chapter3Section1LPCategories.lean) | 1,362 | 36 | 31 | 13 | 0 | 646 (<code>LPFunctor.mk.injEq</code>) | 45,489 (<code>TerminalMidpoint.factor</code>) | [<code>tailSum_succ</code>](Chapter3Section1LPCategories.lean#L822) | — |
| **Chapter3Section2** | [PowersLimits.lean](Chapter3Section2PowersLimits.lean) | 1,954 | 108 | 39 | 0 | 0 | 692 (<code>PersistentObjects.copowTo_app</code>) | 7,902 (<code>coneElt_comp_h</code>) | [<code>tail_eq_sum_add</code>](Chapter3Section2PowersLimits.lean#L735) | — |
| **Chapter4Section1** | [QuotientDistances.lean](Chapter4Section1QuotientDistances.lean) | 1,401 | 62 | 18 | 5 | 0 | 475 (<code>TopologizedHoms.mk.injEq</code>) | 6,331 (<code>interleavingFunctor_rightContinuous</code>) | [<code>nonempty_of_topologized_rc</code>](Chapter4Section1QuotientDistances.lean#L941) | — |
| **Chapter4Section3** | [CompletenessObservable.lean](Chapter4Section3CompletenessObservable.lean) | 1,044 | 58 | 28 | 5 | 0 | 554 (<code>RowStep.mk.injEq</code>) | 4,091 (<code>exists_cat_structure</code>) | [<code>interleavingDist_complete_of_powered</code>](Chapter4Section3CompletenessObservable.lean#L1029) | — |
| **Chapter5Section1** | [ChangeOfEnrichment.lean](Chapter5Section1ChangeOfEnrichment.lean) | 1,691 | 93 | 35 | 7 | 0 | 1,642 (<code>QCopoweredByRepresentables.mk.injEq</code>) | 27,095 (<code>exists_lpcat_sublinear</code>) | [<code>exists_pos_le_smul</code>](Chapter5Section1ChangeOfEnrichment.lean#L306) | — |
| **Chapter5Section2** | [Flows.lean](Chapter5Section2Flows.lean) | 1,610 | 82 | 42 | 2 | 0 | 1,705 (<code>QFlow.mk.inj</code>) | 4,817 (<code>QFlow.mk.injEq</code>) | [<code>Flow.interleavingDist_intrinsic_complete</code>](Chapter5Section2Flows.lean#L990) | — |
| **Chapter6Section1** | [DissimilarityFiltrations.lean](Chapter6Section1DissimilarityFiltrations.lean) | 1,761 | 51 | 37 | 4 | 0 | 431 (<code>Diss.limitConeIsLimit._proof_4</code>) | 17,027 (<code>vrStar_lipschitz</code>) | [<code>Diss.quotientInterleavingDist_spec</code>](Chapter6Section1DissimilarityFiltrations.lean#L941) | — |
| **Chapter6Section2** | [MetricSpaces.lean](Chapter6Section2MetricSpaces.lean) | 1,314 | 48 | 17 | 0 | 0 | 332 (<code>epMetToDiss._proof_10</code>) | 3,694 (<code>epMet_factorization_with</code>) | [<code>epMetc_gh_geodesic</code>](Chapter6Section2MetricSpaces.lean#L801) | — |
| **Chapter6Section5** | [ClusteringDiagrams.lean](Chapter6Section5ClusteringDiagrams.lean) | 2,362 | 64 | 62 | 6 | 0 | 788 (<code>HCl.limitConeIsLimit._proof_3</code>) | 13,303 (<code>instCategoryHCl._proof_9</code>) | [<code>hCl_quotientInterleavingDist_eq</code>](Chapter6Section5ClusteringDiagrams.lean#L2293) | — |
| **Chapter6Section7** | [PersistentSetMetric.lean](Chapter6Section7PersistentSetMetric.lean) | 506 | 28 | 11 | 1 | 0 | 1,121 (<code>qtame_structureMap_of_interleaved</code>) | 8,531 (<code>qtame_structureMap_of_interleaved</code>) | [<code>natPointVal_closed</code>](Chapter6Section7PersistentSetMetric.lean#L96) | — |
|  | [PersistentSets.lean](Chapter6Section7PersistentSets.lean) | 1,566 | 55 | 34 | 4 | 0 | 1,090 (<code>ffsPowered._proof_21</code>) | 17,942 (<code>ffsPowered._proof_20</code>) | [<code>finiteCost_rightContinuous</code>](Chapter6Section7PersistentSets.lean#L996) | — |
|  | [PreliminariesAckerman.lean](PreliminariesAckerman.lean) | 218 | 5 | 6 | 0 | 0 | 135 (<code>singleLinkage_equivalence</code>) | 1,242 (<code>singleLinkage_full</code>) | [<code>singleLinkage_equivalence</code>](PreliminariesAckerman.lean#L196) | — |
|  | [PreliminariesProjectiveChainComplexes.lean](PreliminariesProjectiveChainComplexes.lean) | 1,003 | 59 | 30 | 0 | 0 | 728 (<code>ProjectiveGenerators.surjective_quasiIso_boundaryLift</code>) | 8,661 (<code>ProjectiveGenerators.coverContraction._proof_2</code>) | [<code>ProjectiveGenerators.generatingTrivialCofibrations_hasSmallObjectArgument</code>](PreliminariesProjectiveChainComplexes.lean#L838) | — |
|  | [ScoccolaPhd.lean](../ScoccolaPhd.lean) | 15 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **21,038** | **841** | **466** | **62** | **0** | **1,705** (<code>QFlow.mk.inj</code>) | **45,489** (<code>TerminalMidpoint.factor</code>) | | |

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

## Gaps found during formalization

<!-- BEGIN GENERATED: gaps -->

| Severity | Where | Kind | Lean | Status | Note |
|:---|:---|:---|:---|:---|:---|
| high | Theorem 6.4.6 | error | [`ghInterleaving_le_filteredDist`](Chapter6Section1DissimilarityFiltrations.lean#L1373) | formalized | The reverse inequality fails. An acyclic cover can add later births in a distance-zero fiber (`ghInterleaving_filteredDist_counterexample`). |
| high | weighted extension of Lemma 6.5.8 | error | [`WDiss.density`](Chapter6Section5ClusteringDiagrams.lean#L458) | formalized | The thesis applies the untruncated integral for metric probability spaces to weighted spaces without requiring `M x 0 = 0`. Positive constant mass gives infinite untruncated density by `WDiss.density_constantMass_pos`. The corrected definition truncates the integral at `K(0)`. |
| high | Lemma 6.5.20 | error | [`wDiss_density_stability`](Chapter6Section5ClusteringDiagrams.lean#L628) | formalized | For the untruncated formula, an approximate morphism from positive mass to zero mass cannot bound infinite density by any finite error (`wDiss_density_stability_counterexample`). |
| high | Theorem 6.5.22 | error | [`kdf_uniformContinuous`](Chapter6Section5ClusteringDiagrams.lean#L977) | formalized | Untruncated density sends arbitrarily close one-point weighted spaces to filtrations at infinite quotient distance (`kdf_uniformContinuous_counterexample`). |
| high | Lemma 6.8.2 | error | [`ffsCpx_limits`](Chapter6Section7PersistentSets.lean#L854) | formalized | The thesis uses `max` for the product and pullback filtrations. With its morphism convention `F_X σ ≤ F_Y (f σ)`, the projections instead require `min`. For example, for singleton complexes with constant filtrations `0` and `1`, the proposed `max` product has no projection to the first complex. We use `min` and verify the universal properties directly. |
| high | Theorem 6.7.10 | error | [`singleLinkage_equivalence`](PreliminariesAckerman.lean#L184) | formalized | The thesis claims the completeness equivalence without total boundedness. On `ℕ`, put `d(n,m) = 0` for `n = m`, and `1 + 1/(min(n,m)+1)` otherwise. Every Cauchy sequence is eventually constant, so this ultrametric is complete. At radius `1` the clusters are singletons, whereas the compatible tail clusters at radii `s > 1` have empty intersection; hence single linkage is not right continuous. Ackerman distinguishes ordinary Cauchy completeness from strong Cauchy completeness (§2.3, especially Theorem 2.20); they cannot be identified here. We restrict the final assertion to totally bounded spaces, where the compactness argument of Theorem 6.7.11 establishes the claimed equivalence. |
| high | Proposition 2.6.10 | missing hypothesis | [`internalHom_isRightContinuous`](Chapter2Section4EnrichedPersistent.lean#L1274) | formalized | The proof uses `lim_{r' > r} G^{r'} ≅ G^r`, i.e. that `r' ↦ r' + t` maps `{r' > r}` coinitially into `{q > r + t}`, and that `{r' > r}` is codirected. These conditions need not hold for an arbitrary monoidal poset `P`. |
| high | Theorem 4.5.14 | missing hypothesis | [`—`](Chapter4Section1QuotientDistances.lean#L1024) | formalized | The thesis deduces that the structure maps of `H(δ) = Hom(x, y)_δ × Hom(y, x)_δ` are closed from the same fact for each factor; but a product of closed maps need not be closed (a closed map to a point from a non-compact space, times an identity). We assume it. |
| high | Theorem 4.5.18 | missing hypothesis | [`exists_acyclic_cover_of_dist_eq`](Chapter4Section1QuotientDistances.lean#L1378) | formalized | The thesis states this for a relative locally persistent category, but the persistent set `QI(x, y)` is only defined (Definition 4.5.17) when `W` is stable under weighted pullbacks, which the proof also uses (through Section 4.1). We assume it. |
| high | Proposition 5.1.9 | missing hypothesis | [`persistent_quotient_dist`](Chapter5Section1ChangeOfEnrichment.lean#L1506) | formalized | Proposition 5.1.9 assumes `(C, W)` is a relative locally persistent category without stating that `W` is stable under base change (pullbacks); its proof invokes Theorem 4.1.4 and Theorem 4.3.3 via Lemma 4.1.5, which require `W` to be stable under pullbacks. We add `[W.IsStableUnderBaseChange]`. |
| high | Proposition 5.1.15 | missing hypothesis | [`exists_lpcat_sublinear`](Chapter5Section1ChangeOfEnrichment.lean#L1615) | formalized | In `LPCat`, `homZero` requires a bijection `(X ⟶ Y) ≃ hom X Y 0`. Here `hom X Y 0` is `ProjectionHom F ... 0 = Σ q : {q // F q ≤ 0}, X ⟶ Y ∘ q`. Unless `F q ≤ 0 ↔ q = 0`, this sigma type contains extra components for each translation with measure 0, so it is not in bijection with `X ⟶ Y`. The thesis assumes a metric where `d(x, Γ x) = 0` forces `Γ = id`, but `SublinearProjection` does not require definiteness. We add the hypothesis `hF : F q ≤ 0 → q = 0`. |
| high | Lemma 5.2.15 | missing hypothesis | [`exists_weakPower`](Chapter5Section2Flows.lean#L715) | formalized | The thesis states this for any flow. Its map `wp_{ε,0}` is postcomposition by `μ 0 ε` (followed by reindexing), and need not be bijective. For example, take the constant writer flow `T ε X = M × X` on sets, for a two-element monoid `M`. For `x = y = Unit`, the source and target of `wp_{ε,0}` have respectively four and two elements. We assume the flow is semi-strong: the invertible unit then makes `μ 0 ε` invertible by the unit law. No invertibility of positive-degree multiplications is assumed. |
| high | text after Proposition 5.2.11 | missing hypothesis | [`exists_flow_kleisli`](Chapter5Section2Flows.lean#L923) | formalized | The thesis says any flow can be normalized to a semi-strong flow with these object assignments. This fails for the constant writer flow `T ε X = M × X` for a two-element monoid `M`: any Kleisli isomorphism induces a bijection of underlying sets, but a semi-strong unit at `Unit` would give an isomorphism `Unit ≅ T 0 Unit`, whose underlying sets have cardinalities one and two. We assume the original flow is semi-strong and prove the stated normalization by transport along the unit equivalence. The unrestricted transport without a semi-strong conclusion is not asserted by this formalization. |
| medium | Proposition 5.1.4 | proof gap | [`interleavingDist_biLipschitz`](Chapter5Section1ChangeOfEnrichment.lean#L394) | formalized | In the thesis proof (page 98), the inequality `ε₂ w ≤ v` is claimed to give a `(c * δ)`-interleaving for `w` from a `δ`-interleaving for `v`. But `ε₂ w ≤ v` bounds `w` by `v`, so shifting an `ε v`-morphism up to a `w`-morphism requires `v ≤ c w` (the other inequality `ε₁ v ≤ w`, yielding factor `1 / ε₁`). |
| medium | Theorem 5.2.20 | proof gap | [`interleavingDist_complete`](Chapter5Section2Flows.lean#L1109) | formalized | The proof of [Cru19, Theorems 3–4] needs a compatible reverse cone. The lax multiplication need not permit the required factorization. For the writer flow `T 0 X = X` and `T ε X = X × Fin 2` for `ε > 0`, the constant sequence `a k = Unit` defeats the proposed `limit D` construction. This example concerns the construction, not the general completeness statement. |
| medium | Proposition 6.2.18 | proof gap | [`epMet_coherentFactorizations_compact`](Chapter6Section2MetricSpaces.lean#L629) | formalized | The source's convex interpolation on the graph of an interleaving bijection need not be compact: swapping `1/2` and `3/4` in `[0,1]` gives a discontinuous bijection. Its graph closure is compact and has the same distortion bound, but its endpoint projections are surjective isometries, not necessarily bijections. Lean records the quotient `0`-interleavings supplied by these acyclic projections; the stronger ordinary `0`-interleaving conclusion is not established by this argument. |
| medium | Proposition 6.2.15 | proof gap | [`epMetc_gromovHausdorff`](Chapter6Section2MetricSpaces.lean#L1106) | formalized | The source infers compactness merely from uniform convergence of metrics on a fixed underlying set. This does not establish completeness of the limiting metric. Lean instead builds the limit on a compact space of compatible strings in closed correspondences and proves continuity into the limiting metric. |
| low | Example 2.5.9 | imprecise | [`exists_modelStructure_chainComplex`](Chapter2Section4EnrichedPersistent.lean#L896) | formalized | The statement does not say which chain complexes are meant; Lean takes the connective (`ℕ`-indexed) ones, with positive-degree surjections as fibrations. |
| low | Definition 4.1.2 | imprecise | [`IsStableUnderWeightedPullbacks`](Chapter3Section1LPCategories.lean#L696) | formalized | The thesis says "the pullback … is again a morphism in `E`"; weighted pullbacks are only determined up to isomorphism. |
| low | Definition 4.4.1 | imprecise | [`CoherentFactorization`](Chapter4Section1QuotientDistances.lean#L393) | formalized | Definition 4.4.1 requires `z 0 = x` and `z ε = y` on the nose, which fails for `ε = 0` between distinct isomorphic objects, and midpoint constructions only produce endpoint isomorphisms (`0`-interleavings). Furthermore, the composition identities `f_{r',r''} ∘ f_{r,r'} = f_{r,r''}` are neither used in Theorem 4.4.2 nor proved in the thesis for terminal midpoints (the thesis on p. 78 asserts without proof that midpoints give coherent factorizations; see also p. 64). |
| low | Definition 2.5.2 | typo | [`FunctorialWFS`](Chapter2Section4EnrichedPersistent.lean#L301) | formalized | The thesis states the second condition with "left lifting property" twice; the right lifting property is meant. |
| low | Definition 4.5.6 | typo | [`IsCompatibleFamily`](Chapter4Section1QuotientDistances.lean#L690) | formalized | The thesis writes `s ≤ r`; for the posets `(ℕ, ≥)` of Proposition 4.5.7 this is the same condition. |
| low | Theorem 6.2.21 | typo | [`gromovHausdorff_universal_lipschitz`](Chapter6Section2MetricSpaces.lean#L1184) | formalized | The modulus `δ = cε` gives Lipschitz constant `2/c`, not `2c`. |
| low | Lemma 6.8.6 | typo | [`ffsCpx_reflects`](Chapter6Section7PersistentSets.lean#L1144) | formalized | The displayed `QI` definition writes `epMetc` instead of `ffsCpx`, and says that `f, g` interleave the endpoints rather than the intermediate objects `Z, Z'`. |

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free.

<!-- END GENERATED: gaps -->

## Changes

<!-- BEGIN GENERATED: changes -->

| Where | Lean | Change |
|:---|:---|:---|
| Example 2.5.9 | [`exists_modelStructure_chainComplex`](Chapter2Section4EnrichedPersistent.lean#L896) | To show that maps lifting against the fibrations are quasi-isomorphisms, we factor through `X ⊞ P(Y)`, where `P(Y)` is an explicit contractible cover of `Y` surjective in positive degrees. The lifting property makes the original map a retract of the homotopy equivalence `X → X ⊞ P(Y)`. This avoids a separate homology calculation for transfinite cell complexes. |
| Proposition 2.6.10 | [`internalHom_isRightContinuous`](Chapter2Section4EnrichedPersistent.lean#L1274) | Assumes that `P` is totally ordered and that addition satisfies the coinitiality condition `hP`. Both conditions hold for `ℝ≥0` and `ℝ`. |
| Definition 4.1.2 | [`IsStableUnderWeightedPullbacks`](Chapter3Section1LPCategories.lean#L696) | Requires that weighted pullbacks exist and that the projection of every such pullback belongs to `E`. |
| Definition 4.4.1 | [`CoherentFactorization`](Chapter4Section1QuotientDistances.lean#L393) | Uses endpoint `0`-interleavings and interleaving pairs `(f_{r,r'}, g_{r,r'})`, without composition identities between pairs. |
| Theorem 5.2.20 | [`interleavingDist_complete`](Chapter5Section2Flows.lean#L1109) | Requires a strong flow and uses weighted sequential limits in the Kleisli category. |
| Proposition 5.2.21 | [`interleavingDist_complete_of_weakPower`](Chapter5Section2Flows.lean#L1596) | Requires that the induced flow is strong, as in the corrected Theorem 5.2.20. |
| Lemma 6.3.3 | [`RealizationInvertsFullSurjections`](Chapter6Section1DissimilarityFiltrations.lean#L1142) | Encodes the lemma as a property of the realization functor for use as a hypothesis. |
| Proposition 6.3.4 | [`vr_maps_acyclic`](Chapter6Section1DissimilarityFiltrations.lean#L1152) | Assumes Lemma 6.3.3 for the supplied realization and weak equivalences. |
| Theorem 6.3.5 | [`vr_lipschitz`](Chapter6Section1DissimilarityFiltrations.lean#L1200) | Assumes Lemma 6.3.3 for the supplied realization and weak equivalences. |
| Definition 6.4.3 | [`ghInterleaving_spec`](Chapter6Section1DissimilarityFiltrations.lean#L1260) | Specializes the locally `(ℝ≥0 × ℝ≥0)`-persistent structure from an arbitrary `LR` to `persistentLQPCat Diss.{u}` so `persistent_quotient_dist` applies. |
| — | [`ghInterleaving_le_filteredDist`](Chapter6Section1DissimilarityFiltrations.lean#L1373) | States only the upper bound by the filtered metric distance. |
| Theorem 6.4.6 | [`ghInterleaving_birthPreserving_eq_filteredDist`](Chapter6Section1DissimilarityFiltrations.lean#L1600) | Restricts covers to pullbacks of the endpoint birth functions and dissimilarities. |
| Theorem 6.4.7 | [`vrStar_lipschitz`](Chapter6Section1DissimilarityFiltrations.lean#L1660) | Adds `v : ℝ≥0 × ℝ≥0` and hypotheses `hL₁`, `hL₂` witnessing that the `LPCat` structures on `ℝ ⥤ Diss` and `ℝ ⥤ (ℝ ⥤ TopCat)` arise by change of enrichment along `pairFamily v` from `persistentLQPCat` (using `persistentLPCat TopCat` on `ℝ ⥤ TopCat`), instead of unrelated arbitrary `LPCat` instances. |
| Theorem 6.2.20 | [`epMet_quotientInterleavingDist`](Chapter6Section2MetricSpaces.lean#L661) | Establishes the limiting metric by passing the metric-defect bounds to zero along the complete quotient distance on dissimilarity spaces, implementing the metric limit argument of Proposition 6.2.15 without reconstructing its weighted limit. |
| Theorem 6.2.20 | [`epMetc_gromovHausdorff`](Chapter6Section2MetricSpaces.lean#L1106) | Realizes an optimal compact correspondence by Tychonoff compactness of two pointwise choice functions, implementing the compactness step of Lemma 6.2.19. Its convex interpolation has acyclic endpoint covers; quotient `0`-interleavings suffice for the endpoint-patching argument of Theorem 4.5.16. |
| Lemma 6.5.17 | [`isStableUnderWeightedPullbacks_acyclicWDiss`](Chapter6Section5ClusteringDiagrams.lean#L366) | Specializes the locally bi-persistent structure from an arbitrary `LW` satisfying `hLW` to `wDissLQPCat`, so that `exists_powered_of_changeOfEnrichment` applies. |
| Lemma 6.5.20 | [`wDiss_density_stability`](Chapter6Section5ClusteringDiagrams.lean#L628) | Integrates density only up to `K(0)`. |
| Theorem 6.5.22 | [`kdf_uniformContinuous`](Chapter6Section5ClusteringDiagrams.lean#L977) | Uses the truncated filtration, canonical weighted morphisms, and target interleavings that shift bandwidth up, density down, and allow the same spatial error. |
| Theorem 6.5.23 | [`quotientInterleavingDist_wDiss_le_ghp`](Chapter6Section5ClusteringDiagrams.lean#L1054) | Specializes `LW` to `wDissLQPCat` (as in `isStableUnderWeightedPullbacks_acyclicWDiss`) so `IsChangeOfEnrichment` determines composition and units. |
| Lemma 6.6.13 | [`hCl_structure`](Chapter6Section5ClusteringDiagrams.lean#L2202) | Fixes the canonical locally persistent structure, including composition and shift maps. |
| Theorem 6.7.5 | [`rtSet_geodesic_complete`](Chapter6Section7PersistentSetMetric.lean#L484) | Uses pointwise discrete coordinates and compact closures of shifted hom-space images for the compactness argument. Restricting the inverse system to these compact closures avoids asserting that a shifted image equals the inverse limit of its finite restrictions, or that the original structure maps are closed. |
| Theorem 6.7.5 | [`rtSet_geodesic_complete`](Chapter6Section7PersistentSetMetric.lean#L484) | Fixes the canonical locally persistent structure as in Proposition 6.7.3. |
| Proposition 6.7.3 | [`rtSet_structure`](Chapter6Section7PersistentSets.lean#L255) | Fixes the canonical locally persistent structure, including composition and shift maps; an equality of hom-types alone does not determine these operations. |
| Theorem 6.7.11 | [`singleLinkage_compact`](Chapter6Section7PersistentSets.lean#L550) | For compactness, we expand the source’s appeal to completeness into the nested-closed-ball argument: compactness realizes compatible clusters, while right continuity at zero realizes the eventual clusters of a Cauchy sequence. This avoids the incorrect unrestricted completeness assertion in Theorem 6.7.10. |

<!-- END GENERATED: changes -->
