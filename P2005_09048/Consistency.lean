import P2005_09048.Defs

/-!
# Section 4 and Appendix A.3 of 2005.09048: consistency

Lemmas 99, 100, 102, 105 and 106 are internal steps of the proof of Theorem 108 and are not
stated. They need the metric probability space `(S(f), μ_f)`, which the proof may build.
-/

open MeasureTheory Topology Filter Set
open scoped NNReal ENNReal Classical

noncomputable section

namespace P2005_09048

open Clustering

private theorem density_clusters_pos {d : ℕ} (f : Euc d → ℝ) {q : ℝ} (hq : 0 < q) :
    densityHC (tsupport f) f (-q) = components {x : tsupport f | q ≤ f x} := by
  simp [densityHC, extend, hq]

private theorem separation_of_density_clusters {d : ℕ} (f : Euc d → ℝ)
    (hf : IsDensity f) (r : ℝ) (hr : 0 < r) (A A' : Set (tsupport f))
    (hA : A ∈ (densityHC (tsupport f) f (-r)).clusters)
    (hA' : A' ∈ (densityHC (tsupport f) f (-r)).clusters) (hne : A ≠ A') :
    ∃ ε, 0 < ε ∧ ε < r ∧ ∃ B ∈ (densityHC (tsupport f) f (-(r - ε))).clusters,
      ∃ B' ∈ (densityHC (tsupport f) f (-(r - ε))).clusters, B ≠ B' ∧ A ⊆ B ∧ A' ⊆ B' := by
  let S := tsupport f
  let L (q : ℝ) : Set S := {x | q ≤ f x}
  have hclosed (q : ℝ) : IsClosed (L q) := isClosed_le continuous_const
    (hf.1.comp continuous_subtype_val)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hf.2.1
  let : CompactSpace (L r) := isCompact_iff_compactSpace.mp (hclosed r).isCompact
  rw [density_clusters_pos f hr] at hA hA'
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ L r, A = connectedComponentIn (L r) x := hA
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ L r, A' = connectedComponentIn (L r) y := hA'
  let x' : L r := ⟨x, hx⟩
  let y' : L r := ⟨y, hy⟩
  have hyx : y' ∉ connectedComponent x' := by
    intro hyx
    exact hne (connectedComponentIn_eq (by
      rw [connectedComponentIn_eq_image hx]
      exact ⟨y', hyx, rfl⟩))
  rw [connectedComponent_eq_iInter_isClopen] at hyx
  obtain ⟨W, hyW⟩ := not_forall.mp (mt mem_iInter.mpr hyx)
  let U₀ : Set S := Subtype.val '' (W : Set (L r))
  let V₀ : Set S := Subtype.val '' (W : Set (L r))ᶜ
  have hU₀ : IsClosed U₀ := (W.2.1.1.isCompact.image continuous_subtype_val).isClosed
  have hV₀ : IsClosed V₀ := (W.2.1.2.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  obtain ⟨U, V, hU, hV, hUsub, hVsub, hUV⟩ := normal_separation hU₀ hV₀
    (disjoint_image_iff Subtype.val_injective |>.mpr disjoint_compl_right)
  have hcov : L r ⊆ U ∪ V := by
    intro z hz
    by_cases hzW : (⟨z, hz⟩ : L r) ∈ (W : Set (L r))
    · exact Or.inl (hUsub ⟨⟨z, hz⟩, hzW, rfl⟩)
    · exact Or.inr (hVsub ⟨⟨z, hz⟩, hzW, rfl⟩)
  let e (n : ℕ) : ℝ := r / (n + 2)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he' (n : ℕ) : e n < r := by
    dsimp [e]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    exact div_lt_self hr (by linarith)
  have heanti : Antitone e := by
    intro m n hmn
    exact div_le_div_of_nonneg_left hr.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
  have hLanti : Antitone (fun n => L (r - e n)) := fun m n hmn z hz =>
    (sub_le_sub_left (heanti hmn) r).trans hz
  have hlim : (⋂ n, L (r - e n)) ⊆ L r := by
    intro z hz
    change r ≤ f z
    by_contra! h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < (r - f z) / r by positivity)
    have hn' : e n < r - f z := by
      have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 := (lt_div_iff₀ hr).mp hn
      have h2 : r / ((n : ℝ) + 1) < r - f z := by simpa [div_eq_mul_inv, mul_comm] using h1
      exact (div_le_div_of_nonneg_left hr.le hp (by linarith)).trans_lt h2
    have hz' : r - e n ≤ f z := mem_iInter.mp hz n
    linarith
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_compactSpace hLanti.directed_ge
    (fun n => hclosed (r - e n)) ((hU.union hV).mem_nhdsSet.mpr (hlim.trans hcov))
  have hsub : L r ⊆ L (r - e n) := fun z hz => (sub_le_self r (he n).le).trans hz
  have hpos : 0 < r - e n := sub_pos.mpr (he' n)
  refine ⟨e n, he n, he' n, connectedComponentIn (L (r - e n)) x, ?_,
    connectedComponentIn (L (r - e n)) y, ?_, ?_,
    connectedComponentIn_mono x hsub, connectedComponentIn_mono y hsub⟩
  · rw [density_clusters_pos f hpos]
    exact ⟨x, hsub hx, rfl⟩
  · rw [density_clusters_pos f hpos]
    exact ⟨y, hsub hy, rfl⟩
  · intro heq
    have hxU := hUsub (show x ∈ U₀ from ⟨x', W.2.2, rfl⟩)
    have hyV := hVsub (show y ∈ V₀ from ⟨y', hyW, rfl⟩)
    have hpre := isPreconnected_connectedComponentIn (F := L (r - e n)) (x := x)
    obtain ⟨z, -, hzU, hzV⟩ := hpre U V hU hV ((connectedComponentIn_subset _ _).trans hn)
      ⟨x, mem_connectedComponentIn (hsub hx), hxU⟩
      ⟨y, heq ▸ mem_connectedComponentIn (hsub hy), hyV⟩
    exact Set.disjoint_left.mp hUV hzU hzV

/-- Proposition 56. A CI-consistent algorithm gives a Hartigan consistent cluster tree
algorithm. -/
theorem proposition56 {Θ : Type} {d : ℕ} (A : HCAlgorithm Θ d) (hA : ∀ θ P, Monotone (A θ P))
    (f : Euc d → ℝ) (hf : IsDensity f) (hc : CIConsistent A f) : HartiganConsistent A f := by
  obtain ⟨θ, hθ⟩ := hc
  refine ⟨θ, ?_⟩
  intro r hr B hB B' hB' hBB Ω _ ℙ _ ξ hξ
  obtain ⟨ε, hε, hεr, D, hD, D', hD', hDD', hBD, hB'D'⟩ :=
    separation_of_density_clusters f hf r hr B B' hB hB' hBB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hθ (ε / 2) (by positivity) Ω ℙ ξ hξ)
    tendsto_const_nhds ?_ (Eventually.of_forall fun _ => prob_le_one)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  apply measure_mono
  intro ω hω
  let P := sampleSet ξ n ω
  let S := tsupport f
  let H := A (θ n) P
  let E := densityHC S f
  let R := closestCorr (P : Set (Euc d)) S
  let p (z : R) := z.val.1
  let q (z : R) := z.val.2
  have hpne : (P : Set (Euc d)).Nonempty := by
    have hi : 0 < n := by omega
    exact ⟨ξ 0 ω, Finset.mem_image.mpr ⟨⟨0, hi⟩, Finset.mem_univ _, rfl⟩⟩
  have hsne : S.Nonempty := by
    obtain ⟨x, -⟩ := (E (-r)).nonempty B hB
    exact ⟨x.1, x.2⟩
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨y, hy, hy'⟩ := hf.2.1.exists_infDist_eq_dist hsne (x : Euc d)
    exact ⟨⟨(x, ⟨y, hy⟩), Or.inl hy'.symm⟩, rfl⟩
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, hx, hx'⟩ := P.finite_toSet.isCompact.exists_infDist_eq_dist hpne (y : Euc d)
    exact ⟨⟨(⟨x, hx⟩, y), Or.inr ((dist_comm _ _).trans hx'.symm)⟩, rfl⟩
  have hI : Interleaved (fun t => (H t).comap p) (fun t => (E t).comap q) (ε / 2) := hω
  have ht : -r + ε / 2 + ε / 2 = -(r - ε) := by ring
  have exists_C (B₀ D₀ : Set S) (hB₀ : B₀ ∈ (E (-r)).clusters)
      (hD₀ : D₀ ∈ (E (-(r - ε))).clusters) (hsub : B₀ ⊆ D₀) :
      ∃ C ∈ (H (-r + ε / 2)).clusters, trace (P := (P : Set (Euc d))) B₀ ⊆ C ∧
        p ⁻¹' C ⊆ q ⁻¹' D₀ := by
    have hpre : (q ⁻¹' B₀).Nonempty := by
      obtain ⟨x, hx⟩ := (E (-r)).nonempty B₀ hB₀
      obtain ⟨z, rfl⟩ := hq x
      exact ⟨z, hx⟩
    obtain ⟨_, ⟨C, hC, rfl, hCne⟩, hBC⟩ := (hI (-r)).2 _ ⟨B₀, hB₀, rfl, hpre⟩
    obtain ⟨_, ⟨D₁, hD₁, rfl, -⟩, hCD⟩ := (hI (-r + ε / 2)).1 _ ⟨C, hC, rfl, hCne⟩
    have hD₁' : D₁ ∈ (E (-(r - ε))).clusters := ht ▸ hD₁
    have hdeq : D₀ = D₁ := by
      by_contra hne
      obtain ⟨z, hz⟩ := hpre
      exact Set.disjoint_left.mp ((E _).disjoint D₀ hD₀ D₁ hD₁' hne) (hsub hz) (hCD (hBC hz))
    refine ⟨C, hC, ?_, hdeq ▸ hCD⟩
    rintro x ⟨y, hy, hxy⟩
    have hdiag : (x, y) ∈ R := by
      left
      have hyS : (x : Euc d) ∈ S := hxy ▸ y.2
      rw [hxy, dist_self, Metric.infDist_zero_of_mem hyS]
    exact hBC (show (⟨(x, y), hdiag⟩ : R) ∈ q ⁻¹' B₀ from hy)
  obtain ⟨C, hC, htrace, hCD⟩ := exists_C B D hB hD hBD
  obtain ⟨C', hC', htrace', hCD'⟩ := exists_C B' D' hB' hD' hB'D'
  have hdisj : Disjoint C C' := by
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨z, rfl⟩ := hp x
    exact Set.disjoint_left.mp ((E _).disjoint D hD D' hD' hDD') (hCD hx) (hCD' hx')
  exact hdisj.mono (sInter_subset_of_mem ⟨⟨_, hC⟩, htrace⟩)
    (sInter_subset_of_mem ⟨⟨_, hC'⟩, htrace'⟩)

/-- Lemma 92. Distinct clusters of `H(f)(r)` lie in distinct clusters of `H(f)(r - ε)` for some
`ε > 0`. -/
theorem lemma92 {d : ℕ} (f : Euc d → ℝ) (hf : IsDensity f) (r : ℝ) (hr : 0 < r)
    (A A' : Set (tsupport f)) (hA : A ∈ (densityHC (tsupport f) f (-r)).clusters)
    (hA' : A' ∈ (densityHC (tsupport f) f (-r)).clusters) (hne : A ≠ A') :
    ∃ ε, 0 < ε ∧ ε < r ∧ ∃ B ∈ (densityHC (tsupport f) f (-(r - ε))).clusters,
      ∃ B' ∈ (densityHC (tsupport f) f (-(r - ε))).clusters, B ≠ B' ∧ A ⊆ B ∧ A' ⊆ B' := by
  exact separation_of_density_clusters f hf r hr A A' hA hA' hne

/-- The uniform kernel satisfies the hypothesis `hK` of `lemma96` and `theorem108` in every
dimension: its Euclidean integral is the volume of the unit ball. -/
theorem uniform_euclidean_finite (d : ℕ) :
    ∫⁻ x : Euc d, (Kernel.uniform.toFun (‖x‖).toNNReal : ℝ≥0∞) ≠ ∞ := by
  have h : (fun x : Euc d => (Kernel.uniform.toFun (‖x‖).toNNReal : ℝ≥0∞)) =
      (Metric.ball 0 1).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    have hx : (‖x‖).toNNReal < (1 : ℝ≥0) ↔ x ∈ Metric.ball (0 : Euc d) 1 := by
      rw [Real.toNNReal_lt_iff_lt_coe (norm_nonneg _)]
      simp [Metric.mem_ball, dist_zero_right]
    rw [Set.indicator_apply, ← hx]
    by_cases hlt : (‖x‖).toNNReal < (1 : ℝ≥0) <;> simp only [Kernel.uniform, hlt,
      ite_true, ite_false, ENNReal.coe_one, ENNReal.coe_zero]
  rw [h, lintegral_indicator Metric.isOpen_ball.measurableSet]
  simpa using (measure_ball_lt_top (μ := (volume : Measure (Euc d))) (x := 0) (r := 1)).ne

private theorem kernel_pos_radius (K : Kernel) : ∃ r : ℝ, 0 < r ∧ 0 < K.toFun r.toNNReal := by
  have hm := K.anti.measurable.comp (measurable_id.real_toNNReal)
  by_contra! h
  have he : ∀ᵐ r : ℝ ∂(volume : Measure ℝ), r ≠ 0 := by
    rw [ae_iff]
    simp
  have heq : (fun r : ℝ => (K.toFun r.toNNReal : ℝ≥0∞)) =ᵐ[volume.restrict (Ici 0)] 0 := by
    apply (ae_restrict_iff' measurableSet_Ici).mpr
    filter_upwards [he] with r hr hr'
    have hz : K.toFun r.toNNReal = 0 := le_antisymm (h r (lt_of_le_of_ne hr' (Ne.symm hr))) zero_le
    simp [hz]
  exact K.integral_pos.ne' ((lintegral_eq_zero_iff hm.coe_nnreal_ennreal).mpr heq)

private theorem kernel_euclidean_integrable_pos (K : Kernel) {d : ℕ}
    (hK : ∫⁻ x : Euc d, (K.toFun (‖x‖).toNNReal : ℝ≥0∞) ≠ ∞) :
    Integrable (fun x : Euc d => (K.toFun (‖x‖).toNNReal : ℝ)) ∧
      0 < ∫ x : Euc d, (K.toFun (‖x‖).toNNReal : ℝ) := by
  have hm : Measurable (fun x : Euc d => (K.toFun (‖x‖).toNNReal : ℝ≥0∞)) :=
    (K.anti.measurable.comp measurable_norm.real_toNNReal).coe_nnreal_ennreal
  have hi := (integrable_toReal_iff hm.aemeasurable (.of_forall fun _ => ENNReal.coe_ne_top)).mpr hK
  simp only [ENNReal.coe_toReal] at hi
  refine ⟨hi, (integral_pos_iff_support_of_nonneg (fun _ => NNReal.coe_nonneg _) hi).mpr ?_⟩
  obtain ⟨r, hr, hKr⟩ := kernel_pos_radius K
  refine (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr⟩).trans_le (measure_mono ?_)
  intro x hx
  have hxr : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hle : K.toFun r.toNNReal ≤ K.toFun (‖x‖).toNNReal := K.anti (Real.toNNReal_le_toNNReal hxr.le)
  exact (NNReal.coe_pos.mpr (hKr.trans_le hle)).ne'

private theorem normalized_kde_eq (K : Kernel) {d : ℕ} (f : Euc d → ℝ) (hf : IsDensity f)
    (s : ℝ) (hs : 0 < s) (x : Euc d) :
    (kde K (densityMeasure f) s x).toReal / SlicingCurve.kernelVol K d s =
      (∫ u : Euc d, (K.toFun (‖u‖).toNNReal : ℝ) * f (x + s • u)) /
        (∫ u : Euc d, (K.toFun (‖u‖).toNNReal : ℝ)) := by
  let k (u : Euc d) : ℝ := K.toFun (‖u‖).toNNReal
  have hkm : Measurable k := (K.anti.measurable.comp measurable_norm.real_toNNReal).coe_nnreal_real
  have hkn (u : Euc d) : 0 ≤ k u := NNReal.coe_nonneg _
  have hsmul (u : Euc d) : ‖s⁻¹ • u‖ = ‖u‖ / s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le), div_eq_mul_inv, mul_comm]
  have hvol : SlicingCurve.kernelVol K d s =
      s ^ Module.finrank ℝ (Euc d) * (∫ u, k u) := by
    rw [← smul_eq_mul, ← Measure.integral_comp_inv_smul_of_nonneg volume k hs.le]
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun u => hkn (s⁻¹ • u))
      (hkm.comp (by fun_prop)).aestronglyMeasurable]
    simp only [SlicingCurve.kernelVol, k, hsmul, ENNReal.ofReal_coe_nnreal]
  have hg : Measurable (fun y : Euc d => (K.toFun (dist x y / s).toNNReal : ℝ≥0∞)) :=
    (K.anti.measurable.comp (((continuous_const.dist continuous_id).div_const s).measurable.real_toNNReal)).coe_nnreal_ennreal
  have hkde : (kde K (densityMeasure f) s x).toReal =
      ∫ y, k (s⁻¹ • (y - x)) * f y := by
    rw [kde, densityMeasure, lintegral_withDensity_eq_lintegral_mul volume hf.1.measurable.ennreal_ofReal hg]
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => mul_nonneg (hkn _) (hf.2.2.1 y))
      ((hkm.comp (by fun_prop)).mul hf.1.measurable).aestronglyMeasurable]
    congr 1
    apply lintegral_congr
    intro y
    simp only [Pi.mul_apply, k, hsmul, ← dist_eq_norm]
    rw [dist_comm x y, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, mul_comm]
  rw [hkde, hvol]
  have htrans : (∫ y, k (s⁻¹ • (y - x)) * f y) = ∫ u, k (s⁻¹ • u) * f (x + u) := by
    rw [← integral_add_left_eq_self (fun y => k (s⁻¹ • (y - x)) * f y) x]
    simp [add_comm x]
  rw [htrans]
  have hscale : (∫ u, k (s⁻¹ • u) * f (x + u)) =
      s ^ Module.finrank ℝ (Euc d) * ∫ u, k u * f (x + s • u) := by
    rw [← smul_eq_mul, ← Measure.integral_comp_inv_smul_of_nonneg volume
      (fun u => k u * f (x + s • u)) hs.le]
    simp [smul_smul, mul_inv_cancel₀ hs.ne']
  rw [hscale, mul_div_mul_left _ _ (pow_ne_zero _ hs.ne')]

/-- Lemma 96. `f_s / v_s → f` uniformly on `S(f)` as `s → 0`.

**Gap (missing hypothesis).** Definition 25 only asks `∫₀^∞ K < ∞`, which does not make
`v_s = ∫_{ℝ^d} K(‖x‖/s) dx` finite: `K(r) = (1 + r)⁻²` in `d = 2` has `v_s = ∞`. The hypothesis
`hK` requires a finite Euclidean kernel integral in dimension `d`. -/
theorem lemma96 (K : Kernel) {d : ℕ}
    (hK : ∫⁻ x : Euc d, (K.toFun (‖x‖).toNNReal : ℝ≥0∞) ≠ ∞) (f : Euc d → ℝ) (hf : IsDensity f) :
    ∀ ε > 0, ∃ δ > 0, ∀ s, 0 < s → s < δ → ∀ x ∈ tsupport f,
      |(kde K (densityMeasure f) s x).toReal / SlicingCurve.kernelVol K d s - f x| < ε := by
  intro ε hε
  let k (u : Euc d) : ℝ := K.toFun (‖u‖).toNNReal
  let c : ℝ := ∫ u, k u
  have hk (u : Euc d) : 0 ≤ k u := NNReal.coe_nonneg _
  obtain ⟨hki, hc⟩ : Integrable k volume ∧ 0 < c := kernel_euclidean_integrable_pos K hK
  obtain ⟨M₀, hM₀⟩ := hf.2.1.exists_bound_of_continuous hf.1
  let M := max M₀ 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hbound (x : Euc d) : ‖f x‖ ≤ M := (hM₀ x).trans (le_max_left _ _)
  obtain ⟨a, ha, hau⟩ := Metric.uniformContinuous_iff.mp
    (hf.2.1.uniformContinuous_of_continuous hf.1) (ε / 2) (by positivity)
  have htails : Tendsto (fun R : ℝ => ∫ u in (Metric.closedBall (0 : Euc d) R)ᶜ, k u)
      atTop (𝓝 0) := by
    have hcore := (aecover_closedBall (x := (0 : Euc d)) tendsto_id).integral_tendsto_of_countably_generated hki
    have ht : Tendsto (fun R : ℝ => c - ∫ u in Metric.closedBall (0 : Euc d) R, k u) atTop (𝓝 0) := by
      have hcore' : Tendsto (fun R : ℝ => ∫ u in Metric.closedBall (0 : Euc d) R, k u) atTop (𝓝 c) := hcore
      simpa only [sub_self] using tendsto_const_nhds.sub hcore' (a := c)
    apply ht.congr'
    filter_upwards with R
    have h := integral_add_compl (Metric.isClosed_closedBall (x := (0 : Euc d)) (ε := R)).measurableSet hki
    linarith
  have hfb : ∀ᶠ R : ℝ in atTop, (∫ u in (Metric.closedBall (0 : Euc d) R)ᶜ, k u) < ε * c / (4 * M) :=
    (tendsto_order.mp htails).2 _ (by positivity)
  obtain ⟨R, htail, hR⟩ := (hfb.and (eventually_gt_atTop (1 : ℝ))).exists
  have hRpos : 0 < R := zero_lt_one.trans hR
  refine ⟨a / R, by positivity, ?_⟩
  intro s hs hs' x _
  rw [normalized_kde_eq K f hf s hs x]
  change |(∫ u, k u * f (x + s • u)) / c - f x| < ε
  let Q := Metric.closedBall (0 : Euc d) R
  have hQ : MeasurableSet Q := Metric.isClosed_closedBall.measurableSet
  let g (u : Euc d) : ℝ := k u * f (x + s • u)
  have hgi : Integrable g volume := hki.mul_bdd
    (hf.1.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun u => hbound _)
  have hfki : Integrable (fun u => f x * k u) volume := hki.const_mul _
  have hgsub : Integrable (fun u => g u - f x * k u) volume := hgi.sub hfki
  have hval : (∫ u, g u) / c - f x = (∫ u, g u - f x * k u) / c := by
    rw [integral_sub hgi hfki, integral_const_mul]
    change (∫ u, g u) / c - f x = ((∫ u, g u) - f x * c) / c
    field_simp [hc.ne']
  rw [hval, abs_div, abs_of_pos hc, div_lt_iff₀ hc]
  let b (u : Euc d) := ε / 2 * k u + (2 * M) * Qᶜ.indicator k u
  have hbi : Integrable b volume := (hki.const_mul _).add ((hki.indicator hQ.compl).const_mul _)
  have hb : (fun u => |g u - f x * k u|) ≤ b := by
    intro u
    have hrew : |g u - f x * k u| = k u * |f (x + s • u) - f x| := by
      rw [show g u - f x * k u = k u * (f (x + s • u) - f x) by dsimp [g]; ring,
        abs_mul, abs_of_nonneg (hk u)]
    change |g u - f x * k u| ≤ b u
    rw [hrew]
    by_cases hu : u ∈ Q
    · have huR : ‖u‖ ≤ R := by simpa [Q, Metric.mem_closedBall, dist_zero_right] using hu
      have hd : dist (x + s • u) x < a := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        exact (mul_le_mul_of_nonneg_left huR hs.le).trans_lt ((lt_div_iff₀ hRpos).mp hs')
      have hclose : |f (x + s • u) - f x| ≤ ε / 2 := (show dist (f (x + s • u)) (f x) < _ from hau hd).le
      have huc : u ∉ Qᶜ := by simpa using hu
      simpa [b, indicator_of_notMem huc, mul_comm] using mul_le_mul_of_nonneg_left hclose (hk u)
    · have hlarge : |f (x + s • u) - f x| ≤ 2 * M := by
        have h := norm_sub_le (f (x + s • u)) (f x)
        rw [Real.norm_eq_abs] at h
        linarith [hbound (x + s • u), hbound x]
      have huc : u ∈ Qᶜ := hu
      simp only [b, indicator_of_mem huc]
      calc
        k u * |f (x + s • u) - f x| ≤ k u * (2 * M) := mul_le_mul_of_nonneg_left hlarge (hk u)
        _ ≤ ε / 2 * k u + (2 * M) * k u := by nlinarith [hk u]
  have hboundint : (∫ u, b u) < ε * c := by
    dsimp [b]
    rw [integral_add (hki.const_mul _) ((hki.indicator hQ.compl).const_mul _),
      integral_const_mul, integral_const_mul, integral_indicator hQ.compl]
    change (ε / 2) * c + (2 * M) * (∫ u in Qᶜ, k u) < ε * c
    have h := (lt_div_iff₀ (show 0 < 4 * M by positivity)).mp htail
    change (∫ u in Qᶜ, k u) * (4 * M) < ε * c at h
    linarith
  exact (abs_integral_le_integral_abs.trans (integral_mono hgsub.abs hbi hb)).trans_lt hboundint

/-- Lemma 101. A finite open cover of a connected space by non-empty sets has a connected
intersection graph. -/
theorem lemma101 {T : Type} [TopologicalSpace T] [ConnectedSpace T] {n : ℕ}
    (U : Fin n → Set T) (hU : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty)
    (hcov : ⋃ i, U i = Set.univ) (i j : Fin n) :
    Relation.ReflTransGen (fun a b => (U a ∩ U b).Nonempty) i j := by
  let R (a : Fin n) := Relation.ReflTransGen (fun a b => (U a ∩ U b).Nonempty) i a
  let V := ⋃ a : {a // R a}, U a.1
  let W := ⋃ a : {a // ¬ R a}, U a.1
  by_contra hj
  have hV : IsOpen V := isOpen_iUnion fun a => hU a.1
  have hW : IsOpen W := isOpen_iUnion fun a => hU a.1
  have hcov' : (Set.univ : Set T) ⊆ V ∪ W := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hcov ▸ hx)
    by_cases h : R a
    · exact Or.inl (mem_iUnion.mpr ⟨⟨a, h⟩, ha⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨a, h⟩, ha⟩)
  obtain ⟨x, hx⟩ := hne i
  obtain ⟨y, hy⟩ := hne j
  obtain ⟨z, -, hzV, hzW⟩ := isPreconnected_univ V W hV hW hcov'
    ⟨x, mem_univ _, mem_iUnion.mpr ⟨⟨i, Relation.ReflTransGen.refl⟩, hx⟩⟩
    ⟨y, mem_univ _, mem_iUnion.mpr ⟨⟨j, hj⟩, hy⟩⟩
  obtain ⟨a, ha⟩ := mem_iUnion.mp hzV
  obtain ⟨b, hb⟩ := mem_iUnion.mp hzW
  exact b.2 (a.2.tail ⟨z, ha, hb⟩)

private theorem empirical_apply_eq {Z Ω : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ξ : ℕ → Ω → Z) (n : ℕ) (ω : Ω) (B : Set Z) :
    empirical ξ n ω B = (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, B.indicator (1 : Z → ℝ≥0∞) (ξ i ω) := by
  have hs (s : Finset (Fin n)) :
      (∑ i ∈ s, Measure.dirac (ξ i ω)) B = ∑ i ∈ s, B.indicator (1 : Z → ℝ≥0∞) (ξ i ω) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [Finset.sum_insert hi, ih, Measure.dirac_apply]
  rw [empirical, smul_apply, smul_eq_mul, hs]

private theorem empirical_finite {Z Ω : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ξ : ℕ → Ω → Z) (n : ℕ) (ω : Ω) : IsFiniteMeasure (empirical ξ n ω) := by
  constructor
  rw [empirical_apply_eq]
  by_cases hn : n = 0
  · subst n; simp
  · exact (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simpa using hn))
      (ENNReal.sum_ne_top.mpr fun _ _ => by simp)).lt_top

private theorem empirical_measureReal_eq {Z Ω : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ξ : ℕ → Ω → Z) (n : ℕ) (ω : Ω) (B : Set Z) :
    (empirical ξ n ω).real B = (∑ i ∈ Finset.range n, B.indicator (1 : Z → ℝ) (ξ i ω)) / n := by
  rw [measureReal_def, empirical_apply_eq, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun i _ => by by_cases h : ξ i ω ∈ B <;> simp [h])]
  have hsum : (∑ i : Fin n, (B.indicator (1 : Z → ℝ≥0∞) (ξ i ω)).toReal) =
      ∑ i : Fin n, B.indicator (1 : Z → ℝ) (ξ i ω) := by
    exact Finset.sum_congr rfl (fun i _ => by by_cases h : ξ i ω ∈ B <;> simp [h])
  rw [hsum, Fin.sum_univ_eq_sum_range (fun i => B.indicator (1 : Z → ℝ) (ξ i ω)), div_eq_mul_inv, mul_comm]

private theorem empirical_measureReal_tendsto {Z Ω : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] (ξ : ℕ → Ω → Z)
    {μ : Measure Z} (hξ : IsIIDSample ℙ ξ μ) {B : Set Z} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂ℙ, Tendsto (fun n => (empirical ξ n ω).real B) atTop (𝓝 (μ.real B)) := by
  let g : Z → ℝ := B.indicator 1
  let X (i : ℕ) := g ∘ ξ i
  have hg : Measurable g := measurable_const.indicator hB
  have hi : Integrable (X 0) ℙ := (integrable_const 1).mono'
    (hg.comp (hξ.1 0)).aestronglyMeasurable (.of_forall fun ω => by
      by_cases h : ξ 0 ω ∈ B <;> simp [X, g, h])
  have hInd := hξ.2.1.comp (fun _ => g) (fun _ => hg)
  have hId (i : ℕ) : ProbabilityTheory.IdentDistrib (X i) (X 0) ℙ ℙ :=
    (ProbabilityTheory.IdentDistrib.mk (hξ.1 i).aemeasurable (hξ.1 0).aemeasurable
      ((hξ.2.2 i).trans (hξ.2.2 0).symm)).comp hg
  have heq : (∫ ω, X 0 ω ∂ℙ) = μ.real B := by
    change (∫ ω, g (ξ 0 ω) ∂ℙ) = _
    rw [← integral_map (hξ.1 0).aemeasurable hg.aestronglyMeasurable, hξ.2.2 0]
    exact integral_indicator_one hB
  have ht := ProbabilityTheory.strong_law_ae_real X hi (fun _ _ hij => hInd.indepFun hij) hId
  rw [heq] at ht
  simpa only [empirical_measureReal_eq, X, g, Function.comp_apply] using ht

/-- Lemma 107. An i.i.d. sample of a compact metric probability space with full support
converges to it in the Prokhorov and Hausdorff distances, in probability. -/
theorem lemma107 (M : MPS) [CompactSpace M.carrier] [M.μ.IsOpenPosMeasure] {Ω : Type}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] (ξ : ℕ → Ω → M.carrier)
    (hξ : IsIIDSample ℙ ξ M.μ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => ℙ {ω | ENNReal.ofReal ε <
      max (levyProkhorovEDist (empirical ξ n ω) M.μ)
        (Metric.hausdorffEDist (Set.range fun i : Fin n => ξ i ω) Set.univ)}) atTop (𝓝 0) := by
  let r : ℝ := ε / 4
  have hr : 0 < r := by dsimp [r]; positivity
  let V (x : M.carrier) := Metric.ball x r
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  let U (J : Finset ↥t) : Set M.carrier := ⋃ x ∈ J, V x.1
  have hU (J : Finset ↥t) : MeasurableSet (U J) :=
    MeasurableSet.biUnion J.finite_toSet.countable (fun _ _ => Metric.isOpen_ball.measurableSet)
  have hV (x : M.carrier) : 0 < (M.μ (V x)).toReal :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos M.μ ⟨x, Metric.mem_ball_self hr⟩).ne'
      (measure_ne_top _ _)
  obtain ⟨z⟩ := (M.μ : Measure M.carrier).nonempty_of_neZero
  obtain ⟨x₀, hx₀, _⟩ := mem_iUnion₂.mp (ht (mem_univ z))
  have : Nonempty ↥t := ⟨⟨x₀, hx₀⟩⟩
  obtain ⟨a, ha⟩ := Finite.exists_min (fun x : ↥t => (M.μ (V x.1)).toReal)
  let δ := min r ((M.μ (V a.1)).toReal / 2)
  have hδ : 0 < δ := lt_min hr (by linarith [hV a.1])
  have hδr : δ ≤ r := min_le_left _ _
  have hδV (x : ↥t) : δ < (M.μ (V x.1)).toReal :=
    (min_le_right _ _).trans_lt (by linarith [hV a.1, ha x])
  let Bad (n : ℕ) : Set Ω := ⋃ J : Finset ↥t,
    {ω | δ ≤ |(empirical ξ n ω).real (U J) - M.μ.real (U J)|}
  have hBad (n : ℕ) : MeasurableSet (Bad n) := by
    apply MeasurableSet.iUnion
    intro J
    apply measurableSet_le measurable_const
    simp only [empirical_measureReal_eq]
    exact (((Finset.measurable_sum _ (fun i _ =>
      (measurable_const.indicator (hU J)).comp (hξ.1 i))).div_const _).sub_const _).abs
  have hae : ∀ᵐ ω ∂ℙ, ∀ᶠ n in atTop, ω ∉ Bad n := by
    rw [show (∀ᵐ ω ∂ℙ, ∀ᶠ n in atTop, ω ∉ Bad n) ↔
        ∀ᵐ ω ∂ℙ, ∀ J : Finset ↥t, ∀ᶠ n in atTop,
          |(empirical ξ n ω).real (U J) - M.μ.real (U J)| < δ by
      simp only [Bad, mem_iUnion, not_exists, mem_ofPred_eq, not_le, eventually_all]]
    rw [eventually_all]
    intro J
    filter_upwards [empirical_measureReal_tendsto ℙ ξ hξ (hU J)] with ω hω
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hω δ hδ)
  let Tail (n : ℕ) := ⋃ m ≥ n, Bad m
  have hTail₀ : ℙ (⋂ n, Tail n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hae] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    intro h
    obtain ⟨m, hm, hmb⟩ := mem_iUnion₂.mp (mem_iInter.mp h N)
    exact hN m hm hmb
  have hTail : Tendsto (fun n => ℙ (Tail n)) atTop (𝓝 0) := by
    rw [← hTail₀]
    exact tendsto_measure_iInter_atTop
      (fun n => (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ : m ≥ n => hBad m).nullMeasurableSet)
      (fun n m h x hx => by
        obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨k, h.trans hk, hxk⟩)
      ⟨0, measure_ne_top _ _⟩
  apply ENNReal.tendsto_atTop_zero.mpr
  intro η hη
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hTail η hη
  refine ⟨N, fun n hn => (measure_mono ?_).trans (hN n hn)⟩
  intro ω hω
  apply mem_iUnion₂.mpr
  refine ⟨n, le_rfl, ?_⟩
  by_contra hb
  have hc (J : Finset ↥t) : |(empirical ξ n ω).real (U J) - M.μ.real (U J)| < δ := by
    apply lt_of_not_ge
    exact fun h => hb (mem_iUnion.mpr ⟨J, h⟩)
  let _ : IsFiniteMeasure (empirical ξ n ω) := empirical_finite ξ n ω
  have hab (J : Finset ↥t) :
      empirical ξ n ω (U J) ≤ M.μ (U J) + ENNReal.ofReal δ ∧
      M.μ (U J) ≤ empirical ξ n ω (U J) + ENNReal.ofReal δ := by
    have hh := abs_lt.mp (hc J)
    change -δ < (empirical ξ n ω (U J)).toReal - (M.μ (U J)).toReal ∧
      (empirical ξ n ω (U J)).toReal - (M.μ (U J)).toReal < δ at hh
    constructor <;> apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, ENNReal.ofReal_lt_top⟩).ne).mp <;>
      rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] <;>
      linarith [hh.1, hh.2]
  have hLP : levyProkhorovEDist (empirical ξ n ω) M.μ ≤ ENNReal.ofReal ε := by
    apply levyProkhorovEDist_le_of_forall
    intro q B hq hqtop _
    let J := Finset.univ.filter fun x : ↥t => (V x.1 ∩ B).Nonempty
    have hBU : B ⊆ U J := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
      exact mem_iUnion₂.mpr ⟨⟨y, hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxy, hx⟩⟩, hxy⟩
    have hεq : ε < q.toReal := by
      simpa [ENNReal.toReal_ofReal hε.le] using (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hqtop.ne).mpr hq
    have hUq : U J ⊆ Metric.thickening q.toReal B := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
      obtain ⟨b, hbV, hbB⟩ := (Finset.mem_filter.mp hy).2
      apply Metric.mem_thickening_iff.mpr
      refine ⟨b, hbB, (dist_triangle _ y.1 _).trans_lt ?_⟩
      rw [dist_comm y.1 b]
      have hx' : dist x y.1 < ε / 4 := hxy
      have hb' : dist b y.1 < ε / 4 := hbV
      linarith
    have hδq : ENNReal.ofReal δ ≤ q := (ENNReal.ofReal_le_ofReal (hδr.trans (by dsimp [r]; linarith))).trans hq.le
    exact ⟨(measure_mono hBU).trans ((hab J).1.trans (add_le_add (measure_mono hUq) hδq)),
      (measure_mono hBU).trans ((hab J).2.trans (add_le_add (measure_mono hUq) hδq))⟩
  have hH : Metric.hausdorffEDist (Set.range fun i : Fin n => ξ i ω) Set.univ ≤ ENNReal.ofReal ε := by
    apply Metric.hausdorffEDist_le_of_mem_edist
    · exact fun x _ => ⟨x, mem_univ x, by simp⟩
    · intro y _
      obtain ⟨c, hct, hyc⟩ := mem_iUnion₂.mp (ht (mem_univ y))
      let j : ↥t := ⟨c, hct⟩
      have hUj : U {j} = V c := by ext x; simp [U, j]
      have hm : 0 < (empirical ξ n ω).real (V c) := by
        have hh := hc {j}
        rw [hUj] at hh
        have hV' : δ < M.μ.real (V c) := hδV j
        linarith [(abs_lt.mp hh).1]
      obtain ⟨i, hi⟩ : ∃ i : Fin n, ξ i ω ∈ V c := by
        by_contra! hh
        rw [measureReal_def, empirical_apply_eq, Finset.sum_eq_zero (fun i _ => indicator_of_notMem (hh i) _),
          mul_zero, ENNReal.toReal_zero] at hm
        exact lt_irrefl _ hm
      refine ⟨ξ i ω, ⟨i, rfl⟩, ?_⟩
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      refine (dist_triangle _ c _).trans ?_
      rw [dist_comm c (ξ i ω)]
      have hy' : dist y c < ε / 4 := hyc
      have hi' : dist (ξ i ω) c < ε / 4 := hi
      linarith
  exact (not_lt_of_ge (max_le hLP hH)) hω


private theorem dim0_vol : (volume : Measure (Euc 0)) = Measure.dirac 0 :=
  volume_euclideanSpace_eq_dirac (Fin 0)

private theorem dim0_kvol (s : ℝ) : SlicingCurve.kernelVol Kernel.uniform 0 s = 1 := by
  have hfun : ∀ x : Euc 0, x = 0 := fun _ => Subsingleton.elim _ _
  simp [SlicingCurve.kernelVol, hfun, Kernel.uniform, dim0_vol]

private theorem dim0_bar_top (x y ℓ : ℝ) (hx : 0 < x) (hℓ : 0 < ℓ) (hyℓ : y ≤ ℓ) (M : MPS) :
    (lamConCurve x y).barLink Kernel.uniform 0 M (-ℓ) = Clustering.top M.carrier := by
  have hdom : {r | r ∈ (lamConCurve x y).dom ∧ ℓ ≤ (lamConCurve x y).phi Kernel.uniform 0 r} = ∅ := by
    ext r
    simp only [mem_ofPred_eq, SlicingCurve.dom, lamConCurve, SlicingCurve.phi, dim0_kvol,
      div_one, Matrix.cons_val_two, Matrix.cons_val_zero, mem_empty_iff_false, iff_false]
    rintro ⟨⟨hr, hry⟩, hle⟩
    exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal (hyℓ.trans hle))) hry
  have hInv : (lamConCurve x y).phiInv Kernel.uniform 0 ℓ = 0 := by
    rw [SlicingCurve.phiInv, hdom, Real.sInf_empty]
  have hneg : -ℓ < 0 := neg_lt_zero.mpr hℓ
  rw [SlicingCurve.barLink, P2005_09048.extend, ite_eq_left (show -ℓ ∈ Iio 0 from hneg), neg_neg, hInv]
  simp only [lamConCurve, zero_div, sub_zero, mul_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  rw [kernelLinkage, P2005_09048.extend, ite_eq_right (by simp)]
  apply ite_eq_left
  refine ⟨![x,x,-1], by simp [hx], ?_⟩
  have hle : (![x,x,(-1 : ℝ)] : Fin 3 → ℝ) ≤ ![x,x,0] := by
    intro i
    fin_cases i <;> norm_num
  exact lt_of_le_not_ge hle (fun h => by have h' : (0 : ℝ) ≤ -1 := h 2; linarith)

/-- The density `1` on the one-point space `ℝ⁰`. -/
def dim0Density : Euc 0 → ℝ := fun _ => 1

private theorem dim0_isDensity : IsDensity dim0Density := by
  refine ⟨continuous_const, ?_, fun _ => zero_le_one, ?_⟩
  · exact isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)
  · simp [dim0Density, dim0_vol]

private theorem dim0_measure : densityMeasure dim0Density = Measure.dirac 0 := by
  simp [densityMeasure, dim0Density, dim0_vol]

set_option backward.isDefEq.respectTransparency false in
private theorem dim0_bad (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (P : Finset (Euc 0)) (hP : P.Nonempty) :
    ¬InterleavedWrt (gammaAlg Kernel.uniform 0
      (fun θ : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} => lamConCurve θ.1.1 θ.1.2)
      ⟨(x,y),hx,hy⟩ P) (densityHC (tsupport dim0Density) dim0Density)
      (closestCorr (P : Set (Euc 0)) (tsupport dim0Density)) 1 := by
  intro hh
  let ℓ := max y 3
  have hℓ : 0 < ℓ := lt_of_lt_of_le (by norm_num) (le_max_right y 3)
  have ht : (lamConCurve x y).barLink Kernel.uniform 0 (finsetMPS P hP) (-ℓ) = Clustering.top _ :=
    dim0_bar_top x y ℓ hx hℓ (le_max_left _ _) _
  have hrs : -ℓ + 1 < 0 := by dsimp [ℓ]; linarith [le_max_right y (3 : ℝ)]
  have hbot : densityHC (tsupport dim0Density) dim0Density (-ℓ + 1) = Clustering.bot _ := by
    rw [densityHC, P2005_09048.extend, ite_eq_left (show -ℓ + 1 ∈ Iio 0 from hrs)]
    have he : {x : tsupport dim0Density | -(-ℓ + 1) ≤ dim0Density x} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, dim0Density, mem_empty_iff_false, iff_false]
      dsimp [ℓ]
      linarith [le_max_right y (3 : ℝ)]
    rw [he]
    have he' : (Clustering.components (∅ : Set ↑(tsupport dim0Density))).clusters = ∅ := by
      ext C
      simp [Clustering.components]
    generalize Clustering.components (∅ : Set ↑(tsupport dim0Density)) = C at he' ⊢
    cases C
    cases he'
    rfl
  have hs : tsupport dim0Density = univ := by
    simp [tsupport, dim0Density, Function.support]
  have hp' := hP
  obtain ⟨z, hz⟩ := hp'
  have hzS : z ∈ tsupport dim0Density := hs ▸ mem_univ _
  let p : ↑(P : Set (Euc 0)) × ↑(tsupport dim0Density) := (⟨z,hz⟩,⟨z,hzS⟩)
  have hp : p ∈ closestCorr (P : Set (Euc 0)) (tsupport dim0Density) := by
    left
    change dist z z = Metric.infDist z (tsupport dim0Density)
    rw [dist_self, Metric.infDist_zero_of_mem hzS]
  have hi := (hh (-ℓ)).1
  change (gammaAlg _ _ _ _ P (-ℓ)).comap _ ≤ (densityHC _ _ (-ℓ + 1)).comap _ at hi
  simp only [gammaAlg, dite_eq_left hP] at hi
  rw [ht, hbot] at hi
  have hmem : univ ∈ ((Clustering.top (P : Set (Euc 0))).comap
      (fun p : closestCorr (P : Set (Euc 0)) (tsupport dim0Density) => p.1.1)).clusters :=
    ⟨univ, ⟨rfl, ⟨⟨z,hz⟩, mem_univ _⟩⟩, rfl, ⟨⟨p,hp⟩, mem_univ _⟩⟩
  obtain ⟨B, ⟨A, hA, _⟩, _⟩ := hi _ hmem
  exact hA.elim

/-- Theorem 58 as printed fails in dimension `0`. -/
theorem theorem58_dim0_counterexample : ¬CIConsistent (gammaAlg Kernel.uniform 0
    (fun θ : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} => lamConCurve θ.1.1 θ.1.2)) dim0Density := by
  rintro ⟨θ, hθ⟩
  let ℙ : Measure PUnit := Measure.dirac PUnit.unit
  let ξ : ℕ → PUnit → Euc 0 := fun _ _ => 0
  have hξ : IsIIDSample ℙ ξ (densityMeasure dim0Density) := by
    refine ⟨fun _ => measurable_const, ?_, fun i => ?_⟩
    · rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro I sets _
      simp [ℙ, ξ, indicator_apply, Finset.prod_ite_zero]
    · rw [dim0_measure]
      exact Measure.map_dirac PUnit.unit
  have h := hθ 1 zero_lt_one PUnit ℙ ξ hξ
  have hbad : ∀ n ≥ 1, ℙ {ω | InterleavedWrt
      (gammaAlg Kernel.uniform 0 (fun t : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} =>
        lamConCurve t.1.1 t.1.2) (θ n) (sampleSet ξ n ω)) (densityHC (tsupport dim0Density) dim0Density)
        (closestCorr (sampleSet ξ n ω : Set (Euc 0)) (tsupport dim0Density)) 1} = 0 := by
    intro n hn
    have he : ∀ ω, (sampleSet ξ n ω).Nonempty := fun ω =>
      ⟨ξ 0 ω, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    apply measure_eq_zero_iff_ae_notMem.mpr
    apply Eventually.of_forall
    intro ω hw
    exact dim0_bad (θ n).1.1 (θ n).1.2 (θ n).2.1 (θ n).2.2 (sampleSet ξ n ω) (he ω) hw
  have hzero := tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn => (hbad n hn).symm)
  exact zero_ne_one (tendsto_nhds_unique hzero h)

private theorem dim0_lam1_admissible : IsAdmissible (fun x : {x : ℝ // 0 < x} => lamConCurve x 1) := by
  have hdom (x : ℝ) : (lamConCurve x 1).dom = Ioo 0 1 := by
    ext r
    change (0 < r ∧ ENNReal.ofReal r < ENNReal.ofReal 1) ↔ (0 < r ∧ r < 1)
    rw [ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  have hc0 (x r : ℝ) : (lamConCurve x 1).γ r 0 = x * (1 - r) := by simp [lamConCurve]
  have hc1 (x r : ℝ) : (lamConCurve x 1).γ r 1 = x * (1 - r) := by simp [lamConCurve]
  have hc2 (x r : ℝ) : (lamConCurve x 1).γ r 2 = r := rfl
  refine ⟨fun x => ⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨by simp [lamConCurve], ?_, ?_, ?_⟩
    · intro r hr i
      rw [hdom] at hr
      fin_cases i
      · change 0 < (lamConCurve x 1).γ r 0; rw [hc0]; exact mul_pos x.2 (sub_pos.mpr hr.2)
      · change 0 < (lamConCurve x 1).γ r 1; rw [hc1]; exact mul_pos x.2 (sub_pos.mpr hr.2)
      · exact hr.1
    · intro r hr r' hr' hle
      simp only [hc0, hc1, hc2]
      exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_left hle 1) x.2.le,
        mul_le_mul_of_nonneg_left (sub_le_sub_left hle 1) x.2.le, hle⟩
    · apply (continuous_pi (fun i => ?_)).continuousOn
      fin_cases i
      · change Continuous (fun r => (lamConCurve x 1).γ r 0); simp only [hc0]; fun_prop
      · change Continuous (fun r => (lamConCurve x 1).γ r 1); simp only [hc1]; fun_prop
      · exact continuous_id
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      change (lamConCurve x 1).γ a 0 = (lamConCurve x 1).γ b 0 at hab
      rw [hc0, hc0] at hab
      exact sub_right_injective (mul_left_cancel₀ x.2.ne' hab)
    · intro a _ b _ hab
      exact hab
    · change Tendsto (fun r => (lamConCurve x 1).γ r 0)
        (comap ENNReal.ofReal (𝓝[<] ENNReal.ofReal (1 : ℝ)) ⊓ 𝓟 (lamConCurve x 1).dom) (𝓝 0)
      let F := comap ENNReal.ofReal (𝓝[<] ENNReal.ofReal (1 : ℝ)) ⊓ 𝓟 (lamConCurve x 1).dom
      have ht : Tendsto (fun r : ℝ => ENNReal.ofReal r) F (𝓝 (ENNReal.ofReal 1)) :=
        (tendsto_comap.mono_left inf_le_left).mono_right nhdsWithin_le_nhds
      have ht' : Tendsto (fun r : ℝ => (ENNReal.ofReal r).toReal) F (𝓝 (1 : ℝ)) := by
        simpa only [Function.comp_def, ENNReal.toReal_ofReal zero_le_one] using
          (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp ht
      have he : ∀ᶠ r in F, r ∈ (lamConCurve x 1).dom :=
        Filter.mem_inf_of_right (show (lamConCurve x 1).dom ∈ 𝓟 (lamConCurve x 1).dom by simp)
      have htid : Tendsto (fun r : ℝ => r) F (𝓝 (1 : ℝ)) := ht'.congr' (by
        filter_upwards [he] with r hr
        rw [hdom] at hr
        exact ENNReal.toReal_ofReal hr.1.le)
      have hcont : Continuous (fun r : ℝ => (x : ℝ) * (1 - r)) := by fun_prop
      simpa only [hc0, sub_self, mul_zero, Function.comp_def] using (hcont.tendsto 1).comp htid
    · exact tendsto_id.mono_left nhdsWithin_le_nhds
  · refine ⟨?_, ?_⟩
    · apply (contDiff_pi.mpr (fun i => ?_)).contDiffOn
      fin_cases i
      · change ContDiff ℝ 1 (fun r => (lamConCurve x 1).γ r 0); simp only [hc0]; fun_prop
      · change ContDiff ℝ 1 (fun r => (lamConCurve x 1).γ r 1); simp only [hc1]; fun_prop
      · exact contDiff_id
    · intro r hr i
      have hderiv : HasDerivAt (fun r : ℝ => (x : ℝ) * (1 - r)) ((x : ℝ) * (0 - 1)) r :=
        ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).const_mul (x : ℝ)
      fin_cases i
      · change deriv (fun r => (lamConCurve x 1).γ r 0) r ≠ 0
        simp only [hc0, hderiv.deriv]; exact mul_ne_zero x.2.ne' (by norm_num)
      · change deriv (fun r => (lamConCurve x 1).γ r 1) r ≠ 0
        simp only [hc1, hderiv.deriv]; exact mul_ne_zero x.2.ne' (by norm_num)
      · change deriv (id : ℝ → ℝ) r ≠ 0
        rw [(hasDerivAt_id r).deriv]
        exact one_ne_zero
  · intro b hb
    refine ⟨⟨b / 2, by positivity⟩, fun r hr => ?_⟩
    rw [hdom] at hr
    simp only [hc0, hc1]
    have hle : (b / 2) * (1 - r) ≤ b / 2 := by
      calc
        _ ≤ (b / 2) * 1 := mul_le_mul_of_nonneg_left (by linarith [hr.1]) (by positivity)
        _ = _ := mul_one _
    exact ⟨hle.trans_lt (by linarith), hle.trans_lt (by linarith)⟩

/-- Theorem 108 as printed fails in dimension `0`, for an admissible family. -/
theorem theorem108_dim0_counterexample : ∃ (Γ : {x : ℝ // 0 < x} → SlicingCurve), IsAdmissible Γ ∧
    (∫⁻ x : Euc 0, (Kernel.uniform.toFun (‖x‖).toNNReal : ℝ≥0∞)) ≠ ∞ ∧
    ¬CIConsistent (gammaAlg Kernel.uniform 0 Γ) dim0Density := by
  refine ⟨fun x => lamConCurve x 1, dim0_lam1_admissible, ?_, ?_⟩
  · simp [dim0_vol, Kernel.uniform]
  · rintro ⟨θ, hθ⟩
    apply theorem58_dim0_counterexample
    exact ⟨fun n => ⟨((θ n).1, 1), (θ n).2, zero_lt_one⟩, hθ⟩

/-- Theorem 108. For an admissible family of slicing curves and any kernel, `γ̄-link` is
CI-consistent with respect to every continuous, compactly supported density.

**Gap (missing hypothesis).** The proof normalizes by `v_s` through Lemma 96, so it needs the
hypothesis `hK` of `lemma96`. Theorem 58 is an instance with the uniform kernel.

**Gap (missing hypothesis).** In dimension `0` the statement fails:
see `theorem108_dim0_counterexample`. The hypothesis `hd : 0 < d` excludes this case. -/
theorem theorem108 {Θ : Type} (K : Kernel) (d : ℕ) (hd : 0 < d)
    (hK : ∫⁻ x : Euc d, (K.toFun (‖x‖).toNNReal : ℝ≥0∞) ≠ ∞) (Γ : Θ → SlicingCurve)
    (hΓ : IsAdmissible Γ) (f : Euc d → ℝ) (hf : IsDensity f) :
    CIConsistent (gammaAlg K d Γ) f := by
  sorry
/-- Theorem 58. `λ̄-link` with parameters `{λ^{x,y}_con}` is CI-consistent with respect to every
continuous, compactly supported density.

Stated after Theorem 108, which its proof uses.

**Gap (missing hypothesis).** In dimension `0` the statement fails:
see `theorem58_dim0_counterexample`. The hypothesis `hd : 0 < d` excludes this case. -/
theorem theorem58 (d : ℕ) (hd : 0 < d) (f : Euc d → ℝ) (hf : IsDensity f) :
    CIConsistent (gammaAlg Kernel.uniform d
      (fun θ : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} => lamConCurve θ.1.1 θ.1.2)) f := by
  sorry

end P2005_09048
