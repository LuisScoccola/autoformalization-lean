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
`v_s = ∫_{ℝ^d} K(‖x‖/s) dx` finite: `K(r) = (1 + r)⁻²` in `d = 2` has `v_s = ∞`.

**Change.** Requires a finite Euclidean kernel integral in dimension `d`. -/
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

private theorem consistency_kernelVol {d : ℕ} (K : Kernel) {s : ℝ} (hs : 0 < s) :
    SlicingCurve.kernelVol K d s = s ^ d * ∫ u : Euc d, (K.toFun (‖u‖).toNNReal : ℝ) := by
  let k (u : Euc d) : ℝ := K.toFun (‖u‖).toNNReal
  have hkm : Measurable k := (K.anti.measurable.comp measurable_norm.real_toNNReal).coe_nnreal_real
  change SlicingCurve.kernelVol K d s = s ^ d * ∫ u, k u
  have he : s ^ d = s ^ Module.finrank ℝ (Euc d) := by rw [finrank_euclideanSpace_fin]
  rw [he, ← smul_eq_mul, ← Measure.integral_comp_inv_smul_of_nonneg volume k hs.le]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun u => NNReal.coe_nonneg _)
    (hkm.comp (by fun_prop)).aestronglyMeasurable]
  have hsmul (u : Euc d) : ‖s⁻¹ • u‖ = ‖u‖ / s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le), div_eq_mul_inv, mul_comm]
  simp only [SlicingCurve.kernelVol, hsmul, ENNReal.ofReal_coe_nnreal]

private theorem consistency_phiInv {d : ℕ} (hd : 0 < d) (K : Kernel)
    (hK : ∫⁻ x : Euc d, (K.toFun (‖x‖).toNNReal : ℝ≥0∞) ≠ ∞)
    (c : SlicingCurve) (hv : c.IsValid) (hc : c.IsCovering) :
    StrictMonoOn (c.phi K d) c.dom ∧ ∀ q > 0,
      c.phiInv K d q ∈ c.dom ∧ c.phi K d (c.phiInv K d q) = q := by
  let C : ℝ := ∫ u : Euc d, (K.toFun (‖u‖).toNNReal : ℝ)
  have hC : 0 < C := (kernel_euclidean_integrable_pos K hK).2
  have hv' (r : ℝ) (hr : r ∈ c.dom) i : 0 < c.γ r i := hv.2.1 r hr i
  have heq (r : ℝ) (hr : r ∈ c.dom) : c.phi K d r = c.γ r 2 / ((c.γ r 0) ^ d * C) :=
    congrArg (fun z => c.γ r 2 / z) (consistency_kernelVol K (hv' r hr 0))
  have hpos (r : ℝ) (hr : r ∈ c.dom) : 0 < (c.γ r 0) ^ d * C :=
    mul_pos (pow_pos (hv' r hr 0) _) hC
  have hm : StrictMonoOn (c.phi K d) c.dom := by
    intro a ha b hb hab
    obtain ⟨hs, -, hk⟩ := hv.2.2.1 a ha b hb hab.le
    have hk' := lt_of_le_of_ne hk (fun e => hab.ne (hc.2.1 ha hb e))
    rw [heq _ ha, heq _ hb]
    exact (div_lt_div_of_pos_right hk' (hpos _ ha)).trans_le
      (div_le_div_of_nonneg_left (hv' b hb 2).le (hpos _ hb)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hv' b hb 0).le hs _) hC.le))
  have hcont (i : Fin 3) : ContinuousOn (fun r => c.γ r i) c.dom :=
    (continuous_apply i).comp_continuousOn hv.2.2.2
  have hpcont : ContinuousOn (c.phi K d) c.dom := by
    apply ContinuousOn.congr ((hcont 2).div (((hcont 0).pow d).mul_const C) (fun r hr => (hpos r hr).ne'))
    exact heq
  obtain ⟨m, hm₀, hm₁⟩ := exists_between hv.1
  let r₀ := m.toReal
  have hr₀ : r₀ ∈ c.dom := ⟨ENNReal.toReal_pos hm₀.ne' (hm₁.trans_le le_top).ne,
    by simpa only [r₀, ENNReal.ofReal_toReal (hm₁.trans_le le_top).ne] using hm₁⟩
  let F := comap ENNReal.ofReal (𝓝[<] c.maxγ) ⊓ 𝓟 c.dom
  have hend : ∀ᶠ r : ℝ in F, r ∈ c.dom ∧ r₀ ≤ r := by
    have ht : Tendsto ENNReal.ofReal F (𝓝 c.maxγ) :=
      (tendsto_comap.mono_left inf_le_left).mono_right nhdsWithin_le_nhds
    filter_upwards [Filter.mem_inf_of_right (show c.dom ∈ 𝓟 c.dom by simp),
      ht ((eventually_gt_nhds hm₁) : ∀ᶠ u in 𝓝 c.maxγ, m < u)] with r hr hr'
    refine ⟨hr, (ENNReal.ofReal_le_ofReal_iff hr.1.le).mp ?_⟩
    rw [ENNReal.ofReal_toReal (hm₁.trans_le le_top).ne]
    exact (show m < ENNReal.ofReal r from hr').le
  have hF : NeBot F := by
    by_cases htop : c.maxγ = ∞
    · have ht : Tendsto ENNReal.ofReal atTop (𝓝[<] c.maxγ) := by
        rw [htop, tendsto_nhdsWithin_iff]
        exact ⟨ENNReal.tendsto_ofReal_atTop, Eventually.of_forall fun _ => ENNReal.ofReal_lt_top⟩
      apply neBot_of_le (f := atTop) (le_inf ((Filter.map_le_iff_le_comap).mp ht) ?_)
      apply le_principal_iff.mpr
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact ⟨hr, htop ▸ ENNReal.ofReal_lt_top⟩
    · let z := c.maxγ.toReal
      have hz : 0 < z := ENNReal.toReal_pos hv.1.ne' htop
      have he : ENNReal.ofReal z = c.maxγ := ENNReal.ofReal_toReal htop
      have ht : Tendsto ENNReal.ofReal (𝓝[<] z) (𝓝[<] c.maxγ) := by
        rw [tendsto_nhdsWithin_iff, ← he]
        refine ⟨(ENNReal.continuous_ofReal.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact (ENNReal.ofReal_lt_ofReal_iff hz).mpr hr
      apply neBot_of_le (f := 𝓝[<] z) (le_inf ((Filter.map_le_iff_le_comap).mp ht) ?_)
      apply le_principal_iff.mpr
      filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds hz).filter_mono nhdsWithin_le_nhds] with r hr hr'
      exact ⟨hr', he ▸ (ENNReal.ofReal_lt_ofReal_iff hz).mpr hr⟩
  refine ⟨hm, fun q hq => ?_⟩
  have hden : Tendsto (fun r => (c.γ r 0) ^ d * C) F (𝓝 0) := by
    simpa only [zero_pow hd.ne', zero_mul] using (hc.2.2.1.pow d).mul_const C
  let _ := hF
  obtain ⟨b, ⟨hb, hrb⟩, hsmall⟩ := (hend.and ((tendsto_order.mp hden).2 _
    (div_pos (hv' _ hr₀ 2) hq))).exists
  have hqb : q < c.phi K d b := by
    rw [heq _ hb, lt_div_iff₀ (hpos _ hb)]
    exact ((lt_div_iff₀ hq).mp hsmall).trans_le' (by rw [mul_comm]) |>.trans_le (hv.2.2.1 _ hr₀ _ hb hrb).2.2
  have hsa : ∀ᶠ a : ℝ in 𝓝[>] 0, c.γ a 2 < q * ((c.γ b 0) ^ d * C) :=
    (tendsto_order.mp hc.2.2.2).2 _ (mul_pos hq (hpos _ hb))
  have hnear : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioo (0 : ℝ) b :=
    inter_mem self_mem_nhdsWithin ((eventually_lt_nhds hb.1).filter_mono nhdsWithin_le_nhds)
  obtain ⟨a, hqa, ha₀, hab⟩ := (hsa.and hnear).exists
  have hai : Icc a b ⊆ c.dom := fun r hr =>
    ⟨ha₀.trans_le hr.1, (ENNReal.ofReal_le_ofReal hr.2).trans_lt hb.2⟩
  have ha := hai (left_mem_Icc.mpr hab.le)
  have hqa' : c.phi K d a ≤ q := by
    rw [heq _ ha, div_le_iff₀ (hpos _ ha)]
    exact hqa.le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hv' _ hb 0).le (hv.2.2.1 _ ha _ hb hab.le).1 _) hC.le) hq.le)
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hab.le (hpcont.mono hai)
    (show q ∈ Icc (c.phi K d a) (c.phi K d b) from ⟨hqa', hqb.le⟩)
  have hr' := hai hr
  have hinv : c.phiInv K d q = r := by
    apply IsLeast.csInf_eq
    refine ⟨⟨hr', he.ge⟩, ?_⟩
    intro x hx
    exact le_of_not_gt (fun hl => (not_lt_of_ge hx.2) (he ▸ hm hx.1 hr' hl))
  rw [hinv]
  exact ⟨hr', he⟩

private theorem consistency_barLink_eq {d : ℕ} (K : Kernel) (M : MPS) (c : SlicingCurve)
    (hv : c.IsValid) {q : ℝ} (hq : 0 < q) (hr : c.phiInv K d q ∈ c.dom) :
    c.barLink K d M (-q) = singleLinkage
      (kernelFiltration K M (c.γ (c.phiInv K d q) 0) (c.γ (c.phiInv K d q) 2))
      (c.γ (c.phiInv K d q) 1) := by
  have hρ : -q ∈ Iio (0 : ℝ) := neg_neg_of_pos hq
  have h0 := hv.2.1 _ hr 0
  have h1 := hv.2.1 _ hr 1
  have h2 := hv.2.1 _ hr 2
  simp [SlicingCurve.barLink, extend, hρ, kernelLinkage, h0, h1, neg_lt_zero.mpr h2]

private theorem consistency_barLink_mono {d : ℕ} (K : Kernel) (M : MPS) (c : SlicingCurve)
    (hv : c.IsValid) (hm : StrictMonoOn (c.phi K d) c.dom)
    (hi : ∀ q > 0, c.phiInv K d q ∈ c.dom ∧ c.phi K d (c.phiInv K d q) = q) :
    Monotone (c.barLink K d M) := by
  intro a b hab
  by_cases hb : b < 0
  · have ha : a < 0 := hab.trans_lt hb
    obtain ⟨hra, hqa⟩ := hi (-a) (neg_pos.mpr ha)
    obtain ⟨hrb, hqb⟩ := hi (-b) (neg_pos.mpr hb)
    have hr : c.phiInv K d (-b) ≤ c.phiInv K d (-a) := by
      by_contra! h
      have hp := hm hra hrb h
      rw [hqa, hqb] at hp
      exact (not_lt_of_ge (neg_le_neg hab)) hp
    have hea := consistency_barLink_eq K M c hv (neg_pos.mpr ha) hra
    have heb := consistency_barLink_eq K M c hv (neg_pos.mpr hb) hrb
    rw [neg_neg] at hea heb
    rw [hea, heb]
    obtain ⟨hs, ht, hk⟩ := hv.2.2.1 _ hrb _ hra hr
    have hA : kernelFiltration K M (c.γ (c.phiInv K d (-a)) 0) (c.γ (c.phiInv K d (-a)) 2) ⊆
        kernelFiltration K M (c.γ (c.phiInv K d (-b)) 0) (c.γ (c.phiInv K d (-b)) 2) := by
      intro x hx
      refine (ENNReal.ofReal_le_ofReal hk).trans (hx.trans ?_)
      apply lintegral_mono
      intro y
      exact ENNReal.coe_le_coe.mpr (K.anti (Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_left dist_nonneg (hv.2.1 _ hra 0) hs)))
    rintro C ⟨x, hx, rfl⟩
    refine ⟨_, ⟨x, hA hx, rfl⟩, ?_⟩
    intro y hy
    clear hx
    change Relation.EqvGen _ x y at hy ⊢
    induction hy with
    | rel u v h => exact .rel _ _ ⟨hA h.1, hA h.2.1, h.2.2.trans ht⟩
    | refl => exact .refl _
    | symm _ _ _ hi => exact .symm _ _ hi
    | trans _ _ _ _ _ hi hj => exact .trans _ _ _ hi hj
  · have hp : ∃ p ∈ Iio (0 : ℝ), p < b := ⟨-1, by norm_num, by linarith⟩
    have he : c.barLink K d M b = top M.carrier := by
      unfold SlicingCurve.barLink extend
      rw [ite_eq_right (show b ∉ Iio 0 from hb), ite_eq_left hp]
    rw [he]
    intro C hC
    obtain ⟨x, hx⟩ := (c.barLink K d M a).nonempty C hC
    exact ⟨univ, ⟨rfl, ⟨x, mem_univ x⟩⟩, subset_univ _⟩

private theorem consistency_density_mono {d : ℕ} (S : Set (Euc d)) (f : Euc d → ℝ) :
    Monotone (densityHC S f) := by
  intro a b hab
  by_cases hb : b < 0
  · have ha : a < 0 := hab.trans_lt hb
    have hs : {x : S | -a ≤ f x} ⊆ {x : S | -b ≤ f x} := fun x hx => (neg_le_neg hab).trans hx
    simp only [densityHC, extend, mem_Iio, ha, hb, ite_true]
    rintro C ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hs hx, rfl⟩, connectedComponentIn_mono x hs⟩
  · have hp : ∃ p ∈ Iio (0 : ℝ), p < b := ⟨-1, by norm_num, by linarith⟩
    have he : densityHC S f b = top S := by
      unfold densityHC extend
      rw [ite_eq_right (show b ∉ Iio 0 from hb), ite_eq_left hp]
    rw [he]
    intro C hC
    obtain ⟨x, hx⟩ := (densityHC S f a).nonempty C hC
    exact ⟨univ, ⟨rfl, ⟨x, mem_univ x⟩⟩, subset_univ _⟩

private theorem consistency_comap_mono {X Y : Type} (p : X → Y) : Monotone (Clustering.comap p) := by
  rintro A B hAB C ⟨U, hU, rfl, hne⟩
  obtain ⟨V, hV, hUV⟩ := hAB U hU
  have hsub : p ⁻¹' U ⊆ p ⁻¹' V := preimage_mono hUV
  exact ⟨_, ⟨V, hV, rfl, hne.mono hsub⟩, hsub⟩

private theorem consistency_pullback_le {U X Y : Type} (p : U → X) (q : U → Y)
    (A : Clustering X) (B : Clustering Y)
    (h : ∀ C ∈ A.clusters, ∀ u v : U, p u ∈ C → p v ∈ C →
      ∃ D ∈ B.clusters, q u ∈ D ∧ q v ∈ D) :
    A.comap p ≤ B.comap q := by
  rintro _ ⟨C, hC, rfl, ⟨u, hu⟩⟩
  obtain ⟨D, hD, hd, -⟩ := h C hC u u hu hu
  refine ⟨q ⁻¹' D, ⟨D, hD, rfl, ⟨u, hd⟩⟩, ?_⟩
  intro v hv
  obtain ⟨E, hE, hdu, hdv⟩ := h C hC u v hu hv
  have he : D = E := by
    by_contra hne
    exact Set.disjoint_left.mp (B.disjoint D hD E hE hne) hd hdu
  exact he ▸ hdv

private theorem consistency_chain {X : Type} [MetricSpace X] [PreconnectedSpace X]
    {t : ℝ} (ht : 0 < t) (x y : X) : Relation.EqvGen (fun a b : X => dist a b < t) x y := by
  let R := Relation.EqvGen (fun a b : X => dist a b < t)
  let C := {z | R x z}
  have hball (a b : X) (hab : b ∈ Metric.ball a t) : a ∈ C ↔ b ∈ C := by
    have e : R a b := .rel _ _ (by rwa [dist_comm])
    exact ⟨fun h => .trans _ _ _ h e, fun h => .trans _ _ _ h (.symm _ _ e)⟩
  have hC : IsClopen C := ⟨isOpen_compl_iff.mp (Metric.isOpen_iff.mpr fun a ha =>
      ⟨t, ht, fun b hb hc => ha ((hball a b hb).mpr hc)⟩),
    Metric.isOpen_iff.mpr fun a ha => ⟨t, ht, fun b hb => (hball a b hb).mp ha⟩⟩
  change y ∈ C
  rw [hC.eq_univ ⟨x, Relation.EqvGen.refl x⟩]
  exact mem_univ y

private theorem consistency_segment {d : ℕ} {f : Euc d → ℝ} {r : ℝ} (hr : 0 < r)
    (x y : tsupport f) (h : ∀ z ∈ segment ℝ (x : Euc d) y, r ≤ f z) :
    y ∈ connectedComponentIn {z : tsupport f | r ≤ f z} x := by
  let A := {z : Euc d | r ≤ f z}
  have hsub : A ⊆ tsupport f := fun z hz => subset_tsupport f (ne_of_gt (hr.trans_le hz))
  let g : A → tsupport f := fun z => ⟨z, hsub z.2⟩
  have hseg : IsPreconnected (segment ℝ (x : Euc d) y) := (convex_segment ..).isPreconnected
  let T : Set A := Subtype.val ⁻¹' (segment ℝ (x : Euc d) y)
  have hT : IsPreconnected T := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    exact (show Subtype.val '' T = segment ℝ (x : Euc d) y from
      Set.image_preimage_eq_inter_range.trans (by rw [Subtype.range_coe]; exact inter_eq_left.mpr h)) ▸ hseg
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  have hx : x ∈ g '' T := ⟨⟨x, h _ (left_mem_segment ℝ _ _)⟩, left_mem_segment ℝ _ _, rfl⟩
  have hy : y ∈ g '' T := ⟨⟨y, h _ (right_mem_segment ℝ _ _)⟩, right_mem_segment ℝ _ _, rfl⟩
  exact (hT.image g hg.continuousOn).subset_connectedComponentIn hx (by rintro _ ⟨z, -, rfl⟩; exact z.2) hy

private theorem consistency_geometry {d : ℕ} (f : Euc d → ℝ) {P : Set (Euc d)}
    (hP : P ⊆ tsupport f) (R : Set (P × tsupport f)) (hR : IsCorr R)
    {r ε a δ t u : ℝ} (hr : ε < r) (hε : 0 < ε) (ha : t < a) (hδa : δ < a)
    (hδu : 3 * δ < u)
    (hclose : ∀ z w : Euc d, dist z w < a → |f z - f w| < ε / 4)
    (hRδ : ∀ p : R, dist (p.1.1 : Euc d) p.1.2 < δ)
    (A B : Set P) (hA : ∀ x ∈ A, r - ε / 4 < f x)
    (hB : ∀ p : R, r ≤ f p.1.2 → p.1.1 ∈ B) :
    (singleLinkage A t).comap (fun p : R => p.1.1) ≤
        (components {y : tsupport f | r - ε ≤ f y}).comap (fun p : R => p.1.2) ∧
      (components {y : tsupport f | r ≤ f y}).comap (fun p : R => p.1.2) ≤
        (singleLinkage B u).comap (fun p : R => p.1.1) := by
  let j (x : P) : tsupport f := ⟨x, hP x.2⟩
  let L := {y : tsupport f | r - ε ≤ f y}
  have bridge (x : P) (hx : x ∈ A) (y : tsupport f) (hxy : dist (x : Euc d) y < a) :
      y ∈ connectedComponentIn L (j x) := by
    apply consistency_segment (sub_pos.mpr hr)
    intro z hz
    have hz' : z ∈ Metric.ball (x : Euc d) a :=
      (convex_ball _ _).segment_subset (Metric.mem_ball_self (dist_nonneg.trans_lt hxy))
        (by rwa [Metric.mem_ball, dist_comm]) hz
    have hh := (abs_lt.mp (hclose z x hz')).1
    linarith [hA x hx]
  constructor
  · apply consistency_pullback_le
    rintro C ⟨x, hx, rfl⟩ p q hp hq
    have iter : ∀ y : P, Relation.EqvGen (fun a b => a ∈ A ∧ b ∈ A ∧ dist a b ≤ t) x y →
        y ∈ A ∧ connectedComponentIn L (j y) = connectedComponentIn L (j x) := by
      suffices ∀ a b : P, Relation.EqvGen (fun a b => a ∈ A ∧ b ∈ A ∧ dist a b ≤ t) a b →
          (a ∈ A ↔ b ∈ A) ∧ connectedComponentIn L (j b) = connectedComponentIn L (j a) by
        exact fun y hy => ⟨(this x y hy).1.mp hx, (this x y hy).2⟩
      intro a b h
      induction h with
      | rel a b he =>
        exact ⟨⟨fun _ => he.2.1, fun _ => he.1⟩,
          (connectedComponentIn_eq (bridge a he.1 (j b) (he.2.2.trans_lt ha))).symm⟩
      | refl => exact ⟨Iff.rfl, rfl⟩
      | symm _ _ _ hi => exact ⟨hi.1.symm, hi.2.symm⟩
      | trans _ _ _ _ _ hi hj => exact ⟨hi.1.trans hj.1, hj.2.trans hi.2⟩
    have px := iter p.1.1 hp
    have qx := iter q.1.1 hq
    refine ⟨connectedComponentIn L (j x), ⟨j x, by dsimp [L, j]; linarith [hA x hx], rfl⟩, ?_, ?_⟩
    · rw [← px.2]
      exact bridge _ px.1 _ ((hRδ p).trans hδa)
    · rw [← qx.2]
      exact bridge _ qx.1 _ ((hRδ q).trans hδa)
  · apply consistency_pullback_le
    rintro C ⟨x, hx, rfl⟩ p q hp hq
    let D := connectedComponentIn {y : tsupport f | r ≤ f y} x
    let _ : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
    have hD (z : D) : r ≤ f (z : tsupport f) := connectedComponentIn_subset _ _ z.2
    choose σ hσ using hR.2
    let v (z : D) : R := ⟨(σ z.1, z.1), hσ z.1⟩
    let R' := fun x y : P => x ∈ B ∧ y ∈ B ∧ dist x y ≤ u
    have edge (p q : R) (hp : r ≤ f p.1.2) (hq : r ≤ f q.1.2)
        (h : dist (p.1.2 : Euc d) q.1.2 ≤ δ) : Relation.EqvGen R' p.1.1 q.1.1 := by
      apply Relation.EqvGen.rel
      refine ⟨hB p hp, hB q hq, ?_⟩
      have ha := dist_triangle (p.1.1 : Euc d) (p.1.2 : Euc d) (q.1.1 : Euc d)
      have hb := dist_triangle (p.1.2 : Euc d) (q.1.2 : Euc d) (q.1.1 : Euc d)
      rw [dist_comm (q.1.2 : Euc d) (q.1.1 : Euc d)] at hb
      change dist (p.1.1 : Euc d) (q.1.1 : Euc d) ≤ u
      linarith [hRδ p, hRδ q]
    let a' : D := ⟨p.1.2, hp⟩
    let b' : D := ⟨q.1.2, hq⟩
    have hδ : 0 < δ := (dist_nonneg.trans_lt (hRδ p))
    have chain : ∀ a b : D, Relation.EqvGen (fun a b : D => dist a b < δ) a b →
        Relation.EqvGen R' (v a).1.1 (v b).1.1 := by
      intro a b hab
      induction hab with
      | rel a b h => exact edge (v a) (v b) (hD a) (hD b) h.le
      | refl => exact .refl _
      | symm _ _ _ hi => exact .symm _ _ hi
      | trans _ _ _ _ _ hi hj => exact .trans _ _ _ hi hj
    have hh := chain _ _ (consistency_chain hδ a' b')
    have hpa := edge p (v a') (hD a') (hD a') (by change dist (p.1.2 : Euc d) p.1.2 ≤ _; simpa using hδ.le)
    have hqb := edge (v b') q (hD b') (hD b') (by change dist (q.1.2 : Euc d) q.1.2 ≤ _; simpa using hδ.le)
    exact ⟨classOf B (fun a b => dist a b ≤ u) p.1.1,
      ⟨p.1.1, hB p (hD a'), rfl⟩, .refl _, .trans _ _ _ hpa (.trans _ _ _ hh hqb)⟩

private theorem consistency_density_prob {d : ℕ} (f : Euc d → ℝ) (hf : IsDensity f) :
    IsProbabilityMeasure (densityMeasure f) := by
  constructor
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hf.1.integrable_of_hasCompactSupport hf.2.1) (.of_forall hf.2.2.1), hf.2.2.2]
  exact ENNReal.ofReal_one

private theorem consistency_density_support {d : ℕ} (f : Euc d → ℝ) (hf : IsDensity f) :
    (densityMeasure f).support = tsupport f := by
  apply subset_antisymm
  · intro x hx
    by_contra hx'
    have hU : IsOpen (tsupport f)ᶜ := hf.2.1.isClosed.isOpen_compl
    have hz : densityMeasure f (tsupport f)ᶜ = 0 := by
      rw [densityMeasure, withDensity_apply _ hU.measurableSet]
      apply (lintegral_eq_zero_iff hf.1.measurable.ennreal_ofReal).mpr
      filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, ENNReal.ofReal_zero, Pi.zero_apply]
    exact ((Measure.mem_support_iff_forall x).mp hx _ (hU.mem_nhds hx')).ne' hz
  · apply closure_minimal _ Measure.isClosed_support
    intro x hx
    rw [Measure.support_eq_forall_isOpen]
    intro U hxU hU
    let V := U ∩ {y | f x / 2 < f y}
    have hx' : 0 < f x := lt_of_le_of_ne (hf.2.2.1 x) (show f x ≠ 0 from hx).symm
    have hV : IsOpen V := hU.inter (isOpen_lt continuous_const hf.1)
    have hpos := hV.measure_pos (volume : Measure (Euc d)) ⟨x, hxU, by change f x / 2 < f x; linarith⟩
    refine lt_of_lt_of_le ?_ (measure_mono (inter_subset_left : V ⊆ U))
    rw [densityMeasure, withDensity_apply _ hV.measurableSet]
    have hle : (∫⁻ _ in V, ENNReal.ofReal (f x / 2)) ≤ ∫⁻ y in V, ENNReal.ofReal (f y) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
      exact ENNReal.ofReal_le_ofReal hy.2.le
    rw [setLIntegral_const] at hle
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hx')).ne' hpos.ne').trans_le hle

private theorem consistency_iid_injective {d : ℕ} (hd : 0 < d) (f : Euc d → ℝ)
    {Ω : Type} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (ξ : ℕ → Ω → Euc d) (hξ : IsIIDSample ℙ ξ (densityMeasure f)) :
    ∀ᵐ ω ∂ℙ, Function.Injective (fun i => ξ i ω) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (Euc d) := inferInstance
  have : NullSingletonClass (densityMeasure f) := by unfold densityMeasure; infer_instance
  have : IsProbabilityMeasure (densityMeasure f) := hξ.2.2 0 ▸ inferInstanceAs (IsProbabilityMeasure (ℙ.map (ξ 0)))
  have hz : (densityMeasure f).prod (densityMeasure f) (diagonal (Euc d)) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    rw [show (fun x : Euc d => (densityMeasure f) (Prod.mk x ⁻¹' diagonal (Euc d))) = 0 from by
      funext x
      have he : Prod.mk x ⁻¹' diagonal (Euc d) = {x} := by ext y; simp [eq_comm]
      rw [he, Pi.zero_apply]
      exact measure_singleton x]
    exact lintegral_zero
  have hpair (i j : ℕ) : ∀ᵐ ω ∂ℙ, ξ i ω = ξ j ω → i = j := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    · have hmap := (hξ.2.1.indepFun h).map_prod_eq_prod_map_map (hξ.1 i).aemeasurable (hξ.1 j).aemeasurable
      rw [hξ.2.2 i, hξ.2.2 j] at hmap
      have hzero := congrArg (fun μ : Measure (Euc d × Euc d) => μ (diagonal (Euc d))) hmap
      rw [Measure.map_apply ((hξ.1 i).prodMk (hξ.1 j)) measurableSet_diagonal, hz] at hzero
      exact (measure_eq_zero_iff_ae_notMem.mp hzero).mono fun ω hw hh => (hw hh).elim
  exact (ae_all_iff.mpr fun i => ae_all_iff.mpr (hpair i)).mono fun _ h _ _ e => h _ _ e

private theorem consistency_closest {d : ℕ} {P S : Set (Euc d)} (hp : IsCompact P)
    (hs : IsCompact S) (hne : P.Nonempty) (hnS : S.Nonempty) (hsub : P ⊆ S)
    {δ : ℝ} (hδ : 0 < δ) (hd : ∀ y ∈ S, ∃ x ∈ P, dist x y < δ) :
    IsCorr (closestCorr P S) ∧ ∀ p : closestCorr P S, dist (p.1.1 : Euc d) p.1.2 < δ := by
  constructor
  · constructor
    · intro x
      obtain ⟨y, hy, hdist⟩ := hs.exists_infDist_eq_dist hnS (x : Euc d)
      exact ⟨⟨y, hy⟩, Or.inl hdist.symm⟩
    · intro y
      obtain ⟨x, hx, hdist⟩ := hp.exists_infDist_eq_dist hne (y : Euc d)
      exact ⟨⟨x, hx⟩, Or.inr ((dist_comm x y).trans hdist.symm)⟩
  · intro p
    rcases p.2 with h | h
    · rw [h, Metric.infDist_zero_of_mem (hsub p.1.1.2)]
      exact hδ
    · obtain ⟨x, hx, hdx⟩ := hd _ p.1.2.2
      rw [h]
      exact (Metric.infDist_le_dist_of_mem hx).trans_lt ((dist_comm _ _).trans_lt hdx)

private theorem consistency_kde_bound {X : Type} [PseudoMetricSpace X] [MeasurableSpace X]
    (K : Kernel) (μ : Measure X) [IsProbabilityMeasure μ] (s : ℝ) (x : X) :
    kde K μ s x ≤ K.toFun 0 := by
  have h := lintegral_mono (μ := μ) (g := fun _ : X => (K.toFun 0 : ℝ≥0∞))
    (fun y => ENNReal.coe_le_coe.mpr (K.anti (zero_le : 0 ≤ (dist x y / s).toNNReal)))
  simpa only [kde, lintegral_const, measure_univ, mul_one] using h

private theorem consistency_comap_top {U X Y : Type} (p : U → X) (q : U → Y) (A : Clustering X) :
    A.comap p ≤ (top Y).comap q := by
  intro C hC
  obtain ⟨u, hu⟩ := (A.comap p).nonempty C hC
  exact ⟨univ, ⟨univ, ⟨rfl, ⟨q u, mem_univ _⟩⟩, preimage_univ.symm, ⟨u, mem_univ _⟩⟩, subset_univ _⟩

private theorem consistency_good {d : ℕ} {K : Kernel} {c : SlicingCurve}
    {f : Euc d → ℝ} {P : Finset (Euc d)} (hne : P.Nonempty)
    (hP : (P : Set (Euc d)) ⊆ tsupport f) (hv : c.IsValid)
    (hm : StrictMonoOn (c.phi K d) c.dom)
    (hi : ∀ q > 0, c.phiInv K d q ∈ c.dom ∧ c.phi K d (c.phiInv K d q) = q)
    {ε a δ Q : ℝ} (hε : 0 < ε) (hδa : δ < a) (hQ : ε < Q)
    (hclose : ∀ z w : Euc d, dist z w < a → |f z - f w| < ε / 4)
    (hb : ∀ x, f x < Q - ε)
    (hr : IsCorr (closestCorr (P : Set (Euc d)) (tsupport f)))
    (hrδ : ∀ p : closestCorr (P : Set (Euc d)) (tsupport f), dist (p.1.1 : Euc d) p.1.2 < δ)
    (ht : ∀ q > 0, c.γ (c.phiInv K d q) 1 < a)
    (hu : ∀ q ∈ Ioc 0 Q, 3 * δ < c.γ (c.phiInv K d q) 1)
    (hpos : ∀ q ∈ Ioc 0 Q, 0 < SlicingCurve.kernelVol K d (c.γ (c.phiInv K d q) 0))
    (happrox : ∀ q ∈ Ioc 0 Q, ∀ x : (P : Set (Euc d)),
      |(kde K (finsetMPS P hne).μ (c.γ (c.phiInv K d q) 0) x).toReal /
        SlicingCurve.kernelVol K d (c.γ (c.phiInv K d q) 0) - f x| < ε / 4) :
    InterleavedWrt (c.barLink K d (finsetMPS P hne)) (densityHC (tsupport f) f)
      (closestCorr (P : Set (Euc d)) (tsupport f)) ε := by
  let M := finsetMPS P hne
  let s (q : ℝ) := c.γ (c.phiInv K d q) 0
  let t (q : ℝ) := c.γ (c.phiInv K d q) 1
  let k (q : ℝ) := c.γ (c.phiInv K d q) 2
  let A (q : ℝ) := kernelFiltration K M (s q) (k q)
  have eA (q : ℝ) (hq : 0 < q) : c.barLink K d M (-q) = singleLinkage (A q) (t q) :=
    consistency_barLink_eq K M c hv hq (hi q hq).1
  have eD (q : ℝ) (hq : 0 < q) : densityHC (tsupport f) f (-q) = components {x : tsupport f | q ≤ f x} := by
    simp [densityHC, extend, neg_lt_zero.mpr hq]
  have hmem (q : ℝ) (hq : q ∈ Ioc 0 Q) (x : M.carrier) :
      x ∈ A q ↔ q ≤ (kde K M.μ (s q) x).toReal / SlicingCurve.kernelVol K d (s q) := by
    have hvol := hpos q hq
    have hk : 0 < k q := hv.2.1 _ (hi q hq.1).1 2
    have he : kde K M.μ (s q) x ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (consistency_kde_bound K M.μ (s q) x)
    change ENNReal.ofReal (k q) ≤ _ ↔ _
    rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top he, ENNReal.toReal_ofReal hk.le, le_div_iff₀ hvol]
    have hq' : k q / SlicingCurve.kernelVol K d (s q) = q := (hi q hq.1).2
    rw [← (div_eq_iff hvol.ne').mp hq']
  have hA (q : ℝ) (hq : q ∈ Ioc 0 Q) (x : (P : Set (Euc d))) (hx : x ∈ A q) : q - ε / 4 < f x := by
    have he := (abs_lt.mp (happrox q hq x)).2
    change (kde K M.μ (s q) x).toReal / SlicingCurve.kernelVol K d (s q) - f x < ε / 4 at he
    linarith [(hmem q hq x).mp hx]
  have hbot : c.barLink K d M (-Q) ≤ bot _ := by
    rw [eA Q (hε.trans hQ)]
    rintro _ ⟨x, hx, rfl⟩
    exfalso
    let y : (P : Set (Euc d)) := x
    linarith [hA Q ⟨hε.trans hQ, le_rfl⟩ y hx, hb y]
  have monoC := consistency_barLink_mono K M c hv hm hi
  have htopC (ρ : ℝ) (hρ : 0 ≤ ρ) : c.barLink K d M ρ = top _ := by
    unfold SlicingCurve.barLink extend
    rw [ite_eq_right (show ρ ∉ Iio (0 : ℝ) from not_lt.mpr hρ),
      ite_eq_left (show ∃ p ∈ Iio (0 : ℝ), p < ρ from ⟨-1, by norm_num, by linarith⟩)]
  have htopD (ρ : ℝ) (hρ : 0 ≤ ρ) : densityHC (tsupport f) f ρ = top _ := by
    unfold densityHC extend
    rw [ite_eq_right (show ρ ∉ Iio (0 : ℝ) from not_lt.mpr hρ),
      ite_eq_left (show ∃ p ∈ Iio (0 : ℝ), p < ρ from ⟨-1, by norm_num, by linarith⟩)]
  dsimp only [InterleavedWrt, Interleaved]
  intro ρ
  constructor
  · by_cases hρ : 0 ≤ ρ + ε
    · rw [htopD _ hρ]
      exact consistency_comap_top _ _ _
    let q := -ρ
    have hq : ε < q := by dsimp [q]; linarith
    by_cases hqQ : Q < q
    · have h := (monoC (show ρ ≤ -Q by dsimp [q] at hqQ; linarith)).trans hbot
      rintro C ⟨U, hU, rfl, -⟩
      obtain ⟨V, hV, -⟩ := h U hU
      exact (notMem_empty V hV).elim
    have hq' : q ∈ Ioc 0 Q := ⟨hε.trans hq, le_of_not_gt hqQ⟩
    rw [show ρ = -q by simp [q], eA q hq'.1, show -q + ε = -(q - ε) by ring, eD _ (sub_pos.mpr hq)]
    exact (consistency_geometry f hP _ hr hq hε (ht q hq'.1) hδa (hu q hq') hclose hrδ
      (A q) univ (hA q hq') (fun _ _ => mem_univ _)).1
  · by_cases hρ : 0 ≤ ρ + ε
    · rw [htopC _ hρ]
      exact consistency_comap_top _ _ _
    let q := -ρ
    have hq : ε < q := by dsimp [q]; linarith
    by_cases hqQ : Q < q
    · rw [show ρ = -q by simp [q], eD q (hε.trans hq)]
      rintro C ⟨D, ⟨x, hx, rfl⟩, rfl, -⟩
      change q ≤ f x at hx
      exfalso
      linarith [hb x]
    have hq' : q - ε ∈ Ioc 0 Q := ⟨sub_pos.mpr hq, by linarith⟩
    have hqq : q ∈ Ioc 0 Q := ⟨hε.trans hq, le_of_not_gt hqQ⟩
    rw [show ρ = -q by simp [q], eD q hqq.1, show -q + ε = -(q - ε) by ring, eA _ hq'.1]
    exact (consistency_geometry f hP _ hr hq hε (ht q hqq.1) hδa (hu _ hq') hclose hrδ
      (A q) (A (q-ε)) (hA q hqq) (fun p hp => (hmem _ hq' p.1.1).mpr (by
        linarith [(abs_lt.mp (happrox _ hq' p.1.1)).1, (abs_lt.mp (hclose _ _ ((hrδ p).trans hδa))).1,
          show q ≤ f p.1.2 from hp]))).2

private theorem consistency_cutoff_nonempty (K : Kernel) {t : ℝ≥0} (ht : 0 < t) :
    ({u | K.toFun u ≤ t} : Set ℝ≥0).Nonempty := by
  by_contra h
  have hh : (∫⁻ _ : ℝ in Ici 0, (t : ℝ≥0∞)) ≤
      ∫⁻ r in Ici (0 : ℝ), (K.toFun r.toNNReal : ℝ≥0∞) := by
    apply lintegral_mono
    intro r
    exact ENNReal.coe_le_coe.mpr (le_of_not_ge fun hr => h ⟨r.toNNReal, hr⟩)
  rw [setLIntegral_const, Real.volume_Ici, ENNReal.mul_top (by exact_mod_cast ht.ne')] at hh
  exact (not_le_of_gt K.integral_lt_top) hh

private theorem consistency_cutoff_lt (K : Kernel) {t u : ℝ≥0} (ht : 0 < t) :
    u < K.inv t ↔ t < K.toFun u := by
  have hb : BddBelow {u | K.toFun u ≤ t} := ⟨0, fun _ _ => zero_le⟩
  have ht' : K.toFun (K.inv t) ≤ t := by
    apply le_of_tendsto ((K.rightCont (K.inv t)).mono Ioi_subset_Ici_self)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : sInf {v | K.toFun v ≤ t} < u := hu
    obtain ⟨v, hv, hvu⟩ := (csInf_lt_iff hb (consistency_cutoff_nonempty K ht)).mp hu'
    exact (K.anti hvu.le).trans hv
  constructor
  · intro h
    by_contra! hw
    exact (not_le_of_gt h) (csInf_le hb hw)
  · intro h
    by_contra! hw
    exact (not_le_of_gt h) ((K.anti hw).trans ht')

private theorem consistency_kde_layer {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (K : Kernel) (μ : Measure X) (s : ℝ) (hs : 0 < s) (x : X) :
    kde K μ s x = ∫⁻ r in Ioi (0 : ℝ), μ (Metric.ball x (s * K.inv r.toNNReal)) := by
  let F : X → ℝ := fun y => (K.toFun (dist x y / s).toNNReal : ℝ)
  have hF : Measurable F := measurable_coe_nnreal_real.comp
    (K.anti.measurable.comp (((continuous_const.dist continuous_id).div_const s).measurable.real_toNNReal))
  have heq : (fun y => (K.toFun (dist x y / s).toNNReal : ℝ≥0∞)) = fun y => ENNReal.ofReal (F y) := by
    funext y
    exact ENNReal.ofReal_coe_nnreal.symm
  rw [kde, heq, lintegral_eq_lintegral_meas_lt μ (ae_of_all μ (fun _ => NNReal.coe_nonneg _)) hF.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  congr 1
  ext y
  change r < F y ↔ dist y x < s * (K.inv r.toNNReal : ℝ)
  rw [dist_comm y x, mul_comm s, ← div_lt_iff₀ hs]
  simpa only [F, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr.le,
    Real.coe_toNNReal _ (div_nonneg dist_nonneg hs.le)] using
    (consistency_cutoff_lt K (u := (dist x y / s).toNNReal) (Real.toNNReal_pos.mpr hr)).symm

private theorem consistency_kde_dilate {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (K : Kernel) (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ s q : ℝ} (hδ : 0 < δ) (hP : levyProkhorovEDist μ ν < ENNReal.ofReal δ)
    (x : X) (hs : 0 < s) {c : ℝ≥0} (hc : 0 < c) (hcK : c < K.toFun 0)
    (hq : s + δ / (K.inv c : ℝ) ≤ q) :
    kde K μ s x ≤ kde K ν q x + ENNReal.ofReal ((K.toFun 0 : ℝ) - c + c * δ) := by
  have hi : 0 < (K.inv c : ℝ) := (consistency_cutoff_lt K hc).mpr hcK
  have hstep : 0 ≤ δ / (K.inv c : ℝ) := div_nonneg hδ.le hi.le
  have hq' : 0 < q := by linarith
  let L : ℝ → ℝ≥0∞ := fun r => ν (Metric.ball x (q * K.inv r.toNNReal))
  let B : ℝ := K.toFun 0
  let A := Ioc (0 : ℝ) (c : ℝ)
  let T := Ioo (c : ℝ) B
  have hc' : 0 < (c : ℝ) := hc
  have hcB : (c : ℝ) < B := hcK
  have hanti : AntitoneOn K.inv (Ioi 0) := fun a ha b hb hab =>
    csInf_le_csInf ⟨0, fun _ _ => zero_le⟩ (consistency_cutoff_nonempty K ha) (fun u hu => hu.trans hab)
  rw [consistency_kde_layer K μ s hs x, consistency_kde_layer K ν q hq' x]
  have hl : (∫⁻ r in A, L r) ≤ ∫⁻ r in Ioi 0, L r :=
    lintegral_mono' (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl
  calc
    _ ≤ ∫⁻ r in Ioi (0 : ℝ), A.indicator (fun r => L r + ENNReal.ofReal δ) r +
          T.indicator (fun _ => (1 : ℝ≥0∞)) r := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      by_cases hrc : r ≤ (c : ℝ)
      · have hu : (K.inv c : ℝ) ≤ (K.inv r.toNNReal : ℝ) := hanti (Real.toNNReal_pos.mpr hr) hc
          (Real.toNNReal_le_iff_le_coe.mpr hrc)
        have hrad : s * (K.inv r.toNNReal : ℝ) + δ ≤ q * (K.inv r.toNNReal : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hu hstep
          rw [div_mul_cancel₀ _ hi.ne'] at hm
          have hm' := mul_le_mul_of_nonneg_right hq (K.inv r.toNNReal).2
          rw [add_mul] at hm'
          exact (add_le_add le_rfl hm).trans hm'
        have h := left_measure_le_of_levyProkhorovEDist_lt hP
          (B := Metric.ball x (s * K.inv r.toNNReal)) Metric.isOpen_ball.measurableSet
        rw [ENNReal.toReal_ofReal hδ.le] at h
        rw [indicator_of_mem (show r ∈ A from ⟨hr, hrc⟩)]
        refine h.trans ((add_le_add_left (measure_mono ?_) _).trans le_self_add)
        intro y hy
        have hh : dist y x < δ + s * (K.inv r.toNNReal : ℝ) := Metric.thickening_ball x δ _ hy
        rw [add_comm] at hh
        exact Metric.mem_ball.mpr (hh.trans_le hrad)
      · by_cases hrB : r < B
        · rw [indicator_of_mem (show r ∈ T from ⟨lt_of_not_ge hrc, hrB⟩)]
          exact prob_le_one.trans le_add_self
        · have hv : K.toFun 0 ≤ r.toNNReal :=
            (Real.le_toNNReal_iff_coe_le' (hc.trans hcK)).mpr (le_of_not_gt hrB)
          have hh : K.inv r.toNNReal = 0 :=
            le_antisymm (csInf_le ⟨0, fun _ _ => zero_le⟩ hv) zero_le
          simp [hh]
    _ = (∫⁻ r in A, L r) + ENNReal.ofReal (B - c + c * δ) := by
      rw [lintegral_add_right _ (measurable_const.indicator (measurableSet_Ioo : MeasurableSet T)),
        lintegral_indicator (measurableSet_Ioc : MeasurableSet A),
        lintegral_indicator (measurableSet_Ioo : MeasurableSet T), Measure.restrict_restrict measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioc_subset_Ioi_self,
        inter_eq_left.mpr (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hc'.le)), setLIntegral_const,
        one_mul, Real.volume_Ioo, lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc,
        sub_zero, ← ENNReal.ofReal_mul hδ.le, mul_comm δ, add_assoc,
        ← ENNReal.ofReal_add (mul_nonneg hc'.le hδ.le) (sub_nonneg.mpr hcB.le), add_comm ((c : ℝ) * δ)]
    _ ≤ _ := add_le_add_left hl _

private theorem consistency_support_sample {d : ℕ} (f : Euc d → ℝ) (hf : IsDensity f)
    {Ω : Type} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (ξ : ℕ → Ω → Euc d) (hξ : IsIIDSample ℙ ξ (densityMeasure f)) :
    ∃ (ν : Measure (tsupport f)) (_ : IsProbabilityMeasure ν) (_ : ν.IsOpenPosMeasure)
      (ζ : ℕ → Ω → tsupport f),
      IsIIDSample ℙ ζ ν ∧ ν.map Subtype.val = densityMeasure f ∧
      ∀ᵐ ω ∂ℙ, ∀ i, (ζ i ω : Euc d) = ξ i ω := by
  have := consistency_density_prob f hf
  have hS := consistency_density_support f hf
  have hmem : ∀ᵐ x ∂densityMeasure f, x ∈ tsupport f := by
    rw [← hS]
    exact Measure.support_mem_ae
  obtain ⟨z, hz⟩ := hmem.exists
  let S := tsupport f
  let g (x : Euc d) : Euc d := S.piecewise id (fun _ => z) x
  have hg : Measurable g := measurable_id.piecewise hf.2.1.isClosed.measurableSet measurable_const
  have hgS : ∀ x, g x ∈ S := fun x => by
    by_cases hx : x ∈ S <;> simp [g, Set.piecewise, hx, hz, S] at *
  let ι (x : Euc d) : S := ⟨g x, hgS x⟩
  have hι : Measurable ι := hg.subtype_mk
  let ν := (densityMeasure f).map ι
  have hν : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure ((densityMeasure f).map ι))
  have he : ν.map (Subtype.val : S → Euc d) = densityMeasure f := by
    dsimp only [ν]
    rw [Measure.map_map measurable_subtype_coe hι]
    calc
      _ = (densityMeasure f).map id := Measure.map_congr (hmem.mono fun x hx => by
        change g x = x
        simp [g, S, hx, Set.piecewise])
      _ = _ := Measure.map_id
  have hopen : ν.IsOpenPosMeasure := by
    constructor
    intro U hU hn
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨x, hx⟩ := hn
    rw [← Measure.map_apply measurable_subtype_coe hV.measurableSet, he]
    have hxS : (x : Euc d) ∈ (densityMeasure f).support := hS.symm ▸ x.2
    exact ((Measure.mem_support_iff_forall (x : Euc d)).mp hxS V (hV.mem_nhds hx)).ne'
  refine ⟨ν, hν, hopen, fun i => ι ∘ ξ i, ⟨fun i => hι.comp (hξ.1 i),
    hξ.2.1.comp (fun _ => ι) (fun _ => hι), fun i => ?_⟩, he, ?_⟩
  · rw [← Measure.map_map hι (hξ.1 i), hξ.2.2 i]
  · rw [ae_all_iff]
    intro i
    have hh : ∀ᵐ ω ∂ℙ, ξ i ω ∈ tsupport f := by
      apply (ae_map_iff (hξ.1 i).aemeasurable hf.2.1.isClosed.measurableSet).mp
      rwa [hξ.2.2 i]
    filter_upwards [hh] with ω hw
    change g (ξ i ω) = ξ i ω
    simp [g, Set.piecewise, S, hw]

private theorem consistency_empirical_prob {X Ω : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (ξ : ℕ → Ω → X) (ω : Ω) {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (empirical ξ n ω) := by
  constructor
  rw [empirical_apply_eq]
  simp only [indicator_of_mem (mem_univ _), Pi.one_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)

private theorem consistency_kde_ambient {d : ℕ} {S : Set (Euc d)} (K : Kernel)
    (ν : Measure S) (s : ℝ) (x : S) : kde K ν s x = kde K (ν.map Subtype.val) s (x : Euc d) := by
  have hm : Measurable (fun y : Euc d => (K.toFun (dist (x : Euc d) y / s).toNNReal : ℝ≥0∞)) :=
    (K.anti.measurable.comp (((continuous_const.dist continuous_id).div_const s).measurable.real_toNNReal)).coe_nnreal_ennreal
  exact (lintegral_map hm measurable_subtype_coe).symm

private theorem consistency_sample_kde {d : ℕ} {S : Set (Euc d)} {Ω : Type} (K : Kernel)
    (ξ : ℕ → Ω → Euc d) (ζ : ℕ → Ω → S) (n : ℕ) (ω : Ω)
    (hinj : Function.Injective (fun i => ξ i ω)) (he : ∀ i, (ζ i ω : Euc d) = ξ i ω)
    (hne : (sampleSet ξ n ω).Nonempty) (s : ℝ) (x : (sampleSet ξ n ω : Set (Euc d))) (hx : (x : Euc d) ∈ S) :
    kde K (finsetMPS (sampleSet ξ n ω) hne).μ s x = kde K (empirical ζ n ω) s ⟨x, hx⟩ := by
  let P := (sampleSet ξ n ω : Set (Euc d))
  let h (i : Fin n) : P := ⟨ξ i ω, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hh : Function.Bijective h := ⟨fun i j hij => Fin.ext (hinj (congrArg Subtype.val hij)),
    fun x => by obtain ⟨i, -, hi⟩ := Finset.mem_image.mp x.2; exact ⟨i, Subtype.ext hi⟩⟩
  let e := Equiv.ofBijective h hh
  have ec : Fintype.card P = n := (Fintype.card_congr e.symm).trans (Fintype.card_fin n)
  unfold kde
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  change (∫⁻ y : P, (K.toFun (dist x y / s).toNNReal : ℝ≥0∞) ∂ProbabilityTheory.uniformOn univ) = _
  have hunif : ProbabilityTheory.uniformOn (univ : Set P) = (Fintype.card P : ℝ≥0∞)⁻¹ • Measure.count := by
    ext U hU
    rw [ProbabilityTheory.uniformOn_univ, smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
  rw [hunif, lintegral_smul_measure, lintegral_count, tsum_fintype, ec,
    empirical, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac, smul_eq_mul]
  congr 1
  apply Fintype.sum_equiv e.symm
  intro y
  change (K.toFun (dist (x : Euc d) (y : Euc d) / s).toNNReal : ℝ≥0∞) =
    K.toFun (dist (x : Euc d) (ζ (e.symm y) ω : Euc d) / s).toNNReal
  rw [he]
  have hh' := congrArg Subtype.val (e.apply_symm_apply y)
  change ξ (e.symm y) ω = (y : Euc d) at hh'
  rw [hh']

private theorem consistency_empirical_approx {d : ℕ} (K : Kernel)
    (hK : ∫⁻ x : Euc d, (K.toFun (‖x‖).toNNReal : ℝ≥0∞) ≠ ∞)
    (f : Euc d → ℝ) (hf : IsDensity f) {ε : ℝ} (hε : 0 < ε) :
    ∃ b > 0, ∀ m > 0, ∃ δ > 0, ∀ (ν μ : Measure (tsupport f))
      [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
      ν.map Subtype.val = densityMeasure f → levyProkhorovEDist μ ν < ENNReal.ofReal δ →
      ∀ s, m ≤ s → s < b → ∀ x : tsupport f,
        |(kde K μ s x).toReal / SlicingCurve.kernelVol K d s - f x| < ε / 4 := by
  let e := ε / 64
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨b, hb, h96⟩ := lemma96 K hK f hf e he
  obtain ⟨M₀, hM₀⟩ := hf.2.1.exists_bound_of_continuous hf.1
  let M := max M₀ 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hbound (x : Euc d) : |f x| ≤ M := (hM₀ x).trans (le_max_left _ _)
  let κ := min 1 (e / M)
  have hκ : 0 < κ := lt_min zero_lt_one (div_pos he hM)
  obtain ⟨τ, hτ, hpow⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun u : ℝ => u ^ d) 1 from (continuous_id.pow d).continuousAt) κ hκ
  let η := min (1 / 4 : ℝ) (τ / 2)
  have hη : 0 < η := lt_min (by norm_num) (half_pos hτ)
  have hη₂ : η ≤ 1 / 4 := min_le_left _ _
  have hητ : η < τ := (min_le_right _ _).trans_lt (by linarith)
  have hpow' (u : ℝ) (hu : |u - 1| ≤ η) : |u ^ d - 1| < κ := by
    have h := hpow (x := u) (show dist u 1 < τ by rw [Real.dist_eq]; exact hu.trans_lt hητ)
    simpa only [Real.dist_eq, one_pow] using h
  refine ⟨b / 2, half_pos hb, fun m hm => ?_⟩
  let C : ℝ := ∫ x : Euc d, (K.toFun (‖x‖).toNNReal : ℝ)
  have hC : 0 < C := (kernel_euclidean_integrable_pos K hK).2
  let v := m ^ d * C
  have hv : 0 < v := mul_pos (pow_pos hm _) hC
  let B : ℝ := K.toFun 0
  have hB : 0 < B := by
    obtain ⟨r, _, hKr⟩ := kernel_pos_radius K
    exact NNReal.coe_pos.mpr (hKr.trans_le (K.anti (zero_le : 0 ≤ r.toNNReal)))
  let w := min (B / 2) (v * e / 2)
  have hw : 0 < w := lt_min (half_pos hB) (half_pos (mul_pos hv he))
  have hwB : w ≤ B / 2 := min_le_left _ _
  have hwe : w ≤ v * e / 2 := min_le_right _ _
  let c : ℝ≥0 := (B - w).toNNReal
  have hcEq : (c : ℝ) = B - w := Real.coe_toNNReal _ (by linarith)
  have hc : 0 < c := NNReal.coe_pos.mp (by rw [hcEq]; linarith)
  have hcB : c < K.toFun 0 := NNReal.coe_lt_coe.mp (by change (c : ℝ) < B; rw [hcEq]; linarith)
  let R : ℝ := K.inv c
  have hR : 0 < R := (consistency_cutoff_lt K hc).mpr hcB
  let δ := min (η * m * R) (v * e / (2 * B))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδs : δ / R ≤ η * m := (div_le_iff₀ hR).mpr (min_le_left _ _)
  have hδe : B * δ ≤ v * e / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * B by positivity)).mp (min_le_right (η * m * R) (v * e / (2 * B)))
    nlinarith
  let E := B - (c : ℝ) + c * δ
  have hE0 : 0 ≤ E := add_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hcB.le))
    (mul_nonneg (NNReal.coe_nonneg _) hδ.le)
  have hE : E ≤ v * e := by
    have h : (c : ℝ) * δ ≤ B * δ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hcB.le) hδ.le
    change B - (c : ℝ) + c * δ ≤ _
    rw [show B - (c : ℝ) = w by rw [hcEq]; ring]
    linarith
  refine ⟨δ, hδ, fun ν μ _ _ hν hP s hs hsb x => ?_⟩
  have hs0 := hm.trans_le hs
  let V := SlicingCurve.kernelVol K d s
  have hV : v ≤ V := by
    rw [show V = s ^ d * C from consistency_kernelVol K hs0]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hs _) hC.le
  have hV0 := hv.trans_le hV
  have hEV : E / V ≤ e := (div_le_iff₀ hV0).mpr (by
    rw [mul_comm e V]
    exact hE.trans (mul_le_mul_of_nonneg_right hV he.le))
  have hpop (u : ℝ) (hu : |u - 1| ≤ η) : |(kde K ν (s * u) x).toReal / V - f x| ≤ 3 * e := by
    have huu := abs_le.mp hu
    have hu0 : 0 < u := by linarith
    have hs' : 0 < s * u := mul_pos hs0 hu0
    have hsb' : s * u < b := calc
      _ ≤ s * 2 := mul_le_mul_of_nonneg_left (by linarith) hs0.le
      _ < b := by linarith
    let F := (kde K ν (s * u) x).toReal / SlicingCurve.kernelVol K d (s * u)
    have hF : |F - f x| < e := by
      dsimp [F]
      rw [consistency_kde_ambient, hν]
      exact h96 _ hs' hsb' x x.2
    have hEq : (kde K ν (s * u) x).toReal / V = u ^ d * F := by
      dsimp [V, F]
      rw [consistency_kernelVol K hs0, consistency_kernelVol K hs', mul_pow]
      change _ / (s ^ d * C) = u ^ d * (_ / (s ^ d * u ^ d * C))
      field_simp [hs0.ne', hu0.ne', hC.ne']
    rw [hEq, show u ^ d * F - f x = u ^ d * (F - f x) + (u ^ d - 1) * f x by ring]
    have hu' := hpow' _ hu
    have hu2 : |u ^ d| ≤ 2 := by
      rw [abs_of_nonneg (pow_nonneg hu0.le _)]
      linarith [(abs_lt.mp hu').2, min_le_left (1 : ℝ) (e / M)]
    have hκe : |u ^ d - 1| ≤ e / M := hu'.le.trans (min_le_right _ _)
    calc
      _ ≤ |u ^ d * (F - f x)| + |(u ^ d - 1) * f x| := abs_add_le ..
      _ ≤ 2 * e + (e / M) * M := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul hu2 hF.le (abs_nonneg _) (by norm_num))
          (mul_le_mul hκe (hbound x) (abs_nonneg _) (div_nonneg he.le hM.le))
      _ = _ := by field_simp [hM.ne']; ring
  have hstep := hδs.trans (mul_le_mul_of_nonneg_left hs hη.le)
  rw [mul_comm η s] at hstep
  have hsminus : 0 < s * (1 - η) := mul_pos hs0 (by linarith)
  have hplus := consistency_kde_dilate K μ ν hδ hP x hs0 hc hcB
    (show s + δ / R ≤ s * (1 + η) by rw [mul_add, mul_one]; linarith)
  have hminus := consistency_kde_dilate K ν μ hδ ((levyProkhorovEDist_comm μ ν) ▸ hP) x hsminus hc hcB
    (show s * (1 - η) + δ / R ≤ s by rw [mul_sub, mul_one]; linarith)
  have hfinite (ν' : Measure (tsupport f)) [IsProbabilityMeasure ν'] (a : ℝ) : kde K ν' a x ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (consistency_kde_bound K ν' a x)
  have hreal {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) (h : a ≤ b + ENNReal.ofReal E) :
      a.toReal / V ≤ b.toReal / V + E / V := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hV0.le
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb, ENNReal.ofReal_ne_top⟩) h
    rwa [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hE0] at hh
  have hp := hreal (hfinite μ s) (hfinite ν _) hplus
  have hn := hreal (hfinite ν _) (hfinite μ s) hminus
  have hp' := (abs_le.mp (hpop (1 + η) (by rw [add_sub_cancel_left, abs_of_pos hη]))).2
  have hn' := (abs_le.mp (hpop (1 - η) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη]))).1
  apply abs_lt.mpr
  constructor <;> dsimp [e] at * <;> linarith

private theorem consistency_diagonal {Θ : Type} {d : ℕ} (μ : Measure (Euc d))
    [IsProbabilityMeasure μ] (Good : Θ → ℝ → Finset (Euc d) → Prop)
    (hm : ∀ θ P, Monotone (fun ε => Good θ ε P))
    (hgood : ∀ ε > 0, ∃ θ, Tendsto (fun n => (Measure.infinitePi (fun _ : ℕ => μ))
      {ω | ¬Good θ ε (sampleSet (fun i (ω : ℕ → Euc d) => ω i) n ω)}) atTop (𝓝 0)) :
    ∃ θ : ℕ → Θ, ∀ ε > 0, ∀ (Ω : Type) [MeasurableSpace Ω] (ℙ : Measure Ω)
      [IsProbabilityMeasure ℙ] (ξ : ℕ → Ω → Euc d), IsIIDSample ℙ ξ μ →
      Tendsto (fun n => ℙ {ω | Good (θ n) ε (sampleSet ξ n ω)}) atTop (𝓝 1) := by
  let a (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have ha (m : ℕ) : 0 < a m := by dsimp [a]; positivity
  have hat : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose θ hθ using fun m => hgood (a m) (ha m)
  let b (m : ℕ) := ENNReal.ofReal (a m)
  have hbt : Tendsto b atTop (𝓝 0) := by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hat
  choose N hN using fun m => ENNReal.tendsto_atTop_zero.mp (hθ m) (b m) (ENNReal.ofReal_pos.mpr (ha m))
  let j (n : ℕ) := Nat.findGreatest (fun m => N m ≤ n) n
  have hj : Tendsto j atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (max m (N m))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  have hNj : ∀ᶠ n in atTop, N (j n) ≤ n := by
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact Nat.findGreatest_spec (P := fun m => N m ≤ n) (m := 0) (Nat.zero_le n) hn
  refine ⟨θ ∘ j, fun ε hε Ω _ ℙ _ ξ hξ => ?_⟩
  let X (ω : Ω) (i : ℕ) := ξ i ω
  have hX : Measurable X := Measurable.of_eval hξ.1
  have hmap : ℙ.map X = Measure.infinitePi (fun _ : ℕ => μ) := by
    have h := hξ.2.1.map_fun_eq_infinitePi_map hξ.1
    simpa only [hξ.2.2] using h
  have hbound : ∀ᶠ n in atTop, ℙ {ω | ¬Good (θ (j n)) ε (sampleSet ξ n ω)} ≤ b (j n) := by
    filter_upwards [hNj, (tendsto_order.mp (hat.comp hj)).2 ε hε] with n hn he
    let Bad : Set (ℕ → Euc d) := {w | ¬Good (θ (j n)) (a (j n))
      (sampleSet (fun i (w : ℕ → Euc d) => w i) n w)}
    have hsub : {ω | ¬Good (θ (j n)) ε (sampleSet ξ n ω)} ⊆ X ⁻¹' Bad := by
      intro ω hω
      exact fun h => hω (hm _ _ he.le h)
    refine (measure_mono hsub).trans ((Measure.le_map_apply hX.aemeasurable Bad).trans ?_)
    rw [hmap]
    exact hN _ _ hn
  apply tendsto_order.mpr
  constructor
  · intro β hβ
    have hβ' : β.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal (hβ.trans ENNReal.one_lt_top).ne ENNReal.one_ne_top).mpr hβ
    have hδ : 0 < 1 - β.toReal := sub_pos.mpr hβ'
    filter_upwards [hbound, (tendsto_order.mp (hbt.comp hj)).2 _ (ENNReal.ofReal_pos.mpr hδ)] with n hn hn'
    let U : Set Ω := {ω | Good (θ (j n)) ε (sampleSet ξ n ω)}
    have hle : 1 ≤ ℙ U + ℙ Uᶜ := by
      have h := measure_union_le (μ := ℙ) U Uᶜ
      rwa [union_compl_self, measure_univ] at h
    have hD : ℙ Uᶜ < ENNReal.ofReal (1 - β.toReal) := hn.trans_lt hn'
    apply (ENNReal.toReal_lt_toReal (hβ.trans ENNReal.one_lt_top).ne (measure_ne_top _ _)).mp
    have hle' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hle'
    have hD' := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hD
    rw [ENNReal.toReal_ofReal hδ.le] at hD'
    change β.toReal < (ℙ U).toReal
    linarith
  · exact fun β hβ => Eventually.of_forall fun _ => prob_le_one.trans_lt hβ

private theorem consistency_gamma_nonempty {Θ : Type} (K : Kernel) {d : ℕ}
    (Γ : Θ → SlicingCurve) (θ : Θ) (P : Finset (Euc d)) (hP : P.Nonempty) :
    gammaAlg K d Γ θ P = (Γ θ).barLink K d (finsetMPS P hP) := by
  exact dite_eq_left hP

private theorem consistency_gamma_empty {Θ : Type} (K : Kernel) {d : ℕ}
    (Γ : Θ → SlicingCurve) (θ : Θ) (P : Finset (Euc d)) (hP : ¬P.Nonempty) :
    gammaAlg K d Γ θ P = fun _ => Clustering.bot (P : Set (Euc d)) := by
  exact dite_eq_right hP

/-- Theorem 108. For an admissible family of slicing curves and any kernel, `γ̄-link` is
CI-consistent with respect to every continuous, compactly supported density.

**Gap (missing hypothesis).** The proof normalizes by `v_s` through Lemma 96, so it needs the
hypothesis `hK` of `lemma96`. Theorem 58 is an instance with the uniform kernel.

**Gap (missing hypothesis).** In dimension `0` the statement fails:
See `theorem108_dim0_counterexample`.

**Change.** Requires positive dimension and a finite Euclidean kernel integral in that dimension. -/
theorem theorem108 {Θ : Type} (K : Kernel) (d : ℕ) (hd : 0 < d)
    (hK : ∫⁻ x : Euc d, (K.toFun (‖x‖).toNNReal : ℝ≥0∞) ≠ ∞) (Γ : Θ → SlicingCurve)
    (hΓ : IsAdmissible Γ) (f : Euc d → ℝ) (hf : IsDensity f) :
    CIConsistent (gammaAlg K d Γ) f := by
  have := consistency_density_prob f hf
  let Good (θ : Θ) (ε : ℝ) (P : Finset (Euc d)) := InterleavedWrt (gammaAlg K d Γ θ P)
    (densityHC (tsupport f) f) (closestCorr (P : Set (Euc d)) (tsupport f)) ε
  apply consistency_diagonal (densityMeasure f) Good
  · intro θ P a b hab hgood ρ
    have hmono : Monotone (gammaAlg K d Γ θ P) := by
      by_cases hP : P.Nonempty
      · rw [consistency_gamma_nonempty K Γ θ P hP]
        obtain ⟨hv, hc, _⟩ := hΓ.1 θ
        obtain ⟨hm, hi⟩ := consistency_phiInv hd K hK (Γ θ) hv hc
        exact consistency_barLink_mono K (finsetMPS P hP) (Γ θ) hv hm hi
      · rw [consistency_gamma_empty K Γ θ P hP]
        exact monotone_const
    have hρ : ρ + a ≤ ρ + b := add_le_add_right hab ρ
    exact ⟨(hgood ρ).1.trans (consistency_comap_mono _ (consistency_density_mono _ _ hρ)),
      (hgood ρ).2.trans (consistency_comap_mono _ (hmono hρ))⟩
  intro ε hε
  obtain ⟨b, hb, happrox⟩ := consistency_empirical_approx K hK f hf hε
  obtain ⟨a, ha, hclose⟩ := Metric.uniformContinuous_iff.mp
    (hf.2.1.uniformContinuous_of_continuous hf.1) (ε / 4) (by positivity)
  obtain ⟨θ, hθ⟩ := hΓ.2 (min a b) (lt_min ha hb)
  refine ⟨θ, ?_⟩
  let c := Γ θ
  obtain ⟨hv, hc, _⟩ := hΓ.1 θ
  obtain ⟨hm, hi⟩ := consistency_phiInv hd K hK c hv hc
  obtain ⟨F, hF⟩ := hf.2.1.exists_bound_of_continuous hf.1
  let Q := max F 0 + ε + 1
  have hQ : ε < Q := by dsimp [Q]; linarith [le_max_right F 0]
  have hF' (x : Euc d) : f x < Q - ε := by
    have h := (le_abs_self (f x)).trans (hF x)
    dsimp [Q]
    linarith [le_max_left F 0]
  let s (q : ℝ) := c.γ (c.phiInv K d q) 0
  let t (q : ℝ) := c.γ (c.phiInv K d q) 1
  have hQt := hi Q (hε.trans hQ)
  have hmin (q : ℝ) (hq : q ∈ Ioc 0 Q) : s Q ≤ s q ∧ t Q ≤ t q := by
    have hdom := hi q hq.1
    have hle : c.phiInv K d q ≤ c.phiInv K d Q := by
      by_contra! hh
      have hh' := hm hQt.1 hdom.1 hh
      rw [hQt.2, hdom.2] at hh'
      exact (not_lt_of_ge hq.2) hh'
    obtain ⟨hs, ht, _⟩ := hv.2.2.1 _ hdom.1 _ hQt.1 hle
    exact ⟨hs, ht⟩
  obtain ⟨δ₀, hδ₀, hδapprox⟩ := happrox (s Q) (hv.2.1 _ hQt.1 0)
  let δ := min (min δ₀ (a / 2)) (t Q / 4)
  have ht0 : 0 < t Q := hv.2.1 _ hQt.1 1
  have hδ : 0 < δ := lt_min (lt_min hδ₀ (half_pos ha)) (by positivity)
  let ℙ := Measure.infinitePi (fun _ : ℕ => densityMeasure f)
  let ξ (i : ℕ) (ω : ℕ → Euc d) := ω i
  have hξ : IsIIDSample ℙ ξ (densityMeasure f) := ⟨fun i => measurable_pi_apply i,
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ : ℕ => (id : Euc d → Euc d)) (fun _ => measurable_id),
    fun i => Measure.infinitePi_map_eval _ i⟩
  obtain ⟨ν, hν, hopen, ζ, hζ, hmap, hae⟩ := consistency_support_sample f hf ℙ ξ hξ
  have hinj := consistency_iid_injective hd f ℙ ξ hξ
  let M : MPS := ⟨tsupport f, ν⟩
  have : CompactSpace M.carrier := isCompact_iff_compactSpace.mp hf.2.1
  have : M.μ.IsOpenPosMeasure := hopen
  have hlim := lemma107 M ℙ ζ hζ (δ / 2) (half_pos hδ)
  apply ENNReal.tendsto_atTop_zero.mpr
  intro u hu
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hlim u hu
  refine ⟨max N 1, fun n hn => (measure_mono_ae ?_).trans (hN n ((le_max_left _ _).trans hn))⟩
  filter_upwards [hae, hinj] with ω hω hiω
  change (¬Good θ ε (sampleSet ξ n ω)) →
    ENNReal.ofReal (δ / 2) < max (levyProkhorovEDist (empirical ζ n ω) ν)
      (Metric.hausdorffEDist (Set.range fun i : Fin n => ζ i ω) univ)
  intro hbad
  by_contra! hg
  apply hbad
  have hn0 : 0 < n := (le_max_right N 1).trans hn
  let P := sampleSet ξ n ω
  have hne : P.Nonempty := ⟨ξ 0 ω, Finset.mem_image.mpr ⟨⟨0, hn0⟩, Finset.mem_univ _, rfl⟩⟩
  have hsub : (P : Set (Euc d)) ⊆ tsupport f := by
    intro x hx
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx
    exact hi ▸ hω i ▸ (ζ i ω).2
  have haes : ∀ y ∈ tsupport f, ∃ x ∈ (P : Set (Euc d)), dist x y < δ := by
    intro y hy
    have hH : Metric.hausdorffEDist (Set.range fun i : Fin n => ζ i ω) univ < ENNReal.ofReal δ :=
      ((le_max_right _ _).trans hg).trans_lt (ENNReal.ofReal_lt_ofReal_iff hδ |>.mpr (by linarith))
    rw [Metric.hausdorffEDist_comm] at hH
    obtain ⟨z, ⟨i, rfl⟩, hz⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt (mem_univ (⟨y, hy⟩ : tsupport f)) hH
    rw [edist_dist] at hz
    have hz' := (ENNReal.ofReal_lt_ofReal_iff hδ).mp hz
    refine ⟨ξ i ω, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    change dist y (ζ i ω : Euc d) < δ at hz'
    rwa [dist_comm, ← hω i]
  have hnS : (tsupport f).Nonempty := (Finset.coe_nonempty.mpr hne).mono hsub
  obtain ⟨hR, hRδ⟩ := consistency_closest P.finite_toSet.isCompact hf.2.1
    (Finset.coe_nonempty.mpr hne) hnS hsub hδ haes
  have hδa : δ < a := (min_le_left _ _).trans_lt ((min_le_right δ₀ (a / 2)).trans_lt (by linarith))
  have htδ : 3 * δ < t Q := by
    have h : δ ≤ t Q / 4 := min_le_right _ _
    linarith
  have hLP : levyProkhorovEDist (empirical ζ n ω) ν < ENNReal.ofReal δ₀ := by
    have h := (le_max_left _ _).trans hg
    refine h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ₀).mpr ?_)
    have h' : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have := consistency_empirical_prob ζ ω hn0
  change Good θ ε P
  change InterleavedWrt (gammaAlg K d Γ θ P) (densityHC (tsupport f) f)
    (closestCorr (P : Set (Euc d)) (tsupport f)) ε
  rw [consistency_gamma_nonempty K Γ θ P hne]
  apply consistency_good hne hsub hv hm hi hε hδa hQ
    (fun z w hw => by simpa only [Real.dist_eq] using hclose hw) hF' hR hRδ
    (fun q hq => ((hθ _ (hi q hq).1).2).trans_le (min_le_left _ _))
    (fun q hq => htδ.trans_le (hmin q hq).2)
  · intro q hq
    have hs := hv.2.1 _ (hi q hq.1).1 0
    rw [consistency_kernelVol K hs]
    exact mul_pos (pow_pos hs _) (kernel_euclidean_integrable_pos K hK).2
  · intro q hq x
    rw [consistency_sample_kde K ξ ζ n ω hiω hω hne _ x (hsub x.2)]
    exact hδapprox ν (empirical ζ n ω) hmap hLP (s q) (hmin q hq).1
      (((hθ _ (hi q hq.1).1).1).trans_le (min_le_right _ _)) _
/-- Theorem 58. `λ̄-link` with parameters `{λ^{x,y}_con}` is CI-consistent with respect to every
continuous, compactly supported density.

Stated after Theorem 108, which its proof uses.

**Gap (missing hypothesis).** In dimension `0` the statement fails:
See `theorem58_dim0_counterexample`.

**Change.** Requires positive dimension. -/
theorem theorem58 (d : ℕ) (hd : 0 < d) (f : Euc d → ℝ) (hf : IsDensity f) :
    CIConsistent (gammaAlg Kernel.uniform d
      (fun θ : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} => lamConCurve θ.1.1 θ.1.2)) f := by
  obtain ⟨θ, hθ⟩ := theorem108 Kernel.uniform d hd (uniform_euclidean_finite d)
    (fun x : {x : ℝ // 0 < x} => lamConCurve x 1) dim0_lam1_admissible f hf
  exact ⟨fun n => ⟨((θ n).1, 1), (θ n).2, zero_lt_one⟩, hθ⟩

end P2005_09048
