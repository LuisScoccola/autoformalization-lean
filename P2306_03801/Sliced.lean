import P2306_03801.PointMeasures

/-!
# 2306.03801, Section 3.2.2 and Appendix A.8: sliced Wasserstein kernel
-/

open MeasureTheory
open scoped Classical BigOperators NNReal ENNReal InnerProductSpace

noncomputable section

namespace P2306_03801

variable {n : ℕ}

private theorem finite_quantile (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    ∃ q : ℝ → ℝ, Measurable q ∧
      ∀ u ∈ Set.Ioo 0 (ρ.real Set.univ), ∀ t, q u ≤ t ↔ u ≤ ρ.real (Set.Iic t) := by
  by_cases hρ : ρ = 0
  · exact ⟨fun _ => 0, measurable_const, by simp [hρ]⟩
  let M := ρ Set.univ
  have hM : M ≠ 0 := by simpa [M, Measure.measure_univ_eq_zero] using hρ
  have hMtop : M ≠ ⊤ := measure_ne_top _ _
  let η := M⁻¹ • ρ
  let : IsProbabilityMeasure η := ⟨by
    change M⁻¹ * M = 1
    exact ENNReal.inv_mul_cancel hM hMtop⟩
  let F := fun t : ℝ => M.toReal * ProbabilityTheory.cdf η t
  have hF (t : ℝ) : F t = ρ.real (Set.Iic t) := by
    change M.toReal * ProbabilityTheory.cdf η t = _
    rw [show ProbabilityTheory.cdf η t = (M⁻¹ * ρ (Set.Iic t)).toReal by
      rw [ProbabilityTheory.cdf_eq_real, measureReal_def]; rfl]
    rw [← ENNReal.toReal_mul, ← mul_assoc, ENNReal.mul_inv_cancel hM hMtop, one_mul, measureReal_def]
  have hbot : Filter.Tendsto F Filter.atBot (nhds 0) := by
    simpa [F] using (ProbabilityTheory.tendsto_cdf_atBot η).const_mul M.toReal
  have htop : Filter.Tendsto F Filter.atTop (nhds M.toReal) := by
    simpa [F] using (ProbabilityTheory.tendsto_cdf_atTop η).const_mul M.toReal
  have hmono : Monotone F := fun _ _ ht =>
    mul_le_mul_of_nonneg_left (ProbabilityTheory.monotone_cdf η ht) ENNReal.toReal_nonneg
  let S := fun u : ℝ => {t : ℝ | u ≤ F t}
  let I := Set.Ioo 0 M.toReal
  let q := fun u : ℝ => if u ∈ I then sInf (S u) else 0
  have hq {u : ℝ} (hu : u ∈ I) (t : ℝ) : q u ≤ t ↔ u ≤ F t := by
    have hn : (S u).Nonempty := by
      obtain ⟨x, hx⟩ := (htop.eventually (Ioi_mem_nhds hu.2)).exists
      exact ⟨x, hx.le⟩
    have hb : BddBelow (S u) := by
      obtain ⟨x, hx⟩ := (hbot.eventually (Iio_mem_nhds hu.1)).exists
      refine ⟨x, fun y hy => le_of_not_gt fun hyx => ?_⟩
      exact hx.not_ge ((show u ≤ F y from hy).trans (hmono hyx.le))
    rw [show q u = sInf (S u) from ite_eq_left hu]
    refine ⟨fun ht => ?_, fun ht => csInf_le hb ht⟩
    have he : ∀ x : ℝ, t < x → u ≤ F x := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hn (ht.trans_lt hx)
      exact (show u ≤ F y from hy).trans (hmono hyx.le)
    have hc : ContinuousWithinAt F (Set.Ioi t) t :=
      (((ProbabilityTheory.cdf η).right_continuous t).const_mul _).mono Set.Ioi_subset_Ici_self
    have : Filter.NeBot (nhdsWithin t (Set.Ioi t)) := nhdsWithin_Ioi_neBot le_rfl
    have hm : ∀ᶠ x in nhdsWithin t (Set.Ioi t), x ∈ Set.Ioi t := self_mem_nhdsWithin
    exact isClosed_Ici.mem_of_tendsto hc (hm.mono he)
  refine ⟨q, measurable_of_Iic fun t => ?_, fun u hu t => (hq hu t).trans (by rw [hF])⟩
  have hset : q ⁻¹' Set.Iic t = (I ∩ Set.Iic (F t)) ∪ (if 0 ≤ t then Iᶜ else ∅) := by
    ext u
    by_cases hu : u ∈ I
    · by_cases ht : 0 ≤ t <;> simp [hu, ht, hq hu]
    · by_cases ht : 0 ≤ t <;> simp [q, hu, ht]
  rw [hset]
  refine (measurableSet_Ioo.inter measurableSet_Iic).union ?_
  split <;> simp [I, measurableSet_Ioo]

private theorem finite_quantile_map (ρ : Measure ℝ) [IsFiniteMeasure ρ] (q : ℝ → ℝ)
    (hq : Measurable q) (hq' : ∀ u ∈ Set.Ioo 0 (ρ.real Set.univ), ∀ t,
      q u ≤ t ↔ u ≤ ρ.real (Set.Iic t)) :
    (volume.restrict (Set.Ioo 0 (ρ.real Set.univ))).map q = ρ := by
  let m := ρ.real Set.univ
  let η : Measure ℝ := volume.restrict (Set.Ioo 0 m)
  letI : IsFiniteMeasure η := ⟨by simp [η, Real.volume_Ioo]⟩
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hq measurableSet_Iic, Measure.restrict_apply (hq measurableSet_Iic)]
  have he : q ⁻¹' Set.Iic t ∩ Set.Ioo 0 m = Set.Ioo 0 m ∩ Set.Iic (ρ.real (Set.Iic t)) := by
    ext u
    by_cases hu : u ∈ Set.Ioo 0 m
    · simp [hu, hq' u hu]
    · simp [hu]
  have hae : Set.Ioo 0 m ∩ Set.Iic (ρ.real (Set.Iic t)) =ᵐ[(volume : Measure ℝ)]
      Set.Ioc 0 m ∩ Set.Iic (ρ.real (Set.Iic t)) := by
    filter_upwards [Ioo_ae_eq_Ioc' (μ := volume) (a := 0) (by simp : volume {m} = 0)] with x hx
    exact propext (and_congr (Iff.of_eq hx) Iff.rfl)
  rw [he, measure_congr hae, Set.Ioc_inter_Iic]
  have hle : ρ.real (Set.Iic t) ≤ m := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  rw [min_eq_right hle, Real.volume_Ioc, sub_zero, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem crossing_measurable {X : Type*} [MeasurableSpace X] {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun z : ℝ × X => ENNReal.ofReal
      |(if f z.2 ≤ z.1 then 1 else 0) - (if g z.2 ≤ z.1 then 1 else 0)| := by
  have hf' : Measurable fun z : ℝ × X => if f z.2 ≤ z.1 then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_le (hf.comp measurable_snd) measurable_fst) measurable_const measurable_const
  have hg' : Measurable fun z : ℝ × X => if g z.2 ≤ z.1 then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_le (hg.comp measurable_snd) measurable_fst) measurable_const measurable_const
  exact (hf'.sub hg').abs.ennreal_ofReal

private theorem crossing_cost (x y : ℝ) :
    (∫⁻ t : ℝ, ENNReal.ofReal |(if x ≤ t then 1 else 0) - (if y ≤ t then 1 else 0)|) = edist x y := by
  rcases le_total x y with h | h
  · have he : (fun t => ENNReal.ofReal |(if x ≤ t then 1 else 0) - (if y ≤ t then 1 else 0)|) =
        (Set.Ico x y).indicator (fun _ => 1) := by
      funext t
      by_cases hx : x ≤ t <;> by_cases hy : y ≤ t <;>
        norm_num [Set.indicator, Set.mem_Ico, ← not_le, hx, hy] <;> linarith
    rw [he, lintegral_indicator_const measurableSet_Ico, one_mul, Real.volume_Ico, edist_dist, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · have he : (fun t => ENNReal.ofReal |(if x ≤ t then 1 else 0) - (if y ≤ t then 1 else 0)|) =
        (Set.Ico y x).indicator (fun _ => 1) := by
      funext t
      by_cases hx : x ≤ t <;> by_cases hy : y ≤ t <;>
        norm_num [Set.indicator, Set.mem_Ico, ← not_le, hx, hy] <;> linarith
    rw [he, lintegral_indicator_const measurableSet_Ico, one_mul, Real.volume_Ico, edist_dist, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr h)]

private theorem crossing_mass {X : Type*} [MeasurableSpace X] (η : Measure X) [IsFiniteMeasure η]
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) (t : ℝ) :
    let A := (η.map f).real (Set.Iic t) - (η.map g).real (Set.Iic t)
    let c := fun z => (if f z ≤ t then (1 : ℝ) else 0) - (if g z ≤ t then 1 else 0)
    (ENNReal.ofReal |A| ≤ (∫⁻ z, ENNReal.ofReal |c z| ∂η)) ∧
      (((0 ≤ᵐ[η] c) ∨ (c ≤ᵐ[η] 0)) → ENNReal.ofReal |A| = (∫⁻ z, ENNReal.ofReal |c z| ∂η)) := by
  dsimp only
  let a : X → ℝ := (f ⁻¹' Set.Iic t).indicator (fun _ => 1)
  let b : X → ℝ := (g ⁻¹' Set.Iic t).indicator (fun _ => 1)
  have ha : Integrable a η := (integrable_const 1).indicator (hf measurableSet_Iic)
  have hb : Integrable b η := (integrable_const 1).indicator (hg measurableSet_Iic)
  let A := (η.map f).real (Set.Iic t) - (η.map g).real (Set.Iic t)
  change (ENNReal.ofReal |A| ≤ ∫⁻ z, ENNReal.ofReal |(a - b) z| ∂η) ∧
    ((0 ≤ᵐ[η] (a - b) ∨ (a - b) ≤ᵐ[η] 0) →
      ENNReal.ofReal |A| = ∫⁻ z, ENNReal.ofReal |(a - b) z| ∂η)
  rw [← ofReal_integral_eq_lintegral_ofReal (ha.sub hb).abs
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
  have he : (∫ z, (a - b) z ∂η) = A := by
    change (∫ z, a z - b z ∂η) = _
    unfold A
    rw [integral_sub ha hb]
    simp [a, b, integral_indicator_const, hf measurableSet_Iic, hg measurableSet_Iic, measureReal_def,
      Measure.map_apply hf measurableSet_Iic, Measure.map_apply hg measurableSet_Iic]
  rw [← he]
  refine ⟨ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs, ?_⟩
  rintro (h | h)
  · rw [abs_of_nonneg (integral_nonneg_of_ae h)]
    exact congrArg ENNReal.ofReal (integral_congr_ae (h.mono fun z hz => (abs_of_nonneg hz).symm))
  · rw [abs_of_nonpos (integral_nonpos_of_ae h), ← integral_neg]
    exact congrArg ENNReal.ofReal (integral_congr_ae (h.mono fun z hz => (abs_of_nonpos hz).symm))

private theorem crossing_transport {X : Type*} [MeasurableSpace X] (η : Measure X)
    [IsFiniteMeasure η] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    let C := ∫⁻ t : ℝ, ENNReal.ofReal |(η.map f).real (Set.Iic t) - (η.map g).real (Set.Iic t)|
    let D := ∫⁻ z, edist (f z) (g z) ∂η
    (C ≤ D) ∧
      ((∀ t : ℝ, (∀ᵐ z ∂η, f z ≤ t → g z ≤ t) ∨ (∀ᵐ z ∂η, g z ≤ t → f z ≤ t)) → C = D) := by
  dsimp only
  have hswap : (∫⁻ t : ℝ, ∫⁻ z, ENNReal.ofReal
      |(if f z ≤ t then 1 else 0) - (if g z ≤ t then 1 else 0)| ∂η) = ∫⁻ z, edist (f z) (g z) ∂η := by
    rw [lintegral_lintegral_swap (crossing_measurable hf hg).aemeasurable]
    exact lintegral_congr fun z => crossing_cost _ _
  rw [← hswap]
  refine ⟨lintegral_mono fun t => (crossing_mass η hf hg t).1, fun h => lintegral_congr fun t => ?_⟩
  apply (crossing_mass η hf hg t).2
  rcases h t with h | h
  · right
    filter_upwards [h] with z hz
    by_cases hft : f z ≤ t <;> simp [hft, hz]
    split <;> norm_num
  · left
    filter_upwards [h] with z hz
    by_cases hgt : g z ≤ t <;> simp [hgt, hz]
    split <;> norm_num

private theorem kr_real_cdf (σ : SignedMeasure ℝ) (hσ : σ Set.univ = 0) :
    krNormReal σ = ∫⁻ t : ℝ, ENNReal.ofReal |σ (Set.Iic t)| := by
  let p := σ.toJordanDecomposition.posPart
  let r := σ.toJordanDecomposition.negPart
  have hp : p.real Set.univ = r.real Set.univ := by
    have h := σ.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ
    change σ Set.univ = p.real Set.univ - r.real Set.univ at h
    linarith
  have he (t : ℝ) : σ (Set.Iic t) = p.real (Set.Iic t) - r.real (Set.Iic t) :=
    σ.apply_eq_posPart_real_sub_negPart_real measurableSet_Iic
  simp only [krNormReal, krNormWith, couplingCost, he]
  change (⨅ ψ : Measure (ℝ × ℝ), ⨅ (_ : ψ.map Prod.fst = p ∧ ψ.map Prod.snd = r),
    ∫⁻ z, edist z.1 z.2 ∂ψ) = _
  apply le_antisymm
  · obtain ⟨q, hq, hqp⟩ := finite_quantile p
    obtain ⟨s, hs, hsr⟩ := finite_quantile r
    let η : Measure ℝ := volume.restrict (Set.Ioo 0 (p.real Set.univ))
    letI : IsFiniteMeasure η := ⟨by simp [η, Real.volume_Ioo]⟩
    have hqmap : η.map q = p := finite_quantile_map p q hq hqp
    have hsmap : η.map s = r := by
      simpa only [η, hp] using finite_quantile_map r s hs hsr
    let j : ℝ → ℝ × ℝ := fun u => (q u, s u)
    have hj : Measurable j := hq.prodMk hs
    let ψ := η.map j
    have hψ : ψ.map Prod.fst = p ∧ ψ.map Prod.snd = r := by
      constructor
      · rw [Measure.map_map measurable_fst hj]; exact hqmap
      · rw [Measure.map_map measurable_snd hj]; exact hsmap
    refine (iInf_le _ ψ).trans ((iInf_le _ hψ).trans ?_)
    rw [lintegral_map (by fun_prop) hj]
    have hc := (crossing_transport η hq hs).2 (fun t => ?_)
    · rw [hqmap, hsmap] at hc
      exact hc.ge
    · have hmem : ∀ᵐ u ∂η, u ∈ Set.Ioo 0 (p.real Set.univ) := ae_restrict_mem measurableSet_Ioo
      rcases le_total (p.real (Set.Iic t)) (r.real (Set.Iic t)) with h | h
      · left
        filter_upwards [hmem] with u hu hqu
        exact (hsr u (hp ▸ hu) t).2 (((hqp u hu t).1 hqu).trans h)
      · right
        filter_upwards [hmem] with u hu hsu
        exact (hqp u hu t).2 (((hsr u (hp ▸ hu) t).1 hsu).trans h)
  · refine le_iInf fun ψ => le_iInf fun hψ => ?_
    letI : IsFiniteMeasure (ψ.map Prod.fst) := hψ.1.symm ▸ (inferInstance : IsFiniteMeasure p)
    letI : IsFiniteMeasure ψ := Measure.isFiniteMeasure_of_map measurable_fst.aemeasurable
    simpa only [hψ.1, hψ.2] using (crossing_transport ψ measurable_fst measurable_snd).1

private theorem slice_measurable (θ : Sphere n) : Measurable (slice θ) :=
  (continuous_const.inner continuous_id).measurable

private theorem slice_edist_le (θ : Sphere n) (x y : Euc n) : edist (slice θ x) (slice θ y) ≤ edist x y := by
  rw [edist_dist, edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have hθ : ‖(θ : Euc n)‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using θ.2
  rw [dist_eq_norm, dist_eq_norm, slice, slice, ← inner_sub_right]
  simpa [hθ] using (norm_inner_le_norm (𝕜 := ℝ) (θ : Euc n) (x - y))

private theorem sliced_cdf (α : Measure (Sphere n)) (μ ν : SignedMeasure (Euc n))
    (hμν : μ Set.univ = ν Set.univ) :
    slicedWasserstein α μ ν = ∫⁻ θ, (∫⁻ t : ℝ, ENNReal.ofReal
      |μ ((slice θ) ⁻¹' Set.Iic t) - ν ((slice θ) ⁻¹' Set.Iic t)|) ∂α := by
  unfold slicedWasserstein
  apply lintegral_congr fun θ => ?_
  rw [kr_real_cdf]
  · apply lintegral_congr fun t => ?_
    rw [sub_apply, VectorMeasure.map_apply _ (slice_measurable θ) measurableSet_Iic,
      VectorMeasure.map_apply _ (slice_measurable θ) measurableSet_Iic]
  · simp [VectorMeasure.map_apply, slice_measurable, hμν]

private theorem cdf_coupling_bound (μ : SignedMeasure (Euc n)) (θ : Sphere n)
    (ψ : Measure (Euc n × Euc n)) (hψ : ψ.map Prod.fst = μ.toJordanDecomposition.posPart ∧
      ψ.map Prod.snd = μ.toJordanDecomposition.negPart) :
    (∫⁻ t : ℝ, ENNReal.ofReal |μ ((slice θ) ⁻¹' Set.Iic t)|) ≤ ∫⁻ z, edist z.1 z.2 ∂ψ := by
  letI : IsFiniteMeasure (ψ.map Prod.fst) := hψ.1.symm ▸ inferInstance
  letI : IsFiniteMeasure ψ := Measure.isFiniteMeasure_of_map measurable_fst.aemeasurable
  have hf := slice_measurable θ
  have h := (crossing_transport ψ (hf.comp measurable_fst) (hf.comp measurable_snd)).1
  simp only [← Measure.map_map hf measurable_fst, ← Measure.map_map hf measurable_snd, hψ.1, hψ.2] at h
  have he (t : ℝ) : μ ((slice θ) ⁻¹' Set.Iic t) =
      (μ.toJordanDecomposition.posPart.map (slice θ)).real (Set.Iic t) -
      (μ.toJordanDecomposition.negPart.map (slice θ)).real (Set.Iic t) := by
    rw [μ.apply_eq_posPart_real_sub_negPart_real (hf measurableSet_Iic), measureReal_def,
      measureReal_def, measureReal_def, measureReal_def, Measure.map_apply hf measurableSet_Iic,
      Measure.map_apply hf measurableSet_Iic]
  simp_rw [he]
  exact h.trans (lintegral_mono fun z => slice_edist_le θ z.1 z.2)

private theorem cdf_le_kr (μ : SignedMeasure (Euc n)) (θ : Sphere n) :
    (∫⁻ t : ℝ, ENNReal.ofReal |μ ((slice θ) ⁻¹' Set.Iic t)|) ≤ krNormEuc μ :=
  le_iInf fun ψ => le_iInf fun hψ => cdf_coupling_bound μ θ ψ hψ

private theorem kr_finite (μ : SignedMeasure (Euc n)) (hm : μ Set.univ = 0) (hf : FirstMoment μ) :
    krNormEuc μ < ⊤ := by
  let p := μ.toJordanDecomposition.posPart
  let r := μ.toJordanDecomposition.negPart
  let M := p Set.univ
  have hM : r Set.univ = M := by
    have ht : r Set.univ ≠ ⊤ := measure_ne_top _ _
    have ht' : M ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_toReal ht']
    congr 1
    have he := μ.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ
    change μ Set.univ = M.toReal - (r Set.univ).toReal at he
    linarith
  have hMt : M ≠ ⊤ := measure_ne_top _ _
  let ψ := M⁻¹ • (p.prod r)
  have hψ : ψ.map Prod.fst = p ∧ ψ.map Prod.snd = r := by
    by_cases h0 : M = 0
    · have hp : p = 0 := Measure.measure_univ_eq_zero.mp h0
      have hr : r = 0 := Measure.measure_univ_eq_zero.mp (hM.trans h0)
      simp [ψ, hp, hr]
    · rw [show ψ = M⁻¹ • p.prod r from rfl, Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod, hM]
      change M⁻¹ • (M • p) = p ∧ M⁻¹ • (M • r) = r
      simp [smul_smul, ENNReal.inv_mul_cancel h0 hMt]
  have hpr : p ≤ p + r := Measure.le_add_right le_rfl
  have hrp : r ≤ p + r := Measure.le_add_left le_rfl
  have hp : (∫⁻ z, ‖z‖ₑ ∂p) < ⊤ := (lintegral_mono' hpr le_rfl).trans_lt hf
  have hr : (∫⁻ z, ‖z‖ₑ ∂r) < ⊤ := (lintegral_mono' hrp le_rfl).trans_lt hf
  have hcost : (∫⁻ z, edist z.1 z.2 ∂ψ) < ⊤ := by
    calc
      _ ≤ ∫⁻ z, ‖z.1‖ₑ + ‖z.2‖ₑ ∂ψ := lintegral_mono fun z => by
        simpa only [edist_comm (0 : Euc n) z.2, edist_zero_right] using edist_triangle z.1 0 z.2
      _ = (∫⁻ z, ‖z‖ₑ ∂p) + ∫⁻ z, ‖z‖ₑ ∂r := by
        rw [lintegral_add_left (by fun_prop), ← lintegral_map (by fun_prop) measurable_fst,
          ← lintegral_map (by fun_prop) measurable_snd, hψ.1, hψ.2]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hp, hr⟩
  exact ((iInf_le _ ψ).trans (iInf_le _ hψ)).trans_lt hcost

private theorem kr_sub_finite (μ ν : M0 n) : krNormEuc (μ.1 - ν.1) < ⊤ := by
  have hv : (μ.1 - ν.1).totalVariation ≤ μ.1.totalVariation + ν.1.totalVariation := by
    simp only [SignedMeasure.totalVariation_eq_variation]
    exact VectorMeasure.variation_sub_le
  apply kr_finite _ (by simp [μ.2.1, ν.2.1])
  apply (lintegral_mono' hv le_rfl).trans_lt
  rw [lintegral_add_measure]
  exact ENNReal.add_lt_top.mpr ⟨μ.2.2, ν.2.2⟩

private theorem slice_cdf_measurable (μ : SignedMeasure (Euc n)) :
    Measurable fun s : Sphere n × ℝ => μ ((slice s.1) ⁻¹' Set.Iic s.2) := by
  have hs : MeasurableSet {z : (Sphere n × ℝ) × Euc n | slice z.1.1 z.2 ≤ z.1.2} := by
    apply measurableSet_le _ (measurable_snd.comp measurable_fst)
    unfold slice
    fun_prop
  have h (ρ : Measure (Euc n)) [IsFiniteMeasure ρ] :
      Measurable fun s : Sphere n × ℝ => ρ.real ((slice s.1) ⁻¹' Set.Iic s.2) := by
    have hc : Measurable (fun _ : (Sphere n × ℝ) × Euc n => (1 : ℝ≥0∞)) := measurable_const
    have hi := hc.indicator hs
    have he (s : Sphere n × ℝ) : (∫⁻ x : Euc n,
        {z : (Sphere n × ℝ) × Euc n | slice z.1.1 z.2 ≤ z.1.2}.indicator (fun _ => 1) (s, x) ∂ρ) =
        ρ ((slice s.1) ⁻¹' Set.Iic s.2) := by
      change (∫⁻ x, ((slice s.1) ⁻¹' Set.Iic s.2).indicator (fun _ => 1) x ∂ρ) = _
      rw [lintegral_indicator_const (slice_measurable s.1 measurableSet_Iic), one_mul]
    simpa only [measureReal_def, he] using (hi.lintegral_prod_right' (ν := ρ)).ennreal_toReal
  convert (h μ.toJordanDecomposition.posPart).sub (h μ.toJordanDecomposition.negPart) using 1
  funext s
  exact μ.apply_eq_posPart_real_sub_negPart_real (slice_measurable s.1 measurableSet_Iic)

private theorem cnd_integrate {X : Type*} [MeasurableSpace X] (η : Measure X) {m : ℕ}
    (a : Fin m → ℝ) (f : Fin m → Fin m → X → ℝ≥0∞) (hf : ∀ i j, Measurable (f i j))
    (hf' : ∀ i j x, f i j x < ⊤) (hf'' : ∀ i j, (∫⁻ x, f i j x ∂η) < ⊤)
    (h : ∀ x, ∑ i, ∑ j, a i * a j * (f i j x).toReal ≤ 0) :
    ∑ i, ∑ j, a i * a j * (∫⁻ x, f i j x ∂η).toReal ≤ 0 := by
  have hI (i j) : Integrable (fun x => a i * a j * (f i j x).toReal) η :=
    (integrable_toReal_of_lintegral_ne_top (hf i j).aemeasurable (hf'' i j).ne).const_mul _
  have he (i j) : a i * a j * (∫⁻ x, f i j x ∂η).toReal = ∫ x, a i * a j * (f i j x).toReal ∂η := by
    rw [integral_const_mul, integral_toReal (hf i j).aemeasurable (Filter.Eventually.of_forall (hf' i j))]
  simp_rw [he]
  have hsum (i : Fin m) : (∑ j, ∫ x, a i * a j * (f i j x).toReal ∂η) =
      ∫ x, ∑ j, a i * a j * (f i j x).toReal ∂η :=
    (integral_finsetSum Finset.univ (fun j _ => hI i j)).symm
  simp_rw [hsum]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
  exact integral_nonpos h

set_option maxHeartbeats 1600000 in
private theorem real_abs_cnd {m : ℕ} (a b : Fin m → ℝ) (ha : ∑ i, a i = 0) :
    ∑ i, ∑ j, a i * a j * |b i - b j| ≤ 0 := by
  let f := fun i j : Fin m => fun t : ℝ => ENNReal.ofReal
    |(if b i ≤ t then 1 else 0) - (if b j ≤ t then 1 else 0)|
  have he (i j) : (∫⁻ t, f i j t) = edist (b i) (b j) := crossing_cost _ _
  have hf (i j : Fin m) : Measurable (f i j) := by
    have hi (k : Fin m) : Measurable fun t : ℝ => if b k ≤ t then (1 : ℝ) else 0 :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    exact ((hi i).sub (hi j)).abs.ennreal_ofReal
  have h := cnd_integrate volume a f hf (fun _ _ _ => ENNReal.ofReal_lt_top)
    (fun i j => (he i j).trans_lt (edist_lt_top _ _)) (fun t => ?_)
  · simpa [he, edist_dist, Real.dist_eq] using h
  · let c := fun i : Fin m => if b i ≤ t then (1 : ℝ) else 0
    have hc (i j) : (f i j t).toReal = (c i - c j)^2 := by
      rw [ENNReal.toReal_ofReal (abs_nonneg _)]
      change |c i - c j| = (c i - c j)^2
      by_cases hi : b i ≤ t <;> by_cases hj : b j ≤ t <;> norm_num [c, hi, hj]
    simp only [hc]
    have hexp (i j : Fin m) : a i * a j * (c i - c j)^2 =
        a i * a j * c i ^ 2 + a i * a j * c j ^ 2 - a i * a j * (2 * c i * c j) := by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h₁ : (∑ i, ∑ j, a i * a j * c i ^ 2) = 0 := by
      simp_rw [show ∀ i j, a i * a j * c i ^ 2 = (a i * c i ^ 2) * a j by intros; ring,
        ← Finset.mul_sum, ha, mul_zero, Finset.sum_const_zero]
    have h₂ : (∑ i, ∑ j, a i * a j * c j ^ 2) = 0 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ha, zero_mul]
    have h₃ : (∑ i, ∑ j, a i * a j * (2 * c i * c j)) = 2 * (∑ i, a i * c i)^2 := by
      rw [sq, Fintype.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h₁, h₂, h₃]
    nlinarith [sq_nonneg (∑ i, a i * c i)]

/-- Lemma 6, p. 20. The sliced Wasserstein distance is conditionally negative semi-definite on
`M₀(ℝ^n)`. The finite first moment and the finiteness of `α` make it finite. Results used: the
Wasserstein distance on the line is an `L¹` distance, [22, Proposition 2.1 (i)] and
[57, Remark 2.30]. -/
theorem lemma6 (α : Measure (Sphere n)) [IsFiniteMeasure α] {m : ℕ} (a : Fin m → ℝ)
    (μ : Fin m → M0 n) (ha : ∑ i, a i = 0) :
    ∑ i, ∑ j, a i * a j * (slicedWasserstein α (μ i).1 (μ j).1).toReal ≤ 0 := by
  let g := fun i j : Fin m => fun s : Sphere n × ℝ => ENNReal.ofReal
    |(μ i).1 ((slice s.1) ⁻¹' Set.Iic s.2) - (μ j).1 ((slice s.1) ⁻¹' Set.Iic s.2)|
  have hg (i j : Fin m) : Measurable (g i j) :=
    ((slice_cdf_measurable (μ i).1).sub (slice_cdf_measurable (μ j).1)).abs.ennreal_ofReal
  let f := fun i j : Fin m => fun θ : Sphere n => ∫⁻ t, g i j (θ, t)
  have hf (i j θ) : f i j θ ≤ krNormEuc ((μ i).1 - (μ j).1) := by
    simpa only [f, g, sub_apply] using cdf_le_kr ((μ i).1 - (μ j).1) θ
  have hsw (i j) : slicedWasserstein α (μ i).1 (μ j).1 = ∫⁻ θ, f i j θ ∂α :=
    sliced_cdf α (μ i).1 (μ j).1 ((μ i).2.1.trans (μ j).2.1.symm)
  simp_rw [hsw]
  apply cnd_integrate α a f (fun i j => (hg i j).lintegral_prod_right')
  · exact fun i j θ => (hf i j θ).trans_lt (kr_sub_finite (μ i) (μ j))
  · intro i j
    exact (lintegral_mono (hf i j)).trans_lt (by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (kr_sub_finite (μ i) (μ j)) (measure_lt_top α _))
  · intro θ
    apply cnd_integrate volume a (fun i j t => g i j (θ, t))
    · exact fun i j => (hg i j).comp (measurable_const.prodMk measurable_id)
    · exact fun _ _ _ => ENNReal.ofReal_lt_top
    · exact fun i j => (hf i j θ).trans_lt (kr_sub_finite (μ i) (μ j))
    · intro t
      simpa only [g, ENNReal.toReal_ofReal (abs_nonneg _)] using
        real_abs_cnd a (fun i => (μ i).1 ((slice θ) ⁻¹' Set.Iic t)) ha

/-- Theorem 3, p. 7, first claim, and Appendix A.8, p. 21. The sliced Wasserstein distance is
bounded by `α(S^{n-1})` times the Kantorovich–Rubinstein norm. Results used: each projection is
1-Lipschitz. -/
theorem theorem3_stability (α : Measure (Sphere n)) (μ ν : SignedMeasure (Euc n))
    (hμν : μ Set.univ = ν Set.univ) :
    slicedWasserstein α μ ν ≤ α Set.univ * krNormEuc (μ - ν) := by
  rw [sliced_cdf α μ ν hμν]
  have h (θ : Sphere n) : (∫⁻ t : ℝ, ENNReal.ofReal
      |μ ((slice θ) ⁻¹' Set.Iic t) - ν ((slice θ) ⁻¹' Set.Iic t)|) ≤ krNormEuc (μ - ν) := by
    unfold krNormEuc krNormWith couplingCost
    simp only [← sub_apply]
    exact le_iInf fun ψ => le_iInf fun hψ => cdf_coupling_bound (μ - ν) θ ψ hψ
  exact (lintegral_mono h).trans_eq (by rw [lintegral_const, mul_comm])

private theorem cnd_anchor_psd {X : Type*} (d : X → X → ℝ) (o : X)
    (hs : ∀ x y, d x y = d y x) (hd : d o o = 0)
    (hc : ∀ (m : ℕ) (a : Fin m → ℝ) (x : Fin m → X), (∑ i, a i = 0) →
      ∑ i, ∑ j, a i * a j * d (x i) (x j) ≤ 0)
    {m : ℕ} (x : Fin m → X) :
    (Matrix.of fun i j => d o (x i) + d o (x j) - d (x i) (x j)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change d o (x j) + d o (x i) - d (x j) (x i) = d o (x i) + d o (x j) - d (x i) (x j)
    rw [hs (x j) (x i), add_comm (d o (x j))]
  · intro a
    let A := ∑ i, a i
    have h := hc (m + 1) (Fin.cons (-A) a) (Fin.cons o x) (by simp [Fin.sum_univ_succ, A])
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hd, mul_zero, zero_add] at h
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial, Finset.mul_sum]
    have h₁ : (∑ j, -A * a j * d o (x j)) = -(∑ j, A * (a j * d o (x j))) := by
      conv_rhs => rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h₂ : (∑ i, a i * -A * d (x i) o) = -(∑ i, (a i * d o (x i)) * A) := by
      conv_rhs => rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hs (x i) o]
      ring
    rw [Finset.sum_add_distrib, h₁, h₂] at h
    have hq : (∑ i, ∑ j, a i * ((d o (x i) + d o (x j) - d (x i) (x j)) * a j)) =
        (∑ i, (a i * d o (x i)) * A) + (∑ j, A * (a j * d o (x j))) -
          ∑ i, ∑ j, a i * a j * d (x i) (x j) := by
      calc
        _ = ∑ i, ∑ j, ((a i * d o (x i)) * a j + a i * (a j * d o (x j)) -
            a i * a j * d (x i) (x j)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by
          have hf : (∑ i, a i * (∑ j, a j * d o (x j))) =
              ∑ j, A * (a j * d o (x j)) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hf, Finset.mul_sum (a := A)]
    rw [hq]
    linarith

private theorem exp_entrywise_psd {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.PosSemidef) :
    (Matrix.of fun i j => Real.exp (B i j)).PosSemidef := by
  have hs (i j) : B j i = B i j := by
    have h := congrFun (congrFun hB.isHermitian i) j
    simpa using h
  have hp (k : ℕ) : (Matrix.of fun i j => B i j ^ k).PosSemidef := by
    induction k with
    | zero =>
      apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      · ext i j
        simp [Matrix.conjTranspose_apply]
      · intro a
        simpa [dotProduct, Matrix.mulVec, ← Finset.sum_mul, ← sq] using sq_nonneg (∑ i, a i)
    | succ k ih =>
      convert ih.hadamard hB using 1
      ext i j
      simp [Matrix.hadamard_apply, pow_succ]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [Matrix.conjTranspose_apply, hs i j]
  · intro a
    let f := fun i j : Fin m => fun k : ℕ => B i j ^ k / (k.factorial : ℝ)
    have he (i j) : HasSum (f i j) (Real.exp (B i j)) :=
      by simpa [Real.exp_eq_exp_ℝ, f] using NormedSpace.expSeries_div_hasSum_exp (B i j)
    have h (i j) : HasSum (fun k => (a i * a j) * f i j k) ((a i * a j) * Real.exp (B i j)) :=
      (he i j).mul_left (a i * a j)
    have h' : HasSum (fun k => ∑ i, ∑ j, (a i * a j) * f i j k)
        (∑ i, ∑ j, (a i * a j) * Real.exp (B i j)) :=
      hasSum_sum fun i _ => hasSum_sum fun j _ => h i j
    have hn (k : ℕ) : 0 ≤ ∑ i, ∑ j, (a i * a j) * f i j k := by
      have hh := (hp k).dotProduct_mulVec_nonneg a
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial, Finset.mul_sum] at hh
      simp only [f, ← mul_div_assoc, ← Finset.sum_div]
      apply div_nonneg _ (by positivity)
      convert hh using 3 <;> ring
    have hnon : 0 ≤ ∑' k : ℕ, ∑ i, ∑ j, (a i * a j) * f i j k := tsum_nonneg hn
    rw [h'.tsum_eq] at hnon
    simpa only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using hnon

private theorem sliced_finite (α : Measure (Sphere n)) [IsFiniteMeasure α] (μ ν : M0 n) :
    slicedWasserstein α μ.1 ν.1 < ⊤ :=
  (theorem3_stability α μ.1 ν.1 (μ.2.1.trans ν.2.1.symm)).trans_lt
    (ENNReal.mul_lt_top (measure_lt_top α _) (kr_sub_finite μ ν))

private theorem sliced_symm (α : Measure (Sphere n)) (μ ν : M0 n) :
    slicedWasserstein α μ.1 ν.1 = slicedWasserstein α ν.1 μ.1 := by
  rw [sliced_cdf _ _ _ (μ.2.1.trans ν.2.1.symm), sliced_cdf _ _ _ (ν.2.1.trans μ.2.1.symm)]
  simp_rw [abs_sub_comm (μ.1 _) (ν.1 _)]

private theorem sliced_zero_diag (α : Measure (Sphere n)) (μ : M0 n) :
    slicedWasserstein α μ.1 μ.1 = 0 := by
  rw [sliced_cdf _ _ _ rfl]
  simp

private theorem sliced_kernel_quadratic (α : Measure (Sphere n)) [IsFiniteMeasure α]
    {m : ℕ} (x : Fin m → M0 n) (a : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * slicedKernel α (x i).1 (x j).1 := by
  let d := fun μ ν : M0 n => (slicedWasserstein α μ.1 ν.1).toReal
  let o : M0 n := ⟨0, by simp, by simp [FirstMoment, SignedMeasure.totalVariation_zero]⟩
  let B := Matrix.of fun i j => d o (x i) + d o (x j) - d (x i) (x j)
  have hB : B.PosSemidef := cnd_anchor_psd d o
    (fun μ ν => congrArg ENNReal.toReal (sliced_symm α μ ν)) (by simp [d, sliced_zero_diag])
    (fun _ => lemma6 α) x
  let w := fun i => a i * Real.exp (-d o (x i))
  have h := (exp_entrywise_psd B hB).dotProduct_mulVec_nonneg w
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial, Finset.mul_sum] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : -d (x i) (x j) = (-d o (x i) + -d o (x j)) + B i j := by
    change _ = _ + (d o (x i) + d o (x j) - d (x i) (x j))
    ring
  unfold slicedKernel
  rw [ite_eq_right (sliced_finite α (x i) (x j)).ne]
  change _ * Real.exp (-d (x i) (x j)) = _
  rw [he, Real.exp_add, Real.exp_add]
  simp only [w]
  ring

/-- Theorem 3, p. 7, second claim, corrected, and Appendix A.8, p. 21. The sliced Wasserstein
kernel is the inner product of a feature map into a Hilbert space, whose squared distances are
bounded by `2 SW^α`. Results used: Lemma 6, Schoenberg's theorem and the kernel construction
[7, Theorem 3.2.2, p. 74].
**Gap (error).** The source claims `‖Φ(μ) - Φ(ν)‖ ≤ 2 SW^α(μ, ν)`. The proof shows
`‖Φ(μ) - Φ(ν)‖² = 2 - 2 k_SW^α(μ, ν) ≤ 2 SW^α(μ, ν)`, with the square that the source omits.
`theorem3_printed_counterexample` refutes the printed bound.

**Change.** Bounds the squared Hilbert space norm instead of the norm. -/
theorem theorem3_kernel (α : Measure (Sphere n)) [IsFiniteMeasure α] :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (Φ : M0 n → H),
      (∀ μ ν : M0 n, slicedKernel α μ.1 ν.1 = ⟪Φ μ, Φ ν⟫_ℝ) ∧
      ∀ μ ν : M0 n, ‖Φ μ - Φ ν‖ ^ 2 ≤ 2 * (slicedWasserstein α μ.1 ν.1).toReal := by
  classical
  let k := fun μ ν : M0 n => slicedKernel α μ.1 ν.1
  have hs (μ ν : M0 n) : k μ ν = k ν μ := by
    unfold k slicedKernel
    rw [sliced_symm α μ ν]
  let M : Matrix (M0 n) (M0 n) ℝ := Matrix.of k
  have hM : M.PosSemidef := by
    refine ⟨?_, ?_⟩
    · ext i j
      simpa [Matrix.conjTranspose_apply, M] using hs j i
    · intro a
      let e := a.support.equivFin
      let x (i : Fin a.support.card) : M0 n := e.symm i
      have he (f : M0 n → ℝ) : (∑ i, f (x i)) = ∑ i ∈ a.support, f i :=
        (Fintype.sum_equiv e.symm _ (fun i : a.support => f i) fun _ => rfl).trans
          (Finset.sum_coe_sort _ _)
      let f (i j : M0 n) : ℝ := a i * a j * slicedKernel α i.1 j.1
      have h : 0 ≤ ∑ i, ∑ j, f (x i) (x j) := sliced_kernel_quadratic α x (fun i => a (x i))
      have hj (i : Fin a.support.card) : (∑ j, f (x i) (x j)) = ∑ j ∈ a.support, f (x i) j :=
        he (f (x i))
      simp_rw [hj] at h
      rw [he (fun i => ∑ j ∈ a.support, f i j)] at h
      simpa only [Finsupp.sum, M, Matrix.of_apply, k, star_trivial, f,
        mul_right_comm (a _) (slicedKernel _ _ _) (a _)] using h
  let K : Matrix (M0 n) (M0 n) (ℝ →L[ℝ] ℝ) :=
    Matrix.of (fun μ ν => k μ ν • (1 : ℝ →L[ℝ] ℝ))
  have hK : K.PosSemidef := by
    apply RKHS.posSemidef_iff_re_sum_kernel'.mpr
    constructor
    · ext μ ν
      simp [K, Matrix.conjTranspose_apply, star_smul, hs ν μ]
    · intro a
      simpa [Finsupp.sum, K, M, hs, mul_assoc, mul_comm, mul_left_comm] using hM.2 a
  letI : Fact K.PosSemidef := ⟨hK⟩
  let H := RKHS.OfKernel K
  let Φ := fun μ : M0 n => RKHS.kerFun H μ (1 : ℝ)
  have hΦ (μ ν : M0 n) : k μ ν = ⟪Φ μ, Φ ν⟫_ℝ := by
    have h := RKHS.kernel_inner (H := H) ν μ (1 : ℝ) (1 : ℝ)
    change ⟪RKHS.kernel (RKHS.OfKernel K) ν μ (1 : ℝ), (1 : ℝ)⟫_ℝ = _ at h
    simpa [RKHS.OfKernel.kernel_ofKernel, K, Φ, hs ν μ] using h
  refine ⟨H, inferInstance, inferInstance, inferInstance, Φ, hΦ, fun μ ν => ?_⟩
  have hdiag (x : M0 n) : ‖Φ x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, ← hΦ]
    simp [k, slicedKernel, sliced_zero_diag]
  rw [norm_sub_sq_real, hdiag, hdiag, ← hΦ]
  have he : k μ ν = Real.exp (-(slicedWasserstein α μ.1 ν.1).toReal) := by
    simp [k, slicedKernel, (sliced_finite α μ ν).ne]
  rw [he]
  linarith [Real.add_one_le_exp (-(slicedWasserstein α μ.1 ν.1).toReal)]

private theorem jordan_dirac_sub {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {x y : X} (h : x ≠ y) :
    ((Measure.dirac x).toSignedMeasure - (Measure.dirac y).toSignedMeasure).toJordanDecomposition =
      { posPart := Measure.dirac x
        negPart := Measure.dirac y
        mutuallySingular := ⟨{y}, measurableSet_singleton y, by simp [h], by simp⟩ } := by
  exact SignedMeasure.toJordanDecomposition_eq rfl

private theorem dirac_signed_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (f : X → Y) (hf : Measurable f) (x : X) :
    (Measure.dirac x).toSignedMeasure.map f = (Measure.dirac (f x)).toSignedMeasure := by
  ext s hs
  rw [VectorMeasure.map_apply _ hf hs]
  simp [Measure.toSignedMeasure_apply, hs, hf hs, Set.indicator, Set.mem_preimage]

private theorem couplingCost_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (c : X → X → ℝ≥0∞) (x y : X) :
    couplingCost c (Measure.dirac x) (Measure.dirac y) = c x y := by
  unfold couplingCost
  apply le_antisymm
  · let ψ : Measure (X × X) := Measure.dirac (x, y)
    have hψ : ψ.map Prod.fst = Measure.dirac x ∧ ψ.map Prod.snd = Measure.dirac y :=
      ⟨Measure.map_dirac (x, y), Measure.map_dirac (x, y)⟩
    refine (iInf_le _ ψ).trans ((iInf_le _ hψ).trans ?_)
    exact (lintegral_dirac (x, y) (fun z => c z.1 z.2)).le
  · refine le_iInf fun ψ => le_iInf fun hψ => ?_
    have hx : ∀ᵐ z ∂ψ, z.1 = x := (ae_map_iff (f := Prod.fst) measurable_fst.aemeasurable
      (measurableSet_singleton x)).1 (by rw [hψ.1, ae_dirac_eq]; rfl)
    have hy : ∀ᵐ z ∂ψ, z.2 = y := (ae_map_iff (f := Prod.snd) measurable_snd.aemeasurable
      (measurableSet_singleton y)).1 (by rw [hψ.2, ae_dirac_eq]; rfl)
    have hψu : ψ Set.univ = 1 := by
      simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
        Measure.dirac_apply_of_mem (Set.mem_univ x)] using congrArg (fun ρ : Measure X => ρ Set.univ) hψ.1
    rw [lintegral_congr_ae (show (fun z : X × X => c z.1 z.2) =ᵐ[ψ] fun _ => c x y by
      filter_upwards [hx, hy] with z hz hw using by simp [hz, hw]), lintegral_const, hψu, mul_one]

private theorem sliced_self (α : Measure (Sphere n)) (μ : SignedMeasure (Euc n)) :
    slicedWasserstein α μ μ = 0 := by
  have h : krNormReal 0 = 0 := by
    simp only [krNormReal, krNormWith, SignedMeasure.toJordanDecomposition_zero,
      JordanDecomposition.zero_posPart, JordanDecomposition.zero_negPart, couplingCost]
    apply le_antisymm _ bot_le
    have hψ : (0 : Measure (ℝ × ℝ)).map Prod.fst = 0 ∧ (0 : Measure (ℝ × ℝ)).map Prod.snd = 0 := by simp
    refine (iInf_le _ (0 : Measure (ℝ × ℝ))).trans ((iInf_le _ hψ).trans ?_)
    simp
  simp [slicedWasserstein, h]

/-- Theorem 3, p. 7. The printed bound `‖Φ(μ) - Φ(ν)‖ ≤ 2 SW^α(μ, ν)` fails for every feature map
of the kernel. A counterexample uses `n = 1`, `α` the Dirac measure at a direction, and two
measures at sliced Wasserstein distance `1/100`. -/
theorem theorem3_printed_counterexample :
    ∃ (α : Measure (Sphere 1)) (_ : IsFiniteMeasure α) (μ ν : M0 1),
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : M0 1 → H),
        (∀ a b : M0 1, slicedKernel α a.1 b.1 = ⟪Φ a, Φ b⟫_ℝ) →
          2 * (slicedWasserstein α μ.1 ν.1).toReal < ‖Φ μ - Φ ν‖ := by
  let v : Euc 1 := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.single, PiLp.norm_single]
  let θ : Sphere 1 := ⟨v, by simpa [Metric.mem_sphere, dist_eq_norm] using hv⟩
  let q : ℝ := 1 / 100
  have hq : 0 < q := by norm_num [q]
  let x : Euc 1 := q • v
  have hx : x ≠ 0 := by
    intro h
    have hn : ‖x‖ = q := by simp [x, norm_smul, hv, abs_of_pos hq]
    rw [h, norm_zero] at hn
    linarith
  let σ := (Measure.dirac x).toSignedMeasure - (Measure.dirac (0 : Euc 1)).toSignedMeasure
  let μ : M0 1 := ⟨σ, by simp [σ, Measure.toSignedMeasure_apply, measureReal_def], by
      unfold FirstMoment SignedMeasure.totalVariation
      change (∫⁻ z, ‖z‖ₑ ∂(σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart)) < ⊤
      rw [show σ.toJordanDecomposition = _ from jordan_dirac_sub hx, lintegral_add_measure]
      simp⟩
  let ν : M0 1 := ⟨0, by simp, by simp [FirstMoment, SignedMeasure.totalVariation_zero]⟩
  let α : Measure (Sphere 1) := Measure.dirac θ
  have hslice : slice θ x = q := by
    simp [slice, θ, x, real_inner_smul_right, hv]
  have hf : Measurable (slice θ) := (continuous_const.inner continuous_id).measurable
  have hSW : slicedWasserstein α μ.1 ν.1 = ENNReal.ofReal q := by
    unfold slicedWasserstein
    rw [lintegral_dirac]
    change krNormReal (σ.map (slice θ) - (0 : SignedMeasure (Euc 1)).map (slice θ)) = _
    rw [VectorMeasure.map_zero, sub_zero]
    change krNormReal ((VectorMeasure.mapGm (M := ℝ) (slice θ)) σ) = _
    rw [show σ = _ from rfl, map_sub]
    change krNormReal ((Measure.dirac x).toSignedMeasure.map (slice θ) -
      (Measure.dirac (0 : Euc 1)).toSignedMeasure.map (slice θ)) = _
    rw [dirac_signed_map _ hf, dirac_signed_map _ hf, hslice, show slice θ 0 = 0 by simp [slice]]
    unfold krNormReal krNormWith
    rw [jordan_dirac_sub hq.ne']
    simp [couplingCost_dirac, edist_dist, Real.dist_eq, abs_of_pos hq]
  refine ⟨α, inferInstanceAs (IsFiniteMeasure (Measure.dirac θ)), μ, ν, ?_⟩
  intro H _ _ Φ hΦ
  have hdiag (a : M0 1) : ‖Φ a‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, ← hΦ, slicedKernel, sliced_self]
    simp
  have hnorm : ‖Φ μ - Φ ν‖ ^ 2 = 2 - 2 * Real.exp (-q) := by
    rw [norm_sub_sq_real, hdiag, hdiag, ← hΦ, slicedKernel, hSW]
    simp [ENNReal.toReal_ofReal hq.le]
    ring
  rw [hSW, ENNReal.toReal_ofReal hq.le]
  have hexp : Real.exp (-q) * (1 + q) ≤ 1 := by
    calc
      _ ≤ Real.exp (-q) * Real.exp q := by gcongr; linarith [Real.add_one_le_exp q]
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hbound : Real.exp (-q) ≤ 1 - q / 2 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 + q by linarith)
    exact hexp.trans (by norm_num [q])
  by_contra! h
  have ht := mul_le_mul h h (norm_nonneg (Φ μ - Φ ν)) (by positivity : 0 ≤ 2 * q)
  nlinarith [mul_pos hq (show 0 < 1 - 4 * q by norm_num [q])]

end P2306_03801
