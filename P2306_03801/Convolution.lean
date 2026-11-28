import P2306_03801.Basic

/-!
# 2306.03801, Section 3.2.1 and Appendix A.8: convolution-based vectorization
-/

open MeasureTheory
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2306_03801

variable {n : ℕ}

private theorem eLpNorm_two_formula {X : Type*} [MeasurableSpace X] {m : Measure X}
    {f : X → ℝ} (hf : AEStronglyMeasurable f m) :
    eLpNorm f 2 m = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂m) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf]
  rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num]
  exact congrArg (fun t : ℝ≥0∞ => t ^ (1 / 2 : ℝ))
    (lintegral_congr fun x => by simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast ‖f x‖ₑ 2)

private theorem lintegral_l2_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {s : Measure Y} [SFinite m] [SFinite s]
    (F : X × Y → ℝ) (hF : Measurable F) (B : Y → ℝ≥0∞) (hB : Measurable B)
    (h : ∀ y, eLpNorm (fun x => F (x, y)) 2 m ≤ B y) :
    eLpNorm (fun x => ∫ y, F (x, y) ∂s) 2 m ≤ ∫⁻ y, B y ∂s := by
  let G : X → Y → ℝ≥0∞ := fun x y => ‖F (x, y)‖ₑ
  have hg : Measurable (Function.uncurry G) := hF.enorm
  have hgm (x : X) : Measurable (G x) := hg.comp (measurable_const.prodMk measurable_id)
  have hgn (y : Y) : Measurable (fun x => G x y) :=
    hg.comp (measurable_id.prodMk measurable_const)
  have hcs (y z : Y) : (∫⁻ x, G x y * G x z ∂m) ≤ B y * B z := by
    have hp : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
    have hnorm (y : Y) : (∫⁻ x, G x y ^ (2 : ℝ) ∂m) ^ (1 / 2 : ℝ) ≤ B y := by
      have hyv : Measurable (fun x : X => F (x, y)) :=
        hF.comp (measurable_id.prodMk measurable_const)
      have hy := h y
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hyv.aestronglyMeasurable,
        show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num] at hy
      exact hy
    exact (ENNReal.lintegral_mul_le_Lp_mul_Lq m hp (hgn y).aemeasurable
      (hgn z).aemeasurable).trans (mul_le_mul' (hnorm y) (hnorm z))
  have hswap (y : Y) : (∫⁻ x, ∫⁻ z, G x y * G x z ∂s ∂m) =
      ∫⁻ z, ∫⁻ x, G x y * G x z ∂m ∂s := by
    apply lintegral_lintegral_swap
    exact (((hgn y).comp measurable_fst).mul hg).aemeasurable
  have houter : Measurable (fun p : X × Y => ∫⁻ z, G p.1 p.2 * G p.1 z ∂s) := by
    have hm : Measurable (fun q : (X × Y) × Y => G q.1.1 q.1.2 * G q.1.1 q.2) :=
      (hg.comp measurable_fst).mul (hg.comp (measurable_fst.fst.prodMk measurable_snd))
    exact hm.lintegral_prod_right'
  rw [eLpNorm_two_formula (hF.stronglyMeasurable.integral_prod_right' (ν := s)).aestronglyMeasurable,
    ← ENNReal.rpow_le_rpow_iff (show 0 < (2 : ℝ) by norm_num),
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    show ∀ r : ℝ≥0∞, r ^ (2 : ℝ) = r ^ (2 : ℕ) from fun r => by
      simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast r 2]
  calc
    (∫⁻ x, ‖∫ y, F (x, y) ∂s‖ₑ ^ (2 : ℕ) ∂m) ≤
        ∫⁻ x, (∫⁻ y, G x y ∂s) ^ (2 : ℕ) ∂m := by
          exact lintegral_mono fun x => pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) _
    _ = ∫⁻ x, ∫⁻ y, ∫⁻ z, G x y * G x z ∂s ∂s ∂m := by
      refine lintegral_congr fun x => ?_
      rw [pow_two, lintegral_lintegral_mul (hgm x).aemeasurable (hgm x).aemeasurable]
    _ = ∫⁻ y, ∫⁻ x, ∫⁻ z, G x y * G x z ∂s ∂m ∂s :=
      lintegral_lintegral_swap houter.aemeasurable
    _ = ∫⁻ y, ∫⁻ z, ∫⁻ x, G x y * G x z ∂m ∂s ∂s := lintegral_congr hswap
    _ ≤ ∫⁻ y, ∫⁻ z, B y * B z ∂s ∂s := lintegral_mono fun y => lintegral_mono (hcs y)
    _ = (∫⁻ y, B y ∂s) ^ (2 : ℕ) := by
      rw [lintegral_lintegral_mul hB.aemeasurable hB.aemeasurable, pow_two]

private theorem ae_integrable_kernel {K : Euc n → ℝ} (hK : IsKernelFunction K)
    (s : Measure (Euc n)) [IsFiniteMeasure s] :
    ∀ᵐ x ∂(volume : Measure (Euc n)), Integrable (fun y => K (x - y)) s := by
  let f : Euc n × Euc n → ℝ := fun p => K (p.2 - p.1) ^ (2 : ℕ)
  have hsq := (memLp_two_iff_integrable_sq hK.2.2.aestronglyMeasurable).1 hK.2.2
  have hm : Measurable f := (hK.2.1.comp (measurable_snd.sub measurable_fst)).pow_const _
  have hi : Integrable f (s.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun y =>
        ((measurePreserving_sub_right volume y).integrable_comp hsq.aestronglyMeasurable).2 hsq
    · have heq (y : Euc n) : (∫ x, ‖f (y, x)‖) = ∫ x, K x ^ (2 : ℕ) := by
        simp only [f, Real.norm_eq_abs, abs_pow, sq_abs]
        exact integral_sub_right_eq_self (fun x => K x ^ (2 : ℕ)) y
      simp_rw [heq]
      exact integrable_const _
  filter_upwards [hi.prod_left_ae] with x hx
  exact ((memLp_two_iff_integrable_sq
    (hK.2.1.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).2 hx).integrable
      (by norm_num)

private theorem convolution_sub_ae (K : Euc n → ℝ) (hK : IsKernelFunction K)
    (μ ν : SignedMeasure (Euc n)) :
    (fun x => convolution K μ x - convolution K ν x) =ᵐ[volume]
      convolution K (μ - ν) := by
  let p (σ : SignedMeasure (Euc n)) := σ.toJordanDecomposition.posPart
  let q (σ : SignedMeasure (Euc n)) := σ.toJordanDecomposition.negPart
  let δ := μ - ν
  have hσ (σ : SignedMeasure (Euc n)) : (p σ).toSignedMeasure - (q σ).toSignedMeasure = σ :=
    σ.toSignedMeasure_toJordanDecomposition
  have heq : p μ + q ν + q δ = q μ + p ν + p δ := by
    apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
    simp only [Measure.toSignedMeasure_add]
    calc
      _ = ((p μ).toSignedMeasure - (q μ).toSignedMeasure -
          ((p ν).toSignedMeasure - (q ν).toSignedMeasure) -
          ((p δ).toSignedMeasure - (q δ).toSignedMeasure)) +
          ((q μ).toSignedMeasure + (p ν).toSignedMeasure + (p δ).toSignedMeasure) := by abel
      _ = _ := by rw [hσ, hσ, hσ]; simp [δ]
  filter_upwards [ae_integrable_kernel hK (p μ), ae_integrable_kernel hK (q μ),
    ae_integrable_kernel hK (p ν), ae_integrable_kernel hK (q ν),
    ae_integrable_kernel hK (p δ), ae_integrable_kernel hK (q δ)] with x hpμ hqμ hpν hqν hpδ hqδ
  have hi := congrArg (fun m : Measure (Euc n) => ∫ y, K (x - y) ∂m) heq
  simp only [integral_add_measure (hpμ.add_measure hqν) hqδ,
    integral_add_measure (hqμ.add_measure hpν) hpδ, integral_add_measure hpμ hqν,
    integral_add_measure hqμ hpν] at hi
  change ((∫ y, K (x - y) ∂p μ) - (∫ y, K (x - y) ∂q μ)) -
    ((∫ y, K (x - y) ∂p ν) - (∫ y, K (x - y) ∂q ν)) =
      (∫ y, K (x - y) ∂p δ) - (∫ y, K (x - y) ∂q δ)
  linear_combination hi

/-- Theorem 2, p. 6, and Appendix A.8, p. 19. Convolution with a kernel whose translates are
`c`-Lipschitz in `L²` is `c`-Lipschitz from `‖-‖^KR_2` to `L²`. Results used: Minkowski's
integral inequality, [44, Theorem 202]. -/
theorem theorem2 (K : Euc n → ℝ) (hK : IsKernelFunction K) {c : ℝ} (hc : 0 < c)
    (hlip : ∀ y z : Euc n,
      eLpNorm (fun x => K (x - y) - K (x - z)) 2 volume ≤ ENNReal.ofReal (c * dist y z))
    (μ ν : SignedMeasure (Euc n)) (hμν : μ Set.univ = ν Set.univ) :
    eLpNorm (fun x => convolution K μ x - convolution K ν x) 2 volume ≤
      ENNReal.ofReal c * krNormEuc (μ - ν) := by
  have _ := hμν
  let δ := μ - ν
  let p := δ.toJordanDecomposition.posPart
  let q := δ.toJordanDecomposition.negPart
  rw [eLpNorm_congr_ae (convolution_sub_ae K hK μ ν)]
  unfold krNormEuc krNormWith couplingCost
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  simp_rw [ENNReal.mul_iInf_of_ne hc0 ENNReal.ofReal_ne_top]
  refine le_iInf fun s => le_iInf fun hs => ?_
  have : IsFiniteMeasure s := ⟨by
    have he := congrArg (fun m : Measure (Euc n) => m Set.univ) hs.1
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at he
    exact he.trans_lt (measure_lt_top _ _)⟩
  let F : Euc n × (Euc n × Euc n) → ℝ := fun r => K (r.1 - r.2.1) - K (r.1 - r.2.2)
  have hF : Measurable F := (hK.2.1.comp (measurable_fst.sub measurable_snd.fst)).sub
    (hK.2.1.comp (measurable_fst.sub measurable_snd.snd))
  have he : convolution K δ =ᵐ[volume] fun x => ∫ yz, F (x, yz) ∂s := by
    filter_upwards [ae_integrable_kernel hK p, ae_integrable_kernel hK q] with x hp hq
    have hm : Measurable (fun y => K (x - y)) :=
      hK.2.1.comp (measurable_const.sub measurable_id)
    have hp' : Integrable (fun y => K (x - y)) (s.map Prod.fst) := hs.1.symm ▸ hp
    have hq' : Integrable (fun y => K (x - y)) (s.map Prod.snd) := hs.2.symm ▸ hq
    have h1 := hp'.comp_measurable measurable_fst
    have h2 := hq'.comp_measurable measurable_snd
    change (∫ y, K (x - y) ∂p) - (∫ y, K (x - y) ∂q) = _
    change _ = ∫ yz, ((fun y => K (x - y)) ∘ Prod.fst) yz -
      ((fun y => K (x - y)) ∘ Prod.snd) yz ∂s
    rw [integral_sub h1 h2]
    have hy := integral_map (μ := s) measurable_fst.aemeasurable hm.aestronglyMeasurable
    have hz := integral_map (μ := s) measurable_snd.aemeasurable hm.aestronglyMeasurable
    rw [hs.1] at hy
    rw [hs.2] at hz
    exact congrArg₂ (· - ·) hy hz
  rw [eLpNorm_congr_ae he, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_l2_bound F hF _ (by fun_prop) fun yz => (hlip yz.1 yz.2).trans_eq ?_
  rw [ENNReal.ofReal_mul hc.le, ← edist_dist]

private theorem memLp_convolution_integral {K : Euc n → ℝ} (hK : IsKernelFunction K)
    (s : Measure (Euc n)) [IsFiniteMeasure s] :
    MemLp (fun x => ∫ y, K (x - y) ∂s) 2 volume := by
  let F : Euc n × Euc n → ℝ := fun p => K (p.1 - p.2)
  have hF : Measurable F := hK.2.1.comp (measurable_fst.sub measurable_snd)
  have h := lintegral_l2_bound (m := volume) (s := s) F hF
    (fun _ => eLpNorm K 2 volume) measurable_const (fun y => by
      have e : (fun x => F (x, y)) = K ∘ (fun x => x + -y) := by
        funext x
        simp only [F, Function.comp_apply, sub_eq_add_neg]
      rw [e]
      exact (eLpNorm_comp_measurePreserving (p := 2) hK.2.2.aestronglyMeasurable
        (measurePreserving_add_right volume (-y))).le)
  exact h.trans_lt (by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hK.2.2 (measure_lt_top _ _))

theorem memLp_convolution (K : Euc n → ℝ) (hK : IsKernelFunction K)
    (μ : SignedMeasure (Euc n)) : MemLp (convolution K μ) 2 volume :=
  (memLp_convolution_integral hK μ.toJordanDecomposition.posPart).sub
    (memLp_convolution_integral hK μ.toJordanDecomposition.negPart)

def convolutionLp (K : Euc n → ℝ) (hK : IsKernelFunction K)
    (μ : SignedMeasure (Euc n)) : Lp ℝ 2 (volume : Measure (Euc n)) :=
  (memLp_convolution K hK μ).toLp (convolution K μ)

theorem convolutionLp_ae_eq (K : Euc n → ℝ) (hK : IsKernelFunction K)
    (μ : SignedMeasure (Euc n)) : convolutionLp K hK μ =ᵐ[volume] convolution K μ :=
  (memLp_convolution K hK μ).coeFn_toLp

theorem theorem2_lp (K : Euc n → ℝ) (hK : IsKernelFunction K) {c : ℝ} (hc : 0 < c)
    (hlip : ∀ y z : Euc n,
      eLpNorm (fun x => K (x - y) - K (x - z)) 2 volume ≤ ENNReal.ofReal (c * dist y z))
    (μ ν : SignedMeasure (Euc n)) (hμν : μ Set.univ = ν Set.univ) :
    edist (convolutionLp K hK μ) (convolutionLp K hK ν) ≤ ENNReal.ofReal c * krNormEuc (μ - ν) := by
  rw [convolutionLp, convolutionLp, Lp.edist_toLp_toLp]
  exact theorem2 K hK hc hlip μ ν hμν

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator in
private theorem gaussian_quadratic_integral (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) :
    ∃ T : Euc n →L[ℝ] Euc n,
      (∀ x, dotProduct (WithLp.ofLp x) (C⁻¹ *ᵥ WithLp.ofLp x) = ‖T x‖ ^ 2) ∧
      (∫ x, Real.exp (-‖T x‖ ^ 2)) = Real.sqrt C.det * Real.pi ^ ((n : ℝ) / 2) := by
  let A := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  obtain ⟨B, hBu, hB⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hC.inv.isStrictlyPositive
  let T := A B
  have hd : LinearMap.det (T : Euc n →ₗ[ℝ] Euc n) = B.det := by
    change LinearMap.det (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) B :
      Euc n →ₗ[ℝ] Euc n) = _
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.det_toLin]
  have hBd : B.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det B).mp hBu).ne_zero
  have hdd : C.det⁻¹ = B.det ^ 2 := by
    calc
      C.det⁻¹ = C⁻¹.det := by simp [Matrix.det_nonsing_inv]
      _ = B.det ^ 2 := by rw [hB, Matrix.det_mul, Matrix.star_eq_conjTranspose,
        Matrix.det_conjTranspose, star_trivial, pow_two]
  have hD : |B.det⁻¹| = Real.sqrt C.det := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq hC.det_pos.le (abs_nonneg _)).2
    rw [sq_abs, inv_pow, ← hdd, inv_inv]
  refine ⟨T, ?_, ?_⟩
  · intro x
    rw [← Matrix.inner_toEuclideanCLM, hB, map_mul, map_star,
      ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  · let g : Euc n → ℝ := fun x => Real.exp (-‖x‖ ^ 2)
    have hg : Continuous g := by fun_prop
    change (∫ x, g (T x)) = _
    have hm : Measure.map (T : Euc n →ₗ[ℝ] Euc n) volume =
        ENNReal.ofReal (Real.sqrt C.det) • volume := by
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hd.trans_ne hBd), hd, hD]
    rw [← integral_map T.continuous.measurable.aemeasurable hg.measurable.aestronglyMeasurable]
    change (∫ x, g x ∂Measure.map (T : Euc n →ₗ[ℝ] Euc n) volume) = _
    rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul]
    congr 1
    simpa [g, finrank_euclideanSpace] using
      (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Euc n) (b := 1) (by norm_num))

/-- Proposition 4, p. 19. A Gaussian kernel is a kernel function whose translates are Lipschitz in
`L²` with the printed constant.
**Gap (proof gap).** The proof computes `‖K‖₂² = 1 / (π^{n/2} det(Σ)^{1/2})`, but the value is
`1 / (2^n π^{n/2} det(Σ)^{1/2})`. The same factor `2^n` is missing from `⟨K_y, K_z⟩`. The best
constant is `2^{n/2}` times smaller, so the printed constant remains valid. -/
theorem proposition4 (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) :
    IsKernelFunction (gaussianKernel C) ∧ ∀ y z : Euc n,
      eLpNorm (fun x => gaussianKernel C (x - y) - gaussianKernel C (x - z)) 2 volume ≤
        ENNReal.ofReal (Real.sqrt ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) C⁻¹‖ /
          (Real.sqrt 2 * Real.pi ^ ((n : ℝ) / 4) * C.det ^ ((1 : ℝ) / 4)) * dist y z) := by
  obtain ⟨T, hT, hInt⟩ := gaussian_quadratic_integral C hC
  let D := Real.sqrt ((2 * Real.pi) ^ n * C.det)
  let P := Real.pi ^ ((n : ℝ) / 4)
  let Q := C.det ^ ((1 : ℝ) / 4)
  let G : Euc n → ℝ := fun x => Real.exp (-‖T x‖ ^ 2)
  let K := gaussianKernel C
  let M := ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) C⁻¹‖
  have hd : 0 < C.det := hC.det_pos
  have hD : 0 < D := by dsimp [D]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hG : Continuous G := by fun_prop
  have hK (x : Euc n) : K x = Real.exp (-(1 / 2) * ‖T x‖ ^ 2) / D := by
    simp only [K, gaussianKernel, D, hT]
  have hmK : Continuous K := by
    simp_rw [show K = fun x => Real.exp (-(1 / 2) * ‖T x‖ ^ 2) / D from funext hK]
    fun_prop
  have hsq (x : Euc n) : K x ^ 2 = G x / D ^ 2 := by
    dsimp [G]
    rw [hK, div_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hJ : Integrable G := .of_integral_ne_zero (by
    change (∫ x, Real.exp (-‖T x‖ ^ 2)) ≠ 0
    rw [hInt]
    positivity)
  have hL : MemLp K 2 volume := (memLp_two_iff_integrable_sq hmK.aestronglyMeasurable).2 (by
    simp_rw [hsq, div_eq_mul_inv]
    exact hJ.mul_const _)
  refine ⟨⟨fun x => ?_, hmK.measurable, hL⟩, fun y z => ?_⟩
  · change 0 ≤ K x
    rw [hK]
    positivity
  let Ky := fun x => K (x - y)
  let Kz := fun x => K (x - z)
  let u : Euc n := (1 / 2 : ℝ) • (y + z)
  let v : Euc n := (1 / 2 : ℝ) • (y - z)
  let I := (Real.sqrt C.det * Real.pi ^ ((n : ℝ) / 2)) / D ^ 2
  have hI : 0 ≤ I := by dsimp [I]; positivity
  have htranslate (f : Euc n → ℝ) (hf : Measurable f) (a : Euc n) :
      (∫ x, f (x - a)) = ∫ x, f x := by
    have ha := measurePreserving_sub_right (volume : Measure (Euc n)) a
    rw [← integral_map ha.measurable.aemeasurable hf.aestronglyMeasurable, ha.map_eq]
  have hcross (x : Euc n) : Ky x * Kz x = Real.exp (-‖T v‖ ^ 2) * (G (x - u) / D ^ 2) := by
    have hy : x - y = (x - u) - v := by dsimp [u, v]; module
    have hz : x - z = (x - u) + v := by dsimp [u, v]; module
    change K (x - y) * K (x - z) = Real.exp (-‖T v‖ ^ 2) *
      (Real.exp (-‖T (x - u)‖ ^ 2) / D ^ 2)
    rw [hK, hK, ← mul_div_mul_comm, ← pow_two D, ← mul_div_assoc,
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    rw [hy, hz, map_sub, map_add, norm_sub_sq_real, norm_add_sq_real]
    ring
  have hGtr (a : Euc n) : Integrable (fun x => G (x - a)) :=
    ((measurePreserving_sub_right volume a).integrable_comp hJ.aestronglyMeasurable).2 hJ
  have hsqInt (a : Euc n) : (∫ x, K (x - a) ^ 2) = I := by
    simp_rw [hsq, div_eq_mul_inv]
    rw [integral_mul_const, htranslate G hG.measurable]
    change (∫ x, Real.exp (-‖T x‖ ^ 2)) * _ = _
    rw [hInt]
    exact (div_eq_mul_inv _ _).symm
  have hiSq (a : Euc n) : Integrable (fun x => K (x - a) ^ 2) := by
    simp_rw [hsq, div_eq_mul_inv]
    exact (hGtr a).mul_const _
  have hiCross : Integrable (fun x => Ky x * Kz x) := by
    simp_rw [hcross, div_eq_mul_inv]
    exact ((hGtr u).mul_const _).const_mul _
  have hiDiff : Integrable (fun x => (Ky x - Kz x) ^ 2) := by
    convert ((hiSq y).add (hiSq z)).sub (hiCross.const_mul 2) using 1
    ext x
    dsimp [Ky, Kz]
    ring
  have heCross : (∫ x, Ky x * Kz x) = Real.exp (-‖T v‖ ^ 2) * I := by
    simp_rw [hcross, div_eq_mul_inv]
    rw [integral_const_mul, integral_mul_const, htranslate G hG.measurable]
    change Real.exp (-‖T v‖ ^ 2) * ((∫ x, Real.exp (-‖T x‖ ^ 2)) * _) = _
    rw [hInt]
    exact congrArg (Real.exp (-‖T v‖ ^ 2) * ·) (div_eq_mul_inv _ _).symm
  have heDiff : (∫ x, (Ky x - Kz x) ^ 2) = 2 * I * (1 - Real.exp (-‖T v‖ ^ 2)) := by
    simp_rw [show ∀ x, (Ky x - Kz x) ^ 2 = Ky x ^ 2 + Kz x ^ 2 - 2 * (Ky x * Kz x) by
      intro x; ring]
    have hiy : Integrable (fun x => Ky x ^ 2) := hiSq y
    have hiz : Integrable (fun x => Kz x ^ 2) := hiSq z
    have his : Integrable (fun x => Ky x ^ 2 + Kz x ^ 2) := hiy.add hiz
    rw [integral_sub his (hiCross.const_mul 2), integral_add hiy hiz, integral_const_mul, heCross]
    change (∫ x, K (x - y) ^ 2) + (∫ x, K (x - z) ^ 2) - _ = _
    rw [hsqInt, hsqInt]
    ring
  have hp2 : P ^ 2 = Real.pi ^ ((n : ℝ) / 2) := by
    dsimp [P]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    push_cast
    ring
  have hq2 : Q ^ 2 = Real.sqrt C.det := by
    dsimp [Q]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hd.le]
    norm_num
  have hId : I ≤ (P ^ 2 * Q ^ 2)⁻¹ := by
    have hp4 : (P ^ 2) ^ 2 = Real.pi ^ n := by
      rw [hp2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_natCast _ n]
      congr 1
      push_cast
      ring
    have hq4 : (Q ^ 2) ^ 2 = C.det := by rw [hq2, Real.sq_sqrt hd.le]
    have hn : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hD2 : D ^ 2 = 2 ^ n * (P ^ 2) ^ 2 * (Q ^ 2) ^ 2 := by
      dsimp [D]
      rw [Real.sq_sqrt (by positivity), mul_pow, hp4, hq4]
    change (Real.sqrt C.det * Real.pi ^ ((n : ℝ) / 2)) / D ^ 2 ≤ _
    rw [← hp2, ← hq2, hD2, ← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ (P ^ 2) ^ 2 * (Q ^ 2) ^ 2 by positivity)]
  have hv : ‖T v‖ ^ 2 ≤ M * dist y z ^ 2 / 4 := by
    have hbd : ‖T (y - z)‖ ^ 2 ≤ M * ‖y - z‖ ^ 2 := by
      rw [← hT, ← Matrix.inner_toEuclideanCLM]
      refine (real_inner_le_norm _ _).trans ?_
      exact (mul_le_mul_of_nonneg_left
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) C⁻¹).le_opNorm (y - z))
        (norm_nonneg _)).trans_eq (by
          dsimp [M]; ring)
    dsimp [v]
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_pow, dist_eq_norm]
    linarith
  let A := Real.sqrt M / (Real.sqrt 2 * P * Q) * dist y z
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA2 : A ^ 2 = 2 * ((P ^ 2 * Q ^ 2)⁻¹) * (M * dist y z ^ 2 / 4) := by
    dsimp [A]
    rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ M),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    ring
  have hBound : (∫ x, (Ky x - Kz x) ^ 2) ≤ A ^ 2 := by
    rw [heDiff, hA2]
    have hExp : 1 - Real.exp (-‖T v‖ ^ 2) ≤ ‖T v‖ ^ 2 := by
      linarith [Real.add_one_le_exp (-‖T v‖ ^ 2)]
    calc
      _ ≤ 2 * I * ‖T v‖ ^ 2 := mul_le_mul_of_nonneg_left hExp (by positivity)
      _ ≤ _ := by gcongr
  change eLpNorm (fun x => Ky x - Kz x) 2 volume ≤ ENNReal.ofReal A
  rw [eLpNorm_two_formula (by
    exact ((hmK.comp (continuous_id.sub continuous_const)).sub
      (hmK.comp (continuous_id.sub continuous_const))).aestronglyMeasurable),
    ← ENNReal.rpow_le_rpow_iff (show 0 < (2 : ℝ) by norm_num),
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    show ∀ r : ℝ≥0∞, r ^ (2 : ℝ) = r ^ (2 : ℕ) from fun r => by
      simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast r 2,
    ← ENNReal.ofReal_pow hA]
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hiDiff (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hBound

/-- Proposition 5, p. 20. A Lipschitz kernel with compact support has `L²`-Lipschitz translates. -/
theorem proposition5 (K : Euc n → ℝ) {a : ℝ≥0} (hK : LipschitzWith a K)
    (hsupp : HasCompactSupport K) (y z : Euc n) :
    eLpNorm (fun x => K (x - y) - K (x - z)) 2 volume ≤
      (a : ℝ≥0∞) * (2 * volume (Function.support K)) ^ (1 / 2 : ℝ) * edist y z := by
  have _ := hsupp
  let f : Euc n → ℝ := fun x => K (x - y) - K (x - z)
  let S := Function.support K
  let U := (fun x : Euc n => x - y) ⁻¹' S ∪ (fun x : Euc n => x - z) ⁻¹' S
  have hS : MeasurableSet S := measurableSet_support hK.continuous.measurable
  have hU : volume U ≤ 2 * volume S := by
    refine (measure_union_le _ _).trans_eq ?_
    rw [(measurePreserving_sub_right volume y).measure_preimage hS.nullMeasurableSet,
      (measurePreserving_sub_right volume z).measure_preimage hS.nullMeasurableSet, two_mul]
  have hf : Continuous f := (hK.continuous.comp (continuous_id.sub continuous_const)).sub
    (hK.continuous.comp (continuous_id.sub continuous_const))
  have hsub : Function.support f ⊆ U := by
    intro x hx
    by_contra h
    have hy : K (x - y) = 0 := not_not.mp fun hy => h (Or.inl hy)
    have hz : K (x - z) = 0 := not_not.mp fun hz => h (Or.inr hz)
    exact hx (sub_eq_zero.mpr (hy.trans hz.symm))
  change eLpNorm f 2 volume ≤ _
  rw [← eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable hsub]
  have hb : ∀ᵐ x ∂volume.restrict U, ‖f x‖ₑ ≤ (a : ℝ≥0∞) * edist y z :=
    Filter.Eventually.of_forall fun x => by
      have hd : edist (x - y) (x - z) = edist y z := by
        rw [edist_comm y z, edist_eq_enorm_sub, edist_eq_enorm_sub, sub_sub_sub_cancel_left]
      simpa [f, hd, edist_eq_enorm_sub (K (x - y)) (K (x - z))] using hK (x - y) (x - z)
  refine (eLpNorm_le_of_ae_enorm_bound hf.measurable.aestronglyMeasurable hb).trans ?_
  rw [smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [show ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) by norm_num]
  rw [mul_right_comm]
  gcongr

end P2306_03801
