import P2306_03801.Basic

/-!
# 2306.03801, Section 2: Kantorovich–Rubinstein norms of point measures
-/

open MeasureTheory P2112_11901
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2306_03801

variable {n : ℕ}

private theorem lpDist_mono {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p)
    (x y : Grade n) : lpDist p x y ≤ lpDist q x y := by
  by_cases htop : p = ⊤
  · subst p
    let : Fact (1 ≤ q) := ⟨hq⟩
    unfold lpDist
    rw [PiLp.edist_eq_iSup]
    exact iSup_le fun i => PiLp.edist_apply_le (WithLp.toLp q x) (WithLp.toLp q y) i
  have hqtop : q ≠ ⊤ := ne_of_lt (hqp.trans_lt (lt_top_iff_ne_top.mpr htop))
  have hP : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le (hq.trans hqp))) htop
  have hQ : 0 < q.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hq)) hqtop
  have hQP := ENNReal.toReal_mono htop hqp
  unfold lpDist
  rw [PiLp.edist_eq_sum hP, PiLp.edist_eq_sum hQ]
  let a : Fin n → ℝ≥0∞ := fun i => edist (x i) (y i) ^ q.toReal
  let S : ℝ≥0∞ := ∑ i, a i
  let r : ℝ := p.toReal / q.toReal
  have hr : 1 ≤ r := (le_div_iff₀ hQ).2 (by simpa using hQP)
  have hrq : q.toReal * r = p.toReal := by dsimp [r]; field_simp
  have hpr : (1 / q.toReal) * p.toReal = r := by dsimp [r]; ring
  change (∑ i, edist (x i) (y i) ^ p.toReal) ^ (1 / p.toReal) ≤ S ^ (1 / q.toReal)
  rw [← ENNReal.rpow_le_rpow_iff hP, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    hpr, one_div_mul_cancel hP.ne', ENNReal.rpow_one]
  calc
    ∑ i, edist (x i) (y i) ^ p.toReal = ∑ i, a i ^ r := by
      simp only [a, ← ENNReal.rpow_mul, hrq]
    _ ≤ ∑ i, a i * S ^ (r - 1) := by
      apply Finset.sum_le_sum
      intro i hi
      conv_lhs => rw [show r = 1 + (r - 1) by ring, ENNReal.rpow_add_of_nonneg _ _
        zero_le_one (sub_nonneg.mpr hr), ENNReal.rpow_one]
      exact mul_le_mul_right (ENNReal.rpow_le_rpow
        (Finset.single_le_sum (fun _ _ => bot_le) hi) (sub_nonneg.mpr hr)) _
    _ = S ^ r := by
      rw [← Finset.sum_mul]
      change S * S ^ (r - 1) = S ^ r
      calc
        S * S ^ (r - 1) = S ^ (1 + (r - 1)) := by
          rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr hr), ENNReal.rpow_one]
        _ = S ^ r := by congr 1; ring

private theorem lpDist_pt {p : ℝ≥0∞} (hp : 1 ≤ p) (a b : ℝ) :
    lpDist p (pt a) (pt b) = edist a b := by
  unfold lpDist
  by_cases htop : p = ⊤
  · subst p
    rw [PiLp.edist_eq_iSup, iSup_unique]
    rfl
  have hP : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp)) htop
  rw [PiLp.edist_eq_sum hP, Fin.sum_univ_one]
  change (edist a b ^ p.toReal) ^ (1 / p.toReal) = _
  rw [← ENNReal.rpow_mul, mul_div_cancel₀ 1 hP.ne', ENNReal.rpow_one]

/-- Remark 1, p. 5. The Kantorovich–Rubinstein norm decreases as `p` grows. Results used: the
`ℓ^p` norms decrease in `p`. -/
theorem remark1_mono {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p) (μ : SignedMeasure (Grade n)) :
    krNorm p μ ≤ krNorm q μ := by
  unfold krNorm krNormWith couplingCost
  exact iInf_mono fun ψ => iInf_mono fun _ => lintegral_mono fun z => lpDist_mono hq hqp z.1 z.2

/-- Remark 1, p. 5. For `n = 1` the Kantorovich–Rubinstein norm does not depend on `p`. Results
used: all `ℓ^p` norms agree on `ℝ`. -/
theorem remark1_one {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (μ : SignedMeasure (Grade 1)) :
    krNorm p μ = krNorm q μ := by
  have h : lpDist (n := 1) p = lpDist q := by
    funext x y
    have eqPt (z : Grade 1) : pt (z 0) = z := by
      funext i
      rw [show i = 0 from Subsingleton.elim _ _]
      rfl
    rw [← eqPt x, ← eqPt y, lpDist_pt hp, lpDist_pt hq]
  unfold krNorm
  rw [h]

private theorem atom_matrix {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    [MeasurableSingletonClass X] (x y : ι → X) (ψ : Measure (X × X))
    (hx : ψ.map Prod.fst = ∑ i, Measure.dirac (x i))
    (hy : ψ.map Prod.snd = ∑ j, Measure.dirac (y j)) (c : X → X → ℝ≥0∞) :
    ∃ W : ι → ι → ℝ≥0∞, (∀ i, ∑ j, W i j = 1) ∧ (∀ j, ∑ i, W i j = 1) ∧
      (∫⁻ z, c z.1 z.2 ∂ψ) = ∑ i, ∑ j, W i j * c (x i) (y j) := by
  let pointRange (x : ι → X) : Finset X := Finset.univ.image x
  let pointMultiplicity (x : ι → X) (a : X) : ℝ≥0∞ :=
    ∑ _i ∈ Finset.univ.filter (fun i => x i = a), 1
  have mem_pointRange (x : ι → X) (i : ι) : x i ∈ pointRange x :=
    Finset.mem_image_of_mem x (Finset.mem_univ i)
  have pointMultiplicity_ne_zero (x : ι → X) {a : X}
      (ha : a ∈ pointRange x) : pointMultiplicity x a ≠ 0 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    have hi : i ∈ Finset.univ.filter (fun j => x j = x i) := by simp
    have h : 1 ≤ pointMultiplicity x (x i) :=
      Finset.single_le_sum (f := fun _ => (1 : ℝ≥0∞)) (fun _ _ => bot_le) hi
    exact ne_of_gt (zero_lt_one.trans_le h)
  have pointMultiplicity_ne_top (x : ι → X) (a : X) : pointMultiplicity x a ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.one_ne_top
  have sum_inverse_fiber (x : ι → X) (f : X → ℝ≥0∞) :
      (∑ i, (pointMultiplicity x (x i))⁻¹ * f (x i)) = ∑ a ∈ pointRange x, f a := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun i _ => mem_pointRange x i)]
    apply Finset.sum_congr rfl
    intro a ha
    calc
      ∑ i ∈ Finset.univ.filter (fun i => x i = a), (pointMultiplicity x (x i))⁻¹ * f (x i) =
          ∑ i ∈ Finset.univ.filter (fun i => x i = a), (1 : ℝ≥0∞) * ((pointMultiplicity x a)⁻¹ * f a) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [(Finset.mem_filter.mp hi).2]
      _ = f a := by
        rw [← Finset.sum_mul]
        change pointMultiplicity x a * ((pointMultiplicity x a)⁻¹ * f a) = f a
        rw [← mul_assoc, ENNReal.mul_inv_cancel (pointMultiplicity_ne_zero x ha)
          (pointMultiplicity_ne_top x a), one_mul]
  have pointMultiplicity_eq (x : ι → X) (a : X) :
      (∑ i, Measure.dirac (x i)) {a} = pointMultiplicity x a := by
    rw [← lintegral_indicator_one (measurableSet_singleton a), lintegral_finsetSum_measure]
    dsimp only [pointMultiplicity]
    rw [Finset.sum_filter]
    simp only [lintegral_dirac, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
  have ae_pointRange (x : ι → X) : ∀ᵐ a ∂(∑ i, Measure.dirac (x i)), a ∈ pointRange x := by
    rw [ae_finsetSum_measure_iff]
    intro i _
    exact (ae_dirac_iff (pointRange x).finite_toSet.measurableSet).2 (mem_pointRange x i)
  let A := pointRange x
  let B := pointRange y
  let m : X → X → ℝ≥0∞ := fun a b => ψ {(a, b)}
  have haeX : ∀ᵐ z ∂ψ, z.1 ∈ A :=
    ae_of_ae_map measurable_fst.aemeasurable (hx ▸ ae_pointRange x)
  have haeY : ∀ᵐ z ∂ψ, z.2 ∈ B :=
    ae_of_ae_map measurable_snd.aemeasurable (hy ▸ ae_pointRange y)
  have hψ : ψ = ∑ z ∈ A ×ˢ B, ψ {z} • Measure.dirac z := by
    apply Measure.ae_mem_finset_iff.mp
    filter_upwards [haeX, haeY] with z hz₁ hz₂
    exact Finset.mem_product.mpr ⟨hz₁, hz₂⟩
  have integralAtoms (f : X × X → ℝ≥0∞) :
      (∫⁻ z, f z ∂ψ) = ∑ a ∈ A, ∑ b ∈ B, m a b * f (a, b) := by
    conv_lhs => rw [hψ]
    rw [lintegral_finsetSum_measure, Finset.sum_product]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, m]
  have row (a : X) (ha : a ∈ A) : (∑ b ∈ B, m a b) = pointMultiplicity x a := by
    have hmap := Measure.map_apply (μ := ψ) measurable_fst (measurableSet_singleton a)
    rw [hx, pointMultiplicity_eq] at hmap
    rw [hmap, ← lintegral_indicator_one (measurable_fst (measurableSet_singleton a)), integralAtoms]
    rw [Finset.sum_eq_single (s := A) a]
    · simp
    · intro a' _ hne
      simp [hne]
    · exact fun h => (h ha).elim
  have col (b : X) (hb : b ∈ B) : (∑ a ∈ A, m a b) = pointMultiplicity y b := by
    have hmap := Measure.map_apply (μ := ψ) measurable_snd (measurableSet_singleton b)
    rw [hy, pointMultiplicity_eq] at hmap
    rw [hmap, ← lintegral_indicator_one (measurable_snd (measurableSet_singleton b)),
      integralAtoms, Finset.sum_comm (s := A) (t := B), Finset.sum_eq_single (s := B) b]
    · simp
    · intro b' _ hne
      simp [hne]
    · exact fun h => (h hb).elim
  let dx : X → ℝ≥0∞ := fun a => (pointMultiplicity x a)⁻¹
  let dy : X → ℝ≥0∞ := fun b => (pointMultiplicity y b)⁻¹
  let W : ι → ι → ℝ≥0∞ := fun i j => dx (x i) * (dy (y j) * m (x i) (y j))
  refine ⟨W, ?_, ?_, ?_⟩
  · intro i
    simp only [W, ← Finset.mul_sum]
    rw [show (∑ j, dy (y j) * m (x i) (y j)) = ∑ b ∈ B, m (x i) b from
      sum_inverse_fiber y (m (x i)), row _ (mem_pointRange x i)]
    exact ENNReal.inv_mul_cancel (pointMultiplicity_ne_zero x (mem_pointRange x i))
      (pointMultiplicity_ne_top x (x i))
  · intro j
    simp only [W, mul_left_comm (dx _) (dy _), ← Finset.mul_sum]
    rw [show (∑ i, dx (x i) * m (x i) (y j)) = ∑ a ∈ A, m a (y j) from
      sum_inverse_fiber x (fun a => m a (y j)), col _ (mem_pointRange y j)]
    exact ENNReal.inv_mul_cancel (pointMultiplicity_ne_zero y (mem_pointRange y j))
      (pointMultiplicity_ne_top y (y j))
  · rw [integralAtoms]
    simp only [W, mul_assoc, ← Finset.mul_sum]
    have h (a : X) : (∑ j, dy (y j) * (m a (y j) * c a (y j))) =
        ∑ b ∈ B, m a b * c a b := sum_inverse_fiber y (fun b => m a b * c a b)
    simp_rw [h]
    exact (sum_inverse_fiber x (fun a => ∑ b ∈ B, m a b * c a b)).symm

private theorem assignment_lower {ι : Type*} [Fintype ι] (c W : ι → ι → ℝ≥0∞)
    (hr : ∀ i, ∑ j, W i j = 1) (hc : ∀ j, ∑ i, W i j = 1) :
    (⨅ γ : Equiv.Perm ι, ∑ i, c i (γ i)) ≤ ∑ i, ∑ j, W i j * c i j := by
  let M : Matrix ι ι ℝ := fun i j => (W i j).toReal
  have hfin (i j : ι) : W i j ≠ ⊤ := by
    have h := ENNReal.sum_ne_top.mp (hr i ▸ ENNReal.one_ne_top) j (Finset.mem_univ j)
    exact h
  have hM : M ∈ doublyStochastic ℝ ι := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ => ENNReal.toReal_nonneg, ?_, ?_⟩
    · intro i
      change (∑ j, (W i j).toReal) = 1
      rw [← ENNReal.toReal_sum (fun j _ => hfin i j), hr i, ENNReal.toReal_one]
    · intro j
      change (∑ i, (W i j).toReal) = 1
      rw [← ENNReal.toReal_sum (fun i _ => hfin i j), hc j, ENNReal.toReal_one]
  obtain ⟨w, hw₀, hw₁, hM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  let w' : Equiv.Perm ι → ℝ≥0∞ := fun γ => ENNReal.ofReal (w γ)
  have hw' : ∑ γ, w' γ = 1 := by
    simp only [w', ← ENNReal.ofReal_sum_of_nonneg (fun γ _ => hw₀ γ), hw₁, ENNReal.ofReal_one]
  have hW (i j : ι) : W i j = ∑ γ, if γ i = j then w' γ else 0 := by
    have hij := congrArg (fun m : Matrix ι ι ℝ => m i j) hM
    have hij' : (∑ γ, if γ i = j then w γ else 0) = (W i j).toReal := by
      simpa [Matrix.sum_apply, Matrix.smul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        M, mul_ite] using hij
    rw [← ENNReal.ofReal_toReal (hfin i j), ← hij', ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl fun γ _ => by split <;> simp_all [w']
    · intro γ _
      split <;> simp_all
  let C : ℝ≥0∞ := ⨅ γ : Equiv.Perm ι, ∑ i, c i (γ i)
  calc
    C = ∑ γ, w' γ * C := by rw [← Finset.sum_mul, hw', one_mul]
    _ ≤ ∑ γ, w' γ * ∑ i, c i (γ i) :=
      Finset.sum_le_sum fun γ _ => mul_le_mul_right (iInf_le _ γ) _
    _ = ∑ i, ∑ j, W i j * c i j := by
      simp only [hW, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun γ i => w' γ * c i (γ i))]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro γ _
      rw [Finset.sum_eq_single (γ i)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp

/-- Proposition 1, p. 5, and Appendix A.3, p. 16. For a point measure the Kantorovich–Rubinstein
norm is an optimal assignment. Results used: Birkhoff–von Neumann, cited as [57, Proposition 2.1]. -/
theorem proposition1 {p : ℝ≥0∞} (hp : 1 ≤ p) {k : ℕ} (x y : Fin k → Grade n)
    (μ : SignedMeasure (Grade n))
    (hpos : μ.toJordanDecomposition.posPart = ∑ i, Measure.dirac (x i))
    (hneg : μ.toJordanDecomposition.negPart = ∑ i, Measure.dirac (y i)) :
    krNorm p μ = ⨅ γ : Equiv.Perm (Fin k), ∑ i, lpDist p (x i) (y (γ i)) := by
  unfold krNorm krNormWith couplingCost
  rw [hpos, hneg]
  apply le_antisymm
  · refine le_iInf fun γ => ?_
    let ψ : Measure (Grade n × Grade n) := ∑ i, Measure.dirac (x i, y (γ i))
    have hψ : ψ.map Prod.fst = (∑ i, Measure.dirac (x i)) ∧
        ψ.map Prod.snd = ∑ j, Measure.dirac (y j) := by
      constructor
      · simp [ψ, Measure.map_finset_sum' measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst]
      · simp only [ψ, Measure.map_finset_sum' measurable_snd.aemeasurable, Measure.map_dirac' measurable_snd]
        exact Equiv.sum_comp γ fun j => Measure.dirac (y j)
    have hle := iInf₂_le ψ hψ (f := fun ψ (_ : ψ.map Prod.fst = (∑ i, Measure.dirac (x i)) ∧
        ψ.map Prod.snd = ∑ j, Measure.dirac (y j)) => ∫⁻ z, lpDist p z.1 z.2 ∂ψ)
    simpa [ψ, lintegral_finsetSum_measure, lintegral_dirac] using hle
  · refine le_iInf fun ψ => le_iInf fun hψ => ?_
    obtain ⟨W, hr, hc, heq⟩ := atom_matrix x y ψ hψ.1 hψ.2 (lpDist p)
    rw [heq]
    exact assignment_lower (fun i j => lpDist p (x i) (y j)) W hr hc

private theorem abs_uncross {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    |a - c| + |b - d| ≤ |a - d| + |b - c| := by
  rcases abs_cases (a - c) with ⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩ <;>
  rcases abs_cases (b - d) with ⟨h₂, h₂'⟩ | ⟨h₂, h₂'⟩ <;>
  rcases abs_cases (a - d) with ⟨h₃, h₃'⟩ | ⟨h₃, h₃'⟩ <;>
  rcases abs_cases (b - c) with ⟨h₄, h₄'⟩ | ⟨h₄, h₄'⟩ <;> linarith

private theorem sorted_abs_assignment {ι : Type*} [LinearOrder ι] (x y : ι → ℝ)
    (hx : Monotone x) (hy : Monotone y) (s : Finset ι) (γ : Equiv.Perm ι)
    (hγ : ∀ i, γ i ∈ s ↔ i ∈ s) :
    (∑ i ∈ s, |x i - y i|) ≤ ∑ i ∈ s, |x i - y (γ i)| := by
  induction s using Finset.induction_on_min generalizing γ with
  | empty => simp
  | insert a t hmin ih =>
    have hat : a ∉ t := fun h => (lt_irrefl a) (hmin a h)
    let cost (δ : Equiv.Perm ι) (i : ι) : ℝ := |x i - y (δ i)|
    let s := insert a t
    have ha : a ∈ s := Finset.mem_insert_self a t
    have fixed (δ : Equiv.Perm ι) (hd : ∀ i, δ i ∈ s ↔ i ∈ s) (hda : δ a = a) :
        (∑ i ∈ s, |x i - y i|) ≤ ∑ i ∈ s, cost δ i := by
      have hd' (i : ι) : δ i ∈ t ↔ i ∈ t := by
        have hiff : δ i = a ↔ i = a := by
          simpa only [hda] using (δ.apply_eq_iff_eq (x := i) (y := a))
        have h := hd i
        change (δ i ∈ insert a t ↔ i ∈ insert a t) at h
        simp only [Finset.mem_insert, hiff] at h
        by_cases hi : i = a
        · subst i
          simp [hda]
        · simpa [hi] using h
      change (∑ i ∈ insert a t, |x i - y i|) ≤ ∑ i ∈ insert a t, cost δ i
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      exact add_le_add (by simp [cost, hda]) (ih δ hd')
    change (∑ i ∈ s, |x i - y i|) ≤ ∑ i ∈ s, cost γ i
    by_cases hfix : γ a = a
    · exact fixed γ hγ hfix
    let b := γ.symm a
    have hba : γ b = a := γ.apply_symm_apply a
    have hb : b ∈ s := (hγ b).1 (by rw [hba]; exact ha)
    have hbne : b ≠ a := fun h => hfix (h ▸ hba)
    have hbt : b ∈ t := (Finset.mem_insert.mp hb).resolve_left hbne
    have hγa : γ a ∈ t := (Finset.mem_insert.mp ((hγ a).2 ha)).resolve_left hfix
    let τ := (Equiv.swap a b).trans γ
    have hτa : τ a = a := by simp [τ, hba]
    have hτb : τ b = γ a := by simp [τ]
    have hτ (i : ι) : τ i ∈ s ↔ i ∈ s := by
      by_cases hia : i = a
      · subst i
        simp [hτa]
      by_cases hib : i = b
      · subst i
        exact iff_of_true (by rw [hτb]; exact (hγ a).2 ha) hb
      simpa only [τ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hia hib] using hγ i
    refine (fixed τ hτ hτa).trans ?_
    change (∑ i ∈ insert a t, cost τ i) ≤ ∑ i ∈ insert a t, cost γ i
    rw [Finset.sum_insert hat, Finset.sum_insert hat, ← Finset.sum_erase_add t (cost τ) hbt,
      ← Finset.sum_erase_add t (cost γ) hbt]
    have hrest : (∑ i ∈ t.erase b, cost τ i) = ∑ i ∈ t.erase b, cost γ i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hh := Finset.mem_erase.mp hi
      simp [cost, τ, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (hmin i hh.2)) hh.1]
    rw [hrest]
    have hswap : cost τ a + cost τ b ≤ cost γ a + cost γ b := by
      simp only [cost, hτa, hτb, hba]
      exact abs_uncross (hx (hmin b hbt).le) (hy (hmin (γ a) hγa).le)
    linarith

/-- Proposition 1, p. 5, and Appendix A.3, p. 16. On the line, sorted lists are optimally matched
by the identity. Results used: the first part and [57, Remark 2.30]. -/
theorem proposition1_line {p : ℝ≥0∞} (hp : 1 ≤ p) {k : ℕ} (x y : Fin k → ℝ)
    (hx : Monotone x) (hy : Monotone y) (μ : SignedMeasure (Grade 1))
    (hpos : μ.toJordanDecomposition.posPart = ∑ i, Measure.dirac (pt (x i)))
    (hneg : μ.toJordanDecomposition.negPart = ∑ i, Measure.dirac (pt (y i))) :
    krNorm p μ = ∑ i, lpDist p (pt (x i)) (pt (y i)) := by
  rw [proposition1 hp (pt ∘ x) (pt ∘ y) μ hpos hneg]
  apply le_antisymm
  · exact iInf_le _ (Equiv.refl (Fin k))
  · refine le_iInf fun γ => ?_
    simp only [Function.comp_apply, lpDist_pt hp, edist_dist, Real.dist_eq,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (sorted_abs_assignment x y hx hy Finset.univ γ (by simp))

end P2306_03801
