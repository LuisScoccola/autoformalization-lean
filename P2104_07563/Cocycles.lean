import P2104_07563.Appendix

/-!
# Sections 3 and 4 of 2104.07563: approximate cocycles, local trivializations and classifying maps

Lemmas 4.6 and 4.7 (independence of the enumeration of the cover) are not stated, because covers
are indexed by a fixed `Fintype`. Remark 4.22 (colimit over covers) and Lemmas 4.23–4.26 (internal
steps of Theorem 4.27) are not stated.
-/

open Matrix Set
open scoped ENNReal NNReal Classical

noncomputable section

namespace P2104_07563

variable {B : Type} [TopologicalSpace B] {ι : Type} [Fintype ι] {U : ι → Set B} {d : ℕ}

open scoped Matrix.Norms.Frobenius in
private theorem frob_norm {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frob A = ‖A‖ := by
  rw [Matrix.frobenius_norm_def, frob, Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs, sq_abs]

open scoped Matrix.Norms.Frobenius in
private theorem frob_smul {m n : Type} [Fintype m] [Fintype n] (r : ℝ) (A : Matrix m n ℝ) :
    frob (r • A) = |r| * frob A := by
  simp only [frob_norm, norm_smul, Real.norm_eq_abs]

open scoped Matrix.Norms.Frobenius in
private theorem frob_sum_le {m n κ : Type} [Fintype m] [Fintype n] (s : Finset κ)
    (A : κ → Matrix m n ℝ) : frob (∑ i ∈ s, A i) ≤ ∑ i ∈ s, frob (A i) := by
  simpa only [frob_norm] using norm_sum_le s A

open scoped Matrix.Norms.Frobenius in
private theorem frob_transpose {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frob Aᵀ = frob A := by simp only [frob_norm, Matrix.frobenius_norm_transpose]

open scoped Matrix.Norms.Frobenius in
private theorem frob_sub_comm {m n : Type} [Fintype m] [Fintype n] (A C : Matrix m n ℝ) :
    frob (A - C) = frob (C - A) := by simp only [frob_norm, norm_sub_rev]

private theorem frob_zero {m n : Type} [Fintype m] [Fintype n] :
    frob (0 : Matrix m n ℝ) = 0 := by simp [frob]

open scoped Matrix.Norms.Frobenius in
private theorem fd_triangle {m n : Type} [Fintype m] [Fintype n] (A C D : Matrix m n ℝ) :
    ENNReal.ofReal (frob (A - D)) ≤ ENNReal.ofReal (frob (A - C)) + ENNReal.ofReal (frob (C - D)) := by
  simp only [frob_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_add_norm_sub A C D)

private theorem close_symm {m n : Type} [Fintype m] [Fintype n] {ε : ℝ≥0∞}
    {A C : Matrix m n ℝ} (h : close ε A C) : close ε C A := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rwa [frob_sub_comm])

private theorem close_le {m n : Type} [Fintype m] [Fintype n] {ε : ℝ≥0∞}
    {A C : Matrix m n ℝ} (h : close ε A C) : ENNReal.ofReal (frob (A - C)) ≤ ε := by
  rcases h with rfl | h
  · simp [frob_zero]
  · exact h.le

private theorem close_mono {m n : Type} [Fintype m] [Fintype n] {ε δ : ℝ≥0∞}
    {A C : Matrix m n ℝ} (h : close ε A C) (hle : ε ≤ δ) : close δ A C :=
  h.imp_right (fun ht => ht.trans_le hle)

private theorem close_triangle {m n : Type} [Fintype m] [Fintype n] {ε δ : ℝ≥0∞}
    {A C D : Matrix m n ℝ} (h₁ : close ε A C) (h₂ : close δ C D) : close (ε + δ) A D := by
  rcases h₁ with rfl | h₁
  · exact close_mono h₂ (by simp)
  rcases h₂ with rfl | h₂
  · exact close_mono (Or.inr h₁) (by simp)
  exact Or.inr ((fd_triangle A C D).trans_lt (ENNReal.add_lt_add h₁ h₂))

private theorem orth_right {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Orth d) : Q * Qᵀ = 1 :=
  mul_eq_one_comm.mp (show Qᵀ * Q = 1 from hQ)

private theorem orth_transpose {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Orth d) : Qᵀ ∈ Orth d := by
  change Qᵀᵀ * Qᵀ = 1
  simpa only [transpose_transpose] using orth_right hQ

private theorem st_mul {n : Type} [Fintype n] {M : Matrix n (Fin d) ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ St d n) (hQ : Q ∈ Orth d) : M * Q ∈ St d n := by
  change (M * Q)ᵀ * (M * Q) = 1
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ M, show Mᵀ * M = 1 from hM, Matrix.one_mul]
  exact hQ

private theorem frob_mul_orth {n : Type} [Fintype n] (A : Matrix n (Fin d) ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Orth d) : frob (A * Q) = frob A := by
  rw [← frob_transpose (A * Q), transpose_mul, (lemmaA_5 Qᵀ (orth_transpose hQ) Aᵀ 0).1,
    frob_transpose]

private theorem close_right_mul {n : Type} [Fintype n] {ε : ℝ≥0∞} {A C : Matrix n (Fin d) ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (h : close ε A C) (hQ : Q ∈ Orth d) : close ε (A * Q) (C * Q) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  exact Or.inr (by rwa [← Matrix.sub_mul, frob_mul_orth _ hQ])

private theorem close_left_mul {n : Type} [Fintype n] {ε : ℝ≥0∞}
    {A C : Matrix (Fin d) (Fin d) ℝ} {Q : Matrix n (Fin d) ℝ}
    (hQ : Q ∈ St d n) : close ε (Q * A) (Q * C) ↔ close ε A C := by
  have hnorm : frob (Q * A - Q * C) = frob (A - C) := by
    rw [← Matrix.mul_sub, (lemmaA_5 Q hQ (A - C) 0).1]
  have hinj : Q * A = Q * C ↔ A = C := by
    constructor
    · intro h
      simpa only [← Matrix.mul_assoc, (show Qᵀ * Q = 1 from hQ), Matrix.one_mul] using congrArg (Qᵀ * ·) h
    · exact congrArg (Q * ·)
  simp only [close, hinj, hnorm]

private theorem witness_compress {n : Type} [Fintype n] {ε : ℝ≥0∞}
    {M N : Matrix n (Fin d) ℝ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ St d n) (h : close ε (M * Q) N) : close ε Q (Mᵀ * N) := by
  have he : Mᵀ * (M * Q) = Q := by rw [← Matrix.mul_assoc, (show Mᵀ * M = 1 from hM), Matrix.one_mul]
  rcases h with h | h
  · exact Or.inl (he.symm.trans (congrArg (Mᵀ * ·) h))
  apply Or.inr
  rw [← he, ← Matrix.mul_sub]
  exact (ENNReal.ofReal_le_ofReal (lemmaA_5 M hM 0 (M * Q - N)).2).trans_lt h

private theorem dz_point {m n : Type} [Fintype m] [Fintype n]
    (W V : ι → ι → B → Matrix m n ℝ) (i j : ι) (y : B) (hy : y ∈ U i ∩ U j) :
    ENNReal.ofReal (frob (W i j y - V i j y)) ≤ dZ U W V :=
  (le_iSup (fun _ : y ∈ U i ∩ U j => ENNReal.ofReal (frob (W i j y - V i j y))) hy).trans
    ((le_iSup (fun y => ⨆ _ : y ∈ U i ∩ U j, ENNReal.ofReal (frob (W i j y - V i j y))) y).trans
      ((le_iSup (fun j => ⨆ y, ⨆ _ : y ∈ U i ∩ U j, ENNReal.ofReal (frob (W i j y - V i j y))) j).trans
        (le_iSup (fun i => ⨆ j, ⨆ y, ⨆ _ : y ∈ U i ∩ U j,
          ENNReal.ofReal (frob (W i j y - V i j y))) i)))

private theorem frob_nonneg {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frob A := Real.sqrt_nonneg _

open scoped Matrix.Norms.Frobenius in
private theorem close_of_frob_le {m n : Type} [Fintype m] [Fintype n] {ε : ℝ≥0∞}
    {A C D E : Matrix m n ℝ} (h : close ε A C)
    (hle : frob (D - E) ≤ frob (A - C)) : close ε D E := by
  rcases h with h | h
  · left
    have hz : frob (D - E) = 0 := by
      subst C
      exact le_antisymm (by simpa [frob_zero] using hle) (frob_nonneg _)
    simpa only [frob_norm, norm_eq_zero, sub_eq_zero] using hz
  · exact Or.inr ((ENNReal.ofReal_le_ofReal hle).trans_lt h)

private theorem dt_point {m n : Type} [Fintype m] [Fintype n]
    (Φ Ψ : ι → B → Matrix m n ℝ) (i : ι) (y : B) (hy : y ∈ U i) :
    ENNReal.ofReal (frob (Φ i y - Ψ i y)) ≤ dT U Φ Ψ :=
  (le_iSup (fun _ : y ∈ U i => ENNReal.ofReal (frob (Φ i y - Ψ i y))) hy).trans
    ((le_iSup (fun y => ⨆ _ : y ∈ U i, ENNReal.ofReal (frob (Φ i y - Ψ i y))) y).trans
      (le_iSup (fun i => ⨆ y, ⨆ _ : y ∈ U i, ENNReal.ofReal (frob (Φ i y - Ψ i y))) i))

private theorem sum_partition (ϕ : PartitionOfUnity ι B) (y : B) : ∑ i, ϕ i y = 1 := by
  simpa only [finsum_eq_sum_of_fintype] using ϕ.sum_eq_one (mem_univ y)

private theorem partition_zero (ϕ : PartitionOfUnity ι B) (hϕ : ϕ.IsSubordinate U)
    (i : ι) (y : B) (hy : y ∉ U i) : ϕ i y = 0 := by
  by_contra h
  exact hy (hϕ i (subset_tsupport (ϕ i) (show y ∈ Function.support (ϕ i) from h)))

private theorem weighted_sum_sq {m : Type} [Fintype m] (ϕ : PartitionOfUnity ι B) (y : B)
    (A : ι → Matrix m (Fin d) ℝ) :
    (∑ p : ι × m, ∑ b, (Real.sqrt (ϕ p.1 y) * A p.1 p.2 b) ^ 2) =
      ∑ i, ϕ i y * frob (A i) ^ 2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have hn : 0 ≤ ∑ a, ∑ b, A i a b ^ 2 := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [frob, Real.sq_sqrt hn]
  simp_rw [mul_pow, Real.sq_sqrt (ϕ.nonneg i y), Finset.mul_sum]

private theorem weighted_sq_le {m : Type} [Fintype m] (ϕ : PartitionOfUnity ι B) (y : B)
    (A : ι → Matrix m (Fin d) ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, ϕ i y ≠ 0 → frob (A i) ≤ r) :
    frob (of (fun p : ι × m => fun b => Real.sqrt (ϕ p.1 y) * A p.1 p.2 b)) ≤ r := by
  rw [frob, Real.sqrt_le_left hr]
  simp only [of_apply]
  rw [weighted_sum_sq]
  calc
    _ ≤ ∑ i, ϕ i y * r ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : ϕ i y = 0
      · simp [hi]
      · exact mul_le_mul_of_nonneg_left (by nlinarith [h i hi, frob_nonneg (A i)]) (ϕ.nonneg i y)
    _ = r ^ 2 := by rw [← Finset.sum_mul, sum_partition, one_mul]

private theorem triv_sub {m : Type} (ϕ : PartitionOfUnity ι B) (y : B)
    (A C : ι → Matrix m (Fin d) ℝ) :
    (of (fun p : ι × m => fun b => Real.sqrt (ϕ p.1 y) * A p.1 p.2 b)) -
      (of (fun p : ι × m => fun b => Real.sqrt (ϕ p.1 y) * C p.1 p.2 b)) =
      of (fun p : ι × m => fun b => Real.sqrt (ϕ p.1 y) * (A p.1 - C p.1) p.2 b) := by
  ext p b
  simp [mul_sub]

/-- Lemma 3.10. Approximate classifying maps at distance less than `δ` are homotopic in
`Gr(d)^{ε+δ}`. -/
theorem lemma3_10 {n : Type} [Fintype n] (ε δ : ℝ≥0∞) (f g : B → Matrix n n ℝ)
    (hf : IsApproxCl d ε f) (hg : IsApproxCl d ε g)
    (hfg : ∀ y, ENNReal.ofReal (frob (f y - g y)) < δ) :
    HomotopicIn (thick (Gr d n) (ε + δ)) f g := by
  let H : B × unitInterval → Matrix n n ℝ := fun p =>
    (1 - (p.2 : ℝ)) • f p.1 + (p.2 : ℝ) • g p.1
  have ht : Continuous (fun p : B × unitInterval => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  refine ⟨H, ((continuous_const.sub ht).smul (hf.1.comp continuous_fst)).add
    (ht.smul (hg.1.comp continuous_fst)), fun y => ?_, fun y => ?_, ?_⟩
  · simp [H]
  · simp [H]
  rintro ⟨y, t⟩
  obtain ⟨P, hP, hc⟩ := hf.2 y
  have hdiff : H (y, t) - f y = (t : ℝ) • (g y - f y) := by
    simp [H, sub_smul, smul_sub]
    abel
  have hnorm : frob (H (y, t) - f y) ≤ frob (f y - g y) := by
    rw [hdiff, frob_smul, abs_of_nonneg t.2.1, frob_sub_comm (g y)]
    exact mul_le_of_le_one_left (frob_nonneg _) t.2.2
  have hd : close δ (H (y, t)) (f y) :=
    Or.inr ((ENNReal.ofReal_le_ofReal hnorm).trans_lt (hfg y))
  refine ⟨P, hP, ?_⟩
  simpa only [add_comm δ ε] using close_triangle hd hc

private theorem triv_cont (hU : ∀ i, IsOpen (U i)) (ϕ : PartitionOfUnity ι B)
    (hϕ : ϕ.IsSubordinate U) (Ω : Cochain U d) (i : ι) : ContinuousOn (triv ϕ Ω i) (U i) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  rintro ⟨j, a⟩ b
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : (y : B) ∈ tsupport (ϕ j)
  · have hΩ := (Ω.cont j i).continuousAt ((hU j).inter (hU i) |>.mem_nhds ⟨hϕ j hy, y.2⟩)
    have he : ContinuousAt (fun x => Ω.Ω j i x a b) (y : B) :=
      (continuous_id.matrix_elem a b).continuousAt.comp hΩ
    exact ((((ϕ j).continuous.sqrt).continuousAt).mul he).comp continuous_subtype_val.continuousAt
  · have hz := (notMem_tsupport_iff_eventuallyEq.mp hy).comp_tendsto continuous_subtype_val.continuousAt
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [hz] with z hz'
    change 0 = Real.sqrt (ϕ j z) * Ω.Ω j i z a b
    simp [show ϕ j z = 0 from hz']

private theorem triv_st (ϕ : PartitionOfUnity ι B) (hϕ : ∀ i y, y ∉ U i → ϕ i y = 0)
    (Ω : Cochain U d) (i : ι) (y : B) (hy : y ∈ U i) : triv ϕ Ω i y ∈ St d (ι × Fin d) := by
  change (triv ϕ Ω i y)ᵀ * triv ϕ Ω i y = 1
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  calc
    _ = ∑ j, ϕ j y * (1 : Matrix (Fin d) (Fin d) ℝ) a b := by
      apply Finset.sum_congr rfl
      intro j _
      have he : ∑ k, (triv ϕ Ω i y)ᵀ a (j,k) * triv ϕ Ω i y (j,k) b =
          ϕ j y * ((Ω.Ω j i y)ᵀ * Ω.Ω j i y) a b := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [triv, transpose_apply]
        have hs := Real.sq_sqrt (ϕ.nonneg j y)
        linear_combination (Ω.Ω j i y k a * Ω.Ω j i y k b) * hs
      rw [he]
      by_cases hj : y ∈ U j
      · rw [show (Ω.Ω j i y)ᵀ * Ω.Ω j i y = 1 from Ω.orth j i y ⟨hj, hy⟩]
      · simp [hϕ j y hj]
    _ = _ := by rw [← Finset.sum_mul, sum_partition, one_mul]

private theorem triv_mul_apply (ϕ : PartitionOfUnity ι B) (Ω : Cochain U d) (i : ι) (y : B)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    triv ϕ Ω i y * Q = of (fun p : ι × Fin d => fun b =>
      Real.sqrt (ϕ p.1 y) * (Ω.Ω p.1 i y * Q) p.2 b) := by
  ext p b
  simp only [Matrix.mul_apply, Matrix.of_apply, triv, Finset.mul_sum, mul_assoc]

theorem lemma4_3_of_zero (ϕ : PartitionOfUnity ι B) (hϕ : ∀ i y, y ∉ U i → ϕ i y = 0)
    (ε : ℝ≥0∞) (Ω : Cochain U d) (hΩ : Ω.IsApproxCocycle ε)
    (hc : ∀ i, ContinuousOn (triv ϕ Ω i) (U i)) :
    IsLT U d (triv ϕ Ω) ∧ IsWitness U ε (triv ϕ Ω) Ω.Ω := by
  refine ⟨fun i => ⟨hc i, triv_st ϕ hϕ Ω i⟩, ?_⟩
  intro i j
  refine ⟨Ω.cont i j, fun y hy => ⟨Ω.orth i j y hy, ?_⟩⟩
  let A := triv ϕ Ω i y * Ω.Ω i j y
  let C := triv ϕ Ω j y
  let D := fun k => Ω.Ω k i y * Ω.Ω i j y - Ω.Ω k j y
  have hdiff : A - C = of (fun p : ι × Fin d => fun b => Real.sqrt (ϕ p.1 y) * D p.1 p.2 b) := by
    unfold A C D
    rw [triv_mul_apply]
    exact triv_sub ϕ y (fun k => Ω.Ω k i y * Ω.Ω i j y) (fun k => Ω.Ω k j y)
  have herr : ∀ k, ϕ k y ≠ 0 → close ε (Ω.Ω k i y * Ω.Ω i j y) (Ω.Ω k j y) := by
    intro k hk
    exact hΩ k i j y ⟨⟨not_not.mp (fun h => hk (hϕ k y h)), hy.1⟩, hy.2⟩
  change close ε A C
  by_cases ht : ε = ⊤
  · exact Or.inr (ht ▸ ENNReal.ofReal_lt_top)
  by_cases hz : ε = 0
  · refine close_of_frob_le (ε := ε) (A := (0 : Matrix (ι × Fin d) (Fin d) ℝ)) (C := 0)
      (D := A) (E := C) (Or.inl rfl) ?_
    rw [sub_zero, frob_zero, hdiff]
    apply weighted_sq_le ϕ y D 0 le_rfl
    intro k hk
    rcases herr k hk with h | h
    · simp [D, h, frob_zero]
    · exact False.elim (not_lt_of_ge bot_le (hz ▸ h))
  have hpos : 0 < ε.toReal := ENNReal.toReal_pos hz ht
  have hlt : ∀ k, ϕ k y ≠ 0 → frob (D k) < ε.toReal := by
    intro k hk
    rcases herr k hk with h | h
    · simpa [D, h, frob_zero] using hpos
    · exact (ENNReal.ofReal_lt_iff_lt_toReal (frob_nonneg _) ht).mp h
  apply Or.inr
  apply (ENNReal.ofReal_lt_iff_lt_toReal (frob_nonneg _) ht).mpr
  rw [hdiff, frob, Real.sqrt_lt' hpos]
  simp only [of_apply]
  rw [weighted_sum_sq]
  obtain ⟨k₀, hk₀⟩ := ϕ.exists_pos (mem_univ y)
  calc
    _ < ∑ k, ϕ k y * ε.toReal ^ 2 := by
      apply Finset.sum_lt_sum
      · intro k _
        by_cases hk : ϕ k y = 0
        · simp [hk]
        · exact mul_le_mul_of_nonneg_left (by nlinarith [hlt k hk, frob_nonneg (D k)]) (ϕ.nonneg k y)
      · exact ⟨k₀, Finset.mem_univ _, mul_lt_mul_of_pos_left
          (by nlinarith [hlt k₀ hk₀.ne', frob_nonneg (D k₀)]) hk₀⟩
    _ = ε.toReal ^ 2 := by rw [← Finset.sum_mul, sum_partition, one_mul]

/-- Lemma 4.3. `triv^ϕ(Ω)` is an `ε`-approximate local trivialization with witness `Ω`. -/
theorem lemma4_3 (hU : ∀ i, IsOpen (U i)) (ϕ : PartitionOfUnity ι B) (hϕ : ϕ.IsSubordinate U)
    (ε : ℝ≥0∞) (Ω : Cochain U d) (hΩ : Ω.IsApproxCocycle ε) :
    IsLT U d (triv ϕ Ω) ∧ IsWitness U ε (triv ϕ Ω) Ω.Ω :=
  lemma4_3_of_zero ϕ (partition_zero ϕ hϕ) ε Ω hΩ (triv_cont hU ϕ hϕ Ω)

private theorem interp_partition {ϕ ϕ' : PartitionOfUnity ι B}
    (hϕ : ϕ.IsSubordinate U) (hϕ' : ϕ'.IsSubordinate U) :
    ∃ ψ : PartitionOfUnity ι (B × unitInterval), ψ.IsSubordinate (fun i => Prod.fst ⁻¹' U i) ∧
      ∀ i p, ψ i p = (1 - (p.2 : ℝ)) * ϕ i p.1 + (p.2 : ℝ) * ϕ' i p.1 := by
  let w : ι → C(B × unitInterval, ℝ) := fun i => ⟨fun p =>
    (1 - (p.2 : ℝ)) * ϕ i p.1 + (p.2 : ℝ) * ϕ' i p.1, by
      have ht : Continuous (fun p : B × unitInterval => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
      exact ((continuous_const.sub ht).mul ((ϕ i).continuous.comp continuous_fst)).add
        (ht.mul ((ϕ' i).continuous.comp continuous_fst))⟩
  have hs (p : B × unitInterval) : ∑ᶠ i, w i p = 1 := by
    rw [finsum_eq_sum_of_fintype]
    change ∑ i, ((1 - (p.2 : ℝ)) * ϕ i p.1 + (p.2 : ℝ) * ϕ' i p.1) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_partition, sum_partition, mul_one, mul_one]
    ring
  let ψ : PartitionOfUnity ι (B × unitInterval) := {
    toFun := w
    locallyFinite' := locallyFinite_of_finite _
    nonneg' := fun i p => add_nonneg (mul_nonneg (sub_nonneg.mpr p.2.2.2) (ϕ.nonneg i p.1))
      (mul_nonneg p.2.2.1 (ϕ'.nonneg i p.1))
    sum_eq_one' := fun p _ => hs p
    sum_le_one' := fun p => (hs p).le }
  refine ⟨ψ, ?_, fun _ _ => rfl⟩
  intro i
  apply Subset.trans (b := Prod.fst ⁻¹' (tsupport (ϕ i) ∪ tsupport (ϕ' i)))
  · have hc : IsClosed (tsupport (ϕ i) ∪ tsupport (ϕ' i)) := isClosed_closure.union isClosed_closure
    apply closure_minimal _ (hc.preimage continuous_fst)
    intro p hp
    by_contra hy
    have h₁ : ϕ i p.1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (Or.inl h))
    have h₂ : ϕ' i p.1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (Or.inr h))
    exact hp (show (1 - (p.2 : ℝ)) * ϕ i p.1 + (p.2 : ℝ) * ϕ' i p.1 = 0 by rw [h₁, h₂]; ring)
  · intro p hp
    exact hp.elim (fun h => hϕ i h) (fun h => hϕ' i h)

private theorem cyl_triv (hU : ∀ i, IsOpen (U i)) (ψ : PartitionOfUnity ι (B × unitInterval))
    (hψ : ψ.IsSubordinate (fun i => Prod.fst ⁻¹' U i)) (ε : ℝ≥0∞) (Ω : Cochain U d)
    (hΩ : Ω.IsApproxCocycle ε) :
    ∃ A : Cochain (fun i => (Prod.fst : B × unitInterval → B) ⁻¹' U i) d,
      (∀ i j p, A.Ω i j p = Ω.Ω i j p.1) ∧
      IsLT (fun i => Prod.fst ⁻¹' U i) d (triv ψ A) ∧
      IsWitness (fun i => Prod.fst ⁻¹' U i) ε (triv ψ A) A.Ω := by
  let A : Cochain (fun i => (Prod.fst : B × unitInterval → B) ⁻¹' U i) d := {
    Ω := fun i j p => Ω.Ω i j p.1
    cont := fun i j => (Ω.cont i j).comp continuous_fst.continuousOn (fun _ h => h)
    orth := fun i j p hp => Ω.orth i j p.1 hp
    symm := fun i j p hp => Ω.symm i j p.1 hp }
  exact ⟨A, fun _ _ _ => rfl, lemma4_3 (fun i => (hU i).preimage continuous_fst) ψ hψ ε A
    (fun i j k p hp => hΩ i j k p.1 hp)⟩

/-- Lemma 4.4. Two partitions of unity give homotopic local trivializations, through
`ε`-approximate local trivializations with witness `Ω`. -/
theorem lemma4_4 (hU : ∀ i, IsOpen (U i)) (ϕ ϕ' : PartitionOfUnity ι B)
    (hϕ : ϕ.IsSubordinate U) (hϕ' : ϕ'.IsSubordinate U) (ε : ℝ≥0∞) (Ω : Cochain U d)
    (hΩ : Ω.IsApproxCocycle ε) :
    LTHomotopic U d ε Ω.Ω (triv ϕ Ω) (triv ϕ' Ω) := by
  obtain ⟨ψ, hψ, hval⟩ := interp_partition hϕ hϕ'
  obtain ⟨A, hA, hLT, hW⟩ := cyl_triv hU ψ hψ ε Ω hΩ
  refine ⟨triv ψ A, ?_, ?_, fun i => (hLT i).1.mono (fun _ h => h.1), fun t => ?_⟩
  · intro i y hy
    ext p b
    simp [triv, hA, hval]
  · intro i y hy
    ext p b
    simp [triv, hA, hval]
  have ht : Continuous (fun y : B => (y,t)) := continuous_id.prodMk continuous_const
  exact ⟨fun i => ⟨(hLT i).1.comp ht.continuousOn (fun _ hy => hy), fun y hy => (hLT i).2 (y,t) hy⟩,
    fun i j => ⟨Ω.cont i j, fun y hy => by simpa only [hA] using (hW i j).2 (y,t) hy⟩⟩

set_option maxHeartbeats 800000 in
/-- Lemma 4.5. `d_T(triv^ϕ(Ω), triv^ϕ(Λ)) ≤ d_Z(Ω, Λ)`. -/
theorem lemma4_5 (ϕ : PartitionOfUnity ι B) (hϕ : ϕ.IsSubordinate U) (Ω Λ : Cochain U d) :
    dT U (triv ϕ Ω) (triv ϕ Λ) ≤ dZ U Ω.Ω Λ.Ω := by
  by_cases htop : dZ U Ω.Ω Λ.Ω = ⊤
  · exact htop ▸ le_top
  unfold dT
  refine iSup_le fun i => iSup_le fun y => iSup_le fun (hy : y ∈ U i) => ?_
  apply (ENNReal.ofReal_le_iff_le_toReal htop).mpr
  change frob (of (fun p : ι × Fin d => fun b => Real.sqrt (ϕ p.1 y) * Ω.Ω p.1 i y p.2 b) -
    of (fun p : ι × Fin d => fun b => Real.sqrt (ϕ p.1 y) * Λ.Ω p.1 i y p.2 b)) ≤ _
  rw [triv_sub ϕ y (fun j => Ω.Ω j i y) (fun j => Λ.Ω j i y)]
  apply weighted_sq_le ϕ y (fun j => Ω.Ω j i y - Λ.Ω j i y) _ ENNReal.toReal_nonneg
  intro j hj
  have hjU : y ∈ U j := not_not.mp (fun h => hj (partition_zero ϕ hϕ j y h))
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp (dz_point Ω.Ω Λ.Ω j i y ⟨hjU, hy⟩)

/-- Lemma 4.9. A symmetric witness of an `ε`-approximate local trivialization is a
`3ε`-approximate cocycle. -/
theorem lemma4_9 {n : Type} [Fintype n] (ε : ℝ≥0∞) (Φ : ι → B → Matrix n (Fin d) ℝ)
    (hΦ : IsLT U d Φ) (Ω : Cochain U d) (hW : IsWitness U ε Φ Ω.Ω) :
    Ω.IsApproxCocycle (3 * ε) := by
  intro i j k y hy
  have hij : y ∈ U i ∩ U j := hy.1
  have hjk : y ∈ U j ∩ U k := ⟨hy.1.2, hy.2⟩
  have hik : y ∈ U i ∩ U k := ⟨hy.1.1, hy.2⟩
  have h₁ := close_right_mul ((hW i j).2 y hij).2 (Ω.orth j k y hjk)
  have h₂ := ((hW j k).2 y hjk).2
  have h₃ := close_symm ((hW i k).2 y hik).2
  have h := close_triangle (close_triangle h₁ h₂) h₃
  rw [Matrix.mul_assoc] at h
  rw [show (3 : ℝ≥0∞) * ε = ε + ε + ε by rw [← two_mul ε, ← add_one_mul]; norm_num]
  exact (close_left_mul ((hΦ i).2 y hij.1)).mp h

/-- Lemma 4.10. Witnesses `Ω` of `Φ` and `Λ` of `Ψ` satisfy
`d_Z(Ω, Λ) ≤ ε + δ + 2 d_T(Φ, Ψ)`.

**Gap (error).** The printed coefficient `√2` is false.
Exact witnesses `Φ_iᵗ Φ_j` of frames on a one-point base,
with `Φ = id` and `Ψ` given by rotations with cosine `4/5`, have `d_T ≤ 1` and `d_Z > √2`
(`lemma4_10_counterexample`). The printed proof bounds `‖Φ_iᵗ Φ_j - Ψ_iᵗ Ψ_j‖` by
`√2 ‖Φ_i - Ψ_i‖` alone, which ignores the change in `Φ_j`.

**Change.** Uses coefficient `2` instead of `√2`. -/
theorem lemma4_10 {n : Type} [Fintype n] (ε δ : ℝ≥0∞) (Φ Ψ : ι → B → Matrix n (Fin d) ℝ)
    (hΦ : IsLT U d Φ) (hΨ : IsLT U d Ψ) (Ω Λ : ι → ι → B → Matrix (Fin d) (Fin d) ℝ)
    (hΩ : IsWitness U ε Φ Ω) (hΛ : IsWitness U δ Ψ Λ) :
    dZ U Ω Λ ≤ ε + δ + 2 * dT U Φ Ψ := by
  refine iSup_le fun i => iSup_le fun j => iSup_le fun y => iSup_le fun (hy : y ∈ U i ∩ U j) => ?_
  have h₁ := close_le ((hΩ i j).2 y hy).2
  have h₂ := dt_point Φ Ψ j y hy.2
  have h₃ := close_le (close_symm ((hΛ i j).2 y hy).2)
  have h₄ : ENNReal.ofReal (frob (Ψ i y * Λ i j y - Φ i y * Λ i j y)) ≤ dT U Φ Ψ := by
    rw [← Matrix.sub_mul, frob_mul_orth _ ((hΛ i j).2 y hy).1, frob_sub_comm]
    exact dt_point Φ Ψ i y hy.1
  have hnorm : frob (Φ i y * Ω i j y - Φ i y * Λ i j y) = frob (Ω i j y - Λ i j y) := by
    rw [← Matrix.mul_sub, (lemmaA_5 (Φ i y) ((hΦ i).2 y hy.1) (Ω i j y - Λ i j y) 0).1]
  rw [← hnorm]
  calc
    _ ≤ ENNReal.ofReal (frob (Φ i y * Ω i j y - Φ j y)) +
          ENNReal.ofReal (frob (Φ j y - Φ i y * Λ i j y)) := fd_triangle _ _ _
    _ ≤ ε + (ENNReal.ofReal (frob (Φ j y - Ψ j y)) +
          ENNReal.ofReal (frob (Ψ j y - Φ i y * Λ i j y))) :=
          add_le_add h₁ (fd_triangle _ _ _)
    _ ≤ ε + (dT U Φ Ψ + (δ + dT U Φ Ψ)) :=
          add_le_add_right (add_le_add h₂ ((fd_triangle _ (Ψ i y * Λ i j y) _).trans
            (add_le_add h₃ h₄))) ε
    _ = ε + δ + 2 * dT U Φ Ψ := by rw [two_mul]; ac_rfl

theorem lemma4_10_counterexample :
    ∃ (Φ Ψ : Bool → Unit → Matrix (Fin 2) (Fin 2) ℝ)
      (W V : Bool → Bool → Unit → Matrix (Fin 2) (Fin 2) ℝ),
      IsLT (fun _ => univ) 2 Φ ∧ IsLT (fun _ => univ) 2 Ψ ∧
      IsWitness (fun _ => univ) 0 Φ W ∧ IsWitness (fun _ => univ) 0 Ψ V ∧
      s2 * dT (fun _ => univ) Φ Ψ < dZ (fun _ => univ) W V := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![(4 : ℝ)/5, -3/5; 3/5, 4/5]
  have hR : R ∈ Orth 2 := by
    change Rᵀ * R = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  let I : Bool → Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1
  let J : Bool → Unit → Matrix (Fin 2) (Fin 2) ℝ := fun i _ => if i then R else Rᵀ
  have hI : ∀ i y, I i y ∈ Orth 2 := by
    intro i y
    simp [I, Orth, St]
  have hJ : ∀ i y, J i y ∈ Orth 2 := by
    intro i y
    cases i
    · exact orth_transpose hR
    · exact hR
  have hLT (A : Bool → Unit → Matrix (Fin 2) (Fin 2) ℝ)
      (hA : ∀ i y, A i y ∈ Orth 2) : IsLT (fun _ => univ) 2 A := by
    intro i
    have he : A i = fun _ => A i () := by funext y; cases y; rfl
    exact ⟨he ▸ continuousOn_const, fun y _ => hA i y⟩
  let L (A : Bool → Unit → Matrix (Fin 2) (Fin 2) ℝ) :
      Bool → Bool → Unit → Matrix (Fin 2) (Fin 2) ℝ := fun i j y => (A i y)ᵀ * A j y
  have hW (A : Bool → Unit → Matrix (Fin 2) (Fin 2) ℝ)
      (hA : ∀ i y, A i y ∈ Orth 2) : IsWitness (fun _ => univ) 0 A (L A) := by
    intro i j
    have he : L A i j = fun _ => L A i j () := by funext y; cases y; rfl
    refine ⟨he ▸ continuousOn_const, fun y _ => ⟨st_mul (orth_transpose (hA i y)) (hA j y), ?_⟩⟩
    apply Or.inl
    change A i y * ((A i y)ᵀ * A j y) = A j y
    rw [← Matrix.mul_assoc, orth_right (hA i y), Matrix.one_mul]
  refine ⟨I, J, L I, L J, hLT I hI, hLT J hJ, hW I hI, hW J hJ, ?_⟩
  have hD : dT (fun _ => univ) I J ≤ 1 := by
    refine iSup_le fun i => iSup_le fun y => iSup_le fun _ => ENNReal.ofReal_le_one.mpr ?_
    have hb : frob ((1 : Matrix (Fin 2) (Fin 2) ℝ) - R) ≤ 1 := by
      unfold frob
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)]
      norm_num [R, Fin.sum_univ_two, Matrix.one_apply]
    cases i
    · change frob ((1 : Matrix (Fin 2) (Fin 2) ℝ) - Rᵀ) ≤ 1
      rw [← transpose_one (α := ℝ), ← transpose_sub, frob_transpose]
      exact hb
    · exact hb
  have hG : s2 < ENNReal.ofReal (frob (L I false true () - L J false true ())) := by
    unfold s2
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    change Real.sqrt 2 < frob ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 - Rᵀᵀ * R)
    rw [transpose_one, transpose_transpose, Matrix.one_mul, frob]
    apply Real.sqrt_lt_sqrt (by norm_num)
    norm_num [R, Fin.sum_univ_two, Matrix.one_apply, Matrix.mul_apply]
  exact (show s2 * dT (fun _ => univ) I J ≤ s2 * 1 by gcongr).trans_lt (by
    rw [mul_one]
    exact hG.trans_le (dz_point (U := fun _ => univ) _ _ false true () (by simp)))

/-- Remark 4.11. `d_Z(Ω, w(triv^ϕ(Ω))) ≤ 2ε` for every witness of `triv^ϕ(Ω)`. -/
theorem remark4_11 (hU : ∀ i, IsOpen (U i)) (ϕ : PartitionOfUnity ι B)
    (hϕ : ϕ.IsSubordinate U) (ε : ℝ≥0∞) (Ω : Cochain U d) (hΩ : Ω.IsApproxCocycle ε)
    (W : ι → ι → B → Matrix (Fin d) (Fin d) ℝ) (hW : IsWitness U ε (triv ϕ Ω) W) :
    dZ U Ω.Ω W ≤ 2 * ε := by
  obtain ⟨hLT, h₀⟩ := lemma4_3 hU ϕ hϕ ε Ω hΩ
  refine iSup_le fun i => iSup_le fun j => iSup_le fun y => iSup_le fun (hy : y ∈ U i ∩ U j) => ?_
  rw [two_mul]
  exact (close_le (close_triangle (witness_compress ((hLT i).2 y hy.1) ((h₀ i j).2 y hy).2)
    (close_symm (witness_compress ((hLT i).2 y hy.1) ((hW i j).2 y hy).2))))

private theorem mix_st {n m : Type} [Fintype n] [Fintype m]
    {M : Matrix n (Fin d) ℝ} {N : Matrix m (Fin d) ℝ}
    (hM : M ∈ St d n) (hN : N ∈ St d m) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    fromRows (a • M) (b • N) ∈ St d (n ⊕ m) := by
  change (fromRows (a • M) (b • N))ᵀ * fromRows (a • M) (b • N) = 1
  rw [transpose_fromRows, fromCols_mul_fromRows]
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    (show Mᵀ * M = 1 from hM), (show Nᵀ * N = 1 from hN), ← add_smul, ← pow_two, hab, one_smul]

private theorem mix_close {n m : Type} [Fintype n] [Fintype m]
    {M P : Matrix n (Fin d) ℝ} {N Q : Matrix m (Fin d) ℝ} {ε : ℝ≥0∞}
    (hM : close ε M P) (hN : close ε N Q) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    close ε (fromRows (a • M) (b • N)) (fromRows (a • P) (b • Q)) := by
  by_cases ht : ε = ⊤
  · exact Or.inr (ht ▸ ENNReal.ofReal_lt_top)
  by_cases h0 : ε = 0
  · simp only [h0, close, not_lt_zero, or_false] at hM hN ⊢
    rw [hM, hN]
  have hp : 0 < ε.toReal := ENNReal.toReal_pos h0 ht
  have hlt {l : Type} [Fintype l] (A C : Matrix l (Fin d) ℝ)
      (h : close ε A C) : frob (A - C) < ε.toReal := by
    rcases h with rfl | h
    · simpa [frob_zero] using hp
    · exact (ENNReal.ofReal_lt_iff_lt_toReal (frob_nonneg _) ht).mp h
  have hdiff : fromRows (a • M) (b • N) - fromRows (a • P) (b • Q) =
      fromRows (a • (M - P)) (b • (N - Q)) := by
    ext i j
    cases i <;> simp [smul_sub]
  have hs {l : Type} [Fintype l] (A : Matrix l (Fin d) ℝ) : frob A ^ 2 = ∑ i, ∑ j, A i j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hnorm : frob (fromRows (a • (M - P)) (b • (N - Q))) ^ 2 =
        a ^ 2 * frob (M - P) ^ 2 + b ^ 2 * frob (N - Q) ^ 2 := by
    rw [hs, Fintype.sum_sum_type]
    simp only [fromRows_apply_inl, fromRows_apply_inr]
    rw [← hs (a • (M - P)), ← hs (b • (N - Q)),
      frob_smul, frob_smul, mul_pow, mul_pow, sq_abs, sq_abs]
  have hm : frob (M - P) ^ 2 < ε.toReal ^ 2 := by nlinarith [hlt _ _ hM, frob_nonneg (M - P)]
  have hn : frob (N - Q) ^ 2 < ε.toReal ^ 2 := by nlinarith [hlt _ _ hN, frob_nonneg (N - Q)]
  have hsq : a ^ 2 * frob (M - P) ^ 2 + b ^ 2 * frob (N - Q) ^ 2 < ε.toReal ^ 2 := by
    calc
      _ < a ^ 2 * ε.toReal ^ 2 + b ^ 2 * ε.toReal ^ 2 := by
        rcases eq_or_lt_of_le (sq_nonneg a) with ha | ha
        · have hb : 0 < b ^ 2 := by linarith
          simp only [← ha, zero_mul, zero_add]
          exact mul_lt_mul_of_pos_left hn hb
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hm ha)
            (mul_le_mul_of_nonneg_left hn.le (sq_nonneg b))
      _ = _ := by rw [← add_mul, hab, one_mul]
  apply Or.inr
  apply (ENNReal.ofReal_lt_iff_lt_toReal (frob_nonneg _) ht).mpr
  rw [hdiff]
  nlinarith [hnorm, frob_nonneg (fromRows (a • (M - P)) (b • (N - Q)))]

private theorem fromRows_cont {X n : Type} [TopologicalSpace X] {f g : X → Matrix n (Fin d) ℝ}
    {s : Set X} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun p => fromRows (f p) (g p)) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hf hg ⊢
  apply continuous_matrix
  intro i j
  cases i with
  | inl i => exact hf.matrix_elem i j
  | inr i => exact hg.matrix_elem i j

/-- Lemma 4.12. Two local trivializations with a common witness `W` are homotopic, after one
stabilization, through `ε`-approximate local trivializations with witness `W`.

**Gap (typo).** The source says "`Φ` and `Ψ` are `ε`-approximate cocycles"; it means local
trivializations. -/
theorem lemma4_12 {n : Type} [Fintype n] (ε : ℝ≥0∞) (Φ Ψ : ι → B → Matrix n (Fin d) ℝ)
    (hΦ : IsLT U d Φ) (hΨ : IsLT U d Ψ) (W : ι → ι → B → Matrix (Fin d) (Fin d) ℝ)
    (hWΦ : IsWitness U ε Φ W) (hWΨ : IsWitness U ε Ψ W) :
    LTHomotopic U d ε W (stabLT Φ) (stabLT Ψ) := by
  let a : unitInterval → ℝ := fun t => Real.sqrt (max (1 - 2 * (t : ℝ)) 0)
  let b : unitInterval → ℝ := fun t => Real.sqrt (max (2 * (t : ℝ) - 1) 0)
  let c : unitInterval → ℝ := fun t => Real.sqrt (1 - |2 * (t : ℝ) - 1|)
  let H : ι → B × unitInterval → Matrix (n ⊕ n) (Fin d) ℝ := fun i p =>
    fromRows (a p.2 • Φ i p.1 + b p.2 • Ψ i p.1) (c p.2 • Φ i p.1)
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hcont : ∀ i, ContinuousOn (H i) (U i ×ˢ univ) := by
    intro i
    have hm : MapsTo (Prod.fst : B × unitInterval → B) (U i ×ˢ univ) (U i) := fun _ h => h.1
    have hf := (hΦ i).1.comp continuous_fst.continuousOn hm
    have hg := (hΨ i).1.comp continuous_fst.continuousOn hm
    exact fromRows_cont (((ha.comp continuous_snd).continuousOn.smul hf).add
      ((hb.comp continuous_snd).continuousOn.smul hg)) ((hc.comp continuous_snd).continuousOn.smul hf)
  refine ⟨H, ?_, ?_, hcont, ?_⟩
  · intro i y hy
    simp [H, a, b, c, stabLT]
  · intro i y hy
    norm_num [H, a, b, c, stabLT]
  intro t
  have hslice : ∀ i, ContinuousOn (fun y => H i (y,t)) (U i) :=
    fun i => (hcont i).comp (continuous_id.prodMk continuous_const).continuousOn (fun y hy => ⟨hy, mem_univ _⟩)
  have ht : 0 ≤ 1 - |2 * (t : ℝ) - 1| := by
    rw [sub_nonneg, abs_le]
    exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hm (F G : ι → B → Matrix n (Fin d) ℝ) (hF : IsLT U d F) (hG : IsLT U d G)
      (hWF : IsWitness U ε F W) (hWG : IsWitness U ε G W) (r s : ℝ) (hrs : r ^ 2 + s ^ 2 = 1)
      (he : ∀ i y, H i (y,t) = fromRows (r • F i y) (s • G i y)) :
      IsLT U d (fun i y => H i (y,t)) ∧ IsWitness U ε (fun i y => H i (y,t)) W := by
    refine ⟨fun i => ⟨hslice i, fun y hy => ?_⟩, fun i j => ⟨(hWF i j).1, fun y hy => ?_⟩⟩
    · change H i (y,t) ∈ _
      rw [he]
      exact mix_st ((hF i).2 y hy) ((hG i).2 y hy) r s hrs
    · obtain ⟨hO, hF'⟩ := (hWF i j).2 y hy
      refine ⟨hO, ?_⟩
      change close ε (H i (y,t) * W i j y) (H j (y,t))
      rw [he, he, fromRows_mul, Matrix.smul_mul, Matrix.smul_mul]
      exact mix_close hF' ((hWG i j).2 y hy).2 r s hrs
  by_cases h : 2 * (t : ℝ) - 1 ≤ 0
  · refine hm Φ Φ hΦ hΦ hWΦ hWΦ (a t) (c t) ?_ ?_
    · dsimp [a, c]
      rw [Real.sq_sqrt (le_max_right _ _), Real.sq_sqrt ht, abs_of_nonpos h,
        max_eq_left (by linarith : 0 ≤ 1 - 2 * (t : ℝ))]
      ring
    · intro i y
      simp [H, b, max_eq_right h]
  · have hp := le_of_lt (lt_of_not_ge h)
    refine hm Ψ Φ hΨ hΦ hWΨ hWΦ (b t) (c t) ?_ ?_
    · dsimp [b, c]
      rw [Real.sq_sqrt (le_max_right _ _), Real.sq_sqrt ht, abs_of_nonneg hp, max_eq_left hp]
      ring
    · intro i y
      simp [H, a, max_eq_right (by linarith : 1 - 2 * (t : ℝ) ≤ 0)]

/-- Lemma 4.13. For a non-degenerate `ε`-approximate local trivialization, the Procrustes
minimizers `Q(Φ_iᵗ Φ_j)` form a `3ε`-approximate cocycle. -/
theorem lemma4_13 {n : Type} [Fintype n] (ε : ℝ≥0∞) (Φ : ι → B → Matrix n (Fin d) ℝ)
    (hΦ : IsApproxLT U d ε Φ) (hnd : NonDegenerate U d Φ) :
    ∃ Ω : Cochain U d, (∀ i j, ∀ y ∈ U i ∩ U j, Ω.Ω i j y = polarQ ((Φ i y)ᵀ * Φ j y)) ∧
      IsWitness U ε Φ Ω.Ω ∧ Ω.IsApproxCocycle (3 * ε) := by
  obtain ⟨hLT, W, hW⟩ := hΦ
  let A := fun i j y => (Φ i y)ᵀ * Φ j y
  have hp := (corollaryA_4 (n := Fin d) (d := d)).1
  let Ω : Cochain U d := {
    Ω := fun i j y => polarQ (A i j y)
    cont := fun i j => (corollaryA_4 (n := Fin d) (d := d)).2.comp
      (by
        rw [continuousOn_iff_continuous_domRestrict]
        exact ((continuousOn_iff_continuous_domRestrict.mp ((hLT i).1.mono inter_subset_left)).matrix_transpose).matrix_mul
          (continuousOn_iff_continuous_domRestrict.mp ((hLT j).1.mono inter_subset_right)))
      (fun y hy => hnd i j y hy)
    orth := fun i j y hy => (hp (A i j y) (hnd i j y hy)).1
    symm := by
      intro i j y hy
      obtain ⟨hQ, P, hP, hPQ⟩ := hp (A i j y) (hnd i j y hy)
      obtain ⟨hQ', P', hP', hPQ'⟩ := hp (A j i y) (hnd j i y ⟨hy.2, hy.1⟩)
      let Q := polarQ (A i j y)
      have hs : Pᵀ = P := by simpa only [conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
      have ht : (A i j y)ᵀ = A j i y := by simp [A, transpose_mul]
      have hpt : (Q * P * Qᵀ).PosSemidef := by
        simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hP.mul_mul_conjTranspose_same Q
      have hpt_eq : A j i y = Qᵀ * (Q * P * Qᵀ) := by
        rw [← ht, hPQ, transpose_mul, hs]
        simp only [← Matrix.mul_assoc, show Qᵀ * Q = 1 from hQ, Matrix.one_mul]
        rfl
      have hu := (lemmaA_3_unique (A j i y) Qᵀ _ _ P' (orth_transpose hQ) hQ' hpt hP' hpt_eq hPQ').2
        (hnd j i y ⟨hy.2, hy.1⟩)
      simpa only [transpose_transpose] using congrArg Matrix.transpose hu }
  have hw : IsWitness U ε Φ Ω.Ω := by
    intro i j
    refine ⟨Ω.cont i j, fun y hy => ⟨Ω.orth i j y hy, ?_⟩⟩
    obtain ⟨hQ, P, hP, hPQ⟩ := hp (A i j y) (hnd i j y hy)
    exact close_of_frob_le ((hW i j).2 y hy).2 (procrustes _ _ _ P hQ hP hPQ _ ((hW i j).2 y hy).1)
  exact ⟨Ω, fun _ _ _ _ => rfl, hw, lemma4_9 ε Φ hLT Ω hw⟩

/-- Lemma 4.14. For `ε ≤ 1`, every `ε`-approximate local trivialization is non-degenerate. -/
theorem lemma4_14 {n : Type} [Fintype n] (ε : ℝ≥0∞) (hε : ε ≤ 1)
    (Φ : ι → B → Matrix n (Fin d) ℝ) (hΦ : IsApproxLT U d ε Φ) : NonDegenerate U d Φ := by
  obtain ⟨hLT, W, hW⟩ := hΦ
  intro i j y hy
  obtain ⟨hO, hc⟩ := (hW i j).2 y hy
  have hlt : frob ((Φ i y)ᵀ * Φ j y - W i j y) < 1 := by
    rcases close_symm (witness_compress ((hLT i).2 y hy.1) hc) with he | he
    · simp [he, frob_zero]
    · exact ENNReal.ofReal_lt_one.mp (he.trans_le hε)
  have hd := lemmaA_15 _ _ hO hlt
  simpa using Matrix.rank_mul_eq_left_of_det_ne_zero _ (1 : Matrix (Fin d) (Fin d) ℝ) hd

private theorem proj_gr {n : Type} [Fintype n] {M : Matrix n (Fin d) ℝ}
    (hM : M ∈ St d n) : proj M ∈ Gr d n := by
  have h := show Mᵀ * M = 1 from hM
  refine ⟨by simp [proj, transpose_mul], ?_, ?_⟩
  · change (M * Mᵀ) * (M * Mᵀ) = M * Mᵀ
    rw [Matrix.mul_assoc M Mᵀ, ← Matrix.mul_assoc Mᵀ M, h, Matrix.one_mul]
  · calc
      (proj M).rank = Mᵀ.rank := by simpa only [proj, transpose_transpose] using Matrix.rank_transpose_mul_self Mᵀ
      _ = M.rank := Matrix.rank_transpose M
      _ = d := by rw [← Matrix.rank_transpose_mul_self M, h, Matrix.rank_one, Fintype.card_fin]

private theorem proj_mul_orth {n : Type} [Fintype n] (M : Matrix n (Fin d) ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Orth d) : proj (M * Q) = proj M := by
  unfold proj
  rw [transpose_mul, Matrix.mul_assoc M Q, ← Matrix.mul_assoc Q Qᵀ, orth_right hQ, Matrix.one_mul]

private theorem proj_cont {n : Type} [Fintype n] : Continuous (proj (n := n) (d := d)) :=
  continuous_id.matrix_mul continuous_id.matrix_transpose

private theorem av_cont {n : Type} [Fintype n] (hU : ∀ i, IsOpen (U i)) (ϕ : PartitionOfUnity ι B)
    (hϕ : ϕ.IsSubordinate U) (A : ι → B → Matrix n (Fin d) ℝ)
    (hA : ∀ i, ContinuousOn (A i) (U i)) : Continuous (av ϕ A) := by
  apply continuous_finsetSum
  intro i _
  apply ϕ.continuous_smul
  intro y hy
  exact proj_cont.continuousAt.comp ((hA i).continuousAt ((hU i).mem_nhds (hϕ i hy)))

private theorem av_dist_le {n : Type} [Fintype n] (ϕ : PartitionOfUnity ι B) (y : B)
    (A C : ι → Matrix n n ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, ϕ i y ≠ 0 → frob (A i - C i) ≤ r) :
    frob ((∑ i, ϕ i y • A i) - ∑ i, ϕ i y • C i) ≤ r := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  refine (frob_sum_le Finset.univ _).trans ?_
  simp_rw [frob_smul, abs_of_nonneg (ϕ.nonneg _ _)]
  calc
    _ ≤ ∑ i, ϕ i y * r := Finset.sum_le_sum fun i _ => by
      by_cases hi : ϕ i y = 0
      · simp [hi]
      · exact mul_le_mul_of_nonneg_left (h i hi) (ϕ.nonneg i y)
    _ = r := by rw [← Finset.sum_mul, sum_partition, one_mul]

theorem av_close {n : Type} [Fintype n] (ϕ : PartitionOfUnity ι B) (y : B)
    (A : ι → Matrix n n ℝ) (P : Matrix n n ℝ) (ε : ℝ≥0∞)
    (h : ∀ i, ϕ i y ≠ 0 → close ε (A i) P) : close ε (∑ i, ϕ i y • A i) P := by
  have hs : ∑ i, ϕ i y • P = P := by rw [← Finset.sum_smul, sum_partition, one_smul]
  by_cases ht : ε = ⊤
  · exact Or.inr (ht ▸ ENNReal.ofReal_lt_top)
  by_cases hz : ε = 0
  · refine close_of_frob_le (ε := ε) (A := (0 : Matrix n n ℝ)) (C := 0)
      (D := ∑ i, ϕ i y • A i) (E := P) (Or.inl rfl) ?_
    rw [sub_zero, frob_zero, ← hs]
    apply av_dist_le ϕ y _ _ 0 le_rfl
    intro i hi
    rcases h i hi with he | he
    · simp [he, frob_zero]
    · exact False.elim (not_lt_of_ge bot_le (hz ▸ he))
  have hp : 0 < ε.toReal := ENNReal.toReal_pos hz ht
  have hlt : ∀ i, ϕ i y ≠ 0 → frob (A i - P) < ε.toReal := by
    intro i hi
    rcases h i hi with he | he
    · simpa [he, frob_zero] using hp
    · exact (ENNReal.ofReal_lt_iff_lt_toReal (frob_nonneg _) ht).mp he
  apply Or.inr
  apply (ENNReal.ofReal_lt_iff_lt_toReal (frob_nonneg _) ht).mpr
  rw [← hs, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  refine (frob_sum_le Finset.univ _).trans_lt ?_
  simp_rw [frob_smul, abs_of_nonneg (ϕ.nonneg _ _)]
  obtain ⟨i₀, hi₀⟩ := ϕ.exists_pos (mem_univ y)
  calc
    _ < ∑ i, ϕ i y * ε.toReal := by
      apply Finset.sum_lt_sum
      · intro i _
        by_cases hi : ϕ i y = 0
        · simp [hi]
        · exact mul_le_mul_of_nonneg_left (hlt i hi).le (ϕ.nonneg i y)
      · exact ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hlt i₀ hi₀.ne') hi₀⟩
    _ = _ := by rw [← Finset.sum_mul, sum_partition, one_mul]

private theorem s2_pos : 0 < s2 := ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 (by norm_num))

private theorem close_proj {n : Type} [Fintype n] {M N : Matrix n (Fin d) ℝ}
    (hM : M ∈ St d n) (hN : N ∈ St d n) {ε : ℝ≥0∞} (h : close ε M N) :
    close (s2 * ε) (proj M) (proj N) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  apply Or.inr
  refine (ENNReal.ofReal_le_ofReal (lemmaA_6 M N hM hN)).trans_lt ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.mul_lt_mul_right s2_pos.ne' ENNReal.ofReal_ne_top h

private theorem av_close_proj {n : Type} [Fintype n] (ϕ : PartitionOfUnity ι B)
    (hϕ : ∀ i y, y ∉ U i → ϕ i y = 0) (ε : ℝ≥0∞) (Φ : ι → B → Matrix n (Fin d) ℝ)
    (hΦ : IsApproxLT U d ε Φ) (i : ι) (y : B) (hy : y ∈ U i) :
    close (s2 * ε) (av ϕ Φ y) (proj (Φ i y)) := by
  obtain ⟨hLT, W, hW⟩ := hΦ
  apply av_close
  intro j hj
  have hj' : y ∈ U j := not_not.mp (fun h => hj (hϕ j y h))
  obtain ⟨hQ, hc⟩ := (hW j i).2 y ⟨hj', hy⟩
  simpa only [proj_mul_orth _ hQ] using
    close_proj (st_mul ((hLT j).2 y hj') hQ) ((hLT i).2 y hy) hc

/-- Lemma 4.16. `av^ϕ(Φ)` is a `√2 ε`-approximate classifying map. -/
theorem lemma4_16 {n : Type} [Fintype n] (hU : ∀ i, IsOpen (U i)) (ϕ : PartitionOfUnity ι B)
    (hϕ : ϕ.IsSubordinate U) (ε : ℝ≥0∞) (Φ : ι → B → Matrix n (Fin d) ℝ)
    (hΦ : IsApproxLT U d ε Φ) : IsApproxCl d (s2 * ε) (av ϕ Φ) := by
  refine ⟨av_cont hU ϕ hϕ Φ (fun i => (hΦ.1 i).1), fun y => ?_⟩
  obtain ⟨i, hi⟩ := ϕ.exists_pos (mem_univ y)
  have hy : y ∈ U i := not_not.mp (fun h => hi.ne' (partition_zero ϕ hϕ i y h))
  exact ⟨proj (Φ i y), proj_gr ((hΦ.1 i).2 y hy), av_close_proj ϕ (partition_zero ϕ hϕ) ε Φ hΦ i y hy⟩

/-- Lemma 4.17 (1). `d_C(av^ϕ(Φ), av^ϕ(Ψ)) ≤ √2 d_T(Φ, Ψ)`. -/
theorem lemma4_17_dist {n : Type} [Fintype n] (ϕ : PartitionOfUnity ι B)
    (hϕ : ϕ.IsSubordinate U) (Φ Ψ : ι → B → Matrix n (Fin d) ℝ) (hΦ : IsLT U d Φ)
    (hΨ : IsLT U d Ψ) : dC (av ϕ Φ) (av ϕ Ψ) ≤ s2 * dT U Φ Ψ := by
  by_cases ht : dT U Φ Ψ = ⊤
  · simp [ht, ENNReal.mul_top, s2_pos.ne']
  have he : s2 * dT U Φ Ψ = ENNReal.ofReal (Real.sqrt 2 * (dT U Φ Ψ).toReal) := by
    rw [s2, ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_toReal ht]
  rw [he]
  refine iSup_le fun y => ENNReal.ofReal_le_ofReal ?_
  apply av_dist_le ϕ y _ _ _ (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)
  intro i hi
  have hy : y ∈ U i := not_not.mp (fun h => hi (partition_zero ϕ hϕ i y h))
  exact (lemmaA_6 _ _ ((hΦ i).2 y hy) ((hΨ i).2 y hy)).trans
    (mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_iff_le_toReal ht).mp (dt_point Φ Ψ i y hy)) (Real.sqrt_nonneg _))

/-- Lemma 4.17 (2). Homotopic `ε`-approximate local trivializations give homotopic
classifying maps in `Gr(d)^{√2 ε}`. -/
theorem lemma4_17_homotopy {n : Type} [Fintype n] (hU : ∀ i, IsOpen (U i))
    (ϕ : PartitionOfUnity ι B) (hϕ : ϕ.IsSubordinate U) (ε : ℝ≥0∞)
    (W : ι → ι → B → Matrix (Fin d) (Fin d) ℝ) (Φ Ψ : ι → B → Matrix n (Fin d) ℝ)
    (h : LTHomotopic U d ε W Φ Ψ) :
    HomotopicIn (thick (Gr d n) (s2 * ε)) (av ϕ Φ) (av ϕ Ψ) := by
  obtain ⟨H, h₀, h₁, hcont, ht⟩ := h
  let ψ : PartitionOfUnity ι (B × unitInterval) := {
    toFun := fun i => ⟨fun p => ϕ i p.1, (ϕ i).continuous.comp continuous_fst⟩
    locallyFinite' := locallyFinite_of_finite _
    nonneg' := fun i p => ϕ.nonneg i p.1
    sum_eq_one' := fun p _ => ϕ.sum_eq_one (mem_univ p.1)
    sum_le_one' := fun p => ϕ.sum_le_one p.1 }
  have hψ : ψ.IsSubordinate (fun i => Prod.fst ⁻¹' U i) := by
    intro i
    exact (continuous_fst.closure_preimage_subset (Function.support (ϕ i))).trans
      (preimage_mono (hϕ i))
  refine ⟨av ψ H, av_cont (U := fun i => Prod.fst ⁻¹' U i) (fun i => (hU i).preimage continuous_fst) ψ hψ H
    (fun i => (hcont i).mono (fun p hp => ⟨hp, mem_univ _⟩)),
    ?_, ?_, ?_⟩
  · intro y
    apply Finset.sum_congr rfl
    intro i _
    by_cases hy : y ∈ U i
    · simp only [h₀ i y hy]; rfl
    · change ϕ i y • proj (H i (y,0)) = ϕ i y • proj (Φ i y)
      rw [partition_zero ϕ hϕ i y hy, zero_smul, zero_smul]
  · intro y
    apply Finset.sum_congr rfl
    intro i _
    by_cases hy : y ∈ U i
    · simp only [h₁ i y hy]; rfl
    · change ϕ i y • proj (H i (y,1)) = ϕ i y • proj (Ψ i y)
      rw [partition_zero ϕ hϕ i y hy, zero_smul, zero_smul]
  · rintro ⟨y,t⟩
    exact (lemma4_16 hU ϕ hϕ ε (fun i z => H i (z,t)) ⟨(ht t).1, W, (ht t).2⟩).2 y

theorem commonWitness_blockHomotopy {n m : Type} [Fintype n] [Fintype m]
    (ϕ : PartitionOfUnity ι B) (hϕ : ∀ i y, y ∉ U i → ϕ i y = 0) (ε : ℝ≥0∞)
    (Φ : ι → B → Matrix n (Fin d) ℝ) (Ψ : ι → B → Matrix m (Fin d) ℝ)
    (hΦ : IsLT U d Φ) (hΨ : IsLT U d Ψ)
    (cΦ : ∀ i, Continuous (Φ i)) (cΨ : ∀ i, Continuous (Ψ i))
    (Ω : Cochain U d) (hWΦ : IsWitness U ε Φ Ω.Ω) (hWΨ : IsWitness U ε Ψ Ω.Ω) :
    HomotopicIn (thick (Gr d (n ⊕ m)) (s2 * ε))
      (fun y => fromBlocks (av ϕ Φ y) 0 0 0) (fun y => fromBlocks 0 0 0 (av ϕ Ψ y)) := by
  let a (t : unitInterval) := Real.sqrt (1 - (t : ℝ))
  let b (t : unitInterval) := Real.sqrt (t : ℝ)
  have hs (t : unitInterval) : a t ^ 2 + b t ^ 2 = 1 := by
    dsimp [a, b]
    rw [Real.sq_sqrt (sub_nonneg.mpr t.2.2), Real.sq_sqrt t.2.1]
    ring
  let H (i : ι) (p : B × unitInterval) := fromRows (a p.2 • Φ i p.1) (b p.2 • Ψ i p.1)
  let G (p : B × unitInterval) := ∑ i, ϕ i p.1 • proj (H i p)
  have hH (i : ι) : Continuous (H i) := by
    apply continuous_matrix
    rintro (r | r) j
    · change Continuous (fun p : B × unitInterval => a p.2 * Φ i p.1 r j)
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).sqrt).mul
        (((cΦ i).matrix_elem r j).comp continuous_fst)
    · change Continuous (fun p : B × unitInterval => b p.2 * Ψ i p.1 r j)
      exact (continuous_subtype_val.comp continuous_snd).sqrt.mul
        (((cΨ i).matrix_elem r j).comp continuous_fst)
  refine ⟨G, continuous_finsetSum _ (fun i _ =>
    ((ϕ i).continuous.comp continuous_fst).smul ((hH i).matrix_mul (hH i).matrix_transpose)),
    ?_, ?_, ?_⟩
  · intro y
    ext (i | i) (j | j) <;>
      simp [G, H, a, b, proj, av, Matrix.sum_apply, transpose_fromRows, fromRows_mul_fromCols]
  · intro y
    ext (i | i) (j | j) <;>
      simp [G, H, a, b, proj, av, Matrix.sum_apply, transpose_fromRows, fromRows_mul_fromCols]
  rintro ⟨y, t⟩
  obtain ⟨i, hi⟩ := ϕ.exists_pos (mem_univ y)
  have hy : y ∈ U i := not_not.mp fun h => hi.ne' (hϕ i y h)
  have hLT : IsLT U d (fun j z => H j (z, t)) := fun j =>
    ⟨((hH j).comp (continuous_id.prodMk continuous_const)).continuousOn,
      fun z hz => mix_st ((hΦ j).2 z hz) ((hΨ j).2 z hz) _ _ (hs t)⟩
  have hW : IsWitness U ε (fun j z => H j (z,t)) Ω.Ω := fun j k =>
    ⟨Ω.cont j k, fun z hz => ⟨Ω.orth j k z hz, by
      change close ε (H j (z,t) * Ω.Ω j k z) (H k (z,t))
      rw [show H j (z,t) = fromRows (a t • Φ j z) (b t • Ψ j z) from rfl,
        fromRows_mul, Matrix.smul_mul, Matrix.smul_mul]
      exact mix_close ((hWΦ j k).2 z hz).2 ((hWΨ j k).2 z hz).2 _ _ (hs t)⟩⟩
  exact ⟨proj (H i (y,t)), proj_gr ((hLT i).2 y hy),
    av_close_proj ϕ hϕ ε _ ⟨hLT, Ω.Ω, hW⟩ i y hy⟩

private theorem stab_av {n : Type} [Fintype n] (ϕ : PartitionOfUnity ι B)
    (Φ : ι → B → Matrix n (Fin d) ℝ) : av ϕ (stabLT Φ) = stab (av ϕ Φ) := by
  funext y
  have he (i : ι) : proj (stabLT Φ i y) = fromBlocks (proj (Φ i y)) 0 0 0 := by
    simp only [stabLT, proj, transpose_fromRows, fromRows_mul_fromCols, transpose_zero, Matrix.mul_zero, Matrix.zero_mul]
  ext (i | i) (j | j) <;> simp [av, stab, he, Matrix.sum_apply, smul_apply]

private theorem continuousOn_mul_rect {X l m n : Type} [TopologicalSpace X] [Fintype m]
    {A : X → Matrix l m ℝ} {C : X → Matrix m n ℝ} {s : Set X}
    (hA : ContinuousOn A s) (hC : ContinuousOn C s) : ContinuousOn (fun y => A y * C y) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hA hC ⊢
  exact hA.matrix_mul hC

private theorem continuousOn_transpose {X l m : Type} [TopologicalSpace X]
    {A : X → Matrix l m ℝ} {s : Set X} (hA : ContinuousOn A s) : ContinuousOn (fun y => (A y)ᵀ) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hA ⊢
  exact hA.matrix_transpose

/-- Lemma 4.18. Cohomologous `ε`-approximate cocycles have the same classifying map in
`[B, Gr(d)^{√2 ε}]`. -/
theorem lemma4_18 (hU : ∀ i, IsOpen (U i)) (ϕ : PartitionOfUnity ι B) (hϕ : ϕ.IsSubordinate U)
    (ε : ℝ≥0∞) (Ω Ω' : Cochain U d) (hΩ : Ω.IsApproxCocycle ε) (hΩ' : Ω'.IsApproxCocycle ε)
    (h : Cohomologous Ω Ω') : ClEq d (s2 * ε) (cl ϕ Ω) (cl ϕ Ω') := by
  obtain ⟨Θ, hΘ⟩ := h
  obtain ⟨hLT, hW⟩ := lemma4_3 hU ϕ hϕ ε Ω hΩ
  obtain ⟨hLT', hW'⟩ := lemma4_3 hU ϕ hϕ ε Ω' hΩ'
  let Φ := fun i y => triv ϕ Ω i y * (Θ.Θ i y)ᵀ
  have hΦ : IsLT U d Φ := fun i => ⟨continuousOn_mul_rect (hLT i).1 (continuousOn_transpose (Θ.cont i)),
    fun y hy => st_mul ((hLT i).2 y hy) (orth_transpose (Θ.orth i y hy))⟩
  have hWΦ : IsWitness U ε Φ Ω'.Ω := by
    intro i j
    refine ⟨Ω'.cont i j, fun y hy => ⟨Ω'.orth i j y hy, ?_⟩⟩
    change close ε (triv ϕ Ω i y * (Θ.Θ i y)ᵀ * Ω'.Ω i j y) (triv ϕ Ω j y * (Θ.Θ j y)ᵀ)
    rw [hΘ i j y hy]
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc (Θ.Θ i y)ᵀ (Θ.Θ i y),
      (show (Θ.Θ i y)ᵀ * Θ.Θ i y = 1 from Θ.orth i y hy.1), Matrix.one_mul] using
      close_right_mul ((hW i j).2 y hy).2 (orth_transpose (Θ.orth j y hy.2))
  have hav : av ϕ Φ = cl ϕ Ω := by
    funext y
    apply Finset.sum_congr rfl
    intro i _
    by_cases hy : y ∈ U i
    · simp [Φ, proj_mul_orth _ (orth_transpose (Θ.orth i y hy))]
    · simp [partition_zero ϕ hϕ i y hy]
  have hh := lemma4_17_homotopy hU ϕ hϕ ε Ω'.Ω (stabLT Φ) (stabLT (triv ϕ Ω'))
    (lemma4_12 ε Φ (triv ϕ Ω') hΦ hLT' Ω'.Ω hWΦ hW')
  change HomotopicIn _ (stab (cl ϕ Ω)) (stab (av ϕ (triv ϕ Ω')))
  simpa only [stab_av, hav] using hh

private theorem gauge_exists {κ : Type} {V : κ → Set B} (Θ : ZeroCochain V d) (Ω : Cochain V d) :
    ∃ A : Cochain V d, ∀ i j y, A.Ω i j y = Θ.Θ i y * Ω.Ω i j y * (Θ.Θ j y)ᵀ := by
  refine ⟨{
    Ω := fun i j y => Θ.Θ i y * Ω.Ω i j y * (Θ.Θ j y)ᵀ
    cont := fun i j => (((Θ.cont i).mono inter_subset_left).mul (Ω.cont i j)).mul
      ((continuous_id.matrix_transpose.continuousOn).comp ((Θ.cont j).mono inter_subset_right)
        (fun _ _ => mem_univ _))
    orth := fun i j y hy => st_mul (st_mul (Θ.orth i y hy.1) (Ω.orth i j y hy)) (orth_transpose (Θ.orth j y hy.2))
    symm := by
      intro i j y hy
      have hs := Ω.symm i j y hy
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      rw [hs] }, fun _ _ _ => rfl⟩

private theorem gauge_cocycle {κ : Type} {V : κ → Set B} {Ω Λ : Cochain V d}
    (h : Cohomologous Ω Λ) (ε : ℝ≥0∞) : Ω.IsApproxCocycle ε ↔ Λ.IsApproxCocycle ε := by
  obtain ⟨Θ, hΘ⟩ := h
  have hpoint (i j k : κ) (y : B) (hy : y ∈ V i ∩ V j ∩ V k) :
      close ε (Ω.Ω i j y * Ω.Ω j k y) (Ω.Ω i k y) ↔
        close ε (Λ.Ω i j y * Λ.Ω j k y) (Λ.Ω i k y) := by
    rw [hΘ i j y hy.1, hΘ j k y ⟨hy.1.2, hy.2⟩, hΘ i k y ⟨hy.1.1, hy.2⟩]
    have he : Θ.Θ i y * Ω.Ω i j y * (Θ.Θ j y)ᵀ *
          (Θ.Θ j y * Ω.Ω j k y * (Θ.Θ k y)ᵀ) =
        Θ.Θ i y * (Ω.Ω i j y * Ω.Ω j k y) * (Θ.Θ k y)ᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Θ.Θ j y)ᵀ (Θ.Θ j y),
        show (Θ.Θ j y)ᵀ * Θ.Θ j y = 1 from Θ.orth j y hy.1.2, Matrix.one_mul]
    rw [he]
    have hO := Θ.orth k y hy.2
    have hL := close_left_mul (ε := ε) (Θ.orth i y hy.1.1)
      (A := Ω.Ω i j y * Ω.Ω j k y) (C := Ω.Ω i k y)
    rw [← hL]
    constructor
    · exact fun h => close_right_mul h (orth_transpose hO)
    · intro h
      simpa only [Matrix.mul_assoc, (show (Θ.Θ k y)ᵀ * Θ.Θ k y = 1 from hO), Matrix.mul_one]
        using close_right_mul h hO
  exact ⟨fun h i j k y hy => (hpoint i j k y hy).mp (h i j k y hy),
    fun h i j k y hy => (hpoint i j k y hy).mpr (h i j k y hy)⟩

private theorem coho_refl {κ : Type} {V : κ → Set B} (Ω : Cochain V d) : Cohomologous Ω Ω := by
  refine ⟨⟨fun _ _ => 1, fun _ => continuousOn_const, fun _ _ _ => ?_⟩, ?_⟩
  · change (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ * 1 = 1
    simp
  · intro i j y hy
    simp

/-- Lemma 4.20. Two refinements `mu, nu` give classes with `d_Ȟ(mu(Ω), nu(Ω)) ≤ 2ε`.

**Gap (imprecise).** The source states `‖mu(Ω)_jk - nu(Ω)_jk‖ < 2ε`; its proof bounds
`‖mu(Ω)_jk - (Θ · nu(Ω))_jk‖` instead.

**Change.** Bounds the distance `d_Ȟ` between the two classes rather than the norm between their representatives. -/
theorem lemma4_20 {κ : Type} [Fintype κ] {V : κ → Set B} (mu nu : κ → ι)
    (hmu : ∀ k, V k ⊆ U (mu k)) (hnu : ∀ k, V k ⊆ U (nu k)) (ε : ℝ≥0∞) (Ω : Cochain U d)
    (hΩ : Ω.IsApproxCocycle ε) :
    dH (Ω.refine mu hmu) (Ω.refine nu hnu) ≤ 2 * ε := by
  let Θ : ZeroCochain V d := ⟨fun i => Ω.Ω (mu i) (nu i),
    fun i => (Ω.cont (mu i) (nu i)).mono (fun y hy => ⟨hmu i hy, hnu i hy⟩),
    fun i y hy => Ω.orth (mu i) (nu i) y ⟨hmu i hy, hnu i hy⟩⟩
  let A := Ω.refine mu hmu
  let C := Ω.refine nu hnu
  obtain ⟨D, hD⟩ := gauge_exists Θ C
  have hco : Cohomologous C D := ⟨Θ, fun i j y _ => hD i j y⟩
  have hbound : dH A C ≤ dZ V A.Ω D.Ω :=
    (iInf_le _ A).trans ((iInf_le _ (coho_refl A)).trans ((iInf_le _ D).trans (iInf_le _ hco)))
  refine hbound.trans (iSup_le fun i => iSup_le fun j => iSup_le fun y =>
    iSup_le fun (hy : y ∈ V i ∩ V j) => ?_)
  have hmi := hmu i hy.1
  have hmj := hmu j hy.2
  have hni := hnu i hy.1
  have hnj := hnu j hy.2
  have h₁ := close_symm (hΩ (mu i) (nu i) (mu j) y ⟨⟨hmi, hni⟩, hmj⟩)
  have h₂ := close_symm (hΩ (nu i) (nu j) (mu j) y ⟨⟨hni, hnj⟩, hmj⟩)
  have h := close_triangle h₁ ((close_left_mul (Ω.orth (mu i) (nu i) y ⟨hmi, hni⟩)).mpr h₂)
  rw [← Matrix.mul_assoc, Ω.symm (nu j) (mu j) y ⟨hnj, hmj⟩] at h
  rw [two_mul, hD]
  exact close_le h

private theorem stab_frob {n : Type} [Fintype n] (A C : Matrix n n ℝ) :
    frob (fromBlocks A 0 0 (0 : Matrix n n ℝ) - fromBlocks C 0 0 0) = frob (A - C) := by
  simp [frob, Fintype.sum_sum_type, sub_apply]

private theorem stab_gr {n : Type} [Fintype n] (P : Matrix n n ℝ) (hP : P ∈ Gr d n) :
    fromBlocks P 0 0 (0 : Matrix n n ℝ) ∈ Gr d (n ⊕ n) := by
  obtain ⟨hs, hi, hr⟩ := hP
  refine ⟨by simp [fromBlocks_transpose, hs], by simp [fromBlocks_multiply, hi], ?_⟩
  rw [← hr]
  apply le_antisymm
  · rw [show fromBlocks P 0 0 (0 : Matrix n n ℝ) =
      fromRows P (0 : Matrix n n ℝ) * fromCols (1 : Matrix n n ℝ) (0 : Matrix n n ℝ) by
        simp only [fromRows_mul_fromCols, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero]]
    refine (Matrix.rank_mul_le_left _ _).trans ?_
    rw [show fromRows P (0 : Matrix n n ℝ) =
      fromRows (1 : Matrix n n ℝ) (0 : Matrix n n ℝ) * P by simp]
    exact Matrix.rank_mul_le_right _ _
  · have h := Matrix.rank_submatrix_le (fromBlocks P 0 0 (0 : Matrix n n ℝ)) Sum.inl Sum.inl
    exact h

private theorem stab_hom {n : Type} [Fintype n] {ε : ℝ≥0∞} {f g : B → Matrix n n ℝ}
    (h : HomotopicIn (thick (Gr d n) ε) f g) : ClEq d ε f g := by
  obtain ⟨H, hc, h₀, h₁, hv⟩ := h
  refine ⟨fun p => fromBlocks (H p) 0 0 0,
    hc.matrix_fromBlocks continuous_const continuous_const continuous_const,
    fun y => by simp [stab, h₀], fun y => by simp [stab, h₁], fun p => ?_⟩
  obtain ⟨P, hP, hPc⟩ := hv p
  refine ⟨fromBlocks P 0 0 0, stab_gr P hP, ?_⟩
  change close ε (fromBlocks (H p) 0 0 (0 : Matrix n n ℝ)) (fromBlocks P 0 0 0)
  rcases hPc with he | he
  · exact Or.inl (by rw [he])
  · exact Or.inr (by rwa [stab_frob])

private theorem hom_mono {X : Type} [TopologicalSpace X] {S T : Set X} {f g : B → X}
    (h : HomotopicIn S f g) (hST : S ⊆ T) : HomotopicIn T f g := by
  obtain ⟨H, hc, h₀, h₁, hv⟩ := h
  exact ⟨H, hc, h₀, h₁, fun p => hST (hv p)⟩

private theorem thick_mono {n : Type} [Fintype n] {ε δ : ℝ≥0∞} (h : ε ≤ δ) :
    thick (Gr d n) ε ⊆ thick (Gr d n) δ := fun _ ⟨P, hP, hc⟩ => ⟨P, hP, close_mono hc h⟩

private theorem hom_cont_left {X : Type} [TopologicalSpace X] {S : Set X} {f g : B → X}
    (h : HomotopicIn S f g) : Continuous f := by
  obtain ⟨H, hc, h₀, h₁, hv⟩ := h
  exact (hc.comp (continuous_id.prodMk continuous_const)).congr h₀

private theorem hom_cont_right {X : Type} [TopologicalSpace X] {S : Set X} {f g : B → X}
    (h : HomotopicIn S f g) : Continuous g := by
  obtain ⟨H, hc, h₀, h₁, hv⟩ := h
  exact (hc.comp (continuous_id.prodMk continuous_const)).congr h₁

private theorem hom_symm {X : Type} [TopologicalSpace X] {S : Set X} {f g : B → X}
    (h : HomotopicIn S f g) : HomotopicIn S g f := by
  obtain ⟨H, hc, h₀, h₁, hv⟩ := h
  refine ⟨fun p => H (p.1, unitInterval.symm p.2),
    hc.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)), ?_, ?_, fun p => hv _⟩
  · intro y; simpa using h₁ y
  · intro y; simpa using h₀ y

private theorem hom_trans {X : Type} [TopologicalSpace X] {S : Set X} {f g k : B → X}
    (hf : HomotopicIn S f g) (hg : HomotopicIn S g k) : HomotopicIn S f k := by
  let F : C(B, X) := ⟨f, hom_cont_left hf⟩
  let G : C(B, X) := ⟨g, hom_cont_left hg⟩
  let K : C(B, X) := ⟨k, hom_cont_right hg⟩
  obtain ⟨H, hH, h₀, h₁, hS⟩ := hf
  obtain ⟨J, hJ, h₂, h₃, hS'⟩ := hg
  let P : C(B,X) → Prop := fun A => ∀ y, A y ∈ S
  let H' : ContinuousMap.HomotopyWith F G P := {
    toHomotopy := ⟨⟨fun p => H p.swap, hH.comp continuous_swap⟩, h₀, h₁⟩
    prop' := fun t y => hS (y,t) }
  let J' : ContinuousMap.HomotopyWith G K P := {
    toHomotopy := ⟨⟨fun p => J p.swap, hJ.comp continuous_swap⟩, h₂, h₃⟩
    prop' := fun t y => hS' (y,t) }
  let E := H'.trans J'
  exact ⟨fun p => E p.swap, E.continuous.comp continuous_swap, E.apply_zero, E.apply_one,
    fun p => E.prop p.2 p.1⟩

/-- Theorem 4.21, independence. The classifying map does not depend on the partition of
unity. -/
theorem theorem4_21_partition (hU : ∀ i, IsOpen (U i)) (ϕ ϕ' : PartitionOfUnity ι B)
    (hϕ : ϕ.IsSubordinate U) (hϕ' : ϕ'.IsSubordinate U) (ε : ℝ≥0∞) (Ω : Cochain U d)
    (hΩ : Ω.IsApproxCocycle ε) : ClEq d (s2 * ε) (cl ϕ Ω) (cl ϕ' Ω) := by
  obtain ⟨ψ, hψ, hval⟩ := interp_partition hϕ hϕ'
  obtain ⟨A, hA, hLT, hW⟩ := cyl_triv hU ψ hψ ε Ω hΩ
  have hcl := lemma4_16 (fun i => (hU i).preimage continuous_fst) ψ hψ ε (triv ψ A) ⟨hLT, A.Ω, hW⟩
  apply stab_hom
  refine ⟨cl ψ A, hcl.1, ?_, ?_, hcl.2⟩
  · intro y
    have he (i : ι) : triv ψ A i (y,0) = triv ϕ Ω i y := by
      ext p b
      simp [triv, hA, hval]
    simp [cl, av, hval, he]
  · intro y
    have he (i : ι) : triv ψ A i (y,1) = triv ϕ' Ω i y := by
      ext p b
      simp [triv, hA, hval]
    simp [cl, av, hval, he]

/-- Theorem 4.21, stability. If `d_Ȟ(Ω, Λ) < δ`, then `cl(Ω) = cl(Λ)` in
`[B, Gr(d)^{√2(ε+δ)}]`. -/
theorem theorem4_21 (hU : ∀ i, IsOpen (U i)) (ϕ : PartitionOfUnity ι B)
    (hϕ : ϕ.IsSubordinate U) (ε δ : ℝ≥0∞) (Ω Λ : Cochain U d) (hΩ : Ω.IsApproxCocycle ε)
    (hΛ : Λ.IsApproxCocycle ε) (h : dH Ω Λ < δ) :
    ClEq d (s2 * (ε + δ)) (cl ϕ Ω) (cl ϕ Λ) := by
  unfold dH at h
  rw [iInf_lt_iff] at h
  obtain ⟨A, h⟩ := h
  rw [iInf_lt_iff] at h
  obtain ⟨hA, h⟩ := h
  rw [iInf_lt_iff] at h
  obtain ⟨C, h⟩ := h
  rw [iInf_lt_iff] at h
  obtain ⟨hC, h⟩ := h
  have hAc := (gauge_cocycle hA ε).mp hΩ
  have hCc := (gauge_cocycle hC ε).mp hΛ
  have hLA := lemma4_3 hU ϕ hϕ ε A hAc
  have hLC := lemma4_3 hU ϕ hϕ ε C hCc
  have hcla := lemma4_16 hU ϕ hϕ ε (triv ϕ A) ⟨hLA.1, A.Ω, hLA.2⟩
  have hclc := lemma4_16 hU ϕ hϕ ε (triv ϕ C) ⟨hLC.1, C.Ω, hLC.2⟩
  have hd : dC (cl ϕ A) (cl ϕ C) < s2 * δ := calc
    _ ≤ s2 * dT U (triv ϕ A) (triv ϕ C) := lemma4_17_dist ϕ hϕ _ _ hLA.1 hLC.1
    _ ≤ s2 * dZ U A.Ω C.Ω := by gcongr; exact lemma4_5 ϕ hϕ A C
    _ < s2 * δ := ENNReal.mul_lt_mul_right s2_pos.ne' ENNReal.ofReal_ne_top h
  have hmid := stab_hom (lemma3_10 _ _ _ _ hcla hclc (fun y =>
    (le_iSup (fun y => ENNReal.ofReal (frob (cl ϕ A y - cl ϕ C y))) y).trans_lt hd))
  rw [← mul_add] at hmid
  have hle : s2 * ε ≤ s2 * (ε + δ) := by gcongr; exact le_self_add
  exact hom_trans (hom_mono (lemma4_18 hU ϕ hϕ ε Ω A hΩ hAc hA) (thick_mono hle))
    (hom_trans hmid (hom_mono (hom_symm (lemma4_18 hU ϕ hϕ ε Λ C hΛ hCc hC)) (thick_mono hle)))

private theorem half_bound {n : Type} [Fintype n] {r : ℝ≥0∞} {A C : Matrix n n ℝ}
    (h : ENNReal.ofReal (frob (A - C)) ≤ r + r) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    ENNReal.ofReal (frob (a • (A - C))) ≤ r := by
  rw [frob_smul, abs_of_nonneg ha, ENNReal.ofReal_mul ha]
  calc
    _ ≤ ENNReal.ofReal (1 / 2) * (r + r) := mul_le_mul' (ENNReal.ofReal_le_ofReal ha') h
    _ = r := by
      rw [← two_mul, ← mul_assoc]
      have he : ENNReal.ofReal (1 / 2) * (2 : ℝ≥0∞) = 1 := by
        rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      rw [he, one_mul]

open scoped Matrix.Norms.Frobenius in
private theorem midpoint_hom {n : Type} [Fintype n] (r : ℝ≥0∞) (f g : B → Matrix n n ℝ)
    (hf : IsApproxCl d r f) (hg : IsApproxCl d r g)
    (hfg : ∀ y, ENNReal.ofReal (frob (f y - g y)) ≤ r + r) :
    HomotopicIn (thick (Gr d n) (r + r)) f g := by
  let H : B × unitInterval → Matrix n n ℝ := fun p =>
    (1 - (p.2 : ℝ)) • f p.1 + (p.2 : ℝ) • g p.1
  have ht : Continuous (fun p : B × unitInterval => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  refine ⟨H, ((continuous_const.sub ht).smul (hf.1.comp continuous_fst)).add
    (ht.smul (hg.1.comp continuous_fst)), fun y => by simp [H], fun y => by simp [H], ?_⟩
  rintro ⟨y, t⟩
  have hclose (E P : Matrix n n ℝ) (hc : close r E P)
      (he : ENNReal.ofReal (frob (H (y,t) - E)) ≤ r) : close (r + r) (H (y,t)) P := by
    rcases hc with h | h
    · subst P
      by_cases hr : r = 0
      · rw [hr, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at he
        exact Or.inl (by simpa only [frob_norm, norm_le_zero_iff, sub_eq_zero] using he)
      · by_cases ht : r = ⊤
        · exact Or.inr (by simp [ht])
        · exact Or.inr (he.trans_lt (ENNReal.lt_add_right ht hr))
    · exact Or.inr ((fd_triangle _ _ _).trans_lt (ENNReal.add_lt_add_of_le_of_lt ENNReal.ofReal_ne_top he h))
  by_cases hc : (t : ℝ) ≤ 1 / 2
  · obtain ⟨P, hP, hcp⟩ := hf.2 y
    refine ⟨P, hP, hclose _ _ hcp ?_⟩
    rw [show H (y,t) - f y = (t : ℝ) • (g y - f y) by simp [H, smul_sub, sub_smul]; abel]
    exact half_bound (by simpa only [frob_sub_comm (g y)] using hfg y) t.2.1 hc
  · obtain ⟨P, hP, hcp⟩ := hg.2 y
    refine ⟨P, hP, hclose _ _ hcp ?_⟩
    rw [show H (y,t) - g y = (1 - (t : ℝ)) • (f y - g y) by simp [H, smul_sub, sub_smul]; abel]
    exact half_bound (hfg y) (sub_nonneg.mpr t.2.2) (by linarith)

/-- Theorem 4.21, refinements. Two refinements `mu, nu : V → U` give the same classifying map
in `[B, Gr(d)^{2√2 ε}]`. -/
theorem theorem4_21_refine {κ : Type} [Fintype κ] {V : κ → Set B} (hV : ∀ k, IsOpen (V k))
    (ψ : PartitionOfUnity κ B) (hψ : ψ.IsSubordinate V) (mu nu : κ → ι)
    (hmu : ∀ k, V k ⊆ U (mu k)) (hnu : ∀ k, V k ⊆ U (nu k)) (ε : ℝ≥0∞) (Ω : Cochain U d)
    (hΩ : Ω.IsApproxCocycle ε) :
    ClEq d (2 * s2 * ε) (cl ψ (Ω.refine mu hmu)) (cl ψ (Ω.refine nu hnu)) := by
  let Θ : ZeroCochain V d := ⟨fun i => Ω.Ω (mu i) (nu i),
    fun i => (Ω.cont (mu i) (nu i)).mono (fun y hy => ⟨hmu i hy, hnu i hy⟩),
    fun i y hy => Ω.orth (mu i) (nu i) y ⟨hmu i hy, hnu i hy⟩⟩
  let A := Ω.refine mu hmu
  let C := Ω.refine nu hnu
  obtain ⟨D, hD⟩ := gauge_exists Θ C
  have hco : Cohomologous C D := ⟨Θ, fun i j y _ => hD i j y⟩
  have hAc : A.IsApproxCocycle ε := fun i j k y hy => hΩ _ _ _ _ ⟨⟨hmu i hy.1.1, hmu j hy.1.2⟩, hmu k hy.2⟩
  have hCc : C.IsApproxCocycle ε := fun i j k y hy => hΩ _ _ _ _ ⟨⟨hnu i hy.1.1, hnu j hy.1.2⟩, hnu k hy.2⟩
  have hDc := (gauge_cocycle hco ε).mp hCc
  have hz : dZ V A.Ω D.Ω ≤ ε + ε := by
    refine iSup_le fun i => iSup_le fun j => iSup_le fun y => iSup_le fun (hy : y ∈ V i ∩ V j) => ?_
    have hmi := hmu i hy.1
    have hmj := hmu j hy.2
    have hni := hnu i hy.1
    have hnj := hnu j hy.2
    have h₁ := close_symm (hΩ (mu i) (nu i) (mu j) y ⟨⟨hmi, hni⟩, hmj⟩)
    have h₂ := close_symm (hΩ (nu i) (nu j) (mu j) y ⟨⟨hni, hnj⟩, hmj⟩)
    have h := close_triangle h₁ ((close_left_mul (Ω.orth (mu i) (nu i) y ⟨hmi, hni⟩)).mpr h₂)
    rw [← Matrix.mul_assoc, Ω.symm (nu j) (mu j) y ⟨hnj, hmj⟩] at h
    rw [hD]
    exact close_le h
  have hLA := lemma4_3 hV ψ hψ ε A hAc
  have hLD := lemma4_3 hV ψ hψ ε D hDc
  have hcla := lemma4_16 hV ψ hψ ε (triv ψ A) ⟨hLA.1, A.Ω, hLA.2⟩
  have hcld := lemma4_16 hV ψ hψ ε (triv ψ D) ⟨hLD.1, D.Ω, hLD.2⟩
  have hd : dC (cl ψ A) (cl ψ D) ≤ s2 * ε + s2 * ε := calc
    _ ≤ s2 * dT V (triv ψ A) (triv ψ D) := lemma4_17_dist ψ hψ _ _ hLA.1 hLD.1
    _ ≤ s2 * dZ V A.Ω D.Ω := by gcongr; exact lemma4_5 ψ hψ A D
    _ ≤ s2 * (ε + ε) := by gcongr
    _ = _ := mul_add _ _ _
  have hmid := stab_hom (midpoint_hom _ _ _ hcla hcld (fun y =>
    (le_iSup (fun y => ENNReal.ofReal (frob (cl ψ A y - cl ψ D y))) y).trans hd))
  have hle : s2 * ε ≤ s2 * ε + s2 * ε := le_self_add
  rw [mul_assoc, two_mul]
  exact hom_trans hmid (hom_mono (hom_symm (lemma4_18 hV ψ hψ ε C D hCc hDc hco)) (thick_mono hle))

private theorem frob_sq_trace {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frob A ^ 2 = (Aᵀ * A).trace := by
  unfold frob
  have hn : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sq_sqrt hn]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
  exact Finset.sum_comm

private theorem frob_pythagoras {m n : Type} [Fintype m] [Fintype n] (A C : Matrix m n ℝ)
    (h : Aᵀ * C = 0) : frob (A + C) ^ 2 = frob A ^ 2 + frob C ^ 2 := by
  have h' : Cᵀ * A = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg Matrix.transpose h
  rw [frob_sq_trace, frob_sq_trace A, frob_sq_trace C, transpose_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_add, h, h', add_zero, zero_add, trace_add]

private theorem trace_projection_rank {n : Type} [Fintype n] (P : Matrix n n ℝ)
    (hP : P * P = P) : P.trace = P.rank := by
  have he : IsIdempotentElem (Matrix.toLinAlgEquiv' P) := by
    change Matrix.toLinAlgEquiv' P * Matrix.toLinAlgEquiv' P = _
    rw [← map_mul, hP]
  have ht := LinearMap.IsProj.trace ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he)
  change LinearMap.trace ℝ (n → ℝ) P.toLin' = (P.rank : ℝ) at ht
  simpa only [Matrix.trace_toLin'_eq] using ht

open scoped Matrix.Norms.Frobenius in
private theorem gr_eq_of_absorb {n : Type} [Fintype n] {P E : Matrix n n ℝ}
    (hP : P ∈ Gr d n) (hE : E ∈ Gr d n) (he : P * E = E) : P = E := by
  obtain ⟨hPt, hPP, hPr⟩ := hP
  obtain ⟨hEt, hEE, hEr⟩ := hE
  have he' : E * P = E := by simpa only [transpose_mul, hPt, hEt] using congrArg Matrix.transpose he
  have hn : frob (P - E) ^ 2 = 0 := by
    rw [frob_sq_trace, transpose_sub, hPt, hEt, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hPP, hEE, he, he', sub_self, sub_zero, trace_sub, trace_projection_rank P hPP,
      trace_projection_rank E hEE, hPr, hEr, sub_self]
  rw [frob_norm, pow_eq_zero_iff (by decide : 2 ≠ 0), norm_eq_zero, sub_eq_zero] at hn
  exact hn

private theorem projected_polar_frame {n : Type} [Fintype n] (P : Matrix n n ℝ)
    (hP : P ∈ Gr d n) (F : Matrix n (Fin d) ℝ) (hF : F ∈ St d n)
    (hclose : frob (P - proj F) < 1) :
    (P * F).rank = d ∧ polarQ (P * F) ∈ St d n ∧ proj (polarQ (P * F)) = P ∧
    frob (polarQ (P * F) - F) ≤ Real.sqrt 2 * frob (P - proj F) := by
  have hFt : Fᵀ * F = 1 := hF
  have hPt := hP.1
  have hPP := hP.2.1
  let M := P * F
  have hMF : M - F = (P - proj F) * F := by
    rw [Matrix.sub_mul, proj, Matrix.mul_assoc F Fᵀ, hFt, Matrix.mul_one]
  have hres : frob (M - F) ≤ frob (P - proj F) := by
    rw [hMF, ← frob_transpose ((P - proj F) * F), transpose_mul]
    exact (lemmaA_5 F hF 0 ((P - proj F)ᵀ)).2.trans_eq (frob_transpose _)
  have hcomp : frob (Fᵀ * M - 1) ≤ frob (P - proj F) := calc
    _ = frob (Fᵀ * (M - F)) := by rw [Matrix.mul_sub, hFt]
    _ ≤ frob (M - F) := (lemmaA_5 F hF 0 _).2
    _ ≤ _ := hres
  have hI : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ Orth d := by simp [Orth, St]
  have hdet : (Fᵀ * M).det ≠ 0 := lemmaA_15 _ _ hI (hcomp.trans_lt hclose)
  have hfull : (Fᵀ * M).rank = d := by
    simpa using Matrix.rank_mul_eq_left_of_det_ne_zero _ (1 : Matrix (Fin d) (Fin d) ℝ) hdet
  have hM : M.rank = d := by
    apply le_antisymm
    · simpa only [Fintype.card_fin] using Matrix.rank_le_card_width M
    · calc
        d = (Fᵀ * M).rank := hfull.symm
        _ ≤ M.rank := Matrix.rank_mul_le_right Fᵀ M
  let Q := polarQ M
  obtain ⟨hQ, R, hR, hMR⟩ := (corollaryA_4 (n := n) (d := d)).1 M hM
  have hRu : IsUnit R.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply hdet
    rw [hMR, ← Matrix.mul_assoc, det_mul, hz, mul_zero]
  have hPM : P * M = M := by rw [show M = P * F from rfl, ← Matrix.mul_assoc, hPP]
  have hPQ : P * Q = Q := by
    have he : (P * Q) * R = Q * R := by
      rw [Matrix.mul_assoc, ← hMR, hPM]
    have hh := congrArg (fun A : Matrix n (Fin d) ℝ => A * R⁻¹) he
    simpa only [Matrix.mul_assoc, R.mul_nonsing_inv hRu, Matrix.mul_one] using hh
  have hproj : proj Q = P := (gr_eq_of_absorb hP (proj_gr hQ) (by
    rw [proj, ← Matrix.mul_assoc, hPQ])).symm
  have hgram : Mᵀ * M = Fᵀ * M := by
    change (P * F)ᵀ * M = Fᵀ * M
    rw [transpose_mul, hPt, Matrix.mul_assoc, hPM]
  have hcor : frob (Q - M) ≤ frob (P - proj F) := by
    rw [frob_sub_comm Q M]
    exact (lemmaA_8 M Q R hQ hR hMR).trans (hgram ▸ hcomp)
  have horth : (Q - M)ᵀ * (M - F) = 0 := by
    have hl : (Q - M)ᵀ * P = (Q - M)ᵀ := by
      have hx : P * (Q - M) = Q - M := by rw [Matrix.mul_sub, hPQ, hPM]
      simpa only [transpose_mul, hPt] using congrArg Matrix.transpose hx
    rw [show M = P * F from rfl, Matrix.mul_sub, ← Matrix.mul_assoc, hl, sub_self]
  have hs := frob_pythagoras (Q - M) (M - F) horth
  rw [sub_add_sub_cancel] at hs
  refine ⟨hM, hQ, hproj, ?_⟩
  have hs₁ := mul_le_mul hres hres (frob_nonneg _) (frob_nonneg _)
  have hs₂ := mul_le_mul hcor hcor (frob_nonneg _) (frob_nonneg _)
  have hs₃ : (Real.sqrt 2 * frob (P - proj F)) ^ 2 = 2 * frob (P - proj F) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  change frob (Q - F) ≤ _
  nlinarith [frob_nonneg (Q - F), mul_nonneg (Real.sqrt_nonneg 2) (frob_nonneg (P - proj F))]

private theorem closest_le {n : Type} [Fintype n] (A P : Matrix n n ℝ) (hP : P ∈ Gr d n)
    (h : frob (A - P) < Real.sqrt 2 / 2) : frob (A - gproj d A) ≤ frob (A - P) := by
  have hex := (lemmaA_11 A ⟨P, hP, h⟩).exists
  unfold gproj
  rw [dif_pos hex]
  exact (Classical.choose_spec hex).2 P hP

private theorem exact_cochain_of_projected_frames {n : Type} [Fintype n]
    (P : B → Matrix n n ℝ) (Ψ : ι → B → Matrix n (Fin d) ℝ) (hΨ : IsLT U d Ψ)
    (hp : ∀ i y, y ∈ U i → proj (Ψ i y) = P y) :
    ∃ Λ : Cochain U d, Λ.IsApproxCocycle 0 ∧ IsWitness U 0 Ψ Λ.Ω := by
  let W := fun i j y => (Ψ i y)ᵀ * Ψ j y
  have hT (i j : ι) (y : B) (hy : y ∈ U i ∩ U j) : Ψ i y * W i j y = Ψ j y := by
    change Ψ i y * ((Ψ i y)ᵀ * Ψ j y) = Ψ j y
    rw [← Matrix.mul_assoc, ← proj, hp i y hy.1, ← hp j y hy.2, proj,
      Matrix.mul_assoc, show (Ψ j y)ᵀ * Ψ j y = 1 from (hΨ j).2 y hy.2, Matrix.mul_one]
  have hc (i j : ι) : ContinuousOn (W i j) (U i ∩ U j) :=
    continuousOn_mul_rect (continuousOn_transpose ((hΨ i).1.mono inter_subset_left))
      ((hΨ j).1.mono inter_subset_right)
  have hO (i j : ι) (y : B) (hy : y ∈ U i ∩ U j) : W i j y ∈ Orth d := by
    change ((Ψ i y)ᵀ * Ψ j y)ᵀ * W i j y = 1
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, hT i j y hy]
    exact (hΨ j).2 y hy.2
  refine ⟨⟨W, hc, hO, fun i j y _ => by simp [W, transpose_mul]⟩, ?_, ?_⟩
  · intro i j k y hy
    apply Or.inl
    change ((Ψ i y)ᵀ * Ψ j y) * W j k y = (Ψ i y)ᵀ * Ψ k y
    rw [Matrix.mul_assoc, hT j k y ⟨hy.1.2, hy.2⟩]
  · exact fun i j => ⟨hc i j, fun y hy => ⟨hO i j y hy, Or.inl (hT i j y hy)⟩⟩

open scoped Matrix.Norms.Frobenius in
private theorem frame_witness_dist {n : Type} [Fintype n] {i j : ι} {y : B}
    {Φ Ψ : ι → B → Matrix n (Fin d) ℝ} {W V : ι → ι → B → Matrix (Fin d) (Fin d) ℝ}
    (hΨ : Ψ i y ∈ St d n) (hWV : W i j y ∈ Orth d) (hV : Ψ i y * V i j y = Ψ j y) :
    frob (W i j y - V i j y) ≤
      frob (Ψ i y - Φ i y) + frob (Φ i y * W i j y - Φ j y) + frob (Ψ j y - Φ j y) := by
  have hiso := (lemmaA_5 (Ψ i y) hΨ (W i j y - V i j y) 0).1
  rw [Matrix.mul_sub, hV] at hiso
  rw [← hiso]
  calc
    _ ≤ frob (Ψ i y * W i j y - Φ i y * W i j y) + frob (Φ i y * W i j y - Ψ j y) := by
      simp only [frob_norm]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [← Matrix.sub_mul, frob_mul_orth _ hWV]
      have ht : frob (Φ i y * W i j y - Ψ j y) ≤
          frob (Φ i y * W i j y - Φ j y) + frob (Ψ j y - Φ j y) := by
        rw [frob_sub_comm (Ψ j y), frob_norm, frob_norm, frob_norm]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith

set_option maxHeartbeats 800000 in
/-- Theorem 4.27. For `ε ≤ √2/4`, an `ε`-approximate cocycle is within `9ε` of an exact cocycle
`Λ` with `cl(Λ) = π_*(cl(Ω))`. -/
theorem theorem4_27 (hU : ∀ i, IsOpen (U i)) (ϕ : PartitionOfUnity ι B)
    (hϕ : ϕ.IsSubordinate U) (ε : ℝ≥0∞) (hε : ε ≤ s2 / 4) (Ω : Cochain U d)
    (hΩ : Ω.IsApproxCocycle ε) :
    ∃ Λ : Cochain U d, Λ.IsApproxCocycle 0 ∧ dZ U Ω.Ω Λ.Ω ≤ 9 * ε ∧
      ClEq d 0 (cl ϕ Λ) (fun y => gproj d (cl ϕ Ω y)) := by
  let r := ε.toReal
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlim : s2 / 4 = ENNReal.ofReal (Real.sqrt 2 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num [s2]
  have hfin : ε ≠ ⊤ := ne_top_of_le_ne_top (hlim ▸ ENNReal.ofReal_ne_top) hε
  have hr : ENNReal.ofReal r = ε := ENNReal.ofReal_toReal hfin
  have hrlim : r ≤ Real.sqrt 2 / 4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hr.symm ▸ hlim ▸ hε)
  have hrad : s2 * ε = ENNReal.ofReal (Real.sqrt 2 * r) := by
    rw [ENNReal.ofReal_mul hs0, hr]
    rfl
  have hwide : s2 * ε + s2 * ε = ENNReal.ofReal (2 * Real.sqrt 2 * r) := by
    rw [hrad, ← ENNReal.ofReal_add (mul_nonneg hs0 hr0) (mul_nonneg hs0 hr0)]
    congr 1
    ring
  have hlim' : s2 / 2 = ENNReal.ofReal (Real.sqrt 2 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num [s2]
  have hradle : s2 * ε ≤ s2 / 2 := by
    rw [hrad, hlim']
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.sqrt 2 * (Real.sqrt 2 / 4) := mul_le_mul_of_nonneg_left hrlim hs0
      _ = 1 / 2 := by nlinarith
      _ ≤ _ := by nlinarith [Real.sqrt_nonneg 2]
  have hwidele : 2 * Real.sqrt 2 * r ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hrlim hs0
    nlinarith
  let Φ := triv ϕ Ω
  let A := cl ϕ Ω
  let P := fun y => gproj d (A y)
  obtain ⟨hΦ, hW⟩ := lemma4_3 hU ϕ hϕ ε Ω hΩ
  have happrox : IsApproxLT U d ε Φ := ⟨hΦ, Ω.Ω, hW⟩
  have hA : IsApproxCl d (s2 * ε) A := lemma4_16 hU ϕ hϕ ε Φ happrox
  obtain ⟨hgr, hgc, _, _⟩ := propositionA_12 (d := d) (n := ι × Fin d) (s2 * ε) hradle
  have hP y : P y ∈ Gr d (ι × Fin d) := hgr _ (hA.2 y)
  have hPc : Continuous P := hgc.comp_continuous hA.1 hA.2
  have hdelta (i : ι) (y : B) (hy : y ∈ U i) : close (s2 * ε + s2 * ε) (P y) (proj (Φ i y)) := by
    have h₁ : close (s2 * ε) (A y) (proj (Φ i y)) :=
      av_close_proj ϕ (partition_zero ϕ hϕ) ε Φ happrox i y hy
    have hsmall : frob (A y - proj (Φ i y)) < Real.sqrt 2 / 2 := by
      rcases h₁ with he | he
      · rw [he, sub_self, frob_zero]; positivity
      · exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (hlim' ▸ he.trans_le hradle)
    have hmin : frob (A y - P y) ≤ frob (A y - proj (Φ i y)) := closest_le _ _
      (proj_gr ((hΦ i).2 y hy)) hsmall
    exact close_triangle (close_symm (close_of_frob_le h₁ hmin)) h₁
  have hbound (i : ι) (y : B) (hy : y ∈ U i) :
      frob (P y - proj (Φ i y)) < 1 ∧ frob (P y - proj (Φ i y)) ≤ 2 * Real.sqrt 2 * r := by
    rcases hdelta i y hy with he | he
    · rw [he, sub_self, frob_zero]
      exact ⟨zero_lt_one, by positivity⟩
    · have hl := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (frob_nonneg _)).mp (hwide ▸ he)
      exact ⟨hl.trans_le hwidele, hl.le⟩
  let Ψ := fun i y => polarQ (P y * Φ i y)
  have hframe (i : ι) (y : B) (hy : y ∈ U i) :=
    projected_polar_frame (P y) (hP y) (Φ i y) ((hΦ i).2 y hy) (hbound i y hy).1
  have hΨ : IsLT U d Ψ := fun i => ⟨
    (corollaryA_4 (n := ι × Fin d) (d := d)).2.comp
      (continuousOn_mul_rect hPc.continuousOn (hΦ i).1) (fun y hy => (hframe i y hy).1),
    fun y hy => (hframe i y hy).2.1⟩
  have hproj (i : ι) (y : B) (hy : y ∈ U i) : proj (Ψ i y) = P y := (hframe i y hy).2.2.1
  have hfrob (i : ι) (y : B) (hy : y ∈ U i) : frob (Ψ i y - Φ i y) ≤ 4 * r := by
    refine (hframe i y hy).2.2.2.trans ((mul_le_mul_of_nonneg_left (hbound i y hy).2 hs0).trans_eq ?_)
    linear_combination (2 * r) * hsq
  obtain ⟨Λ, hΛ, hΛW⟩ := exact_cochain_of_projected_frames P Ψ hΨ hproj
  refine ⟨Λ, hΛ, ?_, ?_⟩
  · refine iSup_le fun i => iSup_le fun j => iSup_le fun y => iSup_le fun (hy : y ∈ U i ∩ U j) => ?_
    have hV : Ψ i y * Λ.Ω i j y = Ψ j y := by
      simpa [close] using ((hΛW i j).2 y hy).2
    have hu : frob (Φ i y * Ω.Ω i j y - Φ j y) ≤ r :=
      (ENNReal.ofReal_le_iff_le_toReal hfin).mp (close_le ((hW i j).2 y hy).2)
    have hd := frame_witness_dist (Φ := Φ) (Ψ := Ψ) ((hΨ i).2 y hy.1) (Ω.orth i j y hy) hV
    have hh : frob (Ω.Ω i j y - Λ.Ω i j y) ≤ 9 * r := by
      linarith [hfrob i y hy.1, hfrob j y hy.2]
    have h9 : ENNReal.ofReal (9 * r) = 9 * ε := by
      rw [ENNReal.ofReal_mul (by norm_num), hr]
      norm_num
    exact (ENNReal.ofReal_le_ofReal hh).trans_eq h9
  · have hav : av ϕ Ψ = P := by
      funext y
      change ∑ i, ϕ i y • proj (Ψ i y) = P y
      calc
        _ = ∑ i, ϕ i y • P y := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hy : y ∈ U i
          · rw [hproj i y hy]
          · simp [partition_zero ϕ hϕ i y hy]
        _ = _ := by rw [← Finset.sum_smul, sum_partition, one_smul]
    obtain ⟨hLT', hW'⟩ := lemma4_3 hU ϕ hϕ 0 Λ hΛ
    have hh := lemma4_17_homotopy hU ϕ hϕ 0 Λ.Ω (stabLT (triv ϕ Λ)) (stabLT Ψ)
      (lemma4_12 0 (triv ϕ Λ) Ψ hLT' hΨ Λ.Ω hW' hΛW)
    change HomotopicIn _ (stab (av ϕ (triv ϕ Λ))) (stab P)
    simpa only [stab_av, hav, mul_zero] using hh

/-- Lemma 4.29. If `Λ ∈ Z¹_ε` and `d_Z(Λ, Ω) < δ`, then `Ω ∈ Z¹_{ε+3δ}`. -/
theorem lemma4_29 (ε δ : ℝ≥0∞) (Λ Ω : Cochain U d) (hΛ : Λ.IsApproxCocycle ε)
    (h : dZ U Λ.Ω Ω.Ω < δ) : Ω.IsApproxCocycle (ε + 3 * δ) := by
  intro i j k y hy
  have hjk : y ∈ U j ∩ U k := ⟨hy.1.2, hy.2⟩
  have hik : y ∈ U i ∩ U k := ⟨hy.1.1, hy.2⟩
  have hc : ∀ i j, y ∈ U i ∩ U j → close δ (Λ.Ω i j y) (Ω.Ω i j y) :=
    fun a b hab => Or.inr ((dz_point _ _ a b y hab).trans_lt h)
  have h₁ := close_right_mul (close_symm (hc i j hy.1)) (Ω.orth j k y hjk)
  have h₂ := (close_left_mul (Λ.orth i j y hy.1)).mpr (close_symm (hc j k hjk))
  have h₃ := hΛ i j k y hy
  have h₄ := hc i k hik
  convert close_triangle (close_triangle (close_triangle h₁ h₂) h₃) h₄ using 1
  rw [show (3 : ℝ≥0∞) * δ = δ + δ + δ by rw [← two_mul δ, ← add_one_mul]; norm_num]
  ac_rfl

/-- Lemma 4.30. The distance from `Ω` to `Ȟ¹_ε` is at least `(r(Ω) - ε)/3`; in particular
`d_Ȟ(Ω, Λ) ≥ r(Ω)/3` for an exact cocycle `Λ`.

**Gap (typo).** The source assumes `ε > r(Ω)`, where the bound is trivial; the intended
hypothesis is `ε < r(Ω)`.

**Change.** Uses truncated subtraction, so the bound holds without a hypothesis comparing `ε` and `r(Ω)`. -/
theorem lemma4_30 (ε : ℝ≥0∞) (Ω Λ : Cochain U d) (hΛ : Λ.IsApproxCocycle ε) :
    (Ω.radius - ε) / 3 ≤ dH Ω Λ := by
  refine le_iInf fun A => le_iInf fun hA => le_iInf fun C => le_iInf fun hC => ?_
  by_contra! hn
  obtain ⟨δ, hδ, hδ'⟩ := exists_between hn
  have hdist : dZ U C.Ω A.Ω < δ := by
    have hs : dZ U C.Ω A.Ω = dZ U A.Ω C.Ω := by
      unfold dZ
      simp_rw [frob_sub_comm (C.Ω _ _ _) (A.Ω _ _ _)]
    rwa [hs]
  have hc := lemma4_29 ε δ C A ((gauge_cocycle hC ε).mp hΛ) hdist
  have hrad : Ω.radius ≤ ε + 3 * δ :=
    (iInf_le _ (ε + 3 * δ)).trans (iInf_le _ ((gauge_cocycle hA _).mpr hc))
  have h₁ : Ω.radius - ε ≤ 3 * δ := by
    apply tsub_le_iff_right.mpr
    simpa only [add_comm] using hrad
  have h₂ : (Ω.radius - ε) / 3 ≤ δ := by
    apply (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr
    simpa only [mul_comm] using h₁
  exact (not_lt_of_ge h₂) hδ'

end P2104_07563
