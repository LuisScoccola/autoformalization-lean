import P2104_07563.Appendix

/-!
# Sections 5 and 6 of 2104.07563: discrete approximate bundles and the first Stiefel–Whitney class

Construction 5.3, Proposition 5.7, Lemma 5.11 to Theorem 5.15 need geometric realizations, the
nerve lemma and the result of Niyogi, Smale and Weinberger; they are not stated. Of Section 6,
only `sw₁` is stated: Mathlib has no Stiefel–Whitney or Euler classes, no Pin groups and no
systoles, so Theorem 6.6, Propositions 6.8, 6.10, 6.13 and the maps `eu` and `sw₂` are not
stated.
-/

open Matrix Set
open scoped ENNReal NNReal Classical

noncomputable section

namespace P2104_07563

open scoped Matrix.Norms.Frobenius in
private theorem frob_eq_norm {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frob A = ‖A‖ := by
  rw [frob, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

open scoped Matrix.Norms.Frobenius in
private theorem frob_sub_symm {m n : Type} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frob (A - B) = frob (B - A) := by
  simp_rw [frob_eq_norm, norm_sub_rev A B]

open scoped Matrix.Norms.Frobenius in
private theorem frob_nonneg {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frob A := by rw [frob_eq_norm]; exact norm_nonneg _

open scoped Matrix.Norms.Frobenius in
private theorem frob_sub_eq_zero {m n : Type} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frob (A - B) = 0 ↔ A = B := by
  rw [frob_eq_norm, norm_eq_zero, sub_eq_zero]

private theorem frob_lt_of_close {m n : Type} [Fintype m] [Fintype n] {ε : ℝ≥0∞}
    (h₀ : ε ≠ 0) (htop : ε ≠ ⊤) {A B : Matrix m n ℝ} (h : close ε A B) :
    frob (A - B) < ε.toReal := by
  rcases h with rfl | h
  · rw [(frob_sub_eq_zero A A).2 rfl]
    exact ENNReal.toReal_pos h₀ htop
  · exact (ENNReal.ofReal_lt_iff_lt_toReal (frob_nonneg _) htop).1 h

open scoped Matrix.Norms.Frobenius in
private theorem frob_right_orth {m : Type} [Fintype m] {d : ℕ}
    (A : Matrix m (Fin d) ℝ) {W : Matrix (Fin d) (Fin d) ℝ} (hW : W ∈ Orth d) :
    frob (A * W) = frob A := by
  change Wᵀ * W = 1 at hW
  have hWt : Wᵀ ∈ St d (Fin d) := by
    change (Wᵀ)ᵀ * Wᵀ = 1
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp hW
  have he := (lemmaA_5 Wᵀ hWt Aᵀ 0).1
  rw [← Matrix.transpose_mul] at he
  simpa only [frob_eq_norm, Matrix.frobenius_norm_transpose] using he

open scoped Matrix.Norms.Frobenius in
private theorem frob_add_sub_le {m n : Type} [Fintype m] [Fintype n] (A B C : Matrix m n ℝ) :
    frob (A + B - C) ≤ frob A + frob B + frob C := by
  simp only [frob_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

private theorem polar_edge {n : Type} [Fintype n] {d : ℕ} {ε : ℝ≥0∞} (hε : ε ≤ 1)
    (M N : Matrix n (Fin d) ℝ) (hM : M ∈ St d n) (W : Matrix (Fin d) (Fin d) ℝ) (hW : W ∈ Orth d)
    (h : close ε (M * W) N) :
    polarQ (Mᵀ * N) ∈ Orth d ∧
      polarQ (Mᵀ * N) = (polarQ (Nᵀ * M))ᵀ ∧ close ε (M * polarQ (Mᵀ * N)) N := by
  have hMt : Mᵀ * M = 1 := hM
  have hnear : frob (M * W - N) < 1 := by
    have hc : close 1 (M * W) N := h.imp id (fun hh => hh.trans_le hε)
    simpa using frob_lt_of_close (by simp : (1 : ℝ≥0∞) ≠ 0) (by simp) hc
  have hdet : (Mᵀ * N).det ≠ 0 := by
    apply lemmaA_15 (Mᵀ * N) W hW
    have he : Mᵀ * N - W = Mᵀ * (N - M * W) := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hMt, Matrix.one_mul]
    rw [he]
    apply (lemmaA_5 M hM (0 : Matrix (Fin d) (Fin d) ℝ) (N - M * W)).2.trans_lt
    rwa [frob_sub_symm]
  have hr : (Mᵀ * N).rank = d := by simpa using Matrix.rank_of_det_ne_zero hdet
  have hrt : (Nᵀ * M).rank = d := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.rank_transpose] using
      (show ((Mᵀ * N)ᵀ).rank = d by rwa [Matrix.rank_transpose])
  obtain ⟨hQ, P, hP, hdec⟩ := corollaryA_4.1 (Mᵀ * N) hr
  obtain ⟨hQ', P', hP', hdec'⟩ := corollaryA_4.1 (Nᵀ * M) hrt
  let Q := polarQ (Mᵀ * N)
  have hQt : Qᵀ * Q = 1 := hQ
  have hQt' : Qᵀ ∈ St d (Fin d) := by
    change (Qᵀ)ᵀ * Qᵀ = 1
    rw [Matrix.transpose_transpose, mul_eq_one_comm]
    exact hQt
  have hpconj : (Q * P * Qᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same Q
  have hPt : Pᵀ = P := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian
  have hrev : Nᵀ * M = Qᵀ * (Q * P * Qᵀ) := by
    calc
      Nᵀ * M = (Mᵀ * N)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = P * Qᵀ := by rw [hdec, Matrix.transpose_mul, hPt]
      _ = _ := by rw [← mul_assoc, ← mul_assoc, hQt, one_mul]
  have hsym := (lemmaA_3_unique (Nᵀ * M) (polarQ (Nᵀ * M)) Qᵀ P'
    (Q * P * Qᵀ) hQ' hQt' hP' hpconj hdec' hrev).2 hrt
  refine ⟨hQ, ?_, ?_⟩
  · rw [hsym, Matrix.transpose_transpose]
  have hopt := procrustes M N Q P hQ hP hdec W hW
  rcases h with he | hh
  · have hz : frob (M * Q - N) = 0 := by
      apply le_antisymm _ (frob_nonneg _)
      exact hopt.trans (le_of_eq ((frob_sub_eq_zero _ _).2 he))
    exact Or.inl ((frob_sub_eq_zero _ _).1 hz)
  · exact Or.inr ((ENNReal.ofReal_le_ofReal hopt).trans_lt hh)

/-- Remark 5.6. For `ε ≤ 1`, the polar witnesses `w(Φ)_ij = Q(Φ_iᵗ Φ_j)` of a discrete
`ε`-approximate local trivialization form a discrete `3ε`-approximate cocycle. -/
theorem remark5_6 {V : Type} [DecidableEq V] (K : Set (Finset V))
    (hK : ∀ σ ∈ K, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ K) (d : ℕ) {n : Type} [Fintype n] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (Φ : V → Matrix n (Fin d) ℝ) (hΦ : IsDApproxLT K d ε Φ) :
    (∀ i j, {i, j} ∈ K → dw Φ i j ∈ Orth d ∧ dw Φ i j = (dw Φ j i)ᵀ) ∧
      ∀ i j k, {i, j, k} ∈ K → close (3 * ε) (dw Φ i j * dw Φ j k) (dw Φ i k) := by
  have hedge (i j : V) (hij : {i, j} ∈ K) :
      dw Φ i j ∈ Orth d ∧ dw Φ i j = (dw Φ j i)ᵀ ∧ close ε (Φ i * dw Φ i j) (Φ j) := by
    obtain ⟨W, hW, hclose⟩ := hΦ.2 i j hij
    exact polar_edge hε (Φ i) (Φ j) (hΦ.1 i) W hW hclose
  refine ⟨fun i j h => ⟨(hedge i j h).1, (hedge i j h).2.1⟩, ?_⟩
  intro i j k hijk
  have hij : {i, j} ∈ K := hK _ hijk _ (by simp [Finset.insert_subset_iff]) (by simp)
  have hjk : {j, k} ∈ K := hK _ hijk _ (by simp) (by simp)
  have hik : {i, k} ∈ K := hK _ hijk _ (by simp [Finset.insert_subset_iff]) (by simp)
  obtain ⟨_, _, ha⟩ := hedge i j hij
  obtain ⟨hb₀, _, hb⟩ := hedge j k hjk
  obtain ⟨_, _, hc⟩ := hedge i k hik
  by_cases he : ε = 0
  · subst ε
    simp only [close, not_lt_zero, or_false] at ha hb hc
    refine Or.inl ?_
    have hi : (Φ i)ᵀ * Φ i = 1 := hΦ.1 i
    have hh := congrArg ((Φ i)ᵀ * ·) (show Φ i * (dw Φ i j * dw Φ j k) = Φ i * dw Φ i k by
      rw [← Matrix.mul_assoc, ha, hb, hc])
    simpa only [← Matrix.mul_assoc, hi, Matrix.one_mul] using hh
  have htop : ε ≠ ⊤ := ne_top_of_le_ne_top (by simp) hε
  have hpos := ENNReal.toReal_pos he htop
  have ha' := frob_lt_of_close he htop ha
  have hb' := frob_lt_of_close he htop hb
  have hc' := frob_lt_of_close he htop hc
  refine Or.inr ?_
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
  have heq : Φ i * (dw Φ i j * dw Φ j k - dw Φ i k) =
      (Φ i * dw Φ i j - Φ j) * dw Φ j k + (Φ j * dw Φ j k - Φ k) - (Φ i * dw Φ i k - Φ k) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc]
    abel
  rw [← (lemmaA_5 (Φ i) (hΦ.1 i) _ (0 : Matrix n (Fin d) ℝ)).1, heq]
  apply (frob_add_sub_le _ _ _).trans_lt
  rw [frob_right_orth _ hb₀]
  linarith only [ha', hb', hc']

private theorem exists_frame {n : Type} [Fintype n] {d : ℕ} (hd : d ≤ Fintype.card n)
    (A : Matrix n n ℝ) (hA : A ∈ Gr d n) : ∃ Q ∈ St d n, proj Q = A := by
  obtain ⟨hs, hi, hr⟩ := hA
  let R := LinearMap.range A.mulVecLin
  let b := Module.finBasisOfFinrankEq ℝ R hr
  let M : Matrix n (Fin d) ℝ := LinearMap.toMatrix' (R.subtype.comp b.equivFun.symm.toLinearMap)
  have hrange : LinearMap.range M.mulVecLin = R := by
    change LinearMap.range (Matrix.toLin' M) = R
    simp [M, LinearMap.range_comp_of_range_eq_top]
  obtain ⟨Q, hQ, P, _, hM⟩ := lemmaA_3_exists hd M
  have hrangeQ : LinearMap.range Q.mulVecLin = R := by
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_le
    · rw [← hrange, hM, Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · change Q.rank ≤ A.rank
      rw [hr]
      simpa using Q.rank_le_card_width
  have hfix : A * Q = Q := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    change (A * Q) *ᵥ v = Q *ᵥ v
    have hv : Q *ᵥ v ∈ R := by
      rw [← hrangeQ]
      exact ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hv
    change A *ᵥ w = Q *ᵥ v at hw
    rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, hi]
  have hfix' : Qᵀ * A = Qᵀ := by
    simpa only [Matrix.transpose_mul, hs] using congrArg Matrix.transpose hfix
  refine ⟨Q, hQ, ?_⟩
  change Qᵀ * Q = 1 at hQ
  have hproj : (Q * Qᵀ) * A = A := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    change ((Q * Qᵀ) * A) *ᵥ v = A *ᵥ v
    have hv : A *ᵥ v ∈ LinearMap.range Q.mulVecLin := by
      rw [hrangeQ]
      exact ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hv
    change Q *ᵥ w = A *ᵥ v at hw
    rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, Matrix.mul_assoc, hQ, Matrix.mul_one]
  rw [Matrix.mul_assoc, hfix'] at hproj
  exact hproj

/-- Lemma 5.10, local trivialization part. A `δ`-approximate `ℓ`-Lipschitz map
`f : X → Gr(d, n)` lifts to frames that form a discrete `(2ℓε + δ)`-approximate local
trivialization on `Č(X)(ε)`.

**Gap (typo).** The source writes `Gr(n, d)` for `Gr(d, n)`. -/
theorem lemma5_10 {E : Type} [MetricSpace E] [DecidableEq E] (X : Finset E) (ε δ ℓ : ℝ)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hℓ : 0 < ℓ) (d : ℕ) {n : Type} [Fintype n]
    (hd : d ≤ Fintype.card n) (f : E → Matrix n n ℝ) (hf : ∀ x ∈ X, f x ∈ Gr d n)
    (hL : ∀ x ∈ X, ∀ x' ∈ X, frob (f x - f x') ≤ ℓ * dist x x' + δ) :
    ∃ Φ : E → Matrix n (Fin d) ℝ, (∀ x ∈ X, proj (Φ x) = f x) ∧
      IsDApproxLT (cech X ε) d (ENNReal.ofReal (2 * ℓ * ε + δ)) Φ := by
  obtain ⟨Q₀, hQ₀, _, _, _⟩ := lemmaA_3_exists hd (0 : Matrix n (Fin d) ℝ)
  have hframe (x : E) : ∃ Q ∈ St d n, x ∈ X → proj Q = f x := by
    by_cases hx : x ∈ X
    · obtain ⟨Q, hQ, hproj⟩ := exists_frame hd (f x) (hf x hx)
      exact ⟨Q, hQ, fun _ => hproj⟩
    · exact ⟨Q₀, hQ₀, fun h => (hx h).elim⟩
  choose Φ hΦ hproj using hframe
  refine ⟨Φ, hproj, hΦ, ?_⟩
  intro i j hij
  obtain ⟨hsub, _, z, hz⟩ := hij
  have hi : i ∈ ({i, j} : Finset E) := by simp
  have hj : j ∈ ({i, j} : Finset E) := by simp
  obtain ⟨W, hW, hdist⟩ := lemmaA_9 (Φ i) (Φ j) (hΦ i) (hΦ j)
  refine ⟨W, hW, Or.inr ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)⟩
  rw [hproj i (hsub hi), hproj j (hsub hj)] at hdist
  have hball : dist i j < 2 * ε := by
    have ht := dist_triangle_right i j z
    linarith only [ht, hz i hi, hz j hj]
  apply hdist.trans_lt ((hL i (hsub hi) j (hsub hj)).trans_lt ?_)
  have hm := mul_lt_mul_of_pos_left hball hℓ
  linarith only [hm]

private theorem det_sign {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (h : A ∈ Orth d) :
    A.det = 1 ∨ A.det = -1 := by
  change Aᵀ * A = 1 at h
  have h' := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h'
  have h'' : (A.det - 1) * (A.det + 1) = 0 := by nlinarith only [h']
  rcases mul_eq_zero.mp h'' with hh | hh
  · exact Or.inl (by linarith only [hh])
  · exact Or.inr (by linarith only [hh])

private theorem det_eq_of_close {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ Orth d) (hB : B ∈ Orth d) (h : close 2 A B) : A.det = B.det := by
  rcases h with rfl | h
  · rfl
  have hl : frob (A - B) < 2 := by
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mp (by simpa using h)
  rcases det_sign hA with ha | ha <;> rcases det_sign hB with hb | hb
  · exact ha.trans hb.symm
  · exact (not_le_of_gt hl (lemmaA_13 A B hA hB ha hb)).elim
  · rw [frob_sub_symm] at hl
    exact (not_le_of_gt hl (lemmaA_13 B A hB hA hb ha)).elim
  · exact ha.trans hb.symm

private theorem orth_mul {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ Orth d) (hB : B ∈ Orth d) : A * B ∈ Orth d := by
  change Aᵀ * A = 1 at hA
  change Bᵀ * B = 1 at hB
  change (A * B)ᵀ * (A * B) = 1
  rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc Aᵀ A B, hA, one_mul, hB]

private theorem sw1_forward {B : Type} [TopologicalSpace B] {ι : Type} {U : ι → Set B}
    {d : ℕ} (Ω : Cochain U d) (i j : ι) (y : B) (hy : y ∈ U i ∩ U j) :
    sw1 Ω i j y = (Ω.Ω i j y).det := by
  rw [sw1, Ω.symm i j y hy, Matrix.det_transpose]

private theorem sw1_sign {B : Type} [TopologicalSpace B] {ι : Type} {U : ι → Set B}
    {d : ℕ} (Ω : Cochain U d) (i j : ι) (y : B) (hy : y ∈ U i ∩ U j) :
    sw1 Ω i j y = 1 ∨ sw1 Ω i j y = -1 := by
  rw [sw1_forward Ω i j y hy]
  exact det_sign (Ω.orth i j y hy)

private theorem det_continuous (d : ℕ) : Continuous (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ) := by
  exact continuous_id.matrix_det

private theorem sw1_cohomologous {B : Type} [TopologicalSpace B] {ι : Type} {U : ι → Set B}
    {d : ℕ} (Ω Λ : Cochain U d) (h : Cohomologous Ω Λ) :
    Z2Cohomologous U (sw1 Ω) (sw1 Λ) := by
  obtain ⟨Θ, hΘ⟩ := h
  refine ⟨fun i y => (Θ.Θ i y).det, fun i => (det_continuous d).comp_continuousOn (Θ.cont i),
    fun i y hy => det_sign (Θ.orth i y hy), ?_⟩
  intro i j y hy
  rw [sw1_forward Λ i j y hy, sw1_forward Ω i j y hy, hΘ i j y hy,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]

variable {B : Type} [TopologicalSpace B] {ι : Type} [Fintype ι] {U : ι → Set B} {d : ℕ}

/-- Section 6.2. For `ε ≤ 2`, `sw₁(Ω)` is a continuous `ℤ/2`-valued Čech 1-cocycle. -/
theorem sw1_cocycle (ε : ℝ≥0∞) (hε : ε ≤ 2) (Ω : Cochain U d) (hΩ : Ω.IsApproxCocycle ε) :
    (∀ i j, ContinuousOn (sw1 Ω i j) (U i ∩ U j)) ∧
    (∀ i j, ∀ y ∈ U i ∩ U j, sw1 Ω i j y = 1 ∨ sw1 Ω i j y = -1) ∧
    ∀ i j k, ∀ y ∈ U i ∩ U j ∩ U k, sw1 Ω i j y * sw1 Ω j k y = sw1 Ω i k y := by
  refine ⟨?_, sw1_sign Ω, ?_⟩
  · intro i j
    exact (det_continuous d).comp_continuousOn ((Ω.cont j i).mono (by rw [inter_comm]))
  · intro i j k y hy
    have hij : y ∈ U i ∩ U j := hy.1
    have hjk : y ∈ U j ∩ U k := ⟨hy.1.2, hy.2⟩
    have hik : y ∈ U i ∩ U k := ⟨hy.1.1, hy.2⟩
    rw [sw1_forward Ω i j y hij, sw1_forward Ω j k y hjk, sw1_forward Ω i k y hik, ← Matrix.det_mul]
    apply det_eq_of_close (orth_mul (Ω.orth i j y hij) (Ω.orth j k y hjk)) (Ω.orth i k y hik)
    exact (hΩ i j k y hy).imp id (fun h => h.trans_le hε)

/-- Theorem C, `sw₁` part. `sw₁` is well defined on `Ȟ¹_ε` and `2`-stable: if
`d_Ȟ(Ω, Ω') < 2`, then `sw₁(Ω)` and `sw₁(Ω')` are cohomologous. -/
theorem theoremC_sw1 (Ω Ω' : Cochain U d) (h : Cohomologous Ω Ω' ∨ dH Ω Ω' < 2) :
    Z2Cohomologous U (sw1 Ω) (sw1 Ω') := by
  rcases h with h | h
  · exact sw1_cohomologous Ω Ω' h
  simp only [dH, iInf_lt_iff] at h
  obtain ⟨Λ, hΛ, Λ', hΛ', hdist⟩ := h
  obtain ⟨θ, hθc, hθs, hθ⟩ := sw1_cohomologous Ω Λ hΛ
  obtain ⟨θ', hθ'c, hθ's, hθ'⟩ := sw1_cohomologous Ω' Λ' hΛ'
  refine ⟨fun i y => θ i y * θ' i y, fun i => (hθc i).mul (hθ'c i), ?_, ?_⟩
  · intro i y hy
    rcases hθs i y hy with hs | hs <;> rcases hθ's i y hy with hs' | hs' <;> simp [hs, hs']
  · intro i j y hy
    have hd : ENNReal.ofReal (frob (Λ.Ω i j y - Λ'.Ω i j y)) < 2 :=
      (le_iSup_of_le i (le_iSup_of_le j (le_iSup_of_le y
        (le_iSup (fun _ : y ∈ U i ∩ U j => ENNReal.ofReal (frob (Λ.Ω i j y - Λ'.Ω i j y))) hy)))).trans_lt hdist
    have he : sw1 Λ i j y = sw1 Λ' i j y := by
      rw [sw1_forward Λ i j y hy, sw1_forward Λ' i j y hy]
      exact det_eq_of_close (Λ.orth i j y hy) (Λ'.orth i j y hy) (Or.inr hd)
    have hsquare (k) (hk : y ∈ U k) : θ' k y * θ' k y = 1 := by
      rcases hθ's k y hk with hs | hs <;> simp [hs]
    calc
      sw1 Ω' i j y = θ' i y * sw1 Λ' i j y * θ' j y := by
        rw [hθ' i j y hy]
        calc
          _ = (θ' i y * θ' i y) * sw1 Ω' i j y * (θ' j y * θ' j y) := by
            rw [hsquare i hy.1, hsquare j hy.2, one_mul, mul_one]
          _ = _ := by ring
      _ = (θ i y * θ' i y) * sw1 Ω i j y * (θ j y * θ' j y) := by
        rw [← he, hθ i j y hy]
        ring

end P2104_07563
