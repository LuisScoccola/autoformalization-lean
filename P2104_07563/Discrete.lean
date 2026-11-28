import P2104_07563.Cocycles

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
theorem lemma5_10_frames {E : Type} [MetricSpace E] [DecidableEq E] (X : Finset E) (ε δ ℓ : ℝ)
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

def cechOnVertices {E : Type} [MetricSpace E] [DecidableEq E] (X : Finset E) (ε : ℝ) :
    Set (Finset (↑X : Type)) := {σ | σ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ cech X ε}

private def barycentricFace {E : Type} [DecidableEq E] {X : Finset E} (c : (↑X : Type) → ℝ) :
    Finset (↑X : Type) := Finset.univ.filter fun x => c x ≠ 0

abbrev CechRealization {E : Type} [MetricSpace E] [DecidableEq E] (X : Finset E) (ε : ℝ) :=
  {c : (↑X : Type) → ℝ // (∀ i, 0 ≤ c i) ∧ (∑ i, c i) = 1 ∧ barycentricFace c ∈ cechOnVertices X ε}

def cechBarycentric {E : Type} [MetricSpace E] [DecidableEq E] (X : Finset E) (ε : ℝ) :
    PartitionOfUnity (↑X : Type) (CechRealization X ε) where
  toFun i := ⟨fun p => p.val i, (continuous_apply i).comp continuous_subtype_val⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' i p := p.property.1 i
  sum_eq_one' p _ := by rw [finsum_eq_sum_of_fintype]; exact p.property.2.1
  sum_le_one' p := by rw [finsum_eq_sum_of_fintype]; exact p.property.2.1.le

def cechStar {E : Type} [MetricSpace E] [DecidableEq E] {X : Finset E} {ε : ℝ}
    (i : (↑X : Type)) : Set (CechRealization X ε) := {p | p.val i ≠ 0}

theorem cechStar_isOpen {E : Type} [MetricSpace E] [DecidableEq E] {X : Finset E} {ε : ℝ}
    (i : (↑X : Type)) : IsOpen (cechStar (ε := ε) i) :=
  isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

def cechClassifying {E : Type} [MetricSpace E] [DecidableEq E] {X : Finset E} {ε : ℝ}
    {n : Type} [Fintype n] (f : E → Matrix n n ℝ) (p : CechRealization X ε) : Matrix n n ℝ :=
  ∑ i : (↑X : Type), p.val i • f i.val

private theorem cech_vertices_subset {E : Type} [MetricSpace E] [DecidableEq E]
    {X : Finset E} {ε : ℝ} {σ τ : Finset (↑X : Type)} (hσ : σ ∈ cechOnVertices X ε)
    (hτ : τ ⊆ σ) (hn : τ.Nonempty) : τ ∈ cechOnVertices X ε := by
  change σ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ cech X ε at hσ
  obtain ⟨hX, _, z, hz⟩ := hσ
  have hmap := (Finset.map_subset_map (f := ⟨Subtype.val, Subtype.val_injective⟩)).mpr hτ
  exact ⟨hmap.trans hX, hn.map, z, fun i hi => hz i (hmap hi)⟩

private theorem cech_pair {E : Type} [MetricSpace E] [DecidableEq E] {X : Finset E} {ε : ℝ}
    {p : CechRealization X ε} {i j : (↑X : Type)} (hi : p ∈ cechStar i) (hj : p ∈ cechStar j) :
    {i,j} ∈ cechOnVertices X ε := by
  have hi' : i ∈ barycentricFace p.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hj' : j ∈ barycentricFace p.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  exact cech_vertices_subset p.property.2.2 (by simp [Finset.insert_subset_iff, hi', hj']) (by simp)

private theorem constCochain {V : Type} [DecidableEq V] {K : Set (Finset V)} {n : Type} [Fintype n]
    {d : ℕ} {η : ℝ≥0∞} (e : V ↪ ℕ) (Φ : V → Matrix n (Fin d) ℝ) (hΦ : IsDApproxLT K d η Φ) :
    ∃ Ω : DCochain K d, ∀ i j, {i,j} ∈ K → close η (Φ i * Ω.Ω i j) (Φ j) := by
  classical
  have h (i j : V) : ∃ W, {i,j} ∈ K → W ∈ Orth d ∧ close η (Φ i * W) (Φ j) := by
    by_cases hij : {i,j} ∈ K
    · obtain ⟨W, hW, hw⟩ := hΦ.2 i j hij
      exact ⟨W, fun _ => ⟨hW, hw⟩⟩
    · exact ⟨1, fun H => (hij H).elim⟩
  choose W hW using h
  let ω (i j : V) := if e i < e j then W i j else if e j < e i then (W j i)ᵀ else 1
  have reverse {Q : Matrix (Fin d) (Fin d) ℝ} {A B : Matrix n (Fin d) ℝ}
      (hQ : Q ∈ Orth d) (H : close η (A * Q) B) : Qᵀ ∈ Orth d ∧ close η (B * Qᵀ) A := by
    have hq : Q * Qᵀ = 1 := mul_eq_one_comm.mp (show Qᵀ * Q = 1 from hQ)
    have hQt : Qᵀ ∈ Orth d := by
      change (Qᵀ)ᵀ * Qᵀ = 1
      simpa only [transpose_transpose] using hq
    have he : (A * Q) * Qᵀ = A := by rw [Matrix.mul_assoc, hq, Matrix.mul_one]
    refine ⟨hQt, ?_⟩
    rcases H with H | H
    · exact Or.inl ((congrArg (· * Qᵀ) H).symm.trans he)
    · exact Or.inr (by rw [← he, frob_sub_symm, ← Matrix.sub_mul, frob_right_orth _ hQt]; exact H)
  have hclose (i j : V) (hij : {i,j} ∈ K) : ω i j ∈ Orth d ∧ close η (Φ i * ω i j) (Φ j) := by
    rcases lt_trichotomy (e i) (e j) with hl | he | hg
    · simpa only [ω, if_pos hl] using hW i j hij
    · have hij' := e.injective he
      subst j
      simp [ω, Orth, St, close]
    · have hji : {j,i} ∈ K := by simpa only [Finset.pair_comm] using hij
      simpa only [ω, if_neg hg.not_gt, if_pos hg] using reverse (hW j i hji).1 (hW j i hji).2
  refine ⟨⟨ω, fun i j hij => (hclose i j hij).1, ?_⟩, fun i j hij => (hclose i j hij).2⟩
  intro i j _
  rcases lt_trichotomy (e i) (e j) with hl | he | hg
  · simp [ω, hl, hl.not_gt]
  · have hij := e.injective he
    subst j
    simp [ω]
  · simp [ω, hg, hg.not_gt]

/-- **Change (Lemma 5.10).** Realize the Čech complex by barycentric vectors with weights that vanish outside the open stars.
Compare the classifying maps after inclusion into complementary blocks of a common finite thickened Grassmannian, rather than in the original ambient dimension.
The discrete cocycle uses symmetric witnesses as in Construction 4.8. -/
theorem lemma5_10 {E : Type} [MetricSpace E] [DecidableEq E] (X : Finset E) (ε δ ℓ : ℝ)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hℓ : 0 < ℓ) (d : ℕ) {n : Type} [Fintype n]
    (hd : d ≤ Fintype.card n) (f : E → Matrix n n ℝ) (hf : ∀ x ∈ X, f x ∈ Gr d n)
    (hL : ∀ x ∈ X, ∀ x' ∈ X, frob (f x - f x') ≤ ℓ * dist x x' + δ) :
    let η := ENNReal.ofReal (2 * ℓ * ε + δ)
    let ϕ := cechBarycentric X ε
    IsApproxCl d η (cechClassifying (X := X) (ε := ε) f) ∧
    ∃ (Φ : (↑X : Type) → Matrix n (Fin d) ℝ) (Ω : DCochain (cechOnVertices X ε) d)
      (W : Cochain (cechStar (X := X) (ε := ε)) d),
      IsDApproxLT (cechOnVertices X ε) d η Φ ∧
      (∀ i j, {i,j} ∈ cechOnVertices X ε → close η (Φ i * Ω.Ω i j) (Φ j)) ∧
      (∀ i j p, W.Ω i j p = Ω.Ω i j) ∧ Ω.IsApproxCocycle (3 * η) ∧
      av ϕ (fun i _ => Φ i) = cechClassifying f ∧
      HomotopicIn (thick (Gr d (n ⊕ ((↑X : Type) × Fin d))) (s2 * (3 * η)))
        (fun p => fromBlocks (cechClassifying f p) 0 0 0) (fun p => fromBlocks 0 0 0 (cl ϕ W p)) := by
  classical
  dsimp only
  let η := ENNReal.ofReal (2 * ℓ * ε + δ)
  let ϕ := cechBarycentric X ε
  obtain ⟨Φ₀, hproj, hΦ₀⟩ := lemma5_10_frames X ε δ ℓ hε hδ hℓ d hd f hf hL
  let Φ (i : (↑X : Type)) := Φ₀ i.val
  have hΦ : IsDApproxLT (cechOnVertices X ε) d η Φ := by
    refine ⟨fun i => hΦ₀.1 i.val, fun i j hij => hΦ₀.2 i.val j.val ?_⟩
    simpa [cechOnVertices] using hij
  obtain ⟨Ω, hΩ⟩ := constCochain ((Fintype.equivFin (↑X : Type)).toEmbedding.trans Fin.valEmbedding) Φ hΦ
  let W : Cochain (cechStar (X := X) (ε := ε)) d :=
    ⟨fun i j _ => Ω.Ω i j, fun _ _ => continuousOn_const,
      fun i j _ hp => Ω.orth i j (cech_pair hp.1 hp.2),
      fun i j _ hp => Ω.symm i j (cech_pair hp.1 hp.2)⟩
  have hLT : IsLT (cechStar (X := X) (ε := ε)) d (fun i _ => Φ i) :=
    fun i => ⟨continuousOn_const, fun _ _ => hΦ.1 i⟩
  have hW : IsWitness cechStar η (fun i _ => Φ i) W.Ω := fun i j =>
    ⟨continuousOn_const, fun p hp => ⟨W.orth i j p hp, hΩ i j (cech_pair hp.1 hp.2)⟩⟩
  have hWc := lemma4_9 η (fun i _ => Φ i) hLT W hW
  have hΩc : Ω.IsApproxCocycle (3 * η) := by
    intro i j k hijk
    let σ : Finset (↑X : Type) := {i,j,k}
    have hn : (0 : ℝ) < σ.card := by exact_mod_cast Finset.card_pos.mpr (by simp [σ])
    let c (v : (↑X : Type)) : ℝ := if v ∈ σ then (σ.card : ℝ)⁻¹ else 0
    have hc (v : (↑X : Type)) : c v ≠ 0 ↔ v ∈ σ := by simp [c, hn.ne']
    have hb : barycentricFace c = σ := by ext v; simpa [barycentricFace] using hc v
    have hsum : ∑ v, c v = 1 := by
      unfold c
      rw [← Finset.sum_filter]
      have hfilter : Finset.univ.filter (· ∈ σ) = σ := by ext; simp
      rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
    let p : CechRealization X ε := ⟨c, fun v => by dsimp [c]; split <;> positivity,
      hsum, hb.symm ▸ hijk⟩
    exact hWc i j k p ⟨⟨(hc i).2 (by simp [σ]), (hc j).2 (by simp [σ])⟩, (hc k).2 (by simp [σ])⟩
  have hav : av ϕ (fun i _ => Φ i) = cechClassifying f := by
    funext p
    unfold av cechClassifying
    exact Finset.sum_congr rfl fun i _ => congrArg (p.val i • ·) (hproj i.val i.property)
  have hzero (i : (↑X : Type)) (p : CechRealization X ε) (hp : p ∉ cechStar i) : ϕ i p = 0 :=
    not_not.mp hp
  have htriv (i : (↑X : Type)) : Continuous (triv ϕ W i) := by
    apply continuous_matrix
    intro j a
    exact ((ϕ j.1).continuous.sqrt).mul (continuous_const (y := Ω.Ω j.1 i j.2 a))
  obtain ⟨hΨ, hWΨ⟩ := lemma4_3_of_zero ϕ hzero (3 * η) W hWc (fun i => (htriv i).continuousOn)
  have hm : η ≤ 3 * η := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right
      (show (1 : ℝ≥0∞) ≤ 3 from by norm_num) (show 0 ≤ η from bot_le))
  have hW' : IsWitness cechStar (3 * η) (fun i _ => Φ i) W.Ω := fun i j =>
    ⟨(hW i j).1, fun p hp => ⟨((hW i j).2 p hp).1,
      ((hW i j).2 p hp).2.imp_right (fun h => h.trans_le hm)⟩⟩
  refine ⟨⟨?_, ?_⟩, Φ, Ω, W, hΦ, hΩ, fun _ _ _ => rfl, hΩc, hav, ?_⟩
  · exact continuous_finsetSum _ (fun i _ => (ϕ i).continuous.smul continuous_const)
  · intro p
    obtain ⟨i, hi⟩ := ϕ.exists_pos (Set.mem_univ p)
    refine ⟨f i.val, hf i.val i.property, ?_⟩
    unfold cechClassifying
    apply av_close ϕ p (fun j => f j.val) (f i.val) η
    intro j hj
    have hp := cech_pair (show p ∈ cechStar j from hj) (show p ∈ cechStar i from hi.ne')
    change ({j, i} : Finset (↑X : Type)).map ⟨Subtype.val, Subtype.val_injective⟩ ∈ cech X ε at hp
    obtain ⟨_, _, z, hz⟩ := hp
    have hzj := hz j.val (by simp)
    have hzi := hz i.val (by simp)
    refine Or.inr ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    have hdist : dist j.val i.val < 2 * ε := by
      linarith only [dist_triangle_right j.val i.val z, hzj, hzi]
    exact (hL j.val j.property i.val i.property).trans_lt
      (by linarith only [mul_lt_mul_of_pos_left hdist hℓ])
  · simpa only [hav, cl] using
      commonWitness_blockHomotopy ϕ hzero (3 * η) (fun i _ => Φ i) (triv ϕ W) hLT hΨ
        (fun _ => continuous_const) htriv W hW' hWΨ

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
