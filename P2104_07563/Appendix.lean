import P2104_07563.Basic

/-!
# Appendix A of 2104.07563: matrix lemmas

Lemmas A.1, A.2, A.14, A.16–A.20 (reach, geodesic distances, systoles and coverings) are not
stated: Mathlib has no reach of a set and no systole.
-/

open Matrix Set
open scoped ENNReal NNReal Classical

noncomputable section

namespace P2104_07563

variable {n : Type} [Fintype n] {d : ℕ}

private theorem frob_nonneg {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b ℝ) :
    0 ≤ frob A := Real.sqrt_nonneg _

private theorem frob_sq {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b ℝ) :
    frob A ^ 2 = (Aᵀ * A).trace := by
  unfold frob
  have h : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sq_sqrt h]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
  exact Finset.sum_comm

private theorem frob_transpose {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b ℝ) :
    frob Aᵀ = frob A := by
  have h : frob Aᵀ ^ 2 = frob A ^ 2 := by
    rw [frob_sq, frob_sq, transpose_transpose, trace_mul_comm]
  nlinarith [frob_nonneg A, frob_nonneg Aᵀ]

private theorem frob_sq_sub {a b : Type} [Fintype a] [Fintype b] (A B : Matrix a b ℝ) :
    frob (A - B) ^ 2 = frob A ^ 2 + frob B ^ 2 - 2 * (Aᵀ * B).trace := by
  have h : (Bᵀ * A).trace = (Aᵀ * B).trace := by
    rw [← trace_transpose (Aᵀ * B), transpose_mul, transpose_transpose]
  rw [frob_sq, frob_sq A, frob_sq B, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    trace_sub, trace_sub, trace_sub, h]
  ring

private theorem frob_mul_eq_of_transpose_mul {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq b]
    (M : Matrix a b ℝ) (hM : Mᵀ * M = 1) (A : Matrix b c ℝ) : frob (M * A) = frob A := by
  have h : frob (M * A) ^ 2 = frob A ^ 2 := by
    rw [frob_sq, frob_sq, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ M, hM,
      Matrix.one_mul]
  nlinarith [frob_nonneg (M * A), frob_nonneg A]

private theorem orth_mul_transpose (M : Matrix (Fin d) (Fin d) ℝ) (hM : M ∈ Orth d) :
    M * Mᵀ = 1 := by
  exact mul_eq_one_comm.mp (show Mᵀ * M = 1 from hM)

private theorem frob_sq_proj_diff (M N : Matrix n (Fin d) ℝ) (hM : M ∈ St d n) (hN : N ∈ St d n) :
    frob (proj M - proj N) ^ 2 = 2 * ((d : ℝ) - frob (Mᵀ * N) ^ 2) := by
  have h_proj (A : Matrix n (Fin d) ℝ) (hA : A ∈ St d n) :
      (proj A)ᵀ = proj A ∧ proj A * proj A = proj A ∧ (proj A).trace = d := by
    change Aᵀ * A = 1 at hA
    refine ⟨by simp [proj, transpose_mul], ?_, ?_⟩
    · rw [proj, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA, Matrix.one_mul]
    · rw [proj, trace_mul_comm, hA, trace_one, Fintype.card_fin]
  obtain ⟨hMt, hMm, hMtr⟩ := h_proj M hM
  obtain ⟨hNt, hNm, hNtr⟩ := h_proj N hN
  have hcross : (proj M * proj N).trace = frob (Mᵀ * N) ^ 2 := by
    rw [frob_sq, transpose_mul, transpose_transpose, proj, proj, Matrix.mul_assoc,
      ← Matrix.mul_assoc Mᵀ, ← Matrix.mul_assoc M, trace_mul_comm, Matrix.mul_assoc Nᵀ]
  rw [frob_sq_sub, frob_sq (proj M), frob_sq (proj N), hMt, hNt, hMm, hNm, hMtr, hNtr, hcross]
  ring

private theorem frob_eq_norm {a b : Type} [Fintype a] [Fintype b]
    (A : Matrix a b ℝ) : frob A = (open scoped Matrix.Norms.Frobenius in ‖A‖) := by
  rw [Matrix.frobenius_norm_def, frob, Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem frob_mulVec_lower {a b : Type} [Fintype a] [Fintype b] [DecidableEq b]
    (A : Matrix a b ℝ) (B : Matrix a b ℝ) (hB : Bᵀ * B = 1)
    (v : b → ℝ) (hv : v ≠ 0) (c : ℝ) (hc : 0 ≤ c)
    (h : A *ᵥ v = c • (B *ᵥ v)) : c ≤ frob A := by
  let W := Matrix.replicateCol Unit v
  have hw : W ≠ 0 := by simpa [W] using hv
  have he : A * W = c • (B * W) := by
    rw [← Matrix.replicateCol_mulVec, ← Matrix.replicateCol_mulVec, h, Matrix.replicateCol_smul]
  rw [frob_eq_norm]
  open scoped Matrix.Norms.Frobenius in
  have hpos : 0 < ‖W‖ := norm_pos_iff.mpr hw
  open scoped Matrix.Norms.Frobenius in
  have hs := Matrix.frobenius_norm_mul A W
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, ← frob_eq_norm (B * W),
    frob_mul_eq_of_transpose_mul B hB, frob_eq_norm W] at hs
  exact le_of_mul_le_mul_right hs hpos

private theorem frob_mul_orth {a : Type} [Fintype a] (A : Matrix a (Fin d) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q ∈ Orth d) : frob (A * Q) = frob A := by
  rw [← frob_transpose (A * Q), transpose_mul,
    frob_mul_eq_of_transpose_mul Qᵀ (by simpa only [transpose_transpose] using orth_mul_transpose Q hQ),
    frob_transpose]

private theorem trace_pair_symm {a b : Type} [Fintype a] [Fintype b] (A B : Matrix a b ℝ) :
    (Aᵀ * B).trace = (Bᵀ * A).trace := by
  rw [← trace_transpose (Aᵀ * B), transpose_mul, transpose_transpose]

private theorem frob_le_of_sq_le {a b c e : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype e]
    (A : Matrix a b ℝ) (B : Matrix c e ℝ) (h : frob A ^ 2 ≤ frob B ^ 2) : frob A ≤ frob B := by
  nlinarith [frob_nonneg A, frob_nonneg B]

private theorem posSemidef_transpose_eq {a : Type} [Fintype a] {P : Matrix a a ℝ}
    (h : P.PosSemidef) : Pᵀ = P := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq

private theorem gram_polar (M U : Matrix n (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ)
    (hU : U ∈ St d n) (hP : P.PosSemidef) (h : M = U * P) : Mᵀ * M = P * P := by
  rw [h, transpose_mul, Matrix.mul_assoc Pᵀ, ← Matrix.mul_assoc Uᵀ,
    show Uᵀ * U = 1 from hU, Matrix.one_mul, posSemidef_transpose_eq hP]

private theorem gram_posSemidef (M : Matrix n (Fin d) ℝ) : (Mᵀ * M).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M

private theorem det_gram_ne_zero (M : Matrix n (Fin d) ℝ) (hM : M.rank = d) : (Mᵀ * M).det ≠ 0 := by
  have hr : (Mᵀ * M).rank = Fintype.card (Fin d) := by rw [rank_transpose_mul_self, hM, Fintype.card_fin]
  have hi : Function.Injective (Mᵀ * M).mulVec := by
    change Function.Injective (Mᵀ * M).mulVecLin
    apply LinearMap.injective_iff_surjective.mpr
    exact Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr
  intro hz
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  exact hv (hi (by simpa only [Matrix.mulVec_zero] using he))

open scoped MatrixOrder in
private theorem polar_sqrt_eq (M U : Matrix n (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ)
    (hU : U ∈ St d n) (hP : P.PosSemidef) (h : M = U * P) :
    CFC.sqrt (Mᵀ * M) = P := by
  exact (CFC.sqrt_eq_iff _ _ (gram_posSemidef M).nonneg hP.nonneg).mpr
    (by simpa only [pow_two] using (gram_polar M U P hU hP h).symm)

open scoped MatrixOrder in
private theorem gram_sqrt_full_rank (M : Matrix n (Fin d) ℝ) (hM : M.rank = d) :
    IsUnit (CFC.sqrt (Mᵀ * M)).det := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hh : CFC.sqrt (Mᵀ * M) * CFC.sqrt (Mᵀ * M) = (Mᵀ * M) := by
    simpa only [pow_two] using CFC.sq_sqrt (Mᵀ * M) (gram_posSemidef M).nonneg
  apply det_gram_ne_zero M hM
  rw [← hh, det_mul, hz, zero_mul]

private theorem posSemidef_diagonalize (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.PosSemidef) :
    ∃ U ∈ Orth d, ∃ l : Fin d → ℝ, (∀ i, 0 ≤ l i) ∧ P = U * diagonal l * Uᵀ := by
  let u := hP.isHermitian.eigenvectorUnitary
  have hu : (u : Matrix (Fin d) (Fin d) ℝ) ∈ Orth d := by
    change (u : Matrix (Fin d) (Fin d) ℝ)ᵀ * u = 1
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self u
  refine ⟨u, hu, hP.isHermitian.eigenvalues, hP.eigenvalues_nonneg, ?_⟩
  simpa only [u, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
    hP.isHermitian.spectral_theorem

private theorem orth_conjugate_trace (U A : Matrix (Fin d) (Fin d) ℝ) (hU : U ∈ Orth d) :
    (U * A * Uᵀ).trace = A.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, show Uᵀ * U = 1 from hU, Matrix.one_mul]

private theorem orth_conjugate_mul (U A B : Matrix (Fin d) (Fin d) ℝ) (hU : U ∈ Orth d) :
    (U * A * Uᵀ) * (U * B * Uᵀ) = U * (A * B) * Uᵀ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ U, show Uᵀ * U = 1 from hU, Matrix.one_mul]

private theorem trace_sq_le_trace (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.PosSemidef)
    (hC : (1 - P * P).PosSemidef) : (P * P).trace ≤ P.trace := by
  obtain ⟨U, hu, l, hl, he⟩ := posSemidef_diagonalize P hP
  have huu : Uᵀ * U = 1 := hu
  let D := diagonal (fun i => l i * l i)
  have hs : P * P = U * D * Uᵀ := by
    rw [he, orth_conjugate_mul U _ _ hu, diagonal_mul_diagonal]
  have hEq : Uᵀ * (1 - P * P) * U = 1 - D := by
    rw [hs, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, huu,
      ← Matrix.mul_assoc Uᵀ (U * D), ← Matrix.mul_assoc Uᵀ U, huu, Matrix.one_mul,
      Matrix.mul_assoc D, huu, Matrix.mul_one]
  have hc : (1 - D).PosSemidef := by
    have hh := hC.conjTranspose_mul_mul_same U
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hEq] at hh
  rw [hs, he, orth_conjugate_trace U _ hu, orth_conjugate_trace U _ hu]
  simp only [D, trace_diagonal]
  apply Finset.sum_le_sum
  intro i _
  have hi : 0 ≤ 1 - l i * l i := by simpa [D] using hc.diag_nonneg (i := i)
  have hb : l i ≤ 1 := by nlinarith [hl i]
  simpa using mul_le_mul_of_nonneg_left hb (hl i)

/-- Lemma A.3, existence. A matrix `M ∈ ℝ^{n×d}` with `d ≤ n` has a polar decomposition
`M = Q P` with `Q ∈ V(d, n)` and `P` positive semidefinite. -/
theorem lemmaA_3_exists (hd : d ≤ Fintype.card n) (M : Matrix n (Fin d) ℝ) :
    ∃ Q ∈ St d n, ∃ P : Matrix (Fin d) (Fin d) ℝ, P.PosSemidef ∧ M = Q * P := by
  open scoped MatrixOrder in
  let P := CFC.sqrt (Mᵀ * M)
  have hp : P.PosSemidef := by
    open scoped MatrixOrder in
    exact (CFC.sqrt_nonneg _).posSemidef
  have hpp : P * P = Mᵀ * M := by
    open scoped MatrixOrder in
    simpa only [P, pow_two] using CFC.sq_sqrt (Mᵀ * M) (gram_posSemidef M).nonneg
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin d) ≤ Fintype.card n by
    simpa only [Fintype.card_fin] using hd)
  let f : Fin d → EuclideanSpace ℝ n := fun j => EuclideanSpace.basisFun n ℝ (e j)
  have hf : Orthonormal ℝ f := (EuclideanSpace.basisFun n ℝ).orthonormal.comp e e.injective
  let J : Matrix n (Fin d) ℝ := fun i j => f j i
  have hj : Jᵀ * J = 1 := by
    ext i j
    have hh := inner_matrix_col_col J J i j
    rw [conjTranspose_eq_transpose_of_trivial] at hh
    have he (k : Fin d) : WithLp.toLp 2 (Jᵀ k) = f k := rfl
    rw [he, he, (orthonormal_iff_ite.mp hf)] at hh
    simpa only [Matrix.one_apply, Matrix.of_apply] using hh.symm
  let T := J * P
  have ht : Tᵀ * T = Mᵀ * M := gram_polar T J P hj hp rfl |>.trans hpp
  let g := Matrix.toEuclideanLin T
  let m := Matrix.toEuclideanLin M
  have hin (x y : EuclideanSpace ℝ (Fin d)) :
      inner ℝ (g x) (g y) = inner ℝ (m x) (m y) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, g, m, Matrix.toLpLin_apply]
    rw [← dotProduct_transpose_mulVec T, ← dotProduct_transpose_mulVec M, mulVec_mulVec,
      mulVec_mulVec, ht]
  have hnorm (x : EuclideanSpace ℝ (Fin d)) : ‖g x‖ = ‖m x‖ := by
    have hc := hin x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hc
    nlinarith [norm_nonneg (g x), norm_nonneg (m x)]
  have hk : LinearMap.ker g ≤ LinearMap.ker m := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have he := hnorm x
    rwa [hx, norm_zero, eq_comm, norm_eq_zero] at he
  let L := ((LinearMap.ker g).liftQ m hk).comp g.quotKerEquivRange.symm.toLinearMap
  have hL (x : EuclideanSpace ℝ (Fin d)) : L ⟨g x, LinearMap.mem_range_self g x⟩ = m x := by
    change (LinearMap.ker g).liftQ m hk (g.quotKerEquivRange.symm ⟨g x, _⟩) = m x
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    exact DFunLike.congr_fun (Submodule.liftQ_mkQ (LinearMap.ker g) m hk) x
  let iso : LinearMap.range g →ₗᵢ[ℝ] EuclideanSpace ℝ n :=
    ⟨L, fun y => by
      obtain ⟨x, hx⟩ := y.property
      have hxy : (⟨g x, LinearMap.mem_range_self g x⟩ : LinearMap.range g) = y := Subtype.ext hx
      rw [← hxy, hL]
      exact (hnorm x).symm⟩
  let E := iso.extend
  let Q := Matrix.toEuclideanLin.symm (E.toLinearMap.comp (Matrix.toEuclideanLin J))
  have hQ (x : EuclideanSpace ℝ (Fin d)) : Matrix.toEuclideanLin Q x = E (Matrix.toEuclideanLin J x) := by
    exact DFunLike.congr_fun (LinearEquiv.apply_symm_apply Matrix.toEuclideanLin _) x
  refine ⟨Q, ?_, P, hp, ?_⟩
  · change Qᵀ * Q = 1
    ext i j
    have hv (A : Matrix n (Fin d) ℝ) (k : Fin d) :
        Matrix.toEuclideanLin A (EuclideanSpace.basisFun (Fin d) ℝ k) = WithLp.toLp 2 (Aᵀ k) := by
      simp only [EuclideanSpace.basisFun_apply, toLpLin_apply, PiLp.ofLp_single, mulVec_single_one]
      rfl
    let xi := EuclideanSpace.basisFun (Fin d) ℝ i
    let xj := EuclideanSpace.basisFun (Fin d) ℝ j
    have he : inner ℝ (Matrix.toEuclideanLin Q xi) (Matrix.toEuclideanLin Q xj) =
        inner ℝ (Matrix.toEuclideanLin J xi) (Matrix.toEuclideanLin J xj) := by
      rw [hQ, hQ]
      exact E.inner_map_map _ _
    change inner ℝ (Matrix.toEuclideanLin Q (EuclideanSpace.basisFun (Fin d) ℝ i))
      (Matrix.toEuclideanLin Q (EuclideanSpace.basisFun (Fin d) ℝ j)) = _ at he
    dsimp only [xi, xj] at he
    rw [hv, hv, hv, hv, inner_matrix_col_col, inner_matrix_col_col,
      conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial, hj] at he
    exact he
  · apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    change m x = Matrix.toLpLin 2 2 (Q * P) x
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    change m x = Matrix.toEuclideanLin Q (Matrix.toEuclideanLin P x)
    rw [hQ]
    have hh := iso.extend_apply ⟨g x, LinearMap.mem_range_self g x⟩
    have hg : g x = Matrix.toEuclideanLin J (Matrix.toEuclideanLin P x) := by
      change Matrix.toLpLin 2 2 (J * P) x = _
      rw [Matrix.toLpLin_mul_same]
      rfl
    exact (hL x).symm.trans (hh.symm.trans (congrArg E hg))

/-- Lemma A.3, uniqueness. The factor `P` is unique, and `Q` is unique when `M` has full rank. -/
theorem lemmaA_3_unique (M : Matrix n (Fin d) ℝ) (Q Q' : Matrix n (Fin d) ℝ)
    (P P' : Matrix (Fin d) (Fin d) ℝ) (hQ : Q ∈ St d n) (hQ' : Q' ∈ St d n) (hP : P.PosSemidef)
    (hP' : P'.PosSemidef) (h : M = Q * P) (h' : M = Q' * P') :
    P = P' ∧ (M.rank = d → Q = Q') := by
  have hp := polar_sqrt_eq M Q P hQ hP h
  have hp' := polar_sqrt_eq M Q' P' hQ' hP' h'
  have he := hp.symm.trans hp'
  refine ⟨he, fun hm => ?_⟩
  have hu := gram_sqrt_full_rank M hm
  rw [hp] at hu
  have hright : Q * P = Q' * P := h.symm.trans (he.symm ▸ h')
  have hc := congrArg (fun T : Matrix n (Fin d) ℝ => T * P⁻¹) hright
  simpa only [Matrix.mul_assoc, P.mul_nonsing_inv hu, Matrix.mul_one] using hc

/-- Corollary A.4. On full-rank matrices, `Q` is a polar factor and is continuous. -/
theorem corollaryA_4 :
    (∀ M : Matrix n (Fin d) ℝ, M.rank = d →
      polarQ M ∈ St d n ∧ ∃ P : Matrix (Fin d) (Fin d) ℝ, P.PosSemidef ∧ M = polarQ M * P) ∧
    ContinuousOn (polarQ (n := n) (d := d)) {M | M.rank = d} := by
  open scoped MatrixOrder in
  have he (M : Matrix n (Fin d) ℝ) (hM : M.rank = d) :
      polarQ M ∈ St d n ∧ (CFC.sqrt (Mᵀ * M)).PosSemidef ∧
        M = polarQ M * CFC.sqrt (Mᵀ * M) := by
    let P := CFC.sqrt (Mᵀ * M)
    have hp : P.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
    have hpp : P * P = Mᵀ * M := by
      simpa only [P, pow_two] using CFC.sq_sqrt (Mᵀ * M) (gram_posSemidef M).nonneg
    have hu : IsUnit P.det := gram_sqrt_full_rank M hM
    have hm : M = (M * P⁻¹) * P := (P.nonsing_inv_mul_cancel_right M hu).symm
    have hs : M * P⁻¹ ∈ St d n := by
      change (M * P⁻¹)ᵀ * (M * P⁻¹) = 1
      have hh : (P⁻¹)ᵀ = P⁻¹ := posSemidef_transpose_eq hp.inv
      rw [transpose_mul, hh, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, ← hpp,
        Matrix.mul_assoc P P P⁻¹, P.mul_nonsing_inv hu, Matrix.mul_one, P.nonsing_inv_mul hu]
    have hex : ∃ Q ∈ St d n, ∃ R : Matrix (Fin d) (Fin d) ℝ, R.PosSemidef ∧ M = Q * R :=
      ⟨M * P⁻¹, hs, P, hp, hm⟩
    have hq : polarQ M ∈ St d n ∧ ∃ R : Matrix (Fin d) (Fin d) ℝ,
        R.PosSemidef ∧ M = polarQ M * R := by
      unfold polarQ
      rw [dite_eq_left hex]
      exact Classical.choose_spec hex
    obtain ⟨hQ, R, hR, hEq⟩ := hq
    exact ⟨hQ, hp, polar_sqrt_eq M (polarQ M) R hQ hR hEq ▸ hEq⟩
  refine ⟨fun M hM => ⟨(he M hM).1, _, (he M hM).2⟩, ?_⟩
  open scoped MatrixOrder in
  have hc : ContinuousOn (fun M : Matrix n (Fin d) ℝ => M * (CFC.sqrt (Mᵀ * M))⁻¹)
      {M | M.rank = d} := by
    have hcg : Continuous (fun M : Matrix n (Fin d) ℝ => Mᵀ * M) := by fun_prop
    have hcp : Continuous (fun M : Matrix n (Fin d) ℝ => CFC.sqrt (Mᵀ * M)) := by
      open scoped Matrix.Norms.L2Operator in
      exact (CFC.continuousOn_sqrt (A := Matrix (Fin d) (Fin d) ℝ)).comp_continuous hcg
        (fun M => (gram_posSemidef M).nonneg)
    intro M hM
    obtain ⟨u, hu⟩ := gram_sqrt_full_rank M hM
    have hi := continuousAt_matrix_inv (CFC.sqrt (Mᵀ * M))
      (hu ▸ NormedRing.inverse_continuousAt u)
    have hm : Continuous (fun p : Matrix n (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ => p.1 * p.2) :=
      continuous_fst.matrix_mul continuous_snd
    have hj : ContinuousAt (fun X : Matrix n (Fin d) ℝ => (CFC.sqrt (Xᵀ * X))⁻¹) M :=
      ContinuousAt.comp (f := fun X : Matrix n (Fin d) ℝ => CFC.sqrt (Xᵀ * X)) (g := Inv.inv)
        (x := M) hi hcp.continuousAt
    exact (hm.continuousAt.comp (continuousAt_id.prodMk hj)).continuousWithinAt
  apply hc.congr
  intro M hM
  change polarQ M = M * (CFC.sqrt (Mᵀ * M))⁻¹
  symm
  calc
    _ = polarQ M * CFC.sqrt (Mᵀ * M) * (CFC.sqrt (Mᵀ * M))⁻¹ :=
      congrArg (· * (CFC.sqrt (Mᵀ * M))⁻¹) (he M hM).2.2
    _ = _ := Matrix.mul_nonsing_inv_cancel_right _ _ (gram_sqrt_full_rank M hM)

/-- Section A.2 (orthogonal Procrustes). The polar factor of `MᵗN` minimizes `‖MΩ - N‖` over
`Ω ∈ O(d)`. -/
theorem procrustes (M N : Matrix n (Fin d) ℝ) (Q P : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q ∈ Orth d) (hP : P.PosSemidef) (h : Mᵀ * N = Q * P) :
    ∀ Ω ∈ Orth d, frob (M * Q - N) ≤ frob (M * Ω - N) := by
  intro Ω hΩ
  apply frob_le_of_sq_le
  have heQ : (Qᵀ * (Mᵀ * N)).trace = P.trace := by
    rw [h, ← Matrix.mul_assoc, show Qᵀ * Q = 1 from hQ, Matrix.one_mul]
  have heΩ : (Ωᵀ * (Mᵀ * N)).trace = (Ωᵀ * (Q * P)).trace := by rw [h]
  have hp : 0 ≤ ((Q - Ω) * P * (Q - Ω)ᵀ).trace := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hP.mul_mul_conjTranspose_same (Q - Ω)).trace_nonneg
  have hd (V : Matrix (Fin d) (Fin d) ℝ) (hV : V ∈ Orth d) :
      (V * P * Vᵀ).trace = P.trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, show Vᵀ * V = 1 from hV, Matrix.one_mul]
  have hc : (Ω * P * Qᵀ).trace = (Q * P * Ωᵀ).trace := by
    have hs : Pᵀ = P := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
    rw [← trace_transpose (Ω * P * Qᵀ), transpose_mul, transpose_mul,
      transpose_transpose, hs, ← Matrix.mul_assoc]
  rw [Matrix.sub_mul, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    trace_sub, trace_sub, trace_sub, hd Q hQ, hd Ω hΩ, hc, trace_mul_comm (Q * P) Ωᵀ] at hp
  simp only [frob_sq_sub, frob_mul_orth M Q hQ, frob_mul_orth M Ω hΩ, transpose_mul,
    Matrix.mul_assoc, heQ, heΩ]
  linarith

/-- Lemma A.5. For `M ∈ V(d, n)`, `‖MA‖ = ‖A‖` and `‖MᵗB‖ ≤ ‖B‖`. -/
theorem lemmaA_5 {m : Type} [Fintype m] (M : Matrix n (Fin d) ℝ) (hM : M ∈ St d n)
    (A : Matrix (Fin d) m ℝ) (C : Matrix n m ℝ) :
    frob (M * A) = frob A ∧ frob (Mᵀ * C) ≤ frob C := by
  change Mᵀ * M = 1 at hM
  refine ⟨frob_mul_eq_of_transpose_mul M hM A, ?_⟩
  have hm (X : Matrix (Fin d) m ℝ) : frob (M * X) = frob X :=
    frob_mul_eq_of_transpose_mul M hM X
  have he : (Cᵀ * (M * (Mᵀ * C))).trace = frob (Mᵀ * C) ^ 2 := by
    rw [frob_sq, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hsq := frob_sq_sub C (M * (Mᵀ * C))
  rw [he, hm] at hsq
  nlinarith [sq_nonneg (frob (C - M * (Mᵀ * C))), frob_nonneg (Mᵀ * C), frob_nonneg C]

/-- Lemma A.6. `Proj` is `√2`-Lipschitz on `V(d, n)`. -/
theorem lemmaA_6 (M N : Matrix n (Fin d) ℝ) (hM : M ∈ St d n) (hN : N ∈ St d n) :
    frob (proj M - proj N) ≤ Real.sqrt 2 * frob (M - N) := by
  change Mᵀ * M = 1 at hM
  change Nᵀ * N = 1 at hN
  have hs : frob (M - N) ^ 2 = 2 * ((d : ℝ) - (Mᵀ * N).trace) := by
    rw [frob_sq_sub, frob_sq M, frob_sq N, hM, hN, trace_one, Fintype.card_fin]
    ring
  have hnon := sq_nonneg (frob (Mᵀ * N - 1))
  rw [frob_sq_sub, frob_sq (1 : Matrix (Fin d) (Fin d) ℝ), transpose_one,
    Matrix.one_mul, trace_one, Fintype.card_fin, Matrix.mul_one, trace_transpose] at hnon
  have hsq : frob (proj M - proj N) ^ 2 ≤ (Real.sqrt 2 * frob (M - N)) ^ 2 := by
    rw [frob_sq_proj_diff M N hM hN, mul_pow, Real.sq_sqrt (by norm_num), hs]
    linarith
  nlinarith [frob_nonneg (proj M - proj N), mul_nonneg (Real.sqrt_nonneg 2) (frob_nonneg (M - N))]

/-- Lemma A.7. For positive semidefinite `P` with square root `R`, `‖R - id‖ ≤ ‖P - id‖`. -/
theorem lemmaA_7 (P R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosSemidef) (hRP : R * R = P) :
    frob (R - 1) ≤ frob (P - 1) := by
  subst P
  obtain ⟨U, hu, l, hl, he⟩ := posSemidef_diagonalize R hR
  have hconj (s : Fin d → ℝ) :
      U * diagonal s * Uᵀ - 1 = U * (diagonal s - 1) * Uᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, orth_mul_transpose U hu]
  have hnorm (A : Matrix (Fin d) (Fin d) ℝ) : frob (U * A * Uᵀ) = frob A := by
    have ht : Uᵀ ∈ Orth d := by
      change Uᵀᵀ * Uᵀ = 1
      rw [transpose_transpose, orth_mul_transpose U hu]
    rw [frob_mul_orth _ Uᵀ ht, frob_mul_eq_of_transpose_mul U (show Uᵀ * U = 1 from hu)]
  rw [he, orth_conjugate_mul U _ _ hu, diagonal_mul_diagonal, hconj, hconj, hnorm, hnorm]
  apply frob_le_of_sq_le
  have hdiag (s : Fin d → ℝ) : frob (diagonal s - 1) ^ 2 = ∑ i, (s i - 1) ^ 2 := by
    have hh : diagonal s - 1 = diagonal (fun i => s i - 1) := by
      have ho : diagonal (fun _ : Fin d => (1 : ℝ)) = 1 := diagonal_one
      exact ho ▸ (diagonal_sub s (fun _ : Fin d => (1 : ℝ)))
    rw [hh, frob_sq, diagonal_transpose, diagonal_mul_diagonal, trace_diagonal]
    simp only [pow_two]
  rw [hdiag, hdiag]
  apply Finset.sum_le_sum
  intro i _
  have hh : (l i * l i - 1) ^ 2 = (l i - 1) ^ 2 * (l i + 1) ^ 2 := by ring
  rw [hh]
  have hle : 1 ≤ (l i + 1) ^ 2 := by nlinarith [hl i, sq_nonneg (l i)]
  exact le_mul_of_one_le_right (sq_nonneg _) hle

/-- Lemma A.8. For a polar decomposition `M = U P`, `‖M - U‖ ≤ ‖MᵗM - id‖`. -/
theorem lemmaA_8 (M U : Matrix n (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (hU : U ∈ St d n)
    (hP : P.PosSemidef) (h : M = U * P) : frob (M - U) ≤ frob (Mᵀ * M - 1) := by
  have hp : Pᵀ = P := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  change Uᵀ * U = 1 at hU
  have he : U * P - U = U * (P - 1) := by rw [Matrix.mul_sub, Matrix.mul_one]
  rw [h, he, frob_mul_eq_of_transpose_mul U hU, transpose_mul,
    Matrix.mul_assoc Pᵀ, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, hp]
  exact lemmaA_7 (P * P) P hP rfl

/-- Lemma A.9. For `M, N ∈ V(d, n)` there is `Ω ∈ O(d)` with `‖MΩ - N‖ ≤ ‖MMᵗ - NNᵗ‖`.

**Gap (proof gap).** The last step of the printed proof reads `‖X - id‖ ≤ ‖X - id‖`, a
tautology, so the bound that the proof needs is not shown. -/
theorem lemmaA_9 (M N : Matrix n (Fin d) ℝ) (hM : M ∈ St d n) (hN : N ∈ St d n) :
    ∃ Ω ∈ Orth d, frob (M * Ω - N) ≤ frob (proj M - proj N) := by
  obtain ⟨Q, hQ, P, hP, hp⟩ := lemmaA_3_exists (n := Fin d) (d := d) (by simp) (Mᵀ * N)
  refine ⟨Q, hQ, frob_le_of_sq_le _ _ ?_⟩
  have hm : Mᵀ * M = 1 := hM
  have hn : Nᵀ * N = 1 := hN
  let X := Mᵀ * N
  have hgram : Xᵀ * X = P * P := gram_polar X Q P hQ hP hp
  have hcon : (1 - P * P).PosSemidef := by
    have he : (N - M * X)ᵀ * (N - M * X) = 1 - Xᵀ * X := by
      have hxt : Nᵀ * M = Xᵀ := by simp [X, transpose_mul]
      simp only [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub]
      rw [hn, ← Matrix.mul_assoc Nᵀ, hxt, Matrix.mul_assoc Xᵀ Mᵀ N,
        Matrix.mul_assoc Xᵀ Mᵀ (M * X), ← Matrix.mul_assoc Mᵀ M X, hm, Matrix.one_mul]
      change 1 - Xᵀ * X - (Xᵀ * X - Xᵀ * X) = 1 - Xᵀ * X
      simp
    rw [← hgram, ← he]
    exact gram_posSemidef (N - M * X)
  have htrace := trace_sq_le_trace P hP hcon
  have hc : ((M * Q)ᵀ * N).trace = P.trace := by
    rw [transpose_mul, Matrix.mul_assoc, hp, ← Matrix.mul_assoc, show Qᵀ * Q = 1 from hQ,
      Matrix.one_mul]
  rw [frob_sq_sub, frob_mul_orth M Q hQ, frob_sq M, frob_sq N, hm, hn, trace_one, Fintype.card_fin,
    hc, frob_sq_proj_diff M N hM hN, frob_sq (Mᵀ * N), hgram]
  linarith

private theorem trace_idempotent (P : Matrix n n ℝ) (hP : P * P = P) : P.trace = P.rank := by
  have hh : IsIdempotentElem (Matrix.toLinAlgEquiv' P) := by
    change Matrix.toLinAlgEquiv' P * Matrix.toLinAlgEquiv' P = Matrix.toLinAlgEquiv' P
    rw [← map_mul, hP]
  have he := LinearMap.IsProj.trace ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hh)
  change LinearMap.trace ℝ (n → ℝ) P.toLin' = (P.rank : ℝ) at he
  simpa only [Matrix.trace_toLin'_eq] using he

open scoped Matrix.Norms.Frobenius in
private theorem isCompact_gr : IsCompact (Gr d n) := by
  have he : Gr d n = {P : Matrix n n ℝ | Pᵀ = P ∧ P * P = P ∧ P.trace = (d : ℝ)} := by
    ext P
    constructor
    · rintro ⟨ht, hi, hr⟩
      exact ⟨ht, hi, (trace_idempotent P hi).trans (congrArg (fun q : ℕ => (q : ℝ)) hr)⟩
    · rintro ⟨ht, hi, hr⟩
      refine ⟨ht, hi, ?_⟩
      rw [trace_idempotent P hi] at hr
      exact_mod_cast hr
  have hc : IsClosed (Gr d n) := by
    rw [he]
    exact (isClosed_eq (by fun_prop) continuous_id).inter
      ((isClosed_eq (by fun_prop) continuous_id).inter (isClosed_eq (by
        unfold Matrix.trace Matrix.diag
        fun_prop) continuous_const))
  have hs : Gr d n ⊆ Metric.sphere (0 : Matrix n n ℝ) (Real.sqrt d) := by
    intro P hP
    rw [he] at hP
    obtain ⟨ht, hi, hr⟩ := hP
    have hh := frob_sq P
    rw [ht, hi, hr] at hh
    have hz : frob P = Real.sqrt d := by
      nlinarith [frob_nonneg P, Real.sqrt_nonneg (d : ℝ), Real.sq_sqrt (Nat.cast_nonneg d)]
    simpa only [Metric.mem_sphere, dist_zero_right, ← frob_eq_norm] using hz
  exact (isCompact_sphere _ _).of_isClosed_subset hc hs

private theorem continuous_frob {a b : Type} [Fintype a] [Fintype b] :
    Continuous (frob : Matrix a b ℝ → ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  unfold frob
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem i j).pow 2)

private theorem le_of_argmin_cluster {T : Type} [TopologicalSpace T] {F : Filter T} {A P B : T}
    {f : T → T} {cost : T × T → ℝ} (hc : Continuous cost) (hF : F ≤ nhds A)
    (hcl : MapClusterPt P F f) (h : ∀ᶠ X in F, cost (X, f X) ≤ cost (X, B)) :
    cost (A, P) ≤ cost (A, B) := by
  obtain ⟨u, hu, huP⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have huA : Filter.Tendsto id (u : Filter T) (nhds A) := Filter.tendsto_id'.mpr (hu.trans hF)
  have huB : Filter.Tendsto (fun _ : T => B) (u : Filter T) (nhds B) := tendsto_const_nhds
  have hl : Filter.Tendsto (fun X => cost (X, f X)) (u : Filter T) (nhds (cost (A, P))) :=
    (hc.continuousAt (x := (A, P))).tendsto.comp (huA.prodMk_nhds huP)
  have hr : Filter.Tendsto (fun X => cost (X, B)) (u : Filter T) (nhds (cost (A, B))) :=
    (hc.continuousAt (x := (A, B))).tendsto.comp (huA.prodMk_nhds huB)
  exact le_of_tendsto_of_tendsto hl hr (Filter.Eventually.filter_mono hu h)

private theorem gproj_spec (A : Matrix n n ℝ)
    (h : ∃ P ∈ Gr d n, ∀ Q ∈ Gr d n, frob (A - P) ≤ frob (A - Q)) :
    gproj d A ∈ Gr d n ∧ ∀ Q ∈ Gr d n, frob (A - gproj d A) ≤ frob (A - Q) := by
  unfold gproj
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- Lemma A.11 (cited from Tinarrage). Within distance `√2/2` of `Gr(d, n)` the closest point
is unique. -/
theorem lemmaA_11 (A : Matrix n n ℝ) (hA : ∃ P ∈ Gr d n, frob (A - P) < Real.sqrt 2 / 2) :
    ∃! P, P ∈ Gr d n ∧ ∀ Q ∈ Gr d n, frob (A - P) ≤ frob (A - Q) := by
  obtain ⟨P₀, hP₀, hclose⟩ := hA
  have hc : Continuous (fun Q : Matrix n n ℝ => frob (A - Q)) :=
    continuous_frob.comp (continuous_const.sub continuous_id)
  obtain ⟨P, hP, hmin⟩ := isCompact_gr.exists_isMinOn ⟨P₀, hP₀⟩ hc.continuousOn
  refine ⟨P, ⟨hP, fun Q hQ => hmin hQ⟩, ?_⟩
  intro Q hQ
  have hPclose := (hmin hP₀).trans_lt hclose
  have hQclose := (hQ.2 P₀ hP₀).trans_lt hclose
  sorry

/-- Proposition A.12. For `ε ≤ √2/2`, the closest-point map `π` is a continuous retraction of
`Gr(d, n)^ε` onto `Gr(d, n)`, and the straight-line homotopy from the identity to `π` stays in
`Gr(d, n)^ε`. -/
theorem propositionA_12 (ε : ℝ≥0∞) (hε : ε ≤ s2 / 2) :
    (∀ A ∈ thick (Gr d n) ε, gproj d A ∈ Gr d n) ∧
    ContinuousOn (gproj d (n := n)) (thick (Gr d n) ε) ∧
    (∀ P ∈ Gr d n, gproj d P = P) ∧
    ∀ A ∈ thick (Gr d n) ε, ∀ t ∈ unitInterval, (1 - t) • A + t • gproj d A ∈ thick (Gr d n) ε := by
  have hsmall (A : Matrix n n ℝ) (hA : A ∈ thick (Gr d n) ε) :
      ∃ P ∈ Gr d n, frob (A - P) < Real.sqrt 2 / 2 := by
    obtain ⟨P, hP, hp⟩ := hA
    refine ⟨P, hP, ?_⟩
    have hpos : 0 < Real.sqrt 2 / 2 := by positivity
    rcases hp with rfl | hp
    · simp [frob]
    · have hh : s2 / 2 = ENNReal.ofReal (Real.sqrt 2 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num [s2]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp (hh ▸ hp.trans_le hε)
  have hex (A : Matrix n n ℝ) (hA : A ∈ thick (Gr d n) ε) := lemmaA_11 A (hsmall A hA)
  have hspec (A : Matrix n n ℝ) (hA : A ∈ thick (Gr d n) ε) := gproj_spec A (hex A hA).exists
  have hfixed (P : Matrix n n ℝ) (hP : P ∈ Gr d n) : gproj d P = P := by
    have hPT : P ∈ thick (Gr d n) ε := ⟨P, hP, Or.inl rfl⟩
    have hh := (hspec P hPT).2 P hP
    open scoped Matrix.Norms.Frobenius in
    rw [sub_self, frob_eq_norm, frob_eq_norm, norm_zero, norm_le_zero_iff, sub_eq_zero] at hh
    exact hh.symm
  refine ⟨fun A hA => (hspec A hA).1, ?_, hfixed, ?_⟩
  · intro A hA
    apply isCompact_gr.tendsto_nhds_of_unique_mapClusterPt
    · exact Filter.Eventually.mono self_mem_nhdsWithin fun B hB => (hspec B hB).1
    · intro P hP hcl
      apply (hex A hA).unique ⟨hP, ?_⟩ (hspec A hA)
      intro B hB
      have hc : Continuous (fun s : Matrix n n ℝ × Matrix n n ℝ => frob (s.1 - s.2)) :=
        continuous_frob.comp (continuous_fst.sub continuous_snd)
      exact le_of_argmin_cluster hc nhdsWithin_le_nhds hcl
        (Filter.Eventually.mono self_mem_nhdsWithin fun X hX => (hspec X hX).2 B hB)
  · intro A hA t ht
    refine ⟨gproj d A, (hspec A hA).1, ?_⟩
    obtain ⟨B, hB, he⟩ := hA
    rcases he with rfl | he
    · left
      rw [hfixed A hB, ← add_smul, sub_add_cancel, one_smul]
    · right
      have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have ht1 : 1 - t ≤ 1 := sub_le_self _ ht.1
      have hh : (1 - t) • A + t • gproj d A - gproj d A = (1 - t) • (A - gproj d A) := by
        module
      rw [hh]
      refine (ENNReal.ofReal_le_ofReal ?_).trans_lt he
      open scoped Matrix.Norms.Frobenius in
      rw [frob_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, ← frob_eq_norm]
      exact (mul_le_of_le_one_left (frob_nonneg _) ht1).trans ((hspec A ⟨B, hB, Or.inr he⟩).2 B hB)

/-- Lemma A.13. If `det M = 1 = -det N` for `M, N ∈ O(d)`, then `‖M - N‖ ≥ 2`. -/
theorem lemmaA_13 (M N : Matrix (Fin d) (Fin d) ℝ) (hM : M ∈ Orth d) (hN : N ∈ Orth d)
    (hdM : M.det = 1) (hdN : N.det = -1) : 2 ≤ frob (M - N) := by
  let U := Mᵀ * N
  have hd : U.det = -1 := by simp [U, det_mul, det_transpose, hdM, hdN]
  have hu : Uᵀ * U = 1 := by
    simp only [U, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc M, orth_mul_transpose M hM, Matrix.one_mul, show Nᵀ * N = 1 from hN]
  have hz : (U + 1).det = 0 := by
    have he : Uᵀ * (U + 1) = (U + 1)ᵀ := by
      rw [Matrix.mul_add, hu, Matrix.mul_one, transpose_add, transpose_one, add_comm]
    have hdet := congrArg Matrix.det he
    rw [det_mul, det_transpose, hd, det_transpose] at hdet
    linarith
  obtain ⟨v, hv, hvz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hvz' : U *ᵥ v + v = 0 := by simpa only [Matrix.add_mulVec, Matrix.one_mulVec] using hvz
  have hNv : N *ᵥ v = -(M *ᵥ v) := by
    have hm : M * U = N := by
      change M * (Mᵀ * N) = N
      rw [← Matrix.mul_assoc, orth_mul_transpose M hM, Matrix.one_mul]
    rw [← hm, ← Matrix.mulVec_mulVec, eq_neg_of_add_eq_zero_left hvz', Matrix.mulVec_neg]
  apply frob_mulVec_lower (M - N) M hM v hv 2 (by norm_num)
  rw [Matrix.sub_mulVec, hNv, sub_neg_eq_add, two_smul]

/-- Lemma A.15. A matrix at distance less than `1` from `O(d)` is invertible. -/
theorem lemmaA_15 (A Ω : Matrix (Fin d) (Fin d) ℝ) (hΩ : Ω ∈ Orth d) (h : frob (A - Ω) < 1) :
    A.det ≠ 0 := by
  intro hz
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have he : (Ω - A) *ᵥ v = (1 : ℝ) • (Ω *ᵥ v) := by
    rw [Matrix.sub_mulVec, hAv, sub_zero, one_smul]
  have hge := frob_mulVec_lower (Ω - A) Ω hΩ v hv 1 zero_le_one he
  have heq : frob (Ω - A) = frob (A - Ω) := by
    open scoped Matrix.Norms.Frobenius in
    simp only [frob_eq_norm, norm_sub_rev]
  linarith

end P2104_07563
