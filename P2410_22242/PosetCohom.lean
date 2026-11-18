import P2410_22242.Higher

/-!
# 2410.22242, Section 5.3: a finite poset with field-dependent cohomology

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 19.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

theorem face_commute {Q : Type} [Preorder Q] {m : ℕ}
    (i : Fin (m + 2)) (j : Fin (m + 3)) (h : j.val ≤ i.val)
    (c : Simplex Q (m + 2)) :
    face i (face j c) = face (Fin.castLT j (lt_of_le_of_lt h i.isLt)) (face i.succ c) := by
  apply Subtype.ext
  funext x
  apply congrArg c.val
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_castLT]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

theorem coboundary_sq {k Q : Type} [Field k] [Preorder Q] (m : ℕ) :
    (coboundary k Q (m + 1)).comp (coboundary k Q m) = 0 := by
  classical
  apply LinearMap.ext
  intro a
  funext c
  simp only [LinearMap.comp_apply, coboundary, LinearMap.sum_apply, Finset.sum_apply,
    LinearMap.smul_apply, Pi.smul_apply, LinearMap.funLeft_apply, smul_eq_mul,
    LinearMap.zero_apply, Pi.zero_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_product']
  let P := Fin (m + 2) × Fin (m + 3)
  let S : Finset P := {ij : P | ij.2.val ≤ ij.1.val}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).2 ij.1.isLt), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp only [S, φ, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_succ, Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using congrArg Prod.snd h,
      by simpa [φ, Fin.castSucc_castLT] using congrArg (fun x => Fin.castSucc x.1) h⟩
  · rintro ⟨i', j'⟩ hij'
    simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_le] at hij'
    refine ⟨(j'.pred ?_, i'.castSucc), ?_, ?_⟩
    · intro hz
      subst j'
      simp at hij'
    · simpa [S] using Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i, j⟩ hij
    dsimp only [φ]
    rw [face_commute i j (Finset.mem_filter.mp hij).2 c]
    simp only [Fin.val_succ, Fin.val_castLT, pow_succ]
    ring

theorem redCohomDim_succ_eq_zero_iff {k Q : Type} [Field k] [Preorder Q]
    [Finite Q] (m : ℕ) :
    redCohomDim k Q (m + 1) = 0 ↔
      LinearMap.ker (coboundary k Q (m + 1)) = LinearMap.range (coboundary k Q m) := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  rw [redCohomDim, Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff,
    Submodule.comap_subtype_eq_top]
  exact ⟨fun h => le_antisymm h (LinearMap.range_le_ker_iff.mpr (coboundary_sq m)),
    fun h => h.le⟩

theorem redCohomDim_succ_pos_iff {k Q : Type} [Field k] [Preorder Q]
    [Finite Q] (m : ℕ) :
    0 < redCohomDim k Q (m + 1) ↔
      ∃ a : Simplex Q (m + 1) → k,
        coboundary k Q (m + 1) a = 0 ∧ a ∉ LinearMap.range (coboundary k Q m) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, redCohomDim_succ_eq_zero_iff]
  have hle : LinearMap.range (coboundary k Q m) ≤
      LinearMap.ker (coboundary k Q (m + 1)) :=
    LinearMap.range_le_ker_iff.mpr (coboundary_sq m)
  constructor
  · intro h
    by_contra hn
    apply h
    apply le_antisymm ?_ hle
    intro a ha
    by_contra hb
    exact hn ⟨a, ha, hb⟩
  · rintro ⟨a, ha, hb⟩ he
    exact hb (he ▸ ha)

theorem redCohomDim_succ_rank_formula {k Q : Type} [Field k] [Preorder Q]
    [Fintype Q] (m : ℕ) :
    redCohomDim k Q (m + 1) = Nat.card (Simplex Q (m + 1)) -
      Module.finrank k (LinearMap.range (coboundary k Q (m + 1))) -
      Module.finrank k (LinearMap.range (coboundary k Q m)) := by
  classical
  let : Fintype (Simplex Q (m + 1)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hle : LinearMap.range (coboundary k Q m) ≤
      LinearMap.ker (coboundary k Q (m + 1)) :=
    LinearMap.range_le_ker_iff.mpr (coboundary_sq m)
  have hr := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hk := (coboundary k Q (m + 1)).finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hk
  rw [redCohomDim, Submodule.finrank_quotient, hr]
  omega

/-- Proof of Theorem D (p. 19). For every `m ≥ 1` there is a finite nonempty poset `Q` whose
reduced cohomology in degree `m` has different dimensions over `𝔽₂` and over `ℚ`. It replaces the
face poset of a triangulation of `ℝP^{m+1}`. Source: cited, [51, Theorem 7] and
[50, Example 12.2.3], for the source argument. -/
theorem exists_poset_cohom (m : ℕ) (hm : 1 ≤ m) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q),
      Nonempty Q ∧ redCohomDim (ZMod 2) Q m ≠ redCohomDim ℚ Q m := by
  sorry

end P2410_22242
