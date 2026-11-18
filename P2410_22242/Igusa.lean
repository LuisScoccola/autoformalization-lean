import P2410_22242.ExtIndep

/-!
# 2410.22242, Section 5.3: the theorem of Igusa and Zacharia

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 19.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

section Igusa

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

/-- **Gap (error).** Theorem 5.8 (p. 19), as printed: for `y < x` with `I(x, y)` nonempty and
`i ≥ 2`, `Ext^i(S_x, S_y) ≅ H̃^{i-2}(|I(x, y)|; k)`. It is false with the covariant convention of
the paper. Counterexample: the diamond `y < z₁, z₂ < x`. `S_x = P_x` is projective, so
`Ext^2(S_x, S_y) = 0`, but `I(x, y) = {z₁, z₂}` has `H̃^0 = k`. `theorem5_8` gives the corrected
form, with the arguments of `Ext` swapped. -/
theorem theorem5_8_counterexample :
    ¬ ∀ (P : Type) [PartialOrder P] [Fintype P] (x y : P), y < x → (∃ z, y < z ∧ z < x) →
      ∀ i, 2 ≤ i → ∀ C : Resolution (simple ℚ x), C.IsRes (i + 1) →
        C.extDim (simple ℚ y) i = redCohomDim ℚ {z // y < z ∧ z < x} (i - 2) := by
  classical
  intro h
  let x : Finset (Fin 2) := Finset.univ
  let y : Finset (Fin 2) := ∅
  let f := freeMap (fun _ : Unit => x) (fun q : {q // x < q} => q.1)
    (fun _ => Finsupp.single () (1 : ℚ)) (simple_le x)
  have hmax : ∀ q : Finset (Fin 2), q ≤ x := by decide
  have hf : f = 0 := by
    apply free_hom_ext
    intro q
    exact False.elim ((not_le_of_gt q.2) (hmax q.1))
  haveI : IsIso (cokernel.π f) := cokernel.π_of_zero hf
  let C : Resolution (simple ℚ x) :=
    { I := fun i => if i = 0 then Unit else Empty
      g := fun _ _ => x
      ε := cokernel.π f
      d := fun _ => 0 }
  have hz (i : ℕ) (hi : i ≠ 0) (s : Finset (Fin 2)) :
      Subsingleton ((free ℚ (C.I i) (C.g i)).obj s) := by
    dsimp [C]
    rw [if_neg hi]
    change Subsingleton (Finsupp.supported ℚ ℚ {i : Empty | x ≤ s})
    infer_instance
  have hε (s : Finset (Fin 2)) : Function.Bijective (C.ε.app s).hom := by
    exact (asIso ((cokernel.π f).app s)).toLinearEquiv.bijective
  have hC : C.IsRes 3 := by
    refine ⟨?_, fun s => (hε s).2, ?_⟩
    · intro i _
      dsimp [C]
      split <;> infer_instance
    · intro i _ s
      change LinearMap.range (0 : _ →ₗ[ℚ] _) = C.kerAt i s
      rw [LinearMap.range_zero]
      cases i with
      | zero =>
        change ⊥ = LinearMap.ker (C.ε.app s).hom
        exact (LinearMap.ker_eq_bot.mpr (hε s).1).symm
      | succ i =>
        haveI := hz (i + 1) (by omega) s
        exact Subsingleton.elim _ _
  have hext : C.extDim (simple ℚ y) 2 = 0 := by
    haveI : Subsingleton (free ℚ (C.I 2) (C.g 2) ⟶ simple ℚ y) := by
      apply subsingleton_of_forall_eq 0
      intro φ
      apply free_hom_ext
      intro i
      exact Empty.elim (show Empty from i)
    exact Module.finrank_zero_of_subsingleton
  have hdisc : ∀ a b : {z : Finset (Fin 2) // y < z ∧ z < x}, ¬ a < b := by decide
  have hcard : Fintype.card {z : Finset (Fin 2) // y < z ∧ z < x} = 2 := by decide
  haveI : Nonempty {z : Finset (Fin 2) // y < z ∧ z < x} :=
    ⟨⟨{0}, by decide⟩⟩
  have hred : redCohomDim ℚ {z : Finset (Fin 2) // y < z ∧ z < x} 0 = 1 := by
    rw [redCohomDim_discrete ℚ _ hdisc, hcard]
  have hh := h (Finset (Fin 2)) x y (by decide) ⟨{0}, by decide⟩ 2 le_rfl C hC
  rw [hext, show 2 - 2 = 0 from rfl, hred] at hh
  exact Nat.zero_ne_one hh

/-- **Gap (error).** Corrected form of Theorem 5.8 (p. 19). For a finite poset, `y < x` with
`I(x, y) = {z : y < z < x}` nonempty, and `i ≥ 2`, `Ext^i(S_y, S_x) ≅ H̃^{i-2}(|I(x, y)|; k)`.
Source: cited, [30, Theorem 1.2]. -/
theorem theorem5_8 [Fintype P] {x y : P} (hyx : y < x) (hI : ∃ z, y < z ∧ z < x) {i : ℕ}
    (hi : 2 ≤ i) (C : Resolution (simple k y)) (hC : C.IsRes (i + 1)) :
    C.extDim (simple k x) i = redCohomDim k {z // y < z ∧ z < x} (i - 2) := by
  sorry

end Igusa

end P2410_22242
