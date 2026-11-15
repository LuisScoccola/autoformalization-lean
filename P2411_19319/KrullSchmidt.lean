import Mathlib

/-!
# Krull–Schmidt, as cited by 2411.19319

The source cites [Derksen–Weyman, Theorem 1.7.4] (p. 4) for the Krull–Schmidt property of `rep(Q)`
and [Assem–Simson–Skowroński, Corollary I.4.8(a)] (p. 14) for "a local endomorphism ring implies
indecomposable". Mathlib 2bf9a6d7 has neither result.
-/

open CategoryTheory Limits

namespace P2411_19319

/-- [Assem–Simson–Skowroński, Corollary I.4.8(a)], cited in the proof of Theorem 4.6 (p. 14). A
nonzero object `X` such that every endomorphism `g` has `g` or `𝟙 X - g` invertible is
indecomposable. -/
theorem indecomposable_of_local {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    (X : C) (hX : ¬ IsZero X) (h : ∀ g : X ⟶ X, IsIso g ∨ IsIso (𝟙 X - g)) :
    Indecomposable X := by
  refine ⟨hX, fun Y Z e => ?_⟩
  have hab : (e.hom ≫ (biprod.fst ≫ biprod.inl) ≫ e.inv) +
      (e.hom ≫ (biprod.snd ≫ biprod.inr) ≫ e.inv) = 𝟙 X := by
    rw [← Preadditive.comp_add, ← Preadditive.add_comp, biprod.total, Category.id_comp,
      e.hom_inv_id]
  have hab0 : (e.hom ≫ (biprod.fst ≫ biprod.inl) ≫ e.inv) ≫
      (e.hom ≫ (biprod.snd ≫ biprod.inr) ≫ e.inv) = 0 := by
    simp
  have hba0 : (e.hom ≫ (biprod.snd ≫ biprod.inr) ≫ e.inv) ≫
      (e.hom ≫ (biprod.fst ≫ biprod.inl) ≫ e.inv) = 0 := by
    simp
  have hb : (e.hom ≫ (biprod.snd ≫ biprod.inr) ≫ e.inv) =
      𝟙 X - (e.hom ≫ (biprod.fst ≫ biprod.inl) ≫ e.inv) := eq_sub_of_add_eq' hab
  rcases h (e.hom ≫ (biprod.fst ≫ biprod.inl) ≫ e.inv) with h1 | h1
  · right
    have h0 : (e.hom ≫ (biprod.snd ≫ biprod.inr) ≫ e.inv) = 0 := zero_of_epi_comp _ hab0
    have h2 : (biprod.snd ≫ biprod.inr : Y ⊞ Z ⟶ Y ⊞ Z) = 0 := by
      have := congrArg (fun m => e.inv ≫ m ≫ e.hom) h0
      simpa using this
    rw [IsZero.iff_id_eq_zero]
    have : 𝟙 Z = biprod.inr ≫ (biprod.snd ≫ biprod.inr : Y ⊞ Z ⟶ Y ⊞ Z) ≫ biprod.snd := by simp
    rw [this, h2]; simp
  · left
    rw [← hb] at h1
    have h0 : (e.hom ≫ (biprod.fst ≫ biprod.inl) ≫ e.inv) = 0 := zero_of_epi_comp _ hba0
    have h2 : (biprod.fst ≫ biprod.inl : Y ⊞ Z ⟶ Y ⊞ Z) = 0 := by
      have := congrArg (fun m => e.inv ≫ m ≫ e.hom) h0
      simpa using this
    rw [IsZero.iff_id_eq_zero]
    have : 𝟙 Y = biprod.inl ≫ (biprod.fst ≫ biprod.inl : Y ⊞ Z ⟶ Y ⊞ Z) ≫ biprod.fst := by simp
    rw [this, h2]; simp

/-- Krull–Schmidt [Derksen–Weyman, Theorem 1.7.4], cited on p. 4 and used in the proof of
Corollary C (p. 15), in the form that proof needs (the exchange step of Krull–Remak–Schmidt–Azumaya).
If `V ⊞ V' ≅ ⨁ N` for a finite family `N` of nonzero objects with local endomorphism rings, and `V`
is indecomposable, then `V ≅ N i` for some `i`. Cited result, not proved in the source. -/
theorem krullSchmidt_summand {C : Type*} [Category C] [Abelian C] [HasFiniteBiproducts C]
    [HasBinaryBiproducts C] {n : ℕ} (N : Fin n → C)
    (hN : ∀ i, ¬ IsZero (N i) ∧ ∀ g : N i ⟶ N i, IsIso g ∨ IsIso (𝟙 (N i) - g))
    (V V' : C) (hV : Indecomposable V) (h : Nonempty (V ⊞ V' ≅ ⨁ N)) :
    ∃ i, Nonempty (V ≅ N i) := by
  sorry

end P2411_19319
