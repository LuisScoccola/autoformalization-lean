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

theorem ks_iso_one_sub_comp {C : Type*} [Category C] [Preadditive C] {X Y : C} (a : X ⟶ Y)
    (b : Y ⟶ X) (h : IsIso (𝟙 Y - b ≫ a)) : IsIso (𝟙 X - a ≫ b) := by
  obtain ⟨w, h1, h2⟩ : ∃ w : Y ⟶ Y, (𝟙 Y - b ≫ a) ≫ w = 𝟙 Y ∧ w ≫ (𝟙 Y - b ≫ a) = 𝟙 Y :=
    ⟨inv _, IsIso.hom_inv_id _, IsIso.inv_hom_id _⟩
  have k1 : a ≫ b = a ≫ w ≫ b - a ≫ b ≫ a ≫ w ≫ b := by
    have := congrArg (fun t => a ≫ t ≫ b) h1
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
      Category.id_comp] at this
    exact this.symm
  have k2 : a ≫ b = a ≫ w ≫ b - a ≫ w ≫ b ≫ a ≫ b := by
    have := congrArg (fun t => a ≫ t ≫ b) h2
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
      Category.id_comp] at this
    exact this.symm
  refine ⟨⟨𝟙 X + a ≫ w ≫ b, ?_, ?_⟩⟩
  · simp only [Preadditive.sub_comp, Preadditive.comp_add, Category.assoc, Category.id_comp,
      Category.comp_id]
    rw [k1]
    abel
  · have key : (𝟙 X + a ≫ w ≫ b) ≫ (𝟙 X - a ≫ b) =
        𝟙 X - (a ≫ b - (a ≫ w ≫ b - a ≫ w ≫ b ≫ a ≫ b)) := by
      simp only [Preadditive.add_comp, Preadditive.comp_sub, Category.assoc, Category.id_comp,
        Category.comp_id]
      abel
    rw [key, ← k2]
    simp

theorem ks_iso_of_comp_iso {C : Type*} [Category C] [Abelian C] [HasBinaryBiproducts C]
    {V N : C} (hV : Indecomposable V) (hN : ¬ IsZero N) (a : V ⟶ N) (b : N ⟶ V)
    (h : IsIso (b ≫ a)) : Nonempty (V ≅ N) := by
  obtain ⟨r, hr⟩ : ∃ r : V ⟶ N, b ≫ r = 𝟙 N :=
    ⟨a ≫ inv (b ≫ a), by rw [← Category.assoc]; exact IsIso.hom_inv_id _⟩
  have : IsSplitMono b := IsSplitMono.mk' ⟨r, hr⟩
  have hb := isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel b)
  have iso : V ≅ N ⊞ cokernel b := biprod.uniqueUpToIso N (cokernel b) hb
  rcases hV.2 N (cokernel b) iso with h0 | h0
  · exact absurd h0 hN
  · have : Epi b := Preadditive.epi_of_isZero_cokernel b h0
    have : IsIso b := isIso_of_mono_of_epi b
    exact ⟨(asIso b).symm⟩

theorem ks_induct {C : Type*} [Category C] [Abelian C] [HasBinaryBiproducts C] {V : C}
    (hV : Indecomposable V) : ∀ (n : ℕ) (N : Fin n → C),
    (∀ i, ¬ IsZero (N i) ∧ ∀ g : N i ⟶ N i, IsIso g ∨ IsIso (𝟙 (N i) - g)) →
    ∀ (a : ∀ i, V ⟶ N i) (b : ∀ i, N i ⟶ V), ∑ i, a i ≫ b i = 𝟙 V → ∃ i, Nonempty (V ≅ N i)
  | 0, N, hN, a, b, hs => by
    exfalso
    apply hV.1
    rw [IsZero.iff_id_eq_zero, ← hs]
    simp
  | n + 1, N, hN, a, b, hs => by
    rw [Fin.sum_univ_succ] at hs
    rcases (hN 0).2 (b 0 ≫ a 0) with h | h
    · exact ⟨0, ks_iso_of_comp_iso hV (hN 0).1 (a 0) (b 0) h⟩
    · have hu : IsIso (𝟙 V - a 0 ≫ b 0) := ks_iso_one_sub_comp (a 0) (b 0) h
      have hsum : 𝟙 V - a 0 ≫ b 0 = ∑ i : Fin n, a i.succ ≫ b i.succ :=
        (eq_sub_of_add_eq' hs).symm
      have hs' : ∑ i : Fin n, (inv (𝟙 V - a 0 ≫ b 0) ≫ a i.succ) ≫ b i.succ = 𝟙 V := by
        have : ∑ i : Fin n, (inv (𝟙 V - a 0 ≫ b 0) ≫ a i.succ) ≫ b i.succ =
            inv (𝟙 V - a 0 ≫ b 0) ≫ ∑ i : Fin n, a i.succ ≫ b i.succ := by
          simp only [Category.assoc, Preadditive.comp_sum]
        rw [this, ← hsum]
        exact IsIso.inv_hom_id _
      obtain ⟨i, hi⟩ := ks_induct hV n (fun i => N i.succ) (fun i => hN i.succ)
        (fun i => inv (𝟙 V - a 0 ≫ b 0) ≫ a i.succ) (fun i => b i.succ) hs'
      exact ⟨i.succ, hi⟩

/-- Krull–Schmidt [Derksen–Weyman, Theorem 1.7.4], cited on p. 4 and used in the proof of
Corollary C (p. 15), in the form that proof needs (the exchange step of Krull–Remak–Schmidt–Azumaya).
If `V ⊞ V' ≅ ⨁ N` for a finite family `N` of nonzero objects with local endomorphism rings, and `V`
is indecomposable, then `V ≅ N i` for some `i`. Cited result, not proved in the source. -/
theorem krullSchmidt_summand {C : Type*} [Category C] [Abelian C] [HasFiniteBiproducts C]
    [HasBinaryBiproducts C] {n : ℕ} (N : Fin n → C)
    (hN : ∀ i, ¬ IsZero (N i) ∧ ∀ g : N i ⟶ N i, IsIso g ∨ IsIso (𝟙 (N i) - g))
    (V V' : C) (hV : Indecomposable V) (h : Nonempty (V ⊞ V' ≅ ⨁ N)) :
    ∃ i, Nonempty (V ≅ N i) := by
  obtain ⟨e⟩ := h
  have hs : ∑ i, (biprod.inl ≫ e.hom ≫ biproduct.π N i) ≫
      (biproduct.ι N i ≫ e.inv ≫ biprod.fst) = 𝟙 V := by
    have : ∑ i, (biprod.inl ≫ e.hom ≫ biproduct.π N i) ≫
        (biproduct.ι N i ≫ e.inv ≫ biprod.fst) =
        biprod.inl ≫ e.hom ≫ (∑ i, biproduct.π N i ≫ biproduct.ι N i) ≫ e.inv ≫ biprod.fst := by
      simp only [Category.assoc, Preadditive.sum_comp, Preadditive.comp_sum]
    rw [this, biproduct.total, Category.id_comp, e.hom_inv_id_assoc]
    simp
  exact ks_induct hV n N hN (fun i => biprod.inl ≫ e.hom ≫ biproduct.π N i)
    (fun i => biproduct.ι N i ≫ e.inv ≫ biprod.fst) hs

/-- Not in the source. Used for the corrected proof of `theorem4_6_local` (Theorem 4.6, p. 13).
Let `I` be an ideal of morphisms of `C`. Assume that `𝟙 - x` is invertible for each
endomorphism `x` in `I` of each summand `M i`. Then `𝟙 - g` is invertible for each endomorphism
`g` of `⨁ M` whose blocks are in `I`. Proof: Schur complement and induction on `ι`. -/
theorem isIso_one_sub_of_ideal {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    (I : ∀ {X Y : C}, (X ⟶ Y) → Prop) (hzero : ∀ X Y : C, I (0 : X ⟶ Y))
    (hadd : ∀ {X Y : C} (f g : X ⟶ Y), I f → I g → I (f + g))
    (hleft : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), I g → I (f ≫ g))
    (hright : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), I f → I (f ≫ g))
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → C)
    (hM : ∀ i (x : M i ⟶ M i), I x → IsIso (𝟙 (M i) - x)) (g : ⨁ M ⟶ ⨁ M)
    (hg : ∀ i j, I (biproduct.ι M i ≫ g ≫ biproduct.π M j)) : IsIso (𝟙 (⨁ M) - g) := by
  sorry

end P2411_19319
