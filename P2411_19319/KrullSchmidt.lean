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

private theorem ks_ideal_iso {C : Type*} [Category C] [Preadditive C]
    (I : ∀ {X Y : C}, (X ⟶ Y) → Prop)
    (hleft : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), I g → I (f ≫ g))
    (hright : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), I f → I (f ≫ g))
    {Z Z' : C} (e : Z ≅ Z')
    (h : ∀ x : Z' ⟶ Z', I x → IsIso (𝟙 Z' - x)) :
    ∀ x : Z ⟶ Z, I x → IsIso (𝟙 Z - x) := by
  intro x hx
  have h1 := h (e.inv ≫ x ≫ e.hom) (hleft _ _ (hright _ _ hx))
  have h2 : 𝟙 Z - x = e.hom ≫ (𝟙 Z' - (e.inv ≫ x ≫ e.hom)) ≫ e.inv := by
    simp [Preadditive.comp_sub, Preadditive.sub_comp]
  rw [h2]
  infer_instance

private theorem ks_schur {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    {X₁ X₂ : C} (f₁₁ : X₁ ⟶ X₁) (f₁₂ : X₁ ⟶ X₂) (f₂₁ : X₂ ⟶ X₁) (f₂₂ : X₂ ⟶ X₂)
    [IsIso f₁₁] (h : IsIso (f₂₂ - f₂₁ ≫ inv f₁₁ ≫ f₁₂)) :
    IsIso (Biprod.ofComponents f₁₁ f₁₂ f₂₁ f₂₂) := by
  let L := Biprod.unipotentLower (-f₂₁ ≫ inv f₁₁)
  let R := Biprod.unipotentUpper (-inv f₁₁ ≫ f₁₂)
  have w : L.hom ≫ Biprod.ofComponents f₁₁ f₁₂ f₂₁ f₂₂ ≫ R.hom =
      biprod.map f₁₁ (f₂₂ - f₂₁ ≫ inv f₁₁ ≫ f₁₂) := by
    ext <;> simp [L, R]; abel
  have hm : IsIso (biprod.map f₁₁ (f₂₂ - f₂₁ ≫ inv f₁₁ ≫ f₁₂)) :=
    inferInstanceAs (IsIso (biprod.mapIso (asIso f₁₁) (asIso (f₂₂ - f₂₁ ≫ inv f₁₁ ≫ f₁₂))).hom)
  have : Biprod.ofComponents f₁₁ f₁₂ f₂₁ f₂₂ =
      L.inv ≫ (L.hom ≫ Biprod.ofComponents f₁₁ f₁₂ f₂₁ f₂₂ ≫ R.hom) ≫ R.inv := by simp
  rw [this, w]
  infer_instance

private theorem ks_binary {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    (I : ∀ {X Y : C}, (X ⟶ Y) → Prop)
    (hadd : ∀ {X Y : C} (f g : X ⟶ Y), I f → I g → I (f + g))
    (hleft : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), I g → I (f ≫ g))
    (hright : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), I f → I (f ≫ g))
    (X Y : C) (hX : ∀ x : X ⟶ X, I x → IsIso (𝟙 X - x))
    (hY : ∀ y : Y ⟶ Y, I y → IsIso (𝟙 Y - y)) :
    ∀ g : X ⊞ Y ⟶ X ⊞ Y, I g → IsIso (𝟙 (X ⊞ Y) - g) := by
  intro g hg
  have ha : I (biprod.inl ≫ g ≫ biprod.fst) := hleft _ _ (hright _ _ hg)
  have hc : I (biprod.inr ≫ g ≫ biprod.fst) := hleft _ _ (hright _ _ hg)
  have hd : I (biprod.inr ≫ g ≫ biprod.snd) := hleft _ _ (hright _ _ hg)
  set f : X ⊞ Y ⟶ X ⊞ Y := 𝟙 (X ⊞ Y) - g with hf
  have e11 : biprod.inl ≫ f ≫ biprod.fst = 𝟙 X - biprod.inl ≫ g ≫ biprod.fst := by
    simp [hf, Preadditive.comp_sub, Preadditive.sub_comp]
  have e12 : biprod.inl ≫ f ≫ biprod.snd = - (biprod.inl ≫ g ≫ biprod.snd) := by
    simp [hf, Preadditive.comp_sub, Preadditive.sub_comp]
  have e21 : biprod.inr ≫ f ≫ biprod.fst = - (biprod.inr ≫ g ≫ biprod.fst) := by
    simp [hf, Preadditive.comp_sub, Preadditive.sub_comp]
  have e22 : biprod.inr ≫ f ≫ biprod.snd = 𝟙 Y - biprod.inr ≫ g ≫ biprod.snd := by
    simp [hf, Preadditive.comp_sub, Preadditive.sub_comp]
  have h11 : IsIso (biprod.inl ≫ f ≫ biprod.fst) := by
    rw [e11]; exact hX _ ha
  have hschur : (biprod.inr ≫ f ≫ biprod.snd) - (biprod.inr ≫ f ≫ biprod.fst) ≫
      inv (biprod.inl ≫ f ≫ biprod.fst) ≫ (biprod.inl ≫ f ≫ biprod.snd) =
      𝟙 Y - (biprod.inr ≫ g ≫ biprod.snd +
      (biprod.inr ≫ g ≫ biprod.fst) ≫ inv (biprod.inl ≫ f ≫ biprod.fst) ≫
        (biprod.inl ≫ g ≫ biprod.snd)) := by
    rw [e12, e21, e22]
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, sub_neg_eq_add]
    abel
  have hI : I (biprod.inr ≫ g ≫ biprod.snd +
      (biprod.inr ≫ g ≫ biprod.fst) ≫ inv (biprod.inl ≫ f ≫ biprod.fst) ≫
        (biprod.inl ≫ g ≫ biprod.snd)) :=
    hadd _ _ hd (hright _ _ hc)
  have key := ks_schur (biprod.inl ≫ f ≫ biprod.fst) (biprod.inl ≫ f ≫ biprod.snd)
    (biprod.inr ≫ f ≫ biprod.fst) (biprod.inr ≫ f ≫ biprod.snd)
    (by rw [hschur]; exact hY _ hI)
  show IsIso f
  rw [← Biprod.ofComponents_eq f]
  exact key

private theorem ks_option_iso {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    [HasBinaryBiproducts C] {α : Type} [Fintype α] (M : Option α → C) :
    Nonempty (M none ⊞ ⨁ (fun a => M (some a)) ≅ ⨁ M) := by
  classical
  let u : ⨁ (fun a => M (some a)) ⟶ ⨁ M := biproduct.desc fun a => biproduct.ι M (some a)
  let v : ⨁ M ⟶ ⨁ (fun a => M (some a)) := biproduct.lift fun a => biproduct.π M (some a)
  have hv1 : ∀ k, biproduct.ι M (some k) ≫ v = biproduct.ι (fun a => M (some a)) k := by
    intro k
    refine biproduct.hom_ext _ _ fun a => ?_
    simp [v, biproduct.ι_π]
  have hv0 : biproduct.ι M none ≫ v = 0 := by
    refine biproduct.hom_ext _ _ fun a => ?_
    simp [v, biproduct.ι_π]
  have hu1 : ∀ k, biproduct.ι (fun a => M (some a)) k ≫ u = biproduct.ι M (some k) := by
    intro k
    simp [u]
  have hu0 : u ≫ biproduct.π M none = 0 := by
    refine biproduct.hom_ext' _ _ fun a => ?_
    simp [u, biproduct.ι_π]
  have huv : u ≫ v = 𝟙 _ := by
    refine biproduct.hom_ext' _ _ fun a => ?_
    rw [← Category.assoc, hu1, hv1, Category.comp_id]
  refine ⟨{ hom := biprod.desc (biproduct.ι M none) u
            inv := biprod.lift (biproduct.π M none) v
            hom_inv_id := ?_
            inv_hom_id := ?_ }⟩
  · refine biprod.hom_ext' _ _ ?_ ?_
    · refine biprod.hom_ext _ _ ?_ ?_
      · simp
      · simp [hv0]
    · refine biprod.hom_ext _ _ ?_ ?_
      · simp [hu0]
      · simp [huv]
  · rw [biprod.lift_desc]
    have h0 : biproduct.ι M none ≫ (biproduct.π M none ≫ biproduct.ι M none + v ≫ u) =
        biproduct.ι M none := by
      rw [Preadditive.comp_add, ← Category.assoc, biproduct.ι_π_self, Category.id_comp,
        ← Category.assoc, hv0, zero_comp, add_zero]
    have h1 : ∀ k, biproduct.ι M (some k) ≫ (biproduct.π M none ≫ biproduct.ι M none + v ≫ u) =
        biproduct.ι M (some k) := by
      intro k
      rw [Preadditive.comp_add, ← Category.assoc, biproduct.ι_π_ne M (by simp), zero_comp,
        zero_add, ← Category.assoc, hv1, hu1]
    refine biproduct.hom_ext' _ _ fun k => ?_
    rcases k with _ | k
    · rw [h0, Category.comp_id]
    · rw [h1, Category.comp_id]

private theorem ks_main {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    (I : ∀ {X Y : C}, (X ⟶ Y) → Prop)
    (hadd : ∀ {X Y : C} (f g : X ⟶ Y), I f → I g → I (f + g))
    (hleft : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), I g → I (f ≫ g))
    (hright : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), I f → I (f ≫ g)) (α : Type) [Fintype α] :
    ∀ (M : α → C), (∀ i (x : M i ⟶ M i), I x → IsIso (𝟙 (M i) - x)) →
      ∀ x : ⨁ M ⟶ ⨁ M, I x → IsIso (𝟙 (⨁ M) - x) := by
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  refine Fintype.induction_empty_option
    (P := fun α (_ : Fintype α) => ∀ (M : α → C),
      (∀ i (x : M i ⟶ M i), I x → IsIso (𝟙 (M i) - x)) →
        ∀ x : ⨁ M ⟶ ⨁ M, I x → IsIso (𝟙 (⨁ M) - x)) ?_ ?_ ?_ α
  · intro α β _ e ih M hM
    have : Finite α := Finite.of_equiv β e.symm
    exact ks_ideal_iso I hleft hright (biproduct.reindex e M).symm
      (ih (M ∘ e) (fun i => hM (e i))) 
  · intro M _ x _
    classical
    have h1 : 𝟙 (⨁ M) = 0 := by
      rw [← biproduct.total]
      simp
    have hx : x = 0 := by rw [← Category.comp_id x, h1, Limits.comp_zero]
    rw [hx, sub_zero]
    infer_instance
  · intro α _ ih M hM
    obtain ⟨e⟩ := ks_option_iso M
    exact ks_ideal_iso I hleft hright e.symm
      (ks_binary I hadd hleft hright _ _ (hM none)
        (ih (fun a => M (some a)) (fun a => hM (some a))))

private theorem ks_sum_mem {C : Type*} [Category C] [Preadditive C]
    (I : ∀ {X Y : C}, (X ⟶ Y) → Prop) (hzero : ∀ X Y : C, I (0 : X ⟶ Y))
    (hadd : ∀ {X Y : C} (f g : X ⟶ Y), I f → I g → I (f + g))
    {X Y : C} {κ : Type} (s : Finset κ) (f : κ → (X ⟶ Y)) (h : ∀ k, I (f k)) :
    I (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hzero X Y
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact hadd _ _ (h a) ih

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
  classical
  have hIg : I g := by
    have : g = ∑ i, ∑ j, biproduct.π M i ≫ (biproduct.ι M i ≫ g ≫ biproduct.π M j) ≫
        biproduct.ι M j := by
      calc g = (∑ i, biproduct.π M i ≫ biproduct.ι M i) ≫ g ≫
            (∑ j, biproduct.π M j ≫ biproduct.ι M j) := by
            rw [biproduct.total, Category.id_comp, Category.comp_id]
        _ = _ := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
          exact Finset.sum_comm
    rw [this]
    exact ks_sum_mem I hzero hadd _ _ fun i => ks_sum_mem I hzero hadd _ _ fun j =>
      hleft _ _ (hright _ _ (hg i j))
  exact ks_main I hadd hleft hright ι M hM g hIg

end P2411_19319
