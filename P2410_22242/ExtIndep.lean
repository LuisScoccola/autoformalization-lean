import P2410_22242.Higher

/-!
# 2410.22242, Section 5.3: independence of Ext from the resolution

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 19.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

theorem resolution_d_augmentation {M : PMod P k} {n : ℕ} {C : Resolution M}
    (hC : C.IsRes n) (hn : 0 < n) : C.d 0 ≫ C.ε = 0 := by
  ext r x
  have hx : ((C.d 0).app r).hom x ∈ C.kerAt 0 r := by
    rw [← hC.2.2 0 hn r]
    exact ⟨x, rfl⟩
  exact hx

theorem resolution_d_squared {M : PMod P k} {n : ℕ} {C : Resolution M}
    (hC : C.IsRes n) {j : ℕ} (hj : j + 1 < n) : C.d (j + 1) ≫ C.d j = 0 := by
  ext r x
  have hx : ((C.d (j + 1)).app r).hom x ∈ C.kerAt (j + 1) r := by
    rw [← hC.2.2 (j + 1) hj r]
    exact ⟨x, rfl⟩
  exact hx

theorem resolution_comparison {M : PMod P k} {n : ℕ} {C C' : Resolution M}
    (hC : C.IsRes n) (hC' : C'.IsRes n) :
    ∃ f : ∀ j, free k (C.I j) (C.g j) ⟶ free k (C'.I j) (C'.g j),
      f 0 ≫ C'.ε = C.ε ∧ ∀ j < n, C.d j ≫ f j = f (j + 1) ≫ C'.d j := by
  classical
  obtain ⟨f0, hf0⟩ := lemma2_4 C'.ε hC'.2.1 (C.g 0) C.ε
  have hex : ∀ m ≤ n, ∃ f : ∀ j, free k (C.I j) (C.g j) ⟶
      free k (C'.I j) (C'.g j),
      f 0 ≫ C'.ε = C.ε ∧ ∀ j < m, C.d j ≫ f j = f (j + 1) ≫ C'.d j := by
    intro m
    induction m with
    | zero =>
      intro _
      let f : ∀ j, free k (C.I j) (C.g j) ⟶ free k (C'.I j) (C'.g j)
        | 0 => f0
        | _ + 1 => 0
      exact ⟨f, hf0, by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨f, hf0, hf⟩ := ih (by omega)
      have hmem : ∀ r x, ((C.d m ≫ f m).app r).hom x ∈ C'.kerAt m r := by
        intro r x
        cases m with
        | zero =>
          change (C'.ε.app r).hom (((C.d 0 ≫ f 0).app r).hom x) = 0
          have he : (C.d 0 ≫ f 0) ≫ C'.ε = 0 := by
            rw [Category.assoc, hf0]
            exact resolution_d_augmentation hC (by omega)
          exact congrArg (fun u => (u.app r).hom x) he
        | succ j =>
          change ((C'.d j).app r).hom (((C.d (j + 1) ≫ f (j + 1)).app r).hom x) = 0
          have he : (C.d (j + 1) ≫ f (j + 1)) ≫ C'.d j = 0 := by
            rw [Category.assoc, ← hf j (by omega), ← Category.assoc,
              resolution_d_squared hC (by omega), zero_comp]
          exact congrArg (fun u => (u.app r).hom x) he
      obtain ⟨v, hv⟩ := lift_through_cover (hC'.2.2 m (by omega)) (C.d m ≫ f m) hmem
      refine ⟨Function.update f (m + 1) v, ?_, ?_⟩
      · simpa using hf0
      · intro j hj
        by_cases he : j = m
        · subst j
          simpa using hv.symm
        · have hjm : j < m := by omega
          simpa [Function.update_of_ne (show j ≠ m + 1 by omega),
            Function.update_of_ne (show j + 1 ≠ m + 1 by omega)] using hf j hjm
  exact hex n le_rfl

theorem resolution_homotopy {M : PMod P k} {n : ℕ} {C : Resolution M}
    (hC : C.IsRes n) (hn : 0 < n)
    (t : ∀ j, free k (C.I j) (C.g j) ⟶ free k (C.I j) (C.g j))
    (ht0 : t 0 ≫ C.ε = C.ε)
    (ht : ∀ j < n, C.d j ≫ t j = t (j + 1) ≫ C.d j) :
    ∃ h : ∀ j, free k (C.I j) (C.g j) ⟶ free k (C.I (j + 1)) (C.g (j + 1)),
      h 0 ≫ C.d 0 = t 0 - 𝟙 _ ∧
      ∀ j, j + 1 < n → h (j + 1) ≫ C.d (j + 1) =
        t (j + 1) - 𝟙 _ - C.d j ≫ h j := by
  classical
  have hmem0 : ∀ r x, (((t 0 - 𝟙 _)).app r).hom x ∈ C.kerAt 0 r := by
    intro r x
    change (C.ε.app r).hom (((t 0 - 𝟙 _).app r).hom x) = 0
    have he : (t 0 - 𝟙 _) ≫ C.ε = 0 := by
      simp [Preadditive.sub_comp, ht0]
    exact congrArg (fun u => (u.app r).hom x) he
  obtain ⟨h0, hh0⟩ := lift_through_cover (hC.2.2 0 hn) (t 0 - 𝟙 _) hmem0
  have hex : ∀ m ≤ n, ∃ h : ∀ j, free k (C.I j) (C.g j) ⟶
      free k (C.I (j + 1)) (C.g (j + 1)),
      h 0 ≫ C.d 0 = t 0 - 𝟙 _ ∧
      ∀ j, j + 1 < m → h (j + 1) ≫ C.d (j + 1) =
        t (j + 1) - 𝟙 _ - C.d j ≫ h j := by
    intro m
    induction m with
    | zero =>
      intro _
      let h : ∀ j, free k (C.I j) (C.g j) ⟶
          free k (C.I (j + 1)) (C.g (j + 1))
        | 0 => h0
        | _ + 1 => 0
      exact ⟨h, hh0, by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨h, hh0, hh⟩ := ih (by omega)
      cases m with
      | zero => exact ⟨h, hh0, by omega⟩
      | succ j =>
        have he : (t (j + 1) - 𝟙 _ - C.d j ≫ h j) ≫ C.d j = 0 := by
          rw [Preadditive.sub_comp, Preadditive.sub_comp, Category.id_comp,
            ← ht j (by omega), Category.assoc]
          cases j with
          | zero => rw [hh0, Preadditive.comp_sub, Category.comp_id]; abel
          | succ l =>
            rw [hh l (by omega), Preadditive.comp_sub, Preadditive.comp_sub,
              Category.comp_id, ← Category.assoc, resolution_d_squared hC (by omega),
              zero_comp]
            abel
        have hmem : ∀ r x, ((t (j + 1) - 𝟙 _ - C.d j ≫ h j).app r).hom x ∈
            C.kerAt (j + 1) r := by
          intro r x
          exact congrArg (fun u => (u.app r).hom x) he
        obtain ⟨v, hv⟩ := lift_through_cover (hC.2.2 (j + 1) (by omega))
          (t (j + 1) - 𝟙 _ - C.d j ≫ h j) hmem
        refine ⟨Function.update h (j + 1) v, ?_, ?_⟩
        · simpa using hh0
        · intro l hl
          by_cases heq : l = j
          · subst l
            simpa using hv
          · have hlj : l + 1 < j + 1 := by omega
            simpa [Function.update_of_ne (show l ≠ j + 1 by omega),
              Function.update_of_ne (show l + 1 ≠ j + 1 by omega)] using hh l hlj
  exact hex n le_rfl

theorem resolution_homotopy_coboundary {M : PMod P k} {n : ℕ} {C : Resolution M}
    (hC : C.IsRes n) {i : ℕ} (hi : i + 1 < n)
    (t : ∀ j, free k (C.I j) (C.g j) ⟶ free k (C.I j) (C.g j))
    (ht0 : t 0 ≫ C.ε = C.ε)
    (ht : ∀ j < n, C.d j ≫ t j = t (j + 1) ≫ C.d j)
    {N : PMod P k} (φ : free k (C.I (i + 1)) (C.g (i + 1)) ⟶ N)
    (hφ : C.d (i + 1) ≫ φ = 0) :
    ∃ ψ : free k (C.I i) (C.g i) ⟶ N, t (i + 1) ≫ φ - φ = C.d i ≫ ψ := by
  obtain ⟨h, _, hh⟩ := resolution_homotopy hC (by omega) t ht0 ht
  refine ⟨h i ≫ φ, ?_⟩
  have he := congrArg (fun u => u ≫ φ) (hh i hi)
  simp only [Category.assoc, hφ, comp_zero, Preadditive.sub_comp, Category.id_comp] at he
  exact sub_eq_zero.mp he.symm

theorem quotient_equiv_of_inverse_mod {A B : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (p : Submodule k A) (q : Submodule k B)
    (f : A →ₗ[k] B) (g : B →ₗ[k] A)
    (hf : ∀ x ∈ p, f x ∈ q) (hg : ∀ y ∈ q, g y ∈ p)
    (hgf : ∀ x, g (f x) - x ∈ p) (hfg : ∀ y, f (g y) - y ∈ q) :
    Nonempty ((A ⧸ p) ≃ₗ[k] (B ⧸ q)) := by
  let F : (A ⧸ p) →ₗ[k] (B ⧸ q) := p.mapQ q f hf
  let G : (B ⧸ q) →ₗ[k] (A ⧸ p) := q.mapQ p g hg
  have hGF : ∀ x, G (F x) = x := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      change p.mkQ (g (f x)) = p.mkQ x
      exact (Submodule.Quotient.eq p).mpr (hgf x)
  have hFG : ∀ y, F (G y) = y := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
      change q.mkQ (f (g y)) = q.mkQ y
      exact (Submodule.Quotient.eq q).mpr (hfg y)
  exact ⟨{ F with invFun := G, left_inv := hGF, right_inv := hFG }⟩

/-- Section 5.3 (p. 19). The isomorphism type of `Ext^i(M, N)` does not depend on the projective
resolution. Source: cited, [44]. -/
theorem ext_indep {M : PMod P k} {n : ℕ} {C C' : Resolution M} (hC : C.IsRes n)
    (hC' : C'.IsRes n) (N : PMod P k) {i : ℕ} (hi : i < n) :
    C.extDim N i = C'.extDim N i := by
  cases i with
  | zero => exact ext_indep_zero hC hC' (by omega) N
  | succ i =>
    obtain ⟨f, hf0, hf⟩ := resolution_comparison hC hC'
    obtain ⟨g, hg0, hg⟩ := resolution_comparison hC' hC
    let K := LinearMap.ker (C.cobdry N (i + 1))
    let K' := LinearMap.ker (C'.cobdry N (i + 1))
    let B := (LinearMap.range (C.cobdry N i)).comap K.subtype
    let B' := (LinearMap.range (C'.cobdry N i)).comap K'.subtype
    let F : K' →ₗ[k] K :=
      { toFun := fun φ => ⟨f (i + 1) ≫ φ.1, by
          change C.d (i + 1) ≫ (f (i + 1) ≫ φ.1) = 0
          rw [← Category.assoc, hf (i + 1) hi, Category.assoc]
          have hφ : C'.d (i + 1) ≫ φ.1 = 0 := φ.2
          rw [hφ, comp_zero]⟩
        map_add' := fun φ ψ => by
          apply Subtype.ext
          change f (i + 1) ≫ (φ.1 + ψ.1) = f (i + 1) ≫ φ.1 + f (i + 1) ≫ ψ.1
          simp only [Preadditive.comp_add]
        map_smul' := fun a φ => by
          apply Subtype.ext
          change f (i + 1) ≫ (a • φ.1) = a • (f (i + 1) ≫ φ.1)
          simp only [Linear.comp_smul] }
    let G : K →ₗ[k] K' :=
      { toFun := fun φ => ⟨g (i + 1) ≫ φ.1, by
          change C'.d (i + 1) ≫ (g (i + 1) ≫ φ.1) = 0
          rw [← Category.assoc, hg (i + 1) hi, Category.assoc]
          have hφ : C.d (i + 1) ≫ φ.1 = 0 := φ.2
          rw [hφ, comp_zero]⟩
        map_add' := fun φ ψ => by
          apply Subtype.ext
          change g (i + 1) ≫ (φ.1 + ψ.1) = g (i + 1) ≫ φ.1 + g (i + 1) ≫ ψ.1
          simp only [Preadditive.comp_add]
        map_smul' := fun a φ => by
          apply Subtype.ext
          change g (i + 1) ≫ (a • φ.1) = a • (g (i + 1) ≫ φ.1)
          simp only [Linear.comp_smul] }
    have hF : ∀ φ ∈ B', F φ ∈ B := by
      intro φ hφ
      obtain ⟨ψ, hψ⟩ := hφ
      change C'.d i ≫ ψ = φ.1 at hψ
      refine ⟨f i ≫ ψ, ?_⟩
      change C.d i ≫ (f i ≫ ψ) = f (i + 1) ≫ φ.1
      rw [← Category.assoc, hf i (by omega), Category.assoc, hψ]
    have hG : ∀ φ ∈ B, G φ ∈ B' := by
      intro φ hφ
      obtain ⟨ψ, hψ⟩ := hφ
      change C.d i ≫ ψ = φ.1 at hψ
      refine ⟨g i ≫ ψ, ?_⟩
      change C'.d i ≫ (g i ≫ ψ) = g (i + 1) ≫ φ.1
      rw [← Category.assoc, hg i (by omega), Category.assoc, hψ]
    have ht0 : (f 0 ≫ g 0) ≫ C.ε = C.ε := by
      rw [Category.assoc, hg0, hf0]
    have ht : ∀ j < n, C.d j ≫ (f j ≫ g j) =
        (f (j + 1) ≫ g (j + 1)) ≫ C.d j := by
      intro j hj
      rw [← Category.assoc, hf j hj, Category.assoc, hg j hj, ← Category.assoc]
    have ht0' : (g 0 ≫ f 0) ≫ C'.ε = C'.ε := by
      rw [Category.assoc, hf0, hg0]
    have ht' : ∀ j < n, C'.d j ≫ (g j ≫ f j) =
        (g (j + 1) ≫ f (j + 1)) ≫ C'.d j := by
      intro j hj
      rw [← Category.assoc, hg j hj, Category.assoc, hf j hj, ← Category.assoc]
    have hFG : ∀ φ, F (G φ) - φ ∈ B := by
      intro φ
      obtain ⟨ψ, hψ⟩ := resolution_homotopy_coboundary hC hi
        (fun j => f j ≫ g j) ht0 ht φ.1 φ.2
      refine ⟨ψ, ?_⟩
      change C.d i ≫ ψ = f (i + 1) ≫ (g (i + 1) ≫ φ.1) - φ.1
      simpa only [Category.assoc] using hψ.symm
    have hGF : ∀ φ, G (F φ) - φ ∈ B' := by
      intro φ
      obtain ⟨ψ, hψ⟩ := resolution_homotopy_coboundary hC' hi
        (fun j => g j ≫ f j) ht0' ht' φ.1 φ.2
      refine ⟨ψ, ?_⟩
      change C'.d i ≫ ψ = g (i + 1) ≫ (f (i + 1) ≫ φ.1) - φ.1
      simpa only [Category.assoc] using hψ.symm
    obtain ⟨e⟩ := quotient_equiv_of_inverse_mod B B' G F hG hF hFG hGF
    exact e.finrank_eq

end P2410_22242
