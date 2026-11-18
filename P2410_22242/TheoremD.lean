import P2410_22242.GpGraphs
import P2410_22242.PosetCohom

/-!
# 2410.22242, Section 5.3: Theorem D

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 19–20.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

theorem theoremD_1_degree_two :
    Resolvable (k4.H0 (ZMod 2)) 2 ∧ Resolvable (k4.H0 ℚ) 2 ∧
      betti (k4.H0 (ZMod 2)) 2 ≠ betti (k4.H0 ℚ) 2 := by
  classical
  letI : SmallCategory B3 := Preorder.smallCategory B3
  obtain ⟨_, _, hb2, _⟩ := lemma5_5_corrected (ZMod 2)
  obtain ⟨_, _, hbQ, _⟩ := lemma5_5_corrected ℚ
  refine ⟨resolvable_of_finite _ (h0_finite k4 (ZMod 2)) 2,
    resolvable_of_finite _ (h0_finite k4 ℚ) 2, ?_⟩
  intro heq
  have hh := congrFun heq (b3 true true true)
  rw [hb2, hbQ] at hh
  norm_num [delta, b3, ZMod.ringChar_zmod_n] at hh
  have hs : (b3 true true true : B3) = b3 true true true := rfl
  have hd : delta (b3 true true true) (b3 true true true) = 1 := by
    exact if_pos hs
  change delta (b3 true true true) (b3 true true true) = 0 at hh
  rw [hd] at hh
  exact Nat.one_ne_zero hh

/-- Theorem D (p. 19), first claim. For every `j ≥ 2` there is a finite poset and a finite filtered
graph whose `j`th Betti table of `H₀` depends on the characteristic of the field.
**Gap (error).** The source proof is for `j ≥ 3` and uses `G_p` for the maximum `p`; then
`S_p = P_p` is projective and `β_j^{S_p} = 0`. The proof works with `G_q` for the minimum `q`, by
`theorem5_8` at `(y, x) = (q, p)`. The case `j = 2` uses `lemma5_5_corrected`, since Lemma 5.5 is
false (`lemma5_5_counterexample`). Results used: Lemma 5.6, Lemma 5.7, Theorem 5.8,
`exists_poset_cohom`, `betti_biprod`, `betti_proj`, `resolvable_of_finite`, Lemma 5.5. -/
theorem theoremD_1 (j : ℕ) (hj : 2 ≤ j) :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Fintype P) (G : FGraph P),
      Resolvable (G.H0 (ZMod 2)) j ∧ Resolvable (G.H0 ℚ) j ∧
        betti (G.H0 (ZMod 2)) j ≠ betti (G.H0 ℚ) j := by
  classical
  by_cases hj2 : j = 2
  · subst j
    exact ⟨B3, inferInstance, inferInstance, k4, theoremD_1_degree_two⟩
  · obtain ⟨Q, hQ, hF, hN, hcoh⟩ := exists_poset_cohom (j - 2) (by omega)
    letI := hQ
    letI := hF
    letI := hN
    let P := WithBot (WithTop Q)
    let y : P := ⊥
    let x : P := ((⊤ : WithTop Q) : WithBot (WithTop Q))
    obtain ⟨e⟩ := bounded_interval_iso Q
    have hI : ∃ z : P, y < z ∧ z < x :=
      ⟨(e (Classical.arbitrary Q)).1, (e (Classical.arbitrary Q)).2⟩
    have hyx : y < x := WithBot.bot_lt_coe _
    refine ⟨P, inferInstance, inferInstance, Gp y,
      resolvable_of_finite _ (h0_finite (Gp y) (ZMod 2)) j,
      resolvable_of_finite _ (h0_finite (Gp y) ℚ) j, ?_⟩
    intro heq
    apply hcoh
    have hh := congrFun heq x
    rw [Gp_betti (ZMod 2) y (by omega), Gp_betti ℚ y (by omega)] at hh
    rw [betti_simple_interval (ZMod 2) hyx hI hj,
      betti_simple_interval ℚ hyx hI hj] at hh
    exact (redCohomDim_orderIso (ZMod 2) Q e (j - 2)).trans
      (hh.trans (redCohomDim_orderIso ℚ Q e (j - 2)).symm)

theorem finite_kernel_cover_transfer {P : Type} [PartialOrder P] {k : Type} [Field k]
    {X : PMod P k} {I J K : Type} [Finite J] [Finite K]
    {g : I → P} {h : J → P} {q : K → P}
    {f : free k I g ⟶ X} {f' : free k J h ⟶ X}
    {N : ∀ r, Submodule k (X.obj r)} (hf : Covers f N) (hf' : Covers f' N)
    (d : free k K q ⟶ free k I g)
    (hd : Covers d (fun r => LinearMap.ker (f.app r).hom)) :
    ∃ (L : Type) (_ : Finite L) (s : L → P) (c : free k L s ⟶ free k J h),
      Covers c (fun r => LinearMap.ker (f'.app r).hom) := by
  classical
  obtain ⟨l, hl⟩ := lift_through_cover hf f' (fun r x => by
    rw [← hf' r]
    exact LinearMap.mem_range_self _ x)
  obtain ⟨m, hm⟩ := lift_through_cover hf' f (fun r x => by
    rw [← hf r]
    exact LinearMap.mem_range_self _ x)
  let e : free k J h ⟶ free k J h := 𝟙 _ - l ≫ m
  let s : K ⊕ J → P := Sum.elim q h
  let v : ∀ i : K ⊕ J, (free k J h).obj (s i) :=
    Sum.rec (fun i => ((d ≫ m).app (q i)).hom (gen K q i))
      (fun i => (e.app (h i)).hom (gen J h i))
  let c : free k (K ⊕ J) s ⟶ free k J h := freeDesc _ s v
  have hcgen (i : K ⊕ J) : (c.app (s i)).hom (gen (K ⊕ J) s i) = v i :=
    freeDesc_gen _ s v i
  let a : free k K q ⟶ free k (K ⊕ J) s :=
    freeDesc _ q (fun i => gen (K ⊕ J) s (Sum.inl i))
  let b : free k J h ⟶ free k (K ⊕ J) s :=
    freeDesc _ h (fun i => gen (K ⊕ J) s (Sum.inr i))
  have ha : a ≫ c = d ≫ m := by
    apply free_hom_ext
    intro i
    change (c.app (q i)).hom ((a.app (q i)).hom (gen K q i)) = _
    have hai : (a.app (q i)).hom (gen K q i) = gen (K ⊕ J) s (Sum.inl i) :=
      freeDesc_gen _ q _ i
    rw [hai]
    exact hcgen (Sum.inl i)
  have hb : b ≫ c = e := by
    apply free_hom_ext
    intro i
    change (c.app (h i)).hom ((b.app (h i)).hom (gen J h i)) = _
    have hbi : (b.app (h i)).hom (gen J h i) = gen (K ⊕ J) s (Sum.inr i) :=
      freeDesc_gen _ h _ i
    rw [hbi]
    exact hcgen (Sum.inr i)
  have he : e ≫ f' = 0 := by
    dsimp [e]
    rw [Preadditive.sub_comp, Category.assoc, hm, hl]
    simp
  have hd0 : d ≫ f = 0 := by
    ext r x
    have hx : (d.app r).hom x ∈ LinearMap.ker (f.app r).hom := by
      exact (hd r).le (LinearMap.mem_range_self _ x)
    exact hx
  have hc : c ≫ f' = 0 := by
    apply free_hom_ext
    intro i
    cases i with
    | inl i =>
      change (f'.app (q i)).hom ((c.app (q i)).hom (gen (K ⊕ J) s (Sum.inl i))) = 0
      erw [hcgen (Sum.inl i)]
      change ((d ≫ m ≫ f').app (q i)).hom (gen K q i) = 0
      rw [hm, hd0]
      rfl
    | inr i =>
      change (f'.app (h i)).hom ((c.app (h i)).hom (gen (K ⊕ J) s (Sum.inr i))) = 0
      erw [hcgen (Sum.inr i)]
      change ((e ≫ f').app (h i)).hom (gen J h i) = 0
      rw [he]
      rfl
  refine ⟨K ⊕ J, inferInstance, s, c, fun r => ?_⟩
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hx := comp_eq_apply hc r x
    exact hx
  · intro x hx
    have hlx : (l.app r).hom x ∈ LinearMap.ker (f.app r).hom := by
      change (f.app r).hom ((l.app r).hom x) = 0
      rw [comp_eq_apply hl r x]
      exact hx
    obtain ⟨z, hz⟩ := (hd r).ge hlx
    refine ⟨(a.app r).hom z + (b.app r).hom x, ?_⟩
    rw [map_add, comp_eq_apply ha r z, comp_eq_apply hb r x]
    change (m.app r).hom ((d.app r).hom z) +
      (x - (m.app r).hom ((l.app r).hom x)) = x
    rw [hz]
    abel

open scoped TensorProduct in
theorem finite_cover_scalar_descent {P : Type} [PartialOrder P]
    {k k' : Type} [Field k] [Field k'] [Algebra k k']
    (X : PMod P k) (X' : PMod P k')
    (e : ∀ r, (k' ⊗[k] X.obj r) ≃ₗ[k'] X'.obj r)
    (he : ∀ (r s : P) (a : r ⟶ s) v,
      e s ((X.map a).hom.baseChange k' v) = (X'.map a).hom (e r v))
    {J : Type} [Finite J] (h : J → P) (f : free k' J h ⟶ X') (hf : IsSurj f) :
    ∃ (I : Type) (_ : Finite I) (g : I → P) (c : free k I g ⟶ X), IsSurj c := by
  classical
  choose S hS using fun j => TensorProduct.exists_finset
    ((e (h j)).symm ((f.app (h j)).hom (gen J h j)))
  let I := Σ j : J, ↥(S j)
  let g : I → P := fun i => h i.1
  let x : ∀ i : I, X.obj (g i) := fun i => i.2.1.2
  let c : free k I g ⟶ X := freeDesc X g x
  obtain ⟨eI, _, hnI⟩ := free_scalar_equiv_natural (k := k) (k' := k') g
  obtain ⟨c', hc'⟩ := free_scalar_morphism g eI e hnI he c
  have hcgen (i : I) : (c'.app (g i)).hom (eI (g i) (1 ⊗ₜ[k] gen I g i)) =
      e (g i) (1 ⊗ₜ[k] x i) := by
    rw [hc', LinearMap.baseChange_tmul]
    exact congrArg (fun z => e (g i) (1 ⊗ₜ[k] z)) (freeDesc_gen X g x i)
  let y : ∀ j : J, (free k' I g).obj (h j) := fun j =>
    ∑ t : ↥(S j), t.1.1 • eI (h j) (1 ⊗ₜ[k] gen I g ⟨j, t⟩)
  have hy (j : J) : (c'.app (h j)).hom (y j) = (f.app (h j)).hom (gen J h j) := by
    dsimp only [y]
    rw [map_sum]
    have hcg (t : ↥(S j)) :
        (c'.app (h j)).hom (eI (h j) (1 ⊗ₜ[k] gen I g ⟨j, t⟩)) =
          e (h j) (1 ⊗ₜ[k] x ⟨j, t⟩) := hcgen ⟨j, t⟩
    simp_rw [map_smul, hcg]
    have ht (t : ↥(S j)) : t.1.1 • e (h j) (1 ⊗ₜ[k] x ⟨j, t⟩) =
        e (h j) (t.1.1 ⊗ₜ[k] t.1.2) := by
      rw [← map_smul]
      congr 1
      change t.1.1 • (1 ⊗ₜ[k] t.1.2) = t.1.1 ⊗ₜ[k] t.1.2
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp_rw [ht]
    rw [← map_sum, Finset.sum_coe_sort (S j) (fun t => t.1 ⊗ₜ[k] t.2),
      ← hS j, LinearEquiv.apply_symm_apply]
  let lift : free k' J h ⟶ free k' I g := freeDesc _ h y
  have hlift : lift ≫ c' = f := by
    apply free_hom_ext
    intro j
    change (c'.app (h j)).hom ((lift.app (h j)).hom (gen J h j)) = _
    rw [show (lift.app (h j)).hom (gen J h j) = y j from freeDesc_gen _ h y j]
    exact hy j
  have hsurj : IsSurj c' := by
    intro r z
    obtain ⟨w, hw⟩ := hf r z
    exact ⟨(lift.app r).hom w, (comp_eq_apply hlift r w).trans hw⟩
  refine ⟨I, inferInstance, g, c, fun r => ?_⟩
  apply (Module.FaithfullyFlat.lTensor_surjective_iff_surjective k k' (c.app r).hom).mp
  change Function.Surjective ((c.app r).hom.baseChange k')
  intro z
  obtain ⟨w, hw⟩ := hsurj r (e r z)
  obtain ⟨v, rfl⟩ := (eI r).surjective w
  exact ⟨v, (e r).injective ((hc' r v).symm.trans hw)⟩

open scoped TensorProduct in
theorem finite_kernel_cover_scalar_descent {P : Type} [PartialOrder P]
    {k k' : Type} [Field k] [Field k'] [Algebra k k']
    {Y X : PMod P k} {Y' X' : PMod P k'}
    (f : Y ⟶ X) (f' : Y' ⟶ X')
    (eY : ∀ r, (k' ⊗[k] Y.obj r) ≃ₗ[k'] Y'.obj r)
    (eX : ∀ r, (k' ⊗[k] X.obj r) ≃ₗ[k'] X'.obj r)
    (hnY : ∀ (r s : P) (a : r ⟶ s) v,
      eY s ((Y.map a).hom.baseChange k' v) = (Y'.map a).hom (eY r v))
    (hf : ∀ r v, (f'.app r).hom (eY r v) = eX r ((f.app r).hom.baseChange k' v))
    {J : Type} [Finite J] (h : J → P) (d : free k' J h ⟶ Y')
    (hd : Covers d (fun r => LinearMap.ker (f'.app r).hom)) :
    ∃ (I : Type) (_ : Finite I) (g : I → P) (c : free k I g ⟶ Y),
      Covers c (fun r => LinearMap.ker (f.app r).hom) := by
  classical
  let kerMod (F : Type) [Field F] (A B : PMod P F) (u : A ⟶ B) : PMod P F :=
    { obj := fun r => ModuleCat.of F (LinearMap.ker (u.app r).hom)
      map := fun {r s} a => ModuleCat.ofHom
        { toFun := fun x => ⟨(A.map a).hom x.1, by
            change (u.app s).hom ((A.map a).hom x.1) = 0
            rw [naturality_apply, x.2, map_zero]⟩
          map_add' := fun x y => Subtype.ext (map_add (A.map a).hom x.1 y.1)
          map_smul' := fun b x => Subtype.ext (map_smul (A.map a).hom b x.1) }
      map_id := by
        intro r
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change (A.map (𝟙 r)).hom x.1 = x.1
        rw [A.map_id]
        rfl
      map_comp := by
        intro r s t a b
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change (A.map (a ≫ b)).hom x.1 = (A.map b).hom ((A.map a).hom x.1)
        rw [A.map_comp]
        rfl }
  let N := kerMod k Y X f
  let N' := kerMod k' Y' X' f'
  let eK (r : P) : LinearMap.ker ((f.app r).hom.baseChange k') ≃ₗ[k']
      LinearMap.ker (f'.app r).hom :=
    { toFun := fun x => ⟨eY r x.1, by
        rw [LinearMap.mem_ker, hf, x.2, map_zero]⟩
      invFun := fun x => ⟨(eY r).symm x.1, by
        apply (eX r).injective
        rw [map_zero, ← hf, LinearEquiv.apply_symm_apply]
        exact x.2⟩
      left_inv := fun x => Subtype.ext ((eY r).symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext ((eY r).apply_symm_apply x.1)
      map_add' := fun x y => Subtype.ext (map_add (eY r) x.1 y.1)
      map_smul' := fun a x => Subtype.ext (map_smul (eY r) a x.1) }
  let eN (r : P) : (k' ⊗[k] N.obj r) ≃ₗ[k'] N'.obj r :=
    (LinearMap.tensorKerEquiv k' k' (f.app r).hom).trans (eK r)
  have heN (r : P) (a : k') (x : N.obj r) :
      (eN r (a ⊗ₜ[k] x)).1 = eY r (a ⊗ₜ[k] x.1) := rfl
  have hnN : ∀ (r s : P) (a : r ⟶ s) v,
      eN s ((N.map a).hom.baseChange k' v) = (N'.map a).hom (eN r v) := by
    intro r s a v
    induction v using TensorProduct.inductionOn with
    | tmul b x =>
      apply Subtype.ext
      rw [LinearMap.baseChange_tmul, heN]
      change eY s (b ⊗ₜ[k] (Y.map a).hom x.1) =
        (Y'.map a).hom ((eN r (b ⊗ₜ[k] x)).1)
      rw [heN, ← LinearMap.baseChange_tmul, hnY]
    | add x y hx hy => simp only [map_add, hx, hy]
  let dN : free k' J h ⟶ N' :=
    { app := fun r => ModuleCat.ofHom
        { toFun := fun x => ⟨(d.app r).hom x, (hd r).le ⟨x, rfl⟩⟩
          map_add' := fun x y => Subtype.ext (map_add (d.app r).hom x y)
          map_smul' := fun a x => Subtype.ext (map_smul (d.app r).hom a x) }
      naturality := by
        intro r s a
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact Subtype.ext (naturality_apply d a x) }
  have hdN : IsSurj dN := by
    intro r x
    obtain ⟨y, hy⟩ := (hd r).ge x.2
    exact ⟨y, Subtype.ext hy⟩
  obtain ⟨I, hI, g, cN, hcN⟩ := finite_cover_scalar_descent N N' eN hnN h dN hdN
  let inc : N ⟶ Y :=
    { app := fun r => ModuleCat.ofHom (LinearMap.ker (f.app r).hom).subtype
      naturality := by intros; rfl }
  refine ⟨I, hI, g, cN ≫ inc, fun r => ?_⟩
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ((cN.app r).hom x).2
  · intro x hx
    obtain ⟨y, hy⟩ := hcN r ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩

open scoped TensorProduct in
theorem h0_resolvable_scalar_descent {P : Type} [PartialOrder P]
    {k k' : Type} [Field k] [Field k'] [Algebra k k'] (G : FGraph P) (n : ℕ)
    (h : Resolvable (G.H0 k') n) : Resolvable (G.H0 k) n := by
  classical
  obtain ⟨C, hfin, hsurj, hcov⟩ := h
  let W : ∀ (j : ℕ) (I : Type) (g : I → P) (X : PMod P k), (free k I g ⟶ X) → Prop :=
    fun j I g X α => ∃ (X' : PMod P k') (α' : free k' I g ⟶ X')
      (eI : ∀ r, (k' ⊗[k] (free k I g).obj r) ≃ₗ[k'] (free k' I g).obj r)
      (eX : ∀ r, (k' ⊗[k] X.obj r) ≃ₗ[k'] X'.obj r),
      (∀ (r s : P) (a : r ⟶ s) v,
        eI s (((free k I g).map a).hom.baseChange k' v) =
          ((free k' I g).map a).hom (eI r v)) ∧
      (∀ r v, (α'.app r).hom (eI r v) = eX r ((α.app r).hom.baseChange k' v)) ∧
      ∃ (φ : free k' I g ⟶ free k' (C.I j) (C.g j))
        (ψ : free k' (C.I j) (C.g j) ⟶ free k' I g), φ ≫ ψ = 𝟙 _ ∧
        (∀ r x, (α'.app r).hom x = 0 → (φ.app r).hom x ∈ C.kerAt j r) ∧
        (∀ r y, y ∈ C.kerAt j r → (α'.app r).hom ((ψ.app r).hom y) = 0)
  let U : ℕ → Type 1 := fun j => Σ' (I : Type) (g : I → P) (X : PMod P k)
    (N : ∀ r, Submodule k (X.obj r)) (α : free k I g ⟶ X),
    (j ≤ n → IsMinCover α N ∧ W j I g X α)
  have hex : ∀ (j : ℕ) (u : U j), ∃ (J : Type) (g : J → P)
      (d : free k J g ⟶ free k u.1 u.2.1),
      (j + 1 ≤ n → IsMinCover d (fun r => LinearMap.ker (u.2.2.2.2.1.app r).hom) ∧
        W (j + 1) J g _ d) := by
    intro j u
    by_cases hj : j < n
    · obtain ⟨hmin, X', α', eI, eX, hnI, hα, φ, ψ, hφψ, hφ, hψ⟩ :=
        u.2.2.2.2.2 hj.le
      letI := hfin (j + 1) hj
      have hker : Covers (C.d j ≫ ψ) (fun r => LinearMap.ker (α'.app r).hom) :=
        covers_comp_retract _ (C.kerAt j) (C.d j) (hcov j hj) φ ψ hφψ
          (fun r x hx => hφ r x hx) (fun r y hy => hψ r y hy)
      obtain ⟨J, hJ, g, d, hd⟩ := finite_kernel_cover_scalar_descent
        u.2.2.2.2.1 α' eI eX hnI hα (C.g (j + 1)) (C.d j ≫ ψ) hker
      letI := hJ
      obtain ⟨I2, g2, d2, hd2⟩ := exists_isMinCover _ d hd
      obtain ⟨e2, he2, hn2⟩ := free_scalar_equiv_natural (k := k) (k' := k') g2
      obtain ⟨d2', hd2'⟩ := free_scalar_morphism g2 e2 eI hn2 hnI d2
      have hcov2' : Covers d2' (fun r => LinearMap.ker (α'.app r).hom) :=
        free_scalar_exact g2 u.2.1 e2 eI eX d2 u.2.2.2.2.1 d2' α' hd2' hα hd2.2.1
      have hmin2' : IsMinCover d2' (fun r => LinearMap.ker (α'.app r).hom) :=
        free_scalar_minCover g2 e2 eI he2 d2 d2' hd2' _ hd2 _ hcov2'
      obtain ⟨φ2, ψ2, hret2, hφ2, hψ2⟩ := retract_step
        (fun r => LinearMap.ker (α'.app r).hom) (C.kerAt j)
        d2' (C.d j) hmin2' (hcov j hj) φ ψ hφψ
        (fun r x hx => hφ r x hx) (fun r y hy => hψ r y hy)
      refine ⟨I2, g2, d2, fun _ => ⟨hd2, free k' u.1 u.2.1, d2', e2, eI,
        hn2, hd2', φ2, ψ2, hret2, ?_, ?_⟩⟩
      · intro r x hx
        exact (mem_kerAt_succ C j r _).mpr (hφ2 r x hx)
      · intro r y hy
        exact hψ2 r y ((mem_kerAt_succ C j r y).mp hy)
    · exact ⟨Empty, fun x => x.elim, freeDesc _ _ (fun x => x.elim),
        fun h => (hj h).elim⟩
  have hpres := G.lemma3_1_isRes k
  letI := hpres.1 0 (by omega)
  obtain ⟨I0, g0, ε0, hε0⟩ := exists_isMinCover (fun _ => ⊤) (G.presentation k).ε
    (fun r => LinearMap.range_eq_top.mpr (hpres.2.1 r))
  obtain ⟨e0, he0, hn0⟩ := free_scalar_equiv_natural (k := k) (k' := k') g0
  obtain ⟨eH, _, hnH⟩ := h0_scalar_equiv_natural (k := k) (k' := k') G
  obtain ⟨ε0', hε0'⟩ := free_scalar_morphism g0 e0 eH hn0 hnH ε0
  have hsurj0' : IsSurj ε0' := by
    intro r y
    obtain ⟨v, rfl⟩ := (eH r).surjective y
    obtain ⟨u, hu⟩ := LinearMap.baseChange_surjective k'
      (LinearMap.range_eq_top.mp (hε0.2.1 r)) v
    exact ⟨e0 r u, (hε0' r u).trans (congrArg (eH r) hu)⟩
  have hmin0' : IsMinCover ε0' (fun _ => ⊤) :=
    free_scalar_minCover g0 e0 eH he0 ε0 ε0' hε0' _ hε0 _
      (fun r => LinearMap.range_eq_top.mpr (hsurj0' r))
  obtain ⟨φ0, hφ0⟩ := lemma2_4 C.ε hsurj g0 ε0'
  obtain ⟨ψ0, hψ0⟩ := lemma2_4 ε0' hsurj0' (C.g 0) C.ε
  have hθ : (φ0 ≫ ψ0) ≫ ε0' = ε0' := by
    rw [Category.assoc, hψ0, hφ0]
  haveI : IsIso (φ0 ≫ ψ0) := isIso_of_comp_eq hmin0' _ hθ
  obtain ⟨ψ1, hret0, hψ1⟩ := retract_fix φ0 ψ0
  have hψ1ε : ψ1 ≫ ε0' = C.ε := by rw [hψ1 ε0' hθ, hψ0]
  let base : U 0 := ⟨I0, g0, G.H0 k, fun _ => ⊤, ε0, fun _ =>
    ⟨hε0, G.H0 k', ε0', e0, eH, hn0, hε0', φ0, ψ1, hret0,
      fun r x hx => (mem_kerAt_zero C r _).mpr (by rw [comp_eq_apply hφ0]; exact hx),
      fun r y hy => by rw [comp_eq_apply hψ1ε]; exact (mem_kerAt_zero C r y).mp hy⟩⟩
  choose J g d spec using hex
  let step : ∀ j, U j → U (j + 1) := fun j u =>
    ⟨J j u, g j u, free k u.1 u.2.1, fun r => LinearMap.ker (u.2.2.2.2.1.app r).hom,
      d j u, spec j u⟩
  let S : ∀ j, U j := fun j => Nat.rec (motive := U) base (fun j u => step j u) j
  refine ⟨⟨fun j => (S j).1, fun j => (S j).2.1, (S 0).2.2.2.2.1,
    fun j => (S (j + 1)).2.2.2.2.1⟩, isRes_of_isMinRes ?_⟩
  refine ⟨fun i hi => ((S i).2.2.2.2.2 hi).1.1, ?_, ?_⟩
  · exact ((S 0).2.2.2.2.2 (Nat.zero_le n)).1
  · intro i hi
    have hh := ((S (i + 1)).2.2.2.2.2 hi).1
    cases i <;> exact hh

theorem same_characteristic_of_field_descent {P : Type} [PartialOrder P] (G : FGraph P)
    {k k' : Type} [Field k] [Field k'] (hchar : ringChar k = ringChar k') (n : ℕ)
    (hdown : ∀ (F : Type) [Field F] [Algebra F k], Resolvable (G.H0 F) n) :
    Resolvable (G.H0 k') n ∧ ∀ j ≤ n, betti (G.H0 k) j = betti (G.H0 k') j := by
  classical
  have transfer (F : Type) [Field F] [Algebra F k] [Algebra F k'] :
      Resolvable (G.H0 k') n ∧ ∀ j ≤ n, betti (G.H0 k) j = betti (G.H0 k') j := by
    obtain ⟨_, hk⟩ := G.prop5_2 (k := F) (k' := k) n (hdown F)
    obtain ⟨hres, hk'⟩ := G.prop5_2 (k := F) (k' := k') n (hdown F)
    exact ⟨hres, fun j hj => (hk j hj).symm.trans (hk' j hj)⟩
  letI : CharP k' (ringChar k) := by
    rw [hchar]
    infer_instance
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hz
  · letI : Fact (ringChar k).Prime := ⟨hp⟩
    letI : Algebra (ZMod (ringChar k)) k := ZMod.algebra k (ringChar k)
    letI : Algebra (ZMod (ringChar k)) k' := ZMod.algebra k' (ringChar k)
    exact transfer (ZMod (ringChar k))
  · letI : CharP k 0 := hz ▸ ringChar.charP k
    letI : CharP k' 0 := hz ▸ (inferInstance : CharP k' (ringChar k))
    letI : CharZero k := CharP.charP_to_charZero k
    letI : CharZero k' := CharP.charP_to_charZero k'
    exact transfer ℚ

/-- Theorem D (p. 19), second claim. If `k` and `k'` have the same characteristic and
`H₀(G, f; k)` is finitely `n`-resolvable, then so is `H₀(G, f; k')`, with the same Betti tables in
degrees `≤ n`. **Gap (imprecise).** The source does not state the resolvability hypothesis;
Definition 2.12 defines Betti tables only for resolvable modules. Proposition 5.2 goes from a
field to an extension; the claim also needs the step from `k` down to its prime field.
Results used: Proposition 5.2. -/
theorem theoremD_2 {P : Type} [PartialOrder P] (G : FGraph P) {k k' : Type} [Field k]
    [Field k'] (hchar : ringChar k = ringChar k') (n : ℕ) (h : Resolvable (G.H0 k) n) :
    Resolvable (G.H0 k') n ∧ ∀ j ≤ n, betti (G.H0 k) j = betti (G.H0 k') j := by
  classical
  by_cases hn : n ≤ 1
  · have hC := G.lemma3_1_isRes k'
    refine ⟨⟨G.presentation k', fun i hi => hC.1 i (by omega), hC.2.1,
      fun i hi => hC.2.2 i (by omega)⟩, ?_⟩
    intro j hj
    obtain ⟨h0, h1⟩ := G.theoremC k k'
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1
  · by_cases ha : Nonempty (Algebra k k')
    · letI := Classical.choice ha
      exact G.prop5_2 n h
    · have hdown : ∀ (F : Type) [Field F] [Algebra F k], Resolvable (G.H0 F) n := by
        intro F _ _
        exact h0_resolvable_scalar_descent G n h
      exact same_characteristic_of_field_descent G hchar n hdown

end P2410_22242
