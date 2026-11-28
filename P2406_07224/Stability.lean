import P2406_07224.Hilbert

/-!
# 2406.07224, Section 3.3, Appendix A.3 and Appendix E: applications, isomorphism invariance and
locally Lipschitz objectives

The rank decomposition signed measure (Definition A.3) and the rank exact decomposition are not
defined; their parts of Proposition A.6, Lemma E.1, Corollary E.2 and Proposition E.3 are not
stated.
-/

open MeasureTheory P2112_11901 P2505_13412 P2208_00300
open scoped Classical ENNReal NNReal

noncomputable section

namespace P2406_07224

variable {n : ℕ} {S : FiniteSimplicialComplex} (k : Type) [Field k]

private theorem orientation_erase {α β : Type} [LinearOrder α] [LinearOrder β]
    (e : α ≃ β) (s : Finset α) (v : α) (hv : v ∈ s) :
    let I (t : Finset α) := ∑ x ∈ t, ∑ y ∈ t, if x < y ∧ e y < e x then 1 else 0
    (-1 : k) ^ I s * (-1) ^ ((s.map e.toEmbedding).filter (· < e v)).card =
      (-1) ^ (s.filter (· < v)).card * (-1) ^ I (s.erase v) := by
  let t := s.erase v
  let q (x y : α) : ℕ := if x < y ∧ e y < e x then 1 else 0
  let A (x : α) : ℕ := if x < v then 1 else 0
  let B (x : α) : ℕ := if e x < e v then 1 else 0
  let C (x : α) : ℕ := if x < v ∧ e x < e v then 1 else 0
  have p₁ : ∑ x ∈ s, ∑ y ∈ s, q x y =
      (∑ x ∈ t, ∑ y ∈ t, q x y) + ((∑ x ∈ t, q x v) + ∑ x ∈ t, q v x) := by
    rw [← Finset.sum_erase_add _ _ hv]
    have hs (x : α) : ∑ y ∈ s, q x y = (∑ y ∈ t, q x y) + q x v :=
      (Finset.sum_erase_add _ _ hv).symm
    simp only [hs, Finset.sum_add_distrib, q, lt_irrefl, false_and, ite_false, add_zero, t]
    omega
  have p₂ : (∑ x ∈ t, q x v) + (∑ x ∈ t, q v x) + 2 * (∑ x ∈ s, C x) =
      (∑ x ∈ s, A x) + (∑ x ∈ s, B x) := by
    have hx (x : α) : q x v + q v x + 2 * C x = A x + B x := by
      by_cases h : x = v
      · subst x
        simp [q, A, B, C]
      · rcases lt_or_gt_of_ne h with h₁ | h₁ <;>
          rcases lt_or_gt_of_ne (e.injective.ne h) with h₂ | h₂ <;>
          simp [q, A, B, C, h₁, h₂] <;> grind
    have he (f : α → ℕ) (hf : f v = 0) : ∑ x ∈ t, f x = ∑ x ∈ s, f x := by
      have := Finset.sum_erase_add s f hv
      simpa [t, hf] using this
    rw [he (fun x => q x v) (by simp [q]), he (q v) (by simp [q]), ← Finset.sum_add_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => hx x
  have hA : (s.filter (· < v)).card = ∑ x ∈ s, A x := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hB : ((s.map e.toEmbedding).filter (· < e v)).card = ∑ x ∈ s, B x := by
    rw [Finset.filter_map, Finset.card_map, Finset.card_eq_sum_ones, Finset.sum_filter]
    rfl
  intro I
  rw [hA, hB, ← pow_add, ← pow_add]
  have h : I s + (∑ x ∈ s, B x) + 2 * (∑ x ∈ s, C x) =
      (∑ x ∈ s, A x) + I t + 2 * (∑ x ∈ s, B x) := by
    change (∑ x ∈ s, ∑ y ∈ s, q x y) + _ + _ = _ + (∑ x ∈ t, ∑ y ∈ t, q x y) + _
    omega
  have hp := congrArg (fun m : ℕ => (-1 : k) ^ m) h
  simpa only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one] using hp

open CategoryTheory P2410_22242 in
private theorem oriented_free_iso {P I J : Type} [PartialOrder P] (g : I → P) (h : J → P)
    (u : I ≃ J) (hu : ∀ i, h (u i) = g i) (a : I → k) (ha : ∀ i, a i * a i = 1) :
    ∃ E : free k I g ≅ free k J h, ∀ i r (hr : g i ≤ r),
      ((E.hom.app r).hom (((free k I g).map (homOfLE hr)).hom (gen I g i))).val =
        Finsupp.single (u i) (a i) := by
  let f := freeDesc (free k J h) g (fun i => a i • ((free k J h).map
    (homOfLE (hu i).le)).hom (gen J h (u i)))
  have hv (j : J) : g (u.symm j) = h j := by rw [← hu, u.apply_symm_apply]
  let b := freeDesc (free k I g) h (fun j => a (u.symm j) • ((free k I g).map
    (homOfLE (hv j).le)).hom (gen I g (u.symm j)))
  have hf (i : I) (r : P) (hr : g i ≤ r) :
      (f.app r).hom (((free k I g).map (homOfLE hr)).hom (gen I g i)) =
        a i • ((free k J h).map (homOfLE ((hu i).le.trans hr))).hom (gen J h (u i)) := by
    rw [app_map_gen, freeDesc_gen, map_smul, ← ModuleCat.comp_apply, ← Functor.map_comp]
    rfl
  have hb (j : J) (r : P) (hr : h j ≤ r) :
      (b.app r).hom (((free k J h).map (homOfLE hr)).hom (gen J h j)) =
        a (u.symm j) • ((free k I g).map (homOfLE ((hv j).le.trans hr))).hom (gen I g (u.symm j)) := by
    rw [app_map_gen, freeDesc_gen, map_smul, ← ModuleCat.comp_apply, ← Functor.map_comp]
    rfl
  have f₁ (i : I) : (f.app (g i)).hom (gen I g i) =
      a i • ((free k J h).map (homOfLE (hu i).le)).hom (gen J h (u i)) := freeDesc_gen _ _ _ i
  have b₁ (j : J) : (b.app (h j)).hom (gen J h j) =
      a (u.symm j) • ((free k I g).map (homOfLE (hv j).le)).hom (gen I g (u.symm j)) :=
    freeDesc_gen _ _ _ j
  have h₁ : f ≫ b = 𝟙 _ := by
    apply free_hom_ext
    intro i
    change (b.app (g i)).hom ((f.app (g i)).hom (gen I g i)) = gen I g i
    rw [f₁, map_smul, hb, smul_smul]
    apply Subtype.ext
    change (a i * a (u.symm (u i))) • Finsupp.single (u.symm (u i)) (1 : k) = Finsupp.single i 1
    rw [u.symm_apply_apply, ha, one_smul]
  have h₂ : b ≫ f = 𝟙 _ := by
    apply free_hom_ext
    intro j
    change (f.app (h j)).hom ((b.app (h j)).hom (gen J h j)) = gen J h j
    rw [b₁, map_smul, hf, smul_smul, ha, one_smul]
    apply Subtype.ext
    change Finsupp.single (u (u.symm j)) (1 : k) = Finsupp.single j 1
    rw [u.apply_symm_apply]
  refine ⟨⟨f, b, h₁, h₂⟩, fun i r hr => ?_⟩
  change ((f.app r).hom (((free k I g).map (homOfLE hr)).hom (gen I g i))).val = _
  rw [hf]
  change a i • Finsupp.single (u i) (1 : k) = _
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

open CategoryTheory P2410_22242 in
private theorem oriented_simplex_equiv {S' : FiniteSimplicialComplex} (ψ : SimplicialIso S S') (i : ℕ) :
    ∃ u : S.Simp i ≃ S'.Simp i, ∀ σ, (u σ).val = ψ.map σ.val := by
  let u (σ : S.Simp i) : S'.Simp i := ⟨ψ.map σ.val, by simpa [SimplicialIso.map] using σ.property⟩
  refine ⟨Equiv.ofBijective u ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro σ τ h
    have hx := congrArg (fun x : S'.Simp i => x.val.val) h
    exact Subtype.ext (Subtype.ext (Finset.map_injective ψ.e.toEmbedding hx))
  · intro σ
    let t := σ.val.val.map ψ.e.symm.toEmbedding
    have ht : t.map ψ.e.toEmbedding = σ.val.val := by
      rw [Finset.map_map]
      simp
    have hm := (ψ.mem_iff t).2 (ht.symm ▸ σ.val.property)
    let τ : S.Simp i := ⟨⟨t, hm⟩, by simpa [t] using σ.property⟩
    exact ⟨τ, Subtype.ext (Subtype.ext ht)⟩

open CategoryTheory P2410_22242 in
private theorem oriented_homology_iso {S' : FiniteSimplicialComplex} {P : Type} [PartialOrder P]
    (ψ : SimplicialIso S S') (a : SimplicialFiltration S P) (b : SimplicialFiltration S' P)
    (h : ∀ σ, b.grade (ψ.map σ) = a.grade σ) (i : ℕ) :
    Nonempty (a.homology k i ≅ b.homology k i) := by
  choose u hu using fun j => oriented_simplex_equiv ψ j
  let I (s : Finset (Fin S.vertices)) : ℕ := ∑ x ∈ s, ∑ y ∈ s, if x < y ∧ ψ.e y < ψ.e x then 1 else 0
  let w (j : ℕ) (σ : S.Simp j) : k := (-1 : k) ^ I σ.val.val
  have hw (j : ℕ) (σ : S.Simp j) : w j σ * w j σ = 1 := by
    change (-1 : k) ^ I σ.val.val * (-1) ^ I σ.val.val = 1
    rw [← sq, ← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
  have hb (j : ℕ) (σ : S.Simp j) : b.simpGrade j (u j σ) = a.simpGrade j σ := by
    change b.grade (u j σ).val = a.grade σ.val
    rw [hu, h]
  choose E hE using fun j => oriented_free_iso k (a.simpGrade j) (b.simpGrade j) (u j) (hb j) (w j) (hw j)
  have dgen {T : FiniteSimplicialComplex} (c : SimplicialFiltration T P) (j : ℕ) (σ : T.Simp (j + 1)) :
      ((c.diff k j).app (c.simpGrade (j + 1) σ)).hom (gen _ (c.simpGrade (j + 1)) σ) =
        ∑ v ∈ σ.val.val.attach, (-1 : k) ^ (σ.val.val.filter (· < v.val)).card •
          ((c.chain k j).map (homOfLE (c.mono (Finset.erase_subset _ _)))).hom
            (gen _ (c.simpGrade j) (T.erase j σ v)) := freeDesc_gen _ _ _ σ
  have hc (j : ℕ) : a.diff k j ≫ (E j).hom = (E (j + 1)).hom ≫ b.diff k j := by
    apply free_hom_ext
    intro σ
    let r := a.simpGrade (j + 1) σ
    let τ := u (j + 1) σ
    have ht : τ.val.val = σ.val.val.map ψ.e.toEmbedding := congrArg Subtype.val (hu _ σ)
    have hτ : b.simpGrade (j + 1) τ ≤ r := (hb _ σ).le
    have hE' : (((E (j + 1)).hom.app r).hom (gen _ (a.simpGrade (j + 1)) σ)) =
        w _ σ • ((b.chain k (j + 1)).map (homOfLE hτ)).hom (gen _ (b.simpGrade (j + 1)) τ) := by
      apply Subtype.ext
      refine (hE (j + 1) σ r le_rfl).trans ?_
      change Finsupp.single τ (w _ σ) = w _ σ • Finsupp.single τ (1 : k)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    change ((E j).hom.app r).hom (((a.diff k j).app r).hom (gen _ (a.simpGrade (j + 1)) σ)) =
      ((b.diff k j).app r).hom (((E (j + 1)).hom.app r).hom (gen _ (a.simpGrade (j + 1)) σ))
    erw [dgen a j σ, map_sum, hE', map_smul, app_map_gen, dgen b j τ, map_sum, Finset.smul_sum]
    simp only [map_smul, smul_smul]
    let vmap : {v // v ∈ σ.val.val} ≃ {v // v ∈ τ.val.val} :=
      { toFun := fun v => ⟨ψ.e v.val, by rw [ht]; exact Finset.mem_map_of_mem _ v.property⟩
        invFun := fun v => ⟨ψ.e.symm v.val, by
          have hv : v.val ∈ σ.val.val.map ψ.e.toEmbedding :=
            (congrArg (fun s => v.val ∈ s) ht).mp v.property
          obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hv
          exact (ψ.e.symm_apply_eq.mpr he.symm).symm ▸ hx⟩
        left_inv := fun v => Subtype.ext (ψ.e.symm_apply_apply v.val)
        right_inv := fun v => Subtype.ext (ψ.e.apply_symm_apply v.val) }
    apply Finset.sum_equiv vmap
    · intro v
      simp
    · intro v _
      have hface : u j (S.erase j σ v) = S'.erase j τ (vmap v) := by
        apply Subtype.ext
        apply Subtype.ext
        change (u j (S.erase j σ v)).val.val = τ.val.val.erase (ψ.e v.val)
        rw [hu, ht]
        exact Finset.map_erase _ _ _
      erw [map_smul ((E j).hom.app r).hom]
      apply Subtype.ext
      change (-1 : k) ^ (σ.val.val.filter (· < v.val)).card •
        (((E j).hom.app r).hom (((free k _ (a.simpGrade j)).map
          (homOfLE (a.mono (Finset.erase_subset _ _)))).hom (gen _ (a.simpGrade j) (S.erase j σ v)))).val =
        (w (j + 1) σ * (-1 : k) ^ (τ.val.val.filter (· < (vmap v).val)).card) •
          Finsupp.single (S'.erase j τ (vmap v)) (1 : k)
      erw [hE j (S.erase j σ v) r (a.mono (Finset.erase_subset _ _)), hface]
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      congr 1
      have hv := (orientation_erase k ψ.e σ.val.val v.val v.property).symm
      change (-1 : k) ^ (σ.val.val.filter (· < v.val)).card * w j (S.erase j σ v) =
        w (j + 1) σ * (-1) ^ (τ.val.val.filter (· < ψ.e v.val)).card
      rw [ht]
      exact hv
  let U := (a.complex k).sc i
  let V := (b.complex k).sc i
  have hcomm (l m : ℕ) : (a.complex k).d l m ≫ (E m).hom = (E l).hom ≫ (b.complex k).d l m := by
    by_cases hh : l = m + 1
    · subst l
      simpa only [SimplicialFiltration.complex, ChainComplex.of_d] using hc m
    · simp only [SimplicialFiltration.complex, ChainComplex.of_d_ne _ _ hh]
      exact (CategoryTheory.Limits.zero_comp (f := (E m).hom)).trans
        (CategoryTheory.Limits.comp_zero (f := (E l).hom)).symm
  let R : U ≅ V := ShortComplex.isoMk (E _) (E i) (E _) (hcomm _ _).symm (hcomm _ _).symm
  exact ⟨(ShortComplex.homologyFunctor (PMod P k)).mapIso R⟩

/-- Proposition A.6. The Hilbert function, the rank invariant and the Hilbert decomposition
signed measure are isomorphism invariant. -/
theorem propositionA_6 {S' : FiniteSimplicialComplex} (ψ : SimplicialIso S S') (i : ℕ)
    {g : Filt n S'} (hg : g ∈ Fil n S') :
    hilbert (persHom k i (fun σ => g (ψ.map σ))) = hilbert (persHom k i g) ∧
      (∀ (r s : Grade n) (hrs : r ≤ s),
        rankAt (persHom k i (fun σ => g (ψ.map σ))) hrs = rankAt (persHom k i g) hrs) ∧
      muHil k i (fun σ => g (ψ.map σ)) = muHil k i g := by
  let f : Filt n S := fun σ => g (ψ.map σ)
  have hf : f ∈ Fil n S := by
    intro σ τ h
    exact hg (ψ.map σ) (ψ.map τ) (Finset.map_subset_map.mpr h)
  have h (σ : S.Simplex) : (ofFilt g).grade (ψ.map σ) = (ofFilt f).grade σ := by
    simp only [ofFilt, dite_eq_left hg, dite_eq_left hf]
    rfl
  obtain ⟨e⟩ := oriented_homology_iso k ψ (ofFilt f) (ofFilt g) h i
  let e' : CategoryTheory.Iso (persHom k i f) (persHom k i g) := e
  let E (r : Grade n) := (CategoryTheory.Iso.app e' r).toLinearEquiv
  have he : hilbert (persHom k i f) = hilbert (persHom k i g) := by
    funext r
    exact congrArg Nat.cast (E r).finrank_eq
  refine ⟨he, ?_, ?_⟩
  · intro r s hrs
    let A := ((persHom k i f).map (CategoryTheory.homOfLE hrs)).hom
    let B := ((persHom k i g).map (CategoryTheory.homOfLE hrs)).hom
    have hcomm : (E s).toLinearMap ∘ₗ A = B ∘ₗ (E r).toLinearMap :=
      congrArg ModuleCat.Hom.hom (e'.hom.naturality (CategoryTheory.homOfLE hrs))
    have hm : A.range.map (E s).toLinearMap = B.range := by
      rw [← LinearMap.range_comp, hcomm, LinearMap.range_comp, (E r).range, Submodule.map_top]
    exact congrArg Nat.cast ((E s).ofSubmodules A.range B.range hm).finrank_eq
  · apply (definition2_5 k i hg).2.2 _ (definition2_5 k i hf).1
    rw [← he]
    exact (definition2_5 k i hf).2.1

open CategoryTheory P2410_22242 in
open scoped BigOperators in
private theorem stability_chain_diff_coeff {P : Type} [PartialOrder P]
    (a : SimplicialFiltration S P) (j : ℕ) (r : P) (x : (a.chain k (j + 1)).obj r) :
    (((a.diff k j).app r).hom x).val = x.val.sum (fun σ c =>
      c • ∑ v ∈ σ.val.val.attach, (-1 : k) ^ (σ.val.val.filter (· < v.val)).card •
        Finsupp.single (S.erase j σ v) (1 : k)) := by
  change (Finsupp.supported k k _).subtype (Finsupp.linearCombination k _ x.val) = _
  erw [Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  have hs : a.simpGrade (j + 1) σ ≤ r := x.property hσ
  simp only [descFamily, hs, dite_true, map_sum, map_smul]
  erw [map_smul, map_sum]
  congr 1

open CategoryTheory P2410_22242 in
private theorem stability_free_regrade {I : Type} (X : GridFunction n) (a : I → Grade n) :
    ∃ e : free k I (X.apply ∘ a) ≅ X.regrade (free k I a),
      ∀ r x, ((e.hom.app r).hom x).val = x.val := by
  have h (r : Grade n) (j : I) : (X.apply ∘ a) j ≤ r ↔ a j ≤ X.pullback r :=
    ⟨fun hs l => (X.adjunction l _ _).mp (hs l), fun hs l => (X.adjunction l _ _).mpr (hs l)⟩
  let e (r : Grade n) : (free k I (X.apply ∘ a)).obj r ≅ (X.regrade (free k I a)).obj r :=
    { hom := ModuleCat.ofHom (Submodule.inclusion (Finsupp.supported_mono
          (fun j hj => (h r j).mp hj)))
      inv := ModuleCat.ofHom (Submodule.inclusion (Finsupp.supported_mono
          (fun j hj => (h r j).mpr hj)))
      hom_inv_id := by ext x; exact Subtype.ext rfl
      inv_hom_id := by ext x; exact Subtype.ext rfl }
  exact ⟨NatIso.ofComponents e (by intro r s f; ext x; exact Subtype.ext rfl), fun _ _ => rfl⟩

open CategoryTheory P2410_22242 in
private theorem stability_homology_regrade (a b : SimplicialFiltration S (Grade n))
    (X : GridFunction n) (hX : ∀ σ, X.apply (a.grade σ) = b.grade σ) (i : ℕ) :
    Nonempty ((b.homology k i) ≅ X.regrade (a.homology k i)) := by
  have E (j : ℕ) : ∃ e : b.chain k j ≅ X.regrade (a.chain k j),
      ∀ r x, ((e.hom.app r).hom x).val = x.val := by
    have h : X.apply ∘ a.simpGrade j = b.simpGrade j := funext fun σ => hX σ.val
    change ∃ e : free k (S.Simp j) (b.simpGrade j) ≅ X.regrade (a.chain k j),
      ∀ r x, ((e.hom.app r).hom x).val = x.val
    rw [← h]
    exact stability_free_regrade k X (a.simpGrade j)
  choose e he using E
  let F := (Functor.whiskeringLeft (Grade n) (Grade n) (ModuleCat k)).obj X.pullback.monotone.functor
  have hcomm (l m : ℕ) : (b.complex k).d l m ≫ (e m).hom =
      (e l).hom ≫ F.map ((a.complex k).d l m) := by
    by_cases hl : l = m + 1
    · subst l
      simp only [SimplicialFiltration.complex, ChainComplex.of_d]
      ext r x
      apply Subtype.ext
      change (((e m).hom.app r).hom (((b.diff k m).app r).hom x)).val =
        (((a.diff k m).app (X.pullback r)).hom (((e (m + 1)).hom.app r).hom x)).val
      erw [he, stability_chain_diff_coeff, stability_chain_diff_coeff, he]
    · simp [SimplicialFiltration.complex, ChainComplex.of_d_ne _ _ hl]
      exact (Limits.comp_zero (f := (e l).hom)).symm
  let T := (a.complex k).sc i
  let U := (b.complex k).sc i
  let R : U ≅ T.map F := ShortComplex.isoMk (e _) (e i) (e _) (hcomm _ _).symm (hcomm _ _).symm
  exact ⟨(ShortComplex.homologyFunctor (PM n k)).mapIso R ≪≫ T.mapHomologyIso F⟩

open CategoryTheory P2410_22242 in
private theorem stability_regrade_resolution {M N : PM n k} (X : GridFunction n)
    (e : X.regrade M ≅ N) (R : Resolution M) {L : ℕ} (hR : FreeLengthAtMost R L) :
    ∃ T : Resolution N, FreeLengthAtMost T L ∧ ∀ j, Nat.card (T.I j) = Nat.card (R.I j) := by
  let U (j : ℕ) := (stability_free_regrade k X (R.g j)).choose
  let T : Resolution N := ⟨R.I, fun j => X.apply ∘ R.g j,
    (U 0).hom ≫ X.regradeMap R.ε ≫ e.hom,
    fun j => (U (j + 1)).hom ≫ X.regradeMap (R.d j) ≫ (U j).inv⟩
  have bij {A B : PM n k} (u : A ≅ B) (r : Grade n) :
      Function.Bijective (u.hom.app r).hom :=
    (ConcreteCategory.isIso_iff_bijective (u.hom.app r)).mp inferInstance
  have hex {A B C A' B' C' : ModuleCat k} (u : A ≃ₗ[k] A') (v : B ≃ₗ[k] B')
      (w : C ≃ₗ[k] C') (f : A' →ₗ[k] B') (g : B' →ₗ[k] C')
      (h : LinearMap.range f = LinearMap.ker g) :
      LinearMap.range (v.symm.toLinearMap.comp (f.comp u.toLinearMap)) =
        LinearMap.ker (w.symm.toLinearMap.comp (g.comp v.toLinearMap)) := by
    ext x
    change (∃ y, v.symm (f (u y)) = x) ↔ w.symm (g (v x)) = 0
    constructor
    · rintro ⟨y, hy⟩
      have hmem : v x ∈ LinearMap.range f := ⟨u y, by rw [← hy, v.apply_symm_apply]⟩
      rw [h, LinearMap.mem_ker] at hmem
      rw [hmem, map_zero]
    · intro hx
      have hz : v x ∈ LinearMap.ker g := LinearMap.mem_ker.mpr
        (w.symm.injective (hx.trans (map_zero w.symm).symm))
      obtain ⟨y, hy⟩ := h.symm ▸ hz
      exact ⟨u.symm y, by rw [u.apply_symm_apply, hy, v.symm_apply_apply]⟩
  refine ⟨T, ⟨fun j => ⟨(hR.1 j).1, ?_, ?_⟩, hR.2⟩, fun _ => rfl⟩
  · intro r
    exact (bij e r).2.comp (((hR.1 j).2.1 (X.pullback r)).comp (bij (U 0) r).2)
  · intro a ha r
    let W (l : ℕ) := ((CategoryTheory.Functor.mapIso ((evaluation (Grade n) (ModuleCat k)).obj r)
      (U l))).toLinearEquiv
    let V := ((CategoryTheory.Functor.mapIso ((evaluation (Grade n) (ModuleCat k)).obj r) e.symm)).toLinearEquiv
    cases a with
    | zero => exact hex (W 1) (W 0) V _ _ ((hR.1 j).2.2 0 ha (X.pullback r))
    | succ a =>
      exact hex (W (a + 2)) (W (a + 1)) (W a) _ _ ((hR.1 j).2.2 (a + 1) ha (X.pullback r))

open CategoryTheory P2410_22242 in
private theorem stability_betti_card_le {M : PM n k} (R : Resolution M) (hR : FreeLengthAtMost R n) :
    (bettiBarcode M).positive.card + (bettiBarcode M).negative.card ≤ ∑ j : Fin (n + 1), Nat.card (R.I j) := by
  unfold bettiBarcode
  split
  next h =>
    let C := h.choose
    have hC := h.choose_spec
    have hcard (j : Fin (n + 1)) : (layerBarcode C j (hC.2.1 j |>.1 j le_rfl)).card ≤ Nat.card (R.I j) := by
      have layer_card (D : Resolution M) (hf : Finite (D.I j)) :
          (layerBarcode D j hf).card = Nat.card (D.I j) := by
        letI := Fintype.ofFinite (D.I j)
        simp [layerBarcode, barcode, Nat.card_eq_fintype_card]
      rw [← layer_card R (hR.1 j |>.1 j le_rfl)]
      apply Multiset.card_le_card
      rw [Multiset.le_iff_count]
      intro r
      have hc (D : Resolution M) (hf : Finite (D.I j)) :
          (layerBarcode D j hf).count r = fiberCard (D.g j) r := by
        letI := Fintype.ofFinite (D.I j)
        rw [layerBarcode, barcode, Multiset.count_map, fiberCard, Nat.card_eq_fintype_card,
          Fintype.card_subtype]
        simp only [Finset.card, Finset.filter_val, eq_comm]
      rw [hc, hc]
      exact minimalResolution_rank_le hC.1 hR j r
    change (resolutionBarcode C hC.2).positive.card + (resolutionBarcode C hC.2).negative.card ≤ _
    simp only [resolutionBarcode, Multiset.card_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    by_cases h' : j.val % 2 = 0
    · have hh : ¬ j.val % 2 = 1 := by omega
      simpa [h', hh] using hcard j
    · have hh : j.val % 2 = 1 := by omega
      simpa [h', hh] using hcard j
  next => simpa using (Nat.zero_le (∑ j : Fin (n + 1), Nat.card (R.I j)))

open CategoryTheory CategoryTheory.Limits P2410_22242 in
private theorem stability_high_homology_zero (a : SimplicialFiltration S (Grade n)) (i : ℕ)
    (hi : S.vertices ≤ i) : IsZero (a.homology k i) := by
  have hI : IsEmpty (S.Simp i) := ⟨fun σ => by
    have hs : σ.val.val.card ≤ S.vertices := by simpa using (Finset.card_le_univ σ.val.val)
    have h := σ.property
    omega⟩
  apply ((a.complex k).sc i).isZero_homology_of_isZero_X₂
  change IsZero (a.chain k i)
  rw [IsZero.iff_id_eq_zero]
  ext r x
  exact Subtype.ext (Finsupp.ext fun j => isEmptyElim j)

open CategoryTheory P2410_22242 in
private theorem stability_betti_bound : ∃ B : ℕ, ∀ f ∈ Fil n S, ∀ i : ℕ,
    (bettiBarcode (persHom k i f)).positive.card +
      (bettiBarcode (persHom k i f)).negative.card ≤ B := by
  let code (f : Filt n S) : Fin n → S.Simplex → S.Simplex → Bool :=
    fun l a b => decide (f a l ≤ f b l)
  let U := Set.range (fun f : ↥(Fil n S) => code f.val)
  letI := Fintype.ofFinite U
  have hrep (c : U) : ∃ f : ↥(Fil n S), code f.val = c.val := c.property
  choose rep hrep using hrep
  have hres (c : U) (j : Fin (S.vertices + 1)) : ∃ R : Resolution (persHom k j (rep c).val),
      FreeLengthAtMost R n := by
    obtain ⟨R, _, hR⟩ := minimalResolution_exists (P2306_03801.lemma2 (k := k) (ofFilt (rep c).val) j)
    exact ⟨R, hR⟩
  choose R hR using hres
  let C (p : U × Fin (S.vertices + 1)) := ∑ l : Fin (n + 1), Nat.card ((R p.1 p.2).I l)
  refine ⟨∑ p, C p, fun f hf i => ?_⟩
  let c : U := ⟨code f, ⟨⟨f, hf⟩, rfl⟩⟩
  let j : Fin (S.vertices + 1) := ⟨min i S.vertices, by omega⟩
  let a := ofFilt (rep c).val
  let b := ofFilt f
  have hf' (σ : S.Simplex) : b.grade σ = f σ := by simp [b, ofFilt, hf] <;> rfl
  have hg' (σ : S.Simplex) : a.grade σ = (rep c).val σ := by simp [a, ofFilt, (rep c).property] <;> rfl
  have hh : Compatible a.grade b.grade := by
    intro σ τ l h
    rw [hg', hg'] at h
    rw [hf', hf']
    have eq : decide ((rep c).val σ l ≤ (rep c).val τ l) = decide (f σ l ≤ f τ l) :=
      congrFun (congrFun (congrFun (hrep c) l) σ) τ
    simpa [h, eq_comm] using eq
  obtain ⟨X, hX⟩ := lemma6_9 hh
  obtain ⟨e⟩ := stability_homology_regrade k a b X hX j
  have q : b.homology k j ≅ b.homology k i := by
    by_cases h : i ≤ S.vertices
    · exact eqToIso (congrArg (b.homology k) (min_eq_left h))
    · exact (stability_high_homology_zero k b j (by change S.vertices ≤ min i S.vertices; omega)).iso
        (stability_high_homology_zero k b i (by omega))
  obtain ⟨T, hT, heq⟩ := stability_regrade_resolution k X (e.symm ≪≫ q) (R c j) (hR c j)
  refine (stability_betti_card_le k T hT).trans ?_
  simp_rw [heq]
  exact Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (c, j))

/-- Lemma E.1 (Betti signed barcode part). The size of the Betti signed barcode of `Hᵢ(f)` is
bounded by a constant that depends only on `K` and `n`. Results used: Beecher (2007), Lemma 5.21
of Botnan et al. (2024b). -/
theorem lemmaE_1 : ∃ B : ℕ, ∀ f ∈ Fil n S, ∀ i : ℕ,
    (bettiBarcode (persHom k i f)).positive.card +
      (bettiBarcode (persHom k i f)).negative.card ≤ B := by
  exact stability_betti_bound k

/-- Corollary E.2 (Hilbert part). The number of point masses of `µ^Hil_{Hᵢ(f)}` is bounded by a
constant that depends only on `K` and `n`. Result used: Lemma E.1. -/
theorem corollaryE_2 : ∃ B : ℕ, ∀ f ∈ Fil n S, ∀ i : ℕ, numPos k i f + numNeg k i f ≤ B := by
  obtain ⟨B, hB⟩ := lemmaE_1 k (n := n) (S := S)
  refine ⟨B, fun f hf i => ?_⟩
  change ((bettiBarcode (persHom k i f)).positive - (bettiBarcode (persHom k i f)).negative).card +
    ((bettiBarcode (persHom k i f)).negative - (bettiBarcode (persHom k i f)).positive).card ≤ B
  exact (add_le_add (Multiset.card_le_card (Multiset.sub_le_self _ _))
    (Multiset.card_le_card (Multiset.sub_le_self _ _))).trans (hB f hf i)

open CategoryTheory P2410_22242 in
open scoped BigOperators in
private theorem chain_diff_coeff {P : Type} [PartialOrder P]
    (a : SimplicialFiltration S P) (j : ℕ) (r : P) (x : (a.chain k (j + 1)).obj r) :
    (((a.diff k j).app r).hom x).val = x.val.sum (fun σ c =>
      c • ∑ v ∈ σ.val.val.attach, (-1 : k) ^ (σ.val.val.filter (· < v.val)).card •
        Finsupp.single (S.erase j σ v) (1 : k)) := by
  exact stability_chain_diff_coeff k a j r x

open CategoryTheory P2410_22242 in
private theorem chain_inclusion {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (a : SimplicialFiltration S P) (b : SimplicialFiltration S Q) (r : P) (s : Q)
    (h : ∀ σ, a.grade σ ≤ r → b.grade σ ≤ s) :
    ∃ φ : (((evaluation P (ModuleCat k)).obj r).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (a.complex k) ⟶
      (((evaluation Q (ModuleCat k)).obj s).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (b.complex k),
      ∀ (j : ℕ) (x : (a.chain k j).obj r), ((φ.f j).hom x).val = x.val := by
  let incl (j : ℕ) : (a.chain k j).obj r ⟶ (b.chain k j).obj s :=
    ModuleCat.ofHom (Submodule.inclusion (Finsupp.supported_mono
      (fun σ hσ => h σ.val hσ)))
  refine ⟨⟨incl, ?_⟩, fun _ _ => rfl⟩
  intro l m hlm
  change m + 1 = l at hlm
  subst l
  change incl (m + 1) ≫ ((b.complex k).d (m + 1) m).app s =
    ((a.complex k).d (m + 1) m).app r ≫ incl m
  simp only [SimplicialFiltration.complex, ChainComplex.of_d]
  ext x
  apply Subtype.ext
  change (((b.diff k m).app s).hom ((incl (m + 1)).hom x)).val =
    (((a.diff k m).app r).hom x).val
  rw [chain_diff_coeff, chain_diff_coeff]
  rfl

open CategoryTheory P2410_22242 in
private theorem homology_filtration_interleaved (a b : SimplicialFiltration S (Grade n)) (i : ℕ)
    (ε : ℝ≥0) (hf : ∀ σ, b.grade σ ≤ a.grade σ + diagonal n ε)
    (hg : ∀ σ, a.grade σ ≤ b.grade σ + diagonal n ε) :
    Interleaved (a.homology k i) (b.homology k i) ε := by
  let d := diagonal n ε
  let F := evaluation (Grade n) (ModuleCat k)
  let T (a : SimplicialFiltration S (Grade n)) := (a.complex k).sc i
  let H := ShortComplex.homologyFunctor (ModuleCat k)
  let E (a : SimplicialFiltration S (Grade n)) (r : Grade n) := (T a).mapHomologyIso (F.obj r)
  let C (a : SimplicialFiltration S (Grade n)) (r : Grade n) :=
    ((F.obj r).mapHomologicalComplex (ComplexShape.down ℕ)).obj (a.complex k)
  let U := HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.down ℕ) i
  let incl (a b : SimplicialFiltration S (Grade n)) (r s : Grade n)
      (h : ∀ σ, a.grade σ ≤ r → b.grade σ ≤ s) : C a r ⟶ C b s :=
    (chain_inclusion k a b r s h).choose
  have hi (a b : SimplicialFiltration S (Grade n)) (r s : Grade n)
      (h : ∀ σ, a.grade σ ≤ r → b.grade σ ≤ s) (j : ℕ) (x : (a.chain k j).obj r) :
      (((incl a b r s h).f j).hom x).val = x.val :=
    (chain_inclusion k a b r s h).choose_spec j x
  let G (a b : SimplicialFiltration S (Grade n)) (r s : Grade n)
      (h : ∀ σ, a.grade σ ≤ r → b.grade σ ≤ s) :
      (a.homology k i).obj r ⟶ (b.homology k i).obj s :=
    (E a r).inv ≫ H.map (U.map (incl a b r s h)) ≫ (E b s).hom
  have hcomp (a b c : SimplicialFiltration S (Grade n)) (r s t : Grade n)
      (h₁ : ∀ σ, a.grade σ ≤ r → b.grade σ ≤ s)
      (h₂ : ∀ σ, b.grade σ ≤ s → c.grade σ ≤ t) :
      G a b r s h₁ ≫ G b c s t h₂ = G a c r t (fun σ h => h₂ σ (h₁ σ h)) := by
    have hφ : incl a b r s h₁ ≫ incl b c s t h₂ =
        incl a c r t (fun σ h => h₂ σ (h₁ σ h)) := by
      ext j x
      apply Subtype.ext
      exact (hi b c s t h₂ j _).trans
        ((hi a b r s h₁ j x).trans (hi a c r t (fun σ h => h₂ σ (h₁ σ h)) j x).symm)
    change ((E a r).inv ≫ H.map (U.map (incl a b r s h₁)) ≫ (E b s).hom) ≫
      ((E b s).inv ≫ H.map (U.map (incl b c s t h₂)) ≫ (E c t).hom) =
      (E a r).inv ≫ H.map (U.map (incl a c r t (fun σ h => h₂ σ (h₁ σ h)))) ≫ (E c t).hom
    have hh : H.map (U.map (incl a c r t (fun σ h => h₂ σ (h₁ σ h)))) =
        H.map (U.map (incl a b r s h₁)) ≫ H.map (U.map (incl b c s t h₂)) := by
      rw [← hφ]
      exact (U ⋙ H).map_comp _ _
    refine Eq.trans ?_ (congrArg (fun z => (E a r).inv ≫ z ≫ (E c t).hom) hh.symm)
    have cancel {X₁ X₂ X₃ Y₁ Y₂ Y₃ : ModuleCat k} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂)
        (e₃ : X₃ ≅ Y₃) (u : X₁ ⟶ X₂) (v : X₂ ⟶ X₃) :
        (e₁.inv ≫ u ≫ e₂.hom) ≫ (e₂.inv ≫ v ≫ e₃.hom) = e₁.inv ≫ (u ≫ v) ≫ e₃.hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact cancel (E a r) (E b s) (E c t) (H.map (U.map (incl a b r s h₁))) (H.map (U.map (incl b c s t h₂)))
  have hstep (a : SimplicialFiltration S (Grade n)) (r s : Grade n) (h : r ≤ s) :
      G a a r s (fun σ hσ => hσ.trans h) = step (a.homology k i) h := by
    let τ := F.map (homOfLE h)
    have hmap : U.map (incl a a r s (fun σ hσ => hσ.trans h)) = (T a).mapNatTrans τ := by
      ext <;> apply Subtype.ext <;> exact hi a a r s (fun _ hσ => hσ.trans h) _ _
    unfold G
    rw [hmap]
    exact (NatTrans.app_homology τ (T a)).symm
  let shiftIncl (a b : SimplicialFiltration S (Grade n))
      (h : ∀ σ, b.grade σ ≤ a.grade σ + d) (r : Grade n) (σ : S.Simplex) (hx : a.grade σ ≤ r) :
      b.grade σ ≤ r + d := (h σ).trans (add_le_add_left hx d)
  let α (a b : SimplicialFiltration S (Grade n)) (h : ∀ σ, b.grade σ ≤ a.grade σ + d) :
      a.homology k i ⟶ shift d (b.homology k i) :=
    { app := fun r => G a b r (r + d) (shiftIncl a b h r)
      naturality := by
        intro r s f
        have hr := leOfHom f
        have hs : r + d ≤ s + d := add_le_add_left hr _
        change step (a.homology k i) hr ≫ G a b s (s + d) (shiftIncl a b h s) =
          G a b r (r + d) (shiftIncl a b h r) ≫ step (b.homology k i) hs
        rw [← hstep a r s hr, ← hstep b (r + d) (s + d) hs]
        exact (hcomp a a b r s (s + d) (fun _ hσ => hσ.trans hr) (shiftIncl a b h s)).trans
          (hcomp a b b r (r + d) (s + d) (shiftIncl a b h r) (fun _ hσ => hσ.trans hs)).symm }
  have hd : 0 ≤ d := fun _ => ε.2
  have hr (r : Grade n) : r ≤ r + d + d :=
    (le_add_of_nonneg_right hd : r ≤ r + d).trans (le_add_of_nonneg_right hd)
  refine ⟨⟨hd, hd, α a b hf, α b a hg, ?_, ?_⟩⟩
  · intro r
    change G a b r (r + d) (shiftIncl a b hf r) ≫
      G b a (r + d) (r + d + d) (shiftIncl b a hg (r + d)) = step (a.homology k i) (hr r)
    exact (hcomp a b a r (r + d) (r + d + d) (shiftIncl a b hf r)
      (shiftIncl b a hg (r + d))).trans (hstep a r (r + d + d) (hr r))
  · intro r
    change G b a r (r + d) (shiftIncl b a hg r) ≫
      G a b (r + d) (r + d + d) (shiftIncl a b hf (r + d)) = step (b.homology k i) (hr r)
    exact (hcomp b a b r (r + d) (r + d + d) (shiftIncl b a hg r)
      (shiftIncl a b hf (r + d))).trans (hstep b r (r + d + d) (hr r))

private theorem signedBarcodeMeasure_reduce_eq (A : SignedBarcode n) :
    signedBarcodeMeasure A.reduce = signedBarcodeMeasure A := by
  let f : Grade n → SignedMeasure (Grade n) := fun x => VectorMeasure.dirac x 1
  have hsum (B : Barcode n) : (∑ i : B, f (barcodeGrade i)) = (B.map f).sum := by
    change (Finset.univ.val.map (fun i : B => f (barcodeGrade i))).sum = _
    exact congrArg Multiset.sum (Multiset.map_univ B f)
  change (∑ i : A.positive - A.negative, f (barcodeGrade i)) -
    (∑ i : A.negative - A.positive, f (barcodeGrade i)) =
    (∑ i : A.positive, f (barcodeGrade i)) - (∑ i : A.negative, f (barcodeGrade i))
  simp only [hsum]
  have hp := congrArg (fun B : Barcode n => (B.map f).sum)
    (Multiset.sub_add_inter A.positive A.negative)
  have hn := congrArg (fun B : Barcode n => (B.map f).sum)
    (Multiset.sub_add_inter A.negative A.positive)
  simp only [Multiset.map_add, Multiset.sum_add] at hp hn
  rw [Multiset.inter_comm A.negative A.positive] at hn
  rw [← hp, ← hn, add_sub_add_right_eq_sub]

private theorem ot_le_kantorovich (μ ν : SignedMeasure (Grade n)) :
    OT μ ν ≤ kantorovichNorm (μ - ν) := by
  change (⨅ (γ : Measure (Grade n × Grade n)) (_ : IsCoupling _ _ γ),
    ∫⁻ p, edist p.1 p.2 ∂γ) ≤ _
  unfold kantorovichNorm transportCost
  refine iInf_mono fun γ => iInf_mono fun _ => lintegral_mono fun p => ?_
  rw [edist_nndist, ENNReal.coe_le_coe]
  apply nndist_pi_le_iff.mpr
  intro j
  unfold l1
  exact Finset.single_le_sum (f := fun l => nndist (p.1 l) (p.2 l))
    (fun _ _ => zero_le) (Finset.mem_univ j)

private theorem ot_self_eq (μ : SignedMeasure (Grade n)) : OT μ μ = 0 := by
  unfold OT P2306_03801.krNormWith P2306_03801.couplingCost
  rw [sub_self, SignedMeasure.toJordanDecomposition_zero]
  apply le_antisymm _ zero_le
  refine (iInf_le _ 0).trans ((iInf_le _ ?_).trans ?_)
  · simp
  · simp

/-- Proposition E.3 (Hilbert part). `f ↦ µ^Hil_{Hᵢ(f)}` is Lipschitz from `Filₙ(K) ⊆ (ℝⁿ)^K`,
with the sup distance, to discrete signed measures with `OT`. The other `ℓp` norms give the same
statement up to the constant. Results used: bottleneck stability of the Betti signed barcode
(Oudot and Scoccola, 2024), Remark 5.3 of Oudot and Scoccola (2024), Lemma E.1. -/
theorem propositionE_3 (i : ℕ) : ∃ L : ℝ≥0, ∀ f ∈ Fil n S, ∀ g ∈ Fil n S,
    OT (muHil k i f) (muHil k i g) ≤ L * edist f g := by
  by_cases hn : n = 0
  · subst n
    exact ⟨0, fun f _ g _ => by rw [Subsingleton.elim g f, ot_self_eq]; exact zero_le⟩
  obtain ⟨N, hN⟩ := lemmaE_1 k (n := n) (S := S)
  let D : ℝ≥0 := (n ^ 2 + 2 : ℕ)
  refine ⟨(n : ℝ≥0) * (2 * N) * D, fun f hf g hg => ?_⟩
  let M := persHom k i f
  let M' := persHom k i g
  let A := bettiBarcode M
  let B := bettiBarcode M'
  have hM : FinitelyPresented M := P2306_03801.lemma2 (ofFilt f) i
  have hM' : FinitelyPresented M' := P2306_03801.lemma2 (ofFilt g) i
  let δ := nndist f g
  have hfg (σ : S.Simplex) (j : Fin n) : nndist (f σ j) (g σ j) ≤ δ :=
    (nndist_le_pi_nndist (f σ) (g σ) j).trans (nndist_le_pi_nndist f g σ)
  have hd (σ : S.Simplex) (j : Fin n) : |f σ j - g σ j| ≤ (δ : ℝ) := by
    simpa only [coe_nndist, Real.dist_eq] using NNReal.coe_le_coe.mpr (hfg σ j)
  have hI : Interleaved M M' δ := by
    apply homology_filtration_interleaved
    · intro σ j
      change (ofFilt g).grade σ j ≤ (ofFilt f).grade σ j + (δ : ℝ)
      simp only [ofFilt, dite_eq_left hf, dite_eq_left hg]
      linarith [(abs_le.mp (hd σ j)).1]
    · intro σ j
      change (ofFilt f).grade σ j ≤ (ofFilt g).grade σ j + (δ : ℝ)
      simp only [ofFilt, dite_eq_left hf, dite_eq_left hg]
      linarith [(abs_le.mp (hd σ j)).2]
  have hδ : interleavingDist M M' ≤ (δ : ℝ≥0∞) := iInf₂_le δ hI
  have hbd : signedBottleneck A B ≤ ((D * δ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul]
    by_cases h1 : n = 1
    · subst n
      refine (remark3_3 hM hM').trans ?_
      have hD : (2 : ℝ≥0∞) ≤ (D : ℝ≥0∞) := by norm_num [D]
      exact mul_le_mul' hD hδ
    · refine (P2112_11901.theorem1_1 (show 2 ≤ n by omega) hM hM').trans ?_
      have hD : ((n ^ 2 - 1 : ℕ) : ℝ≥0∞) ≤ (D : ℝ≥0∞) := by
        dsimp [D]
        exact_mod_cast (show n ^ 2 - 1 ≤ n ^ 2 + 2 by omega)
      exact mul_le_mul' hD hδ
  obtain ⟨e, he⟩ := (bottleneck_le_iff_bijectionWithin _ _ (D * δ)).mp hbd
  have hcard : (A.positive + B.negative).card = (B.positive + A.negative).card := by
    simpa using Fintype.card_congr e
  have hm : A.mass = B.mass := by
    simp only [Multiset.card_add] at hcard
    unfold SignedBarcode.mass
    omega
  have hcost : signedWasserstein A B ≤ (n : ℝ≥0∞) * (2 * N) * (D * δ : ℝ≥0) := by
    unfold signedWasserstein wasserstein
    refine (iInf_le _ e).trans ?_
    have hh (x : A.positive + B.negative) :
        l1 (barcodeGrade x) (barcodeGrade (e x)) ≤ (n : ℝ≥0) * (D * δ) := by
      unfold l1
      refine (Finset.sum_le_sum fun j _ => (nndist_le_pi_nndist _ _ j).trans (he x)).trans ?_
      simp
    have hs : (∑ x : A.positive + B.negative, l1 (barcodeGrade x) (barcodeGrade (e x))) ≤
        ((A.positive + B.negative).card : ℝ≥0) * ((n : ℝ≥0) * (D * δ)) := by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun x _ => hh x)
    have hcount : (A.positive + B.negative).card ≤ 2 * N := by
      have h₁ := hN f hf i
      have h₂ := hN g hg i
      change A.positive.card + A.negative.card ≤ N at h₁
      change B.positive.card + B.negative.card ≤ N at h₂
      simp only [Multiset.card_add]
      omega
    rw [← ENNReal.ofNNReal_finsetSum]
    refine (ENNReal.coe_le_coe.mpr hs).trans ?_
    have hn' : (((A.positive + B.negative).card : ℕ) : ℝ≥0∞) ≤ 2 * (N : ℝ≥0∞) := by
      exact_mod_cast hcount
    push_cast
    rw [mul_left_comm, ← mul_assoc]
    gcongr
  have hmeas : OT (muHil k i f) (muHil k i g) ≤ signedWasserstein A B := by
    change OT (signedBarcodeMeasure A.reduce) (signedBarcodeMeasure B.reduce) ≤ _
    rw [signedBarcodeMeasure_reduce_eq, signedBarcodeMeasure_reduce_eq, proposition6_11 A B hm]
    exact ot_le_kantorovich _ _
  refine hmeas.trans (hcost.trans ?_)
  push_cast
  simp only [mul_assoc, δ, edist_nndist, le_refl]

def filtrationLp (p : ℝ≥0∞) (f : Filt n S) : PiLp p (fun _ : S.Simplex × Fin n => ℝ) :=
  WithLp.toLp p (fun x => f x.1 x.2)

theorem propositionE_3_lp (i : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ L : ℝ≥0, ∀ f ∈ Fil n S, ∀ g ∈ Fil n S,
      OT (muHil k i f) (muHil k i g) ≤ L * edist (filtrationLp p f) (filtrationLp p g) := by
  obtain ⟨L, hL⟩ := propositionE_3 k (S := S) i
  refine ⟨L, fun f hf g hg => (hL f hf g hg).trans ?_⟩
  gcongr
  rw [edist_pi_le_iff]
  intro σ
  rw [edist_pi_le_iff]
  intro j
  exact PiLp.edist_apply_le (filtrationLp p f) (filtrationLp p g) (σ, j)

private theorem lexSort_coe (B : Multiset (Grade n)) : Multiset.ofList (lexSort B) = B := by
  unfold lexSort
  rw [← Multiset.map_coe, Multiset.sort_eq]
  erw [Multiset.map_map]
  exact Multiset.map_id (show Multiset (Fin n → ℝ) from B)

private theorem lexSort_length (B : Multiset (Grade n)) : (lexSort B).length = B.card :=
  congrArg Multiset.card (lexSort_coe B)

theorem propositionE_4_representative (i : ℕ) (E' : SignedMeasure (Grade n) → ℝ) :
    ∃ E : (IndMass k i n S → ℝ) → ℝ,
      ∀ f ∈ Fil n S, E' (muHil k i f) = E (sortHil k i f) := by
  classical
  have recover (f g : Filt n S) (hf : f ∈ Fil n S) (hg : g ∈ Fil n S)
      (he : sortHil k i f = sortHil k i g) : muHil k i f = muHil k i g := by
    let c : RCode n S := ⟨code f, f, hf, rfl⟩
    have hfc : code f = c.1 := rfl
    have hgc : code g = c.1 := by
      have e := congrFun he (.inl c)
      simp only [sortHil, if_pos hfc] at e
      by_contra h
      simp [h] at e
    have hrep : rep c ∈ Fil n S := c.2.choose_spec.1
    have hcode : code (rep c) = c.1 := c.2.choose_spec.2
    have hcountf := lemmaD_2 k i hrep f (mem_cell_iff_code.mpr (hfc.trans hcode.symm))
    have hcountg := lemmaD_2 k i hrep g (mem_cell_iff_code.mpr (hgc.trans hcode.symm))
    have hp : (hilBarcode k i f).positive = (hilBarcode k i g).positive := by
      have hl₁ : (lexSort (hilBarcode k i f).positive).length = pCount k i c :=
        (lexSort_length _).trans hcountf.1
      have hl₂ : (lexSort (hilBarcode k i g).positive).length = pCount k i c :=
        (lexSort_length _).trans hcountg.1
      have e := List.ext_getElem (hl₁.trans hl₂.symm) (fun j hj₁ hj₂ => by
        funext l
        have h := congrFun he (.inr ⟨c, (.inl ⟨j, hl₁ ▸ hj₁⟩, l)⟩)
        simpa only [sortHil, if_pos hfc, if_pos hgc, List.getD_eq_getElem _ _ hj₁,
          List.getD_eq_getElem _ _ hj₂] using h)
      exact (lexSort_coe _).symm.trans ((congrArg Multiset.ofList e).trans (lexSort_coe _))
    have hn : (hilBarcode k i f).negative = (hilBarcode k i g).negative := by
      have hl₁ : (lexSort (hilBarcode k i f).negative).length = qCount k i c :=
        (lexSort_length _).trans hcountf.2
      have hl₂ : (lexSort (hilBarcode k i g).negative).length = qCount k i c :=
        (lexSort_length _).trans hcountg.2
      have e := List.ext_getElem (hl₁.trans hl₂.symm) (fun j hj₁ hj₂ => by
        funext l
        have h := congrFun he (.inr ⟨c, (.inr ⟨j, hl₁ ▸ hj₁⟩, l)⟩)
        simpa only [sortHil, if_pos hfc, if_pos hgc, List.getD_eq_getElem _ _ hj₁,
          List.getD_eq_getElem _ _ hj₂] using h)
      exact (lexSort_coe _).symm.trans ((congrArg Multiset.ofList e).trans (lexSort_coe _))
    exact congrArg₂ (fun p q => signedBarcodeMeasure (⟨p, q⟩ : SignedBarcode n)) hp hn
  refine ⟨fun x => if h : ∃ f ∈ Fil n S, sortHil k i f = x then E' (muHil k i h.choose) else 0,
    fun f hf => ?_⟩
  have h : ∃ g ∈ Fil n S, sortHil k i g = sortHil k i f := ⟨f, hf, rfl⟩
  dsimp only
  rw [dite_eq_left h, recover f h.choose hf h.choose_spec.1 h.choose_spec.2.symm]

/-- Proposition E.4. If `E'` is locally Lipschitz on discrete signed measures and
`E' ∘ µ^Hil = E ∘ sortHil` on `Filₙ(K)`, then `E ∘ sortHil` is locally Lipschitz on `Filₙ(K)`.
Result used: Proposition E.3. -/
theorem propositionE_4 (i : ℕ) (E' : SignedMeasure (Grade n) → ℝ) (hE' : LocallyLipschitzDSM E')
    (E : (IndMass k i n S → ℝ) → ℝ)
    (hE : ∀ f ∈ Fil n S, E' (muHil k i f) = E (sortHil k i f)) :
    LocallyLipschitzOn (Fil n S) (fun f => E (sortHil k i f)) := by
  obtain ⟨L, hL⟩ := propositionE_3 k (S := S) i
  intro f hf
  obtain ⟨M, ε, hε, hM⟩ := hE' (muHil k i f) (definition2_5 k i hf).1
  let C := max L 1
  have hC : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show C ≠ 0 from by dsimp [C]; positivity)
  have hc : (L : ℝ≥0∞) ≤ C := by exact_mod_cast (le_max_left L 1)
  refine ⟨M * L, Fil n S ∩ Metric.eball f (ε / C), ?_, ?_⟩
  · exact inter_mem_nhdsWithin _ (Metric.eball_mem_nhds f (ENNReal.div_pos hε.ne' (by simp)))
  · intro g hg g' hg'
    have near (x : Filt n S) (hx : x ∈ Fil n S ∩ Metric.eball f (ε / C)) :
        OT (muHil k i f) (muHil k i x) < ε := by
      refine ((hL f hf x hx.1).trans (mul_left_mono hc)).trans_lt ?_
      change (C : ℝ≥0∞) * edist f x < ε
      rw [mul_comm, ← ENNReal.lt_div_iff_mul_lt (Or.inl hC) (Or.inl (by simp))]
      exact Metric.mem_eball'.mp hx.2
    change edist (E (sortHil k i g)) (E (sortHil k i g')) ≤ _
    rw [← hE g hg.1, ← hE g' hg'.1, edist_dist, Real.dist_eq]
    exact (hM _ _ (definition2_5 k i hg.1).1 (definition2_5 k i hg'.1).1 (near g hg)
      (near g' hg')).trans (by push_cast; rw [mul_assoc]; gcongr; exact hL _ hg.1 _ hg'.1)

open CategoryTheory in
private theorem homology_eval_finrank_eq {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (a : SimplicialFiltration S P) (b : SimplicialFiltration S Q) (r : P) (s : Q) (i : ℕ)
    (h : ∀ σ, a.grade σ ≤ r ↔ b.grade σ ≤ s) :
    Module.finrank k ((a.homology k i).obj r) = Module.finrank k ((b.homology k i).obj s) := by
  obtain ⟨φ, hφ⟩ := chain_inclusion k a b r s fun σ => (h σ).mp
  obtain ⟨ψ, hψ⟩ := chain_inclusion k b a s r fun σ => (h σ).mpr
  have h₁ : φ ≫ ψ = 𝟙 _ := by
    ext j x
    apply Subtype.ext
    exact (hψ j _).trans (hφ j x)
  have h₂ : ψ ≫ φ = 𝟙 _ := by
    ext j x
    apply Subtype.ext
    exact (hφ j _).trans (hψ j x)
  let e := HomologicalComplex.homologyMapIso ⟨φ, ψ, h₁, h₂⟩ i
  let e₁ := ((a.complex k).sc i).mapHomologyIso ((evaluation P (ModuleCat k)).obj r)
  let e₂ := ((b.complex k).sc i).mapHomologyIso ((evaluation Q (ModuleCat k)).obj s)
  exact (e₁.symm ≪≫ e ≪≫ e₂).toLinearEquiv.finrank_eq

/-- Example 3.22, footnote 1. The total mass of `µ^Hil_{Hᵢ(f)}` does not depend on `f`. -/
theorem example3_22_mass (i : ℕ) {f g : Filt n S} (hf : f ∈ Fil n S) (hg : g ∈ Fil n S) :
    (hilBarcode k i f).mass = (hilBarcode k i g).mass := by
  have _ := hf
  have _ := hg
  let a := ofFilt f
  let b := ofFilt g
  let U := (Finset.univ.image a.grade) ∪ (Finset.univ.image b.grade) ∪
    (hilBarcode k i f).positive.toFinset ∪ (hilBarcode k i f).negative.toFinset ∪
    (hilBarcode k i g).positive.toFinset ∪ (hilBarcode k i g).negative.toFinset
  let r : Grade n := fun j => ∑ x ∈ U, |x j|
  have hr {x : Grade n} (hx : x ∈ U) : x ≤ r := by
    intro j
    exact (le_abs_self _).trans (Finset.single_le_sum (fun y _ => abs_nonneg (y j)) hx)
  have hall (σ : S.Simplex) : a.grade σ ≤ r ↔ b.grade σ ≤ r := by
    constructor <;> intro _ <;> apply hr <;> simp [U]
  have hdim : hilbert (persHom k i f) r = hilbert (persHom k i g) r := by
    unfold hilbert
    exact_mod_cast homology_eval_finrank_eq k a b r r i hall
  have hmass (B : SignedBarcode n) (hp : ∀ x ∈ B.positive, x ≤ r)
      (hn : ∀ x ∈ B.negative, x ≤ r) : signedHilbert B r = B.mass := by
    unfold signedHilbert barcodeHilbert SignedBarcode.mass
    rw [Multiset.filter_eq_self.mpr hp, Multiset.filter_eq_self.mpr hn]
  have hf' := congrFun (proposition5_2 (P2306_03801.lemma2 (k := k) a i)).1 r
  have hg' := congrFun (proposition5_2 (P2306_03801.lemma2 (k := k) b i)).1 r
  change signedHilbert (hilBarcode k i f) r = _ at hf'
  change signedHilbert (hilBarcode k i g) r = _ at hg'
  rw [← hmass _ (fun x hx => hr (by simp [U, hx])) (fun x hx => hr (by simp [U, hx])),
    ← hmass _ (fun x hx => hr (by simp [U, hx])) (fun x hx => hr (by simp [U, hx]))]
  exact hf'.trans (hdim.trans hg'.symm)

private theorem barcode_integrable (ψ : Grade n → ℝ) (A : Barcode n) :
    Integrable ψ (barcodeMeasure A) := by
  unfold barcodeMeasure
  apply integrable_finsetSum_measure.mpr
  intro j _
  exact integrable_dirac (by simp)

private theorem barcode_integral (ψ : Grade n → ℝ) (A : Barcode n) :
    (∫ x, ψ x ∂(barcodeMeasure A)) = (A.map ψ).sum := by
  unfold barcodeMeasure
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac]
  change (Finset.univ.val.map (fun j : A => ψ (barcodeGrade j))).sum = _
  exact congrArg Multiset.sum (Multiset.map_univ A ψ)

private theorem signedBarcodeMeasure_cross (B B' : SignedBarcode n) :
    signedBarcodeMeasure ⟨B.positive + B'.negative, B.negative + B'.positive⟩ =
      signedBarcodeMeasure B - signedBarcodeMeasure B' := by
  let f : Grade n → SignedMeasure (Grade n) := fun x => VectorMeasure.dirac x 1
  have hs (A : Barcode n) : (∑ j : A, f (barcodeGrade j)) = (A.map f).sum :=
    congrArg Multiset.sum (Multiset.map_univ A f)
  unfold signedBarcodeMeasure
  change (∑ j : (B.positive + B'.negative : Barcode n), f (barcodeGrade j)) -
    (∑ j : (B.negative + B'.positive : Barcode n), f (barcodeGrade j)) =
    ((∑ j : B.positive, f (barcodeGrade j)) - ∑ j : B.negative, f (barcodeGrade j)) -
      ((∑ j : B'.positive, f (barcodeGrade j)) - ∑ j : B'.negative, f (barcodeGrade j))
  simp only [hs, Multiset.map_add, Multiset.sum_add]
  abel

private theorem ot_matching_add_le (A B C D : Barcode n) :
    (⨅ e : (A + C).ToType ≃ (B + D).ToType, ∑ i, edist (barcodeGrade i) (barcodeGrade (e i))) ≤
      (⨅ e : A.ToType ≃ B.ToType, ∑ i, edist (barcodeGrade i) (barcodeGrade (e i))) +
        (⨅ e : C.ToType ≃ D.ToType, ∑ i, edist (barcodeGrade i) (barcodeGrade (e i))) := by
  rw [ENNReal.iInf_add]
  refine le_iInf fun e => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun f => ?_
  let u (P Q : Barcode n) : P.ToType ⊕ Q.ToType ≃ (P + Q).ToType :=
    (Equiv.sigmaSumDistrib (fun x => Fin (P.count x)) (fun x => Fin (Q.count x))).symm.trans
      (Equiv.sigmaCongrRight fun x => finSumFinEquiv.trans (finCongr (Multiset.count_add x P Q).symm))
  have hu (P Q : Barcode n) (i : P.ToType ⊕ Q.ToType) :
      barcodeGrade (u P Q i) = Sum.elim barcodeGrade barcodeGrade i := by
    cases i <;> rfl
  let p := ((u A C).symm.trans (Equiv.sumCongr e f)).trans (u B D)
  let c : A.ToType ⊕ C.ToType → ℝ≥0∞ := Sum.elim
    (fun i => edist (barcodeGrade i) (barcodeGrade (e i)))
    (fun i => edist (barcodeGrade i) (barcodeGrade (f i)))
  have hs := Fintype.sum_equiv (u A C) c (fun i => edist (barcodeGrade i) (barcodeGrade (p i)))
    (by rintro (i | i) <;> simp [c, p, hu])
  exact (iInf_le _ p).trans_eq (hs.symm.trans (Fintype.sum_sum_type c))

private theorem ot_removeNone_cost_le {α β : Type*} [Fintype α] [Fintype β]
    (a : α → Grade n) (b : β → Grade n) (x : Grade n) (e : Option α ≃ Option β) :
    (∑ i, edist (a i) (b (e.removeNone i))) ≤
      ∑ i, edist (i.elim x a) ((e i).elim x b) := by
  let f : Option α → ℝ≥0∞ := fun i => edist (i.elim x a) ((e i).elim x b)
  let g : α → ℝ≥0∞ := fun i => edist (a i) (b (e.removeNone i))
  change (∑ i, g i) ≤ ∑ i, f i
  rw [Fintype.sum_option]
  have heq (i : α) (hi : e (some i) ≠ none) : g i = f (some i) := by
    obtain ⟨j, hj⟩ : ∃ j, e (some i) = some j := by
      cases h : e (some i) with
      | none => exact (hi h).elim
      | some j => exact ⟨j, rfl⟩
    have h := e.removeNone_some ⟨j, hj⟩
    simp only [f, g, ← h, Option.elim_some]
  cases hz : e.symm none with
  | none =>
    have hs : (∑ i, g i) = ∑ i, f (some i) := by
      refine Finset.sum_congr rfl fun i _ => heq i fun hi => ?_
      have h := e.symm_apply_apply (some i)
      rw [hi, hz] at h
      cases h
    rw [hs]
    exact le_add_left (le_refl _)
  | some z =>
    have hez : e (some z) = none := by rw [← hz, Equiv.apply_symm_apply]
    have hshortcut : g z ≤ f none + f (some z) := by
      dsimp only [f, g]
      rw [← e.removeNone_none hez, hez]
      simpa only [Option.elim_none, Option.elim_some, add_comm] using
        edist_triangle (a z) x (b (e.removeNone z))
    have hs : (∑ i ∈ Finset.univ.erase z, g i) = ∑ i ∈ Finset.univ.erase z, f (some i) := by
      refine Finset.sum_congr rfl fun i hi => heq i fun h => ?_
      exact (Finset.mem_erase.mp hi).1 (Option.some.inj (e.injective (h.trans hez.symm)))
    rw [← Finset.sum_erase_add _ g (Finset.mem_univ z),
      ← Finset.sum_erase_add _ (fun i => f (some i)) (Finset.mem_univ z), hs]
    calc
      _ ≤ (∑ i ∈ Finset.univ.erase z, f (some i)) + (f none + f (some z)) := by gcongr
      _ = _ := by ac_rfl

private theorem ot_matching_cancel_le (A B C : Barcode n) :
    (⨅ e : A.ToType ≃ B.ToType, ∑ i, edist (barcodeGrade i) (barcodeGrade (e i))) ≤
      ⨅ e : (A + C).ToType ≃ (B + C).ToType, ∑ i, edist (barcodeGrade i) (barcodeGrade (e i)) := by
  let W := fun (U V : Barcode n) =>
    ⨅ e : U.ToType ≃ V.ToType, ∑ i, edist (barcodeGrade i) (barcodeGrade (e i))
  change W A B ≤ W (A + C) (B + C)
  induction C using Multiset.induction_on with
  | empty => rw [add_zero, add_zero]
  | cons x C ih =>
    rw [Multiset.add_cons, Multiset.add_cons]
    unfold W at *
    refine ih.trans (le_iInf fun e => ?_)
    let u := (Multiset.consEquiv (m := A + C) (v := x)).symm
    let v := (Multiset.consEquiv (m := B + C) (v := x)).symm
    let p := (u.trans e).trans v.symm
    have hg (D : Barcode n) (i : Option D.ToType) :
        barcodeGrade ((Multiset.consEquiv (m := D) (v := x)).symm i) = i.elim x barcodeGrade := by
      cases i <;> rfl
    have hsum := Fintype.sum_equiv u
      (fun i => edist (i.elim x barcodeGrade) ((p i).elim x barcodeGrade))
      (fun i => edist (barcodeGrade i) (barcodeGrade (e i))) (by
        intro i
        have hp : v (p i) = e (u i) := v.apply_symm_apply _
        rw [← hp, hg, hg])
    exact (iInf_le _ p.removeNone).trans
      ((ot_removeNone_cost_le barcodeGrade barcodeGrade x p).trans_eq hsum)

open private multiplicity_pos sum_div_multiplicity bistochastic_cost_bound from P2112_11901.Transport in
private theorem ot_lift_cost (B C : Barcode n) (e : B ≃ C)
    (a : Grade n × Grade n → ℝ) (ha : ∀ p, 0 ≤ a p)
    (hrow : ∀ i : B, (∑ y ∈ Finset.univ.image (fun j : C => barcodeGrade j),
      a (barcodeGrade i, y)) = (Finset.univ.filter fun j : B => barcodeGrade j = barcodeGrade i).card)
    (hcol : ∀ j : C, (∑ x ∈ Finset.univ.image (fun i : B => barcodeGrade i),
      a (x, barcodeGrade j)) = (Finset.univ.filter fun i : C => barcodeGrade i = barcodeGrade j).card) :
    (⨅ f : B.ToType ≃ C.ToType, ∑ i, edist (barcodeGrade i) (barcodeGrade (f i))).toReal ≤
      ∑ x ∈ Finset.univ.image (fun i : B => barcodeGrade i),
        ∑ y ∈ Finset.univ.image (fun j : C => barcodeGrade j), a (x, y) * (edist x y).toReal := by
  let g : B → Grade n := barcodeGrade
  let k : C → Grade n := barcodeGrade
  let ng (x : Grade n) : ℝ := (Finset.univ.filter fun i => g i = x).card
  let nk (y : Grade n) : ℝ := (Finset.univ.filter fun j => k j = y).card
  let M (i : B) (j : C) : ℝ := (a (g i, k j) / ng (g i)) / nk (k j)
  let N : Matrix B B ℝ := fun i j => M i (e j)
  have hg (i : B) := multiplicity_pos g (Finset.mem_image_of_mem g (Finset.mem_univ i))
  have hk (j : C) := multiplicity_pos k (Finset.mem_image_of_mem k (Finset.mem_univ j))
  have hN : N ∈ doublyStochastic ℝ B := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨?_, ?_, ?_⟩
    · intro i j
      exact div_nonneg (div_nonneg (ha _) (hg i).le) (hk (e j)).le
    · intro i
      change (∑ j : B, M i (e j)) = 1
      rw [e.sum_comp (M i)]
      show (∑ j : C, (a (g i, k j) / ng (g i)) / nk (k j)) = 1
      rw [sum_div_multiplicity k (fun y => a (g i, y) / ng (g i)),
        ← Finset.sum_div, hrow i, div_self (hg i).ne']
    · intro j
      change (∑ i : B, M i (e j)) = 1
      simp only [M, div_div]
      simp_rw [mul_comm _ (nk (k (e j))), ← div_div]
      rw [sum_div_multiplicity g (fun x => a (x, k (e j)) / nk (k (e j))),
        ← Finset.sum_div, hcol (e j), div_self (hk (e j)).ne']
  let D : Matrix B B ℝ := fun i j => (edist (g i) (k (e j))).toReal
  have hp (σ : Equiv.Perm B) :
      (⨅ f : B.ToType ≃ C.ToType, ∑ i, edist (g i) (k (f i))).toReal ≤ ∑ i, D i (σ i) := by
    have hh := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _ => edist_ne_top (g i) (k ((σ.trans e) i))))
      (iInf_le (fun f : B.ToType ≃ C.ToType => ∑ i, edist (g i) (k (f i))) (σ.trans e))
    rw [ENNReal.toReal_sum (fun _ _ => edist_ne_top _ _)] at hh
    exact hh
  refine (bistochastic_cost_bound N D hN _ hp).trans_eq ?_
  change (∑ i : B, ∑ j : B, M i (e j) * (edist (g i) (k (e j))).toReal) = _
  have he (i : B) : (∑ j : B, M i (e j) * (edist (g i) (k (e j))).toReal) =
      ∑ j : C, M i j * (edist (g i) (k j)).toReal :=
    e.sum_comp (fun j => M i j * (edist (g i) (k j)).toReal)
  simp_rw [he]
  have hr (i : B) : (∑ j : C, M i j * (edist (g i) (k j)).toReal) =
      (∑ y ∈ Finset.univ.image k, a (g i, y) * (edist (g i) y).toReal) / ng (g i) := by
    calc
      _ = ∑ j : C, (a (g i, k j) * (edist (g i) (k j)).toReal / ng (g i)) / nk (k j) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [M, div_eq_mul_inv]
        ring
      _ = _ := by
        rw [sum_div_multiplicity k (fun y => a (g i, y) * (edist (g i) y).toReal / ng (g i)),
          ← Finset.sum_div]
  simp_rw [hr]
  exact sum_div_multiplicity g (fun x => ∑ y ∈ Finset.univ.image k, a (x, y) * (edist x y).toReal)

open private barcodeMeasure_finite matching_coupling finite_atoms finite_lintegral coupled_support atom_map_fst atom_map_snd barcode_atom_real from P2112_11901.Transport in
private theorem ot_matching_eq (B C : Barcode n) (h : B.card = C.card) :
    P2306_03801.couplingCost (fun x y => edist x y) (barcodeMeasure B) (barcodeMeasure C) =
      ⨅ e : B.ToType ≃ C.ToType, ∑ i, edist (barcodeGrade i) (barcodeGrade (e i)) := by
  unfold P2306_03801.couplingCost
  refine Eq.symm (le_antisymm (le_iInf fun ψ => le_iInf fun hψ => ?_) ?_)
  · let e : B ≃ C := Fintype.equivOfCardEq (by simpa using h)
    have := barcodeMeasure_finite B
    have : IsFiniteMeasure ψ := ⟨by
      calc
        ψ Set.univ = (ψ.map Prod.fst) Set.univ := by rw [Measure.map_apply measurable_fst
          MeasurableSet.univ, Set.preimage_univ]
        _ < ∞ := by rw [hψ.1]; exact measure_lt_top _ _⟩
    let g : B → Grade n := barcodeGrade
    let k : C → Grade n := barcodeGrade
    let S := Finset.univ.image g
    let T := Finset.univ.image k
    let a (p : Grade n × Grade n) : ℝ≥0∞ := ψ {p}
    have ha (p : Grade n × Grade n) : a p ≠ ∞ := measure_ne_top _ _
    have hA : ψ = ∑ p ∈ S ×ˢ T, a p • Measure.dirac p :=
      finite_atoms ψ _ (coupled_support B C ψ hψ)
    have hrow (i : B) : (∑ y ∈ T, (a (g i, y)).toReal) =
        (Finset.univ.filter fun j => g j = g i).card := by
      have hr : (ψ.map Prod.fst) {g i} = ∑ y ∈ T, a (g i, y) := by
        conv_lhs => rw [hA]
        exact atom_map_fst S T a _ (Finset.mem_image_of_mem g (Finset.mem_univ i))
      rw [hψ.1] at hr
      rw [← ENNReal.toReal_sum (fun y _ => ha (g i, y)), ← hr]
      exact barcode_atom_real B (g i)
    have hcol (j : C) : (∑ x ∈ S, (a (x, k j)).toReal) =
        (Finset.univ.filter fun i => k i = k j).card := by
      have hc : (ψ.map Prod.snd) {k j} = ∑ x ∈ S, a (x, k j) := by
        conv_lhs => rw [hA]
        exact atom_map_snd S T a _ (Finset.mem_image_of_mem k (Finset.mem_univ j))
      rw [hψ.2] at hc
      rw [← ENNReal.toReal_sum (fun x _ => ha (x, k j)), ← hc]
      exact barcode_atom_real C (k j)
    have hcost : (∫⁻ z, edist z.1 z.2 ∂ψ) = ∑ x ∈ S, ∑ y ∈ T, a (x, y) * edist x y := by
      conv_lhs => rw [hA]
      rw [finite_lintegral, Finset.sum_product]
    have hf (x y : Grade n) : a (x, y) * edist x y ≠ ∞ :=
      ENNReal.mul_ne_top (ha (x, y)) (edist_ne_top _ _)
    have hf' (x : Grade n) : (∑ y ∈ T, a (x, y) * edist x y) ≠ ∞ :=
      ENNReal.sum_ne_top.mpr fun y _ => hf x y
    have hw : (⨅ f : B.ToType ≃ C.ToType, ∑ i, edist (g i) (k (f i))) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => edist_ne_top _ _)
        (iInf_le (fun f : B.ToType ≃ C.ToType => ∑ i, edist (g i) (k (f i))) e)
    rw [hcost, ← ENNReal.toReal_le_toReal hw (ENNReal.sum_ne_top.mpr fun x _ => hf' x)]
    rw [ENNReal.toReal_sum (fun x _ => hf' x)]
    simp_rw [ENNReal.toReal_sum (fun y _ => hf _ y), ENNReal.toReal_mul]
    exact ot_lift_cost B C e (fun p => (a p).toReal) (fun _ => ENNReal.toReal_nonneg) hrow hcol
  · apply le_iInf
    intro e
    let ψ : Measure (Grade n × Grade n) := ∑ i : B, Measure.dirac (barcodeGrade i, barcodeGrade (e i))
    calc
      _ ≤ ∫⁻ z, edist z.1 z.2 ∂ψ :=
        (iInf_le _ ψ).trans (iInf_le _ (matching_coupling B C e))
      _ = _ := by
        simp only [ψ, ← Measure.sum_fintype, lintegral_sum_measure, lintegral_dirac, tsum_fintype]

private theorem ot_matching_signed (D : SignedBarcode n) :
    P2306_03801.krNormWith (fun x y => edist x y) (signedBarcodeMeasure D) =
      ⨅ e : D.positive.ToType ≃ D.negative.ToType, ∑ i, edist (barcodeGrade i) (barcodeGrade (e i)) := by
  let W := fun (U V : Barcode n) =>
    ⨅ e : U.ToType ≃ V.ToType, ∑ i, edist (barcodeGrade i) (barcodeGrade (e i))
  change _ = W D.positive D.negative
  have hj := signedBarcodeMeasure_jordan D
  let A := D.reduce.positive
  let B := D.reduce.negative
  have hs (E : Barcode n) : W E E = 0 := by
    exact bot_unique ((iInf_le _ (Equiv.refl E.ToType)).trans_eq (by simp))
  have hp : A + D.positive ∩ D.negative = D.positive := Multiset.sub_add_inter _ _
  have hn : B + D.positive ∩ D.negative = D.negative := by
    rw [Multiset.inter_comm]
    exact Multiset.sub_add_inter _ _
  let E := D.positive ∩ D.negative
  have hAB : W A B = W D.positive D.negative := by
    rw [← show A + E = D.positive from hp, ← show B + E = D.negative from hn]
    refine le_antisymm (ot_matching_cancel_le A B E) ?_
    have h : W (A + E) (B + E) ≤ W A B + W E E := ot_matching_add_le A B E E
    rwa [hs, add_zero] at h
  rw [← hAB]
  unfold W
  by_cases hc : A.card = B.card
  · unfold P2306_03801.krNormWith
    rw [hj.1, hj.2]
    exact ot_matching_eq A B hc
  · have hno : IsEmpty (A.ToType ≃ B.ToType) :=
      ⟨fun e => hc (by simpa using Fintype.card_congr e)⟩
    rw [iInf_of_empty]
    unfold P2306_03801.krNormWith P2306_03801.couplingCost
    rw [hj.1, hj.2]
    refine top_unique (le_iInf fun γ => le_iInf fun hγ => ?_)
    exfalso
    apply hc
    have hm {E : Barcode n} : barcodeMeasure E Set.univ = E.card := by
      simp [barcodeMeasure, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ]
    have hm' : barcodeMeasure A Set.univ = barcodeMeasure B Set.univ := by
      rw [← hγ.1, ← hγ.2, Measure.map_apply measurable_fst MeasurableSet.univ,
        Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, Set.preimage_univ]
    exact_mod_cast (hm (E := A)).symm.trans (hm'.trans (hm (E := B)))

/-- Example 3.22. For a fixed discrete signed measure `ν`, the map `µ ↦ OT(µ, ν)` is
`1`-Lipschitz: it satisfies the triangle inequality on discrete signed measures. -/
theorem example3_22 (μ μ' ν : SignedMeasure (Grade n)) (hμ : P2306_03801.IsPointMeasure μ)
    (hμ' : P2306_03801.IsPointMeasure μ') (hν : P2306_03801.IsPointMeasure ν) :
    OT μ ν ≤ OT μ μ' + OT μ' ν := by
  obtain ⟨A, rfl⟩ := hμ
  obtain ⟨B, rfl⟩ := hμ'
  obtain ⟨C, rfl⟩ := hν
  unfold OT
  rw [← signedBarcodeMeasure_cross A C, ← signedBarcodeMeasure_cross A B,
    ← signedBarcodeMeasure_cross B C, ot_matching_signed, ot_matching_signed, ot_matching_signed]
  let W := fun (U V : Barcode n) =>
    ⨅ e : U.ToType ≃ V.ToType, ∑ i, edist (barcodeGrade i) (barcodeGrade (e i))
  change W (A.positive + C.negative) (A.negative + C.positive) ≤
    W (A.positive + B.negative) (A.negative + B.positive) +
      W (B.positive + C.negative) (B.negative + C.positive)
  have h : W _ _ ≤ W _ _ + W _ _ := ot_matching_add_le
    (A.positive + B.negative) (A.negative + B.positive)
    (B.positive + C.negative) (B.negative + C.positive)
  rw [show (A.positive + B.negative) + (B.positive + C.negative) =
      (A.positive + C.negative) + (B.positive + B.negative) by ac_rfl,
    show (A.negative + B.positive) + (B.negative + C.positive) =
      (A.negative + C.positive) + (B.positive + B.negative) by ac_rfl] at h
  exact (ot_matching_cancel_le _ _ _).trans h

private theorem barIntegral_reduce (ψ : Grade n → ℝ) (B : SignedBarcode n) :
    barIntegral ψ B.reduce = barIntegral ψ B := by
  have h₁ := congrArg (fun A : Barcode n => (A.map ψ).sum)
    (Multiset.sub_add_inter B.positive B.negative)
  have h₂ := congrArg (fun A : Barcode n => (A.map ψ).sum)
    (Multiset.sub_add_inter B.negative B.positive)
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.inter_comm B.negative B.positive] at h₁ h₂
  unfold barIntegral SignedBarcode.reduce
  dsimp at h₁ h₂ ⊢
  linarith

/-- Example 3.23. For a Lipschitz `ψ : ℝⁿ → ℝ`, the map `µ ↦ ∫ ψ dµ` is Lipschitz for `OT` on
discrete signed measures.

**Change.** Requires a positive Lipschitz constant `L`. The bound at `L = 0` would fail for a nonzero constant `ψ` and different total masses because `0 · ∞ = 0`. -/
theorem example3_23 (L : ℝ≥0) (hL : 0 < L) (ψ : Grade n → ℝ) (hψ : LipschitzWith L ψ)
    (B B' : SignedBarcode n) :
    ENNReal.ofReal |barIntegral ψ B - barIntegral ψ B'| ≤
      L * OT (signedBarcodeMeasure B) (signedBarcodeMeasure B') := by
  let D : SignedBarcode n := ⟨B.positive + B'.negative, B.negative + B'.positive⟩
  have hD : barIntegral ψ D = barIntegral ψ B - barIntegral ψ B' := by
    simp only [D, barIntegral, Multiset.map_add, Multiset.sum_add]
    abel
  rw [← hD, ← barIntegral_reduce ψ D]
  unfold OT P2306_03801.krNormWith P2306_03801.couplingCost
  rw [← signedBarcodeMeasure_cross B B']
  change _ ≤ (L : ℝ≥0∞) * ⨅ γ : Measure (Grade n × Grade n),
    ⨅ _ : γ.map Prod.fst = (signedBarcodeMeasure D).toJordanDecomposition.posPart ∧
      γ.map Prod.snd = (signedBarcodeMeasure D).toJordanDecomposition.negPart,
      ∫⁻ z, edist z.1 z.2 ∂γ
  rw [(signedBarcodeMeasure_jordan D).1, (signedBarcodeMeasure_jordan D).2,
    ENNReal.mul_iInf_of_ne (by simpa using ne_of_gt hL) ENNReal.coe_ne_top]
  refine le_iInf fun γ => ?_
  rw [ENNReal.mul_iInf_of_ne (by simpa using ne_of_gt hL) ENNReal.coe_ne_top]
  refine le_iInf fun hγ => ?_
  have hp : Integrable ψ (γ.map Prod.fst) := hγ.1 ▸ barcode_integrable ψ D.reduce.positive
  have hn : Integrable ψ (γ.map Prod.snd) := hγ.2 ▸ barcode_integrable ψ D.reduce.negative
  have hfun : barIntegral ψ D.reduce = ∫ z : Grade n × Grade n, (ψ z.1 - ψ z.2) ∂γ := by
    change _ = ∫ z, (ψ ∘ Prod.fst) z - (ψ ∘ Prod.snd) z ∂γ
    rw [integral_sub (hp.comp_measurable measurable_fst) (hn.comp_measurable measurable_snd)]
    change _ = (∫ z : Grade n × Grade n, ψ z.1 ∂γ) - ∫ z : Grade n × Grade n, ψ z.2 ∂γ
    rw [← integral_map measurable_fst.aemeasurable hp.aestronglyMeasurable,
      ← integral_map measurable_snd.aemeasurable hn.aestronglyMeasurable, hγ.1, hγ.2,
      barcode_integral, barcode_integral]
    rfl
  rw [hfun, ← Real.norm_eq_abs, ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact lintegral_mono fun z => by simpa only [edist_eq_enorm_sub] using hψ z.1 z.2

end P2406_07224
