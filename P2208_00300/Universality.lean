import P2208_00300.RankStability

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def ModuleIsoSetoid (n : ℕ) (k : Type) [Field k] : Setoid (PM n k) where
  r M N := Nonempty (M ≅ N)
  iseqv := ⟨fun M => ⟨Iso.refl M⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev ModuleIsoClass (n : ℕ) (k : Type) [Field k] := Quotient (ModuleIsoSetoid n k)

def IsIndecomposable (M : PM n k) : Prop :=
  PointwiseFinite M ∧ ¬ IsZero M ∧
    ∀ P Q : PM n k, Nonempty (M ≅ P ⊞ Q) → IsZero P ∨ IsZero Q

abbrev ModuleBar (n : ℕ) (k : Type) [Field k] :=
  {c : ModuleIsoClass n k // ∃ M : PM n k, Quotient.mk (ModuleIsoSetoid n k) M = c ∧ IsIndecomposable M}

abbrev ModuleBarcode (n : ℕ) (k : Type) [Field k] := Multiset (ModuleBar n k)

structure SignedModuleBarcode (n : ℕ) (k : Type) [Field k] where
  positive : ModuleBarcode n k
  negative : ModuleBarcode n k

def ModuleBar.representative (b : ModuleBar n k) : PM n k := Classical.choose b.property

private theorem interval_value_zero (I : GradeInterval n) {r : Grade n}
    (hr : r ∉ I.support) (x : intervalValue k I r) : (x : k) = 0 := by
  have hb : intervalValue k I r ≤ (⊥ : Submodule k k) := by
    unfold intervalValue
    rw [ite_eq_right hr]
  exact (Submodule.mem_bot k).mp (hb x.property)

private theorem interval_basis_mem (I : GradeInterval n) (r : I.support) : (1 : k) ∈ intervalValue k I r := by
  simp [intervalValue, r.property]

private theorem interval_map_val (I : GradeInterval n) {r s : Grade n} (f : r ⟶ s)
    (hs : s ∈ I.support) (x : intervalValue k I r) :
    ((intervalMap I f).hom x : k) = (x : k) := by
  simp [intervalMap, hs]

private theorem interval_end_scalar (I : GradeInterval n) (f : intervalModule k I ⟶ intervalModule k I) :
    ∃ a : k, ∀ r (x : intervalValue k I r),
      (show intervalValue k I r from (f.app r).hom x).val = (x : k) * a := by
  let unit (r : I.support) : intervalValue k I r := ⟨1, interval_basis_mem I r⟩
  let g (s : Grade n) : intervalValue k I s →ₗ[k] intervalValue k I s := (f.app s).hom
  let F (r : I.support) : k := (g r (unit r)).val
  have hF (r s : I.support) (h : r.val ≤ s.val) : F r = F s := by
    let u : r.val ⟶ s.val := homOfLE h
    have hmap : (intervalMap (k := k) I u).hom (unit r) = unit s := by
      apply Subtype.ext
      exact interval_map_val I u s.property _
    have H := congrArg (fun f : (intervalModule k I).obj r ⟶ (intervalModule k I).obj s =>
      (show intervalValue k I s from f.hom (unit r)).val) (f.naturality u)
    change (g s ((intervalMap I u).hom (unit r))).val =
      ((intervalMap I u).hom (g r (unit r)) : k) at H
    rw [hmap, interval_map_val I u s.property] at H
    exact H.symm
  obtain ⟨r, hr⟩ := I.nonempty
  have hc (s : I.support) : F ⟨r, hr⟩ = F s := by
    induction I.connected ⟨r, hr⟩ s with
    | refl => rfl
    | @tail t u _ htu ih =>
      rcases htu with h | h
      · exact ih.trans (hF t u h)
      · exact ih.trans (hF u t h).symm
  refine ⟨F ⟨r, hr⟩, fun s x => ?_⟩
  by_cases hs : s ∈ I.support
  · have hx : (x : k) • unit ⟨s, hs⟩ = x := by
      apply Subtype.ext
      change (x : k) * 1 = (x : k)
      simp
    change (g s x).val = _
    calc
      (g s x).val = (g s ((x : k) • unit ⟨s, hs⟩)).val := congrArg (fun z => (g s z).val) hx.symm
      _ = (x : k) * F ⟨s, hs⟩ := by rw [map_smul]; rfl
      _ = _ := by rw [hc]
  · change (g s x).val = _
    rw [interval_value_zero I hs, interval_value_zero I hs x, zero_mul]

private theorem interval_idempotent (I : GradeInterval n)
    (f : intervalModule k I ⟶ intervalModule k I) (hf : f ≫ f = f) : f = 0 ∨ f = 𝟙 _ := by
  obtain ⟨a, ha⟩ := interval_end_scalar I f
  obtain ⟨r, hr⟩ := I.nonempty
  let u : intervalValue k I r := ⟨1, interval_basis_mem I ⟨r, hr⟩⟩
  have H := congrArg (fun g : intervalModule k I ⟶ intervalModule k I =>
    (show intervalValue k I r from (g.app r).hom u).val) hf
  change (show intervalValue k I r from (f.app r).hom ((f.app r).hom u)).val =
    (show intervalValue k I r from (f.app r).hom u).val at H
  rw [ha r ((f.app r).hom u), ha r u] at H
  change 1 * a * a = 1 * a at H
  simp only [one_mul] at H
  have h : a * (a - 1) = 0 := by rw [mul_sub, H, mul_one, sub_self]
  rcases mul_eq_zero.mp h with h | h
  · left
    apply NatTrans.ext
    funext s
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (ha s x).trans (by rw [h, mul_zero]; rfl)
  · right
    have h := sub_eq_zero.mp h
    apply NatTrans.ext
    funext s
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (ha s x).trans (by simp [h])

/-- Sections 2.8–2.9, p. 8. Nonempty interval modules determine indecomposable classes. -/
theorem interval_indecomposable (I : GradeInterval n) : IsIndecomposable (intervalModule k I) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    change Module.Finite k (intervalValue k I r)
    infer_instance
  · intro h
    obtain ⟨r, hr⟩ := I.nonempty
    have he := (IsZero.iff_id_eq_zero _).mp h
    have hh := congrArg (fun f : intervalModule k I ⟶ intervalModule k I =>
      (show intervalValue k I r from (f.app r).hom ⟨1, interval_basis_mem I ⟨r, hr⟩⟩).val) he
    exact one_ne_zero hh
  · rintro P Q ⟨e⟩
    let p : intervalModule k I ⟶ P := e.hom ≫ biprod.fst
    let i : P ⟶ intervalModule k I := biprod.inl ≫ e.inv
    let q : intervalModule k I ⟶ Q := e.hom ≫ biprod.snd
    let j : Q ⟶ intervalModule k I := biprod.inr ≫ e.inv
    have hi : i ≫ p = 𝟙 _ := by simp [i, p]
    have hj : j ≫ q = 𝟙 _ := by simp [j, q]
    have hz : j ≫ p = 0 := by simp [j, p]
    have hf : (p ≫ i) ≫ (p ≫ i) = p ≫ i := by simp [Category.assoc, reassoc_of% hi]
    rcases interval_idempotent I _ hf with h | h
    · left
      apply (IsZero.iff_id_eq_zero _).mpr
      simpa [Category.assoc, reassoc_of% hi, hi] using congrArg (fun f => i ≫ f ≫ p) h
    · right
      apply (IsZero.iff_id_eq_zero _).mpr
      simpa [Category.assoc, reassoc_of% hz, hj] using (congrArg (fun f => j ≫ f ≫ q) h).symm

def intervalModuleBar (k : Type) [Field k] (I : GradeInterval n) : ModuleBar n k :=
  ⟨Quotient.mk (ModuleIsoSetoid n k) (intervalModule k I), ⟨intervalModule k I, rfl, interval_indecomposable I⟩⟩

def SignedIntervalBarcode.toModuleBarcode (k : Type) [Field k] (B : SignedIntervalBarcode n) : SignedModuleBarcode n k :=
  ⟨B.positive.map (intervalModuleBar k), B.negative.map (intervalModuleBar k)⟩

def ModuleBarcode.module (B : ModuleBarcode n k) : PM n k :=
  ∐ fun i : B.ToType => (Multiset.coeEmbedding B i).1.representative

def ModuleBarcode.MatchingWithin (B C : ModuleBarcode n k) (ε : ℝ≥0) : Prop :=
  ∃ (S : Set B.ToType) (T : Set C.ToType) (e : S ≃ T),
    (∀ i : S, Interleaved (Multiset.coeEmbedding B i.val).1.representative
      (Multiset.coeEmbedding C (e i).val).1.representative ε) ∧
    (∀ i ∉ S, Interleaved (Multiset.coeEmbedding B i).1.representative 0 ε) ∧
    (∀ j ∉ T, Interleaved (Multiset.coeEmbedding C j).1.representative 0 ε)

def ModuleBarcode.bottleneck (B C : ModuleBarcode n k) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : B.MatchingWithin C ε), (ε : ℝ≥0∞)

def SignedModuleBarcode.bottleneck (B C : SignedModuleBarcode n k) : ℝ≥0∞ :=
  ModuleBarcode.bottleneck (B.positive + C.negative) (C.positive + B.negative)

def SignedModuleBarcode.IsHook (B : SignedModuleBarcode n k) : Prop :=
  ∀ b ∈ B.positive + B.negative, ∃ H : Hook (Grade n), intervalModuleBar k H.interval = b

private theorem interleaving_symm {M N : PM n k} {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved N M ε := by
  obtain ⟨u⟩ := h
  exact ⟨⟨u.nonnegRight, u.nonnegLeft, u.backward, u.forward, u.backward_forward, u.forward_backward⟩⟩

private theorem interleaving_refl (M : PM n k) (ε : ℝ≥0) : Interleaved M M ε := by
  let v := diagonal n ε
  have hv : 0 ≤ v := fun _ => ε.2
  have h (r : Grade n) : (shiftUnit M hv).app r ≫ (shiftUnit M hv).app (r + v) =
      step M ((le_add_of_nonneg_right hv : r ≤ r + v).trans (le_add_of_nonneg_right hv)) := by
    let h₁ : r ≤ r + v := le_add_of_nonneg_right hv
    let h₂ : r + v ≤ r + v + v := le_add_of_nonneg_right hv
    change M.map (homOfLE h₁) ≫ M.map (homOfLE h₂) = M.map (homOfLE (h₁.trans h₂))
    rw [← M.map_comp, homOfLE_comp]
  exact ⟨⟨hv, hv, shiftUnit M hv, shiftUnit M hv, h, h⟩⟩

private theorem biproduct_zero_padding {I J : Type*} [Fintype I] [Fintype J] (F : I → PM n k) :
    Nonempty ((⨁ (Sum.elim F (fun _ : J => (0 : PM n k)))) ≅ ⨁ F) := by
  let L := Sum.elim F (fun _ : J => (0 : PM n k))
  let f : (⨁ L) ⟶ ⨁ F := biproduct.desc fun j => match j with
    | .inl i => biproduct.ι F i
    | .inr _ => 0
  let g : (⨁ F) ⟶ ⨁ L := biproduct.lift fun j => match j with
    | .inl i => biproduct.π F i
    | .inr _ => 0
  have hf (i : I) : biproduct.ι L (.inl i) ≫ f = biproduct.ι F i := biproduct.ι_desc _ _
  have hπ (i : I) : g ≫ biproduct.π L (.inl i) = biproduct.π F i := biproduct.lift_π _ _
  have hz (j : J) : g ≫ biproduct.π L (.inr j) = 0 := biproduct.lift_π _ _
  have hg (i : I) : biproduct.ι F i ≫ g = biproduct.ι L (.inl i) := by
    apply biproduct.hom_ext
    rintro (j | j)
    · erw [Category.assoc, hπ j]
      by_cases h : i = j
      · subst j
        exact (biproduct.ι_π_self F i).trans (biproduct.ι_π_self L (.inl i)).symm
      · exact (biproduct.ι_π_ne F h).trans (biproduct.ι_π_ne L (fun h' => h (Sum.inl.inj h'))).symm
    · erw [Category.assoc, hz j, comp_zero]
      exact (biproduct.ι_π_ne L (show Sum.inl i ≠ Sum.inr j by simp)).symm
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply biproduct.hom_ext'
    rintro (i | j)
    · erw [← Category.assoc, hf i, hg i, Category.comp_id]
    · exact (isZero_zero (C := PM n k)).eq_of_src _ _
  · apply biproduct.hom_ext'
    intro i
    erw [← Category.assoc, hg i, hf i, Category.comp_id]

/-- Section 2.9, p. 8. Matching bar occurrences bounds the interleaving distance of the sums. -/
theorem interleavingDist_le_moduleBottleneck (B C : ModuleBarcode n k) :
    interleavingDist B.module C.module ≤ ModuleBarcode.bottleneck B C := by
  refine le_iInf fun ε => le_iInf fun ⟨S, T, e, h, hzB, hzC⟩ => ?_
  refine iInf_le_of_le ε (iInf_le_of_le ?_ le_rfl)
  let F (i : B) := (Multiset.coeEmbedding B i).1.representative
  let G (j : C) := (Multiset.coeEmbedding C j).1.representative
  let U := (Sᶜ : Set B)
  let V := (Tᶜ : Set C)
  let v := diagonal n ε
  let A : (S ⊕ U) ⊕ V → PM n k := Sum.elim (F ∘ Equiv.Set.sumCompl S) (fun _ => 0)
  let D : (T ⊕ V) ⊕ U → PM n k := Sum.elim (G ∘ Equiv.Set.sumCompl T) (fun _ => 0)
  let w : ((S ⊕ U) ⊕ V) ≃ ((T ⊕ V) ⊕ U) :=
    (Equiv.sumAssoc S U V).trans ((Equiv.sumCongr e (Equiv.sumComm U V)).trans (Equiv.sumAssoc T V U).symm)
  have hA : (⨁ A) ≅ B.module :=
    (biproduct_zero_padding (J := ↥V) (F ∘ Equiv.Set.sumCompl S)).some ≪≫
      biproduct.whiskerEquiv (Equiv.Set.sumCompl S) (fun _ => Iso.refl _) ≪≫ biproduct.isoCoproduct F
  have hD : (⨁ (D ∘ w)) ≅ C.module :=
    biproduct.whiskerEquiv w (fun _ => Iso.refl _) ≪≫
      (biproduct_zero_padding (J := ↥U) (G ∘ Equiv.Set.sumCompl T)).some ≪≫
      biproduct.whiskerEquiv (Equiv.Set.sumCompl T) (fun _ => Iso.refl _) ≪≫ biproduct.isoCoproduct G
  let u := (Fintype.equivFin ((S ⊕ U) ⊕ V)).symm
  have eA : (⨁ (A ∘ u)) ≅ ⨁ A := biproduct.whiskerEquiv u (fun _ => Iso.refl _)
  have eD : (⨁ ((D ∘ w) ∘ u)) ≅ ⨁ (D ∘ w) := biproduct.whiskerEquiv u (fun _ => Iso.refl _)
  apply interleaved_of_iso (eA ≪≫ hA) (eD ≪≫ hD)
  have hv : 0 ≤ v := fun _ => ε.2
  apply asymInterleaving_biproduct (A ∘ u) ((D ∘ w) ∘ u) v v hv hv
  intro l
  change Interleaved (A (u l)) (D (w (u l))) ε
  obtain ((i | i) | j) := u l
  · exact h i
  · exact hzB i.val i.property
  · exact interleaving_symm (hzC j.val j.property)

private theorem intervalBar_rep_iso (I : GradeInterval n) :
    Nonempty ((intervalModuleBar k I).representative ≅ intervalModule k I) :=
  Quotient.exact (Classical.choose_spec (intervalModuleBar k I).property).1

private theorem matching_transport {I J I' J' : Type*} {F : I → PM n k} {G : J → PM n k}
    {F' : I' → PM n k} {G' : J' → PM n k} {ε : ℝ≥0}
    (u : I' ≃ I) (v : J' ≃ J) (hF : ∀ i, F (u i) ≅ F' i) (hG : ∀ j, G (v j) ≅ G' j)
    (h : ∃ (S : Set I) (T : Set J) (e : S ≃ T),
      (∀ i : S, Interleaved (F i) (G (e i)) ε) ∧
      (∀ i ∉ S, Interleaved (F i) 0 ε) ∧ (∀ j ∉ T, Interleaved (G j) 0 ε)) :
    ∃ (S : Set I') (T : Set J') (e : S ≃ T),
      (∀ i : S, Interleaved (F' i) (G' (e i)) ε) ∧
      (∀ i ∉ S, Interleaved (F' i) 0 ε) ∧ (∀ j ∉ T, Interleaved (G' j) 0 ε) := by
  obtain ⟨S, T, e, h, hS, hT⟩ := h
  let su := Equiv.subtypeEquivOfSubtype (p := (· ∈ S)) u
  let tv := Equiv.subtypeEquivOfSubtype (p := (· ∈ T)) v
  refine ⟨u ⁻¹' S, v ⁻¹' T, su.trans (e.trans tv.symm), ?_, ?_, ?_⟩
  · intro i
    let j := tv.symm (e (su i))
    have hj : v j.val = (e (su i)).val := congrArg Subtype.val (tv.apply_symm_apply _)
    have hh : Interleaved (F (u i.val)) (G (v j.val)) ε := by rw [hj]; exact h (su i)
    exact interleaved_of_iso (hF i.val) (hG j.val) hh
  · exact fun i hi => interleaved_of_iso (hF i) (Iso.refl _) (hS (u i) hi)
  · exact fun j hj => interleaved_of_iso (hG j) (Iso.refl _) (hT (v j) hj)

private theorem matching_map_interval (B C : IntervalBarcode n) (ε : ℝ≥0) :
    ModuleBarcode.MatchingWithin (B.map (intervalModuleBar k)) (C.map (intervalModuleBar k)) ε ↔
      IntervalMatchingWithin k B C ε := by
  let u := B.mapEquiv (intervalModuleBar k)
  let v := C.mapEquiv (intervalModuleBar k)
  have hu := Multiset.mapEquiv_apply B (intervalModuleBar k)
  have hv := Multiset.mapEquiv_apply C (intervalModuleBar k)
  have ei (A : IntervalBarcode n) (w : A ≃ A.map (intervalModuleBar k))
      (hw : ∀ i, (Multiset.coeEmbedding _ (w i)).1 = intervalModuleBar k (intervalGrade i)) (i : A) :
      (Multiset.coeEmbedding _ (w i)).1.representative ≅ intervalModule k (intervalGrade i) := by
    rw [hw]
    exact (intervalBar_rep_iso _).some
  let X (i : B.map (intervalModuleBar k)) := (Multiset.coeEmbedding _ i).1.representative
  let Y (i : C.map (intervalModuleBar k)) := (Multiset.coeEmbedding _ i).1.representative
  let F (i : B) := intervalModule k (intervalGrade i)
  let G (i : C) := intervalModule k (intervalGrade i)
  constructor
  · exact matching_transport (F := X) (G := Y) (F' := F) (G' := G) u v (ei B u hu) (ei C v hv)
  · have eb (i : B.map (intervalModuleBar k)) : F (u.symm i) ≅ X i := by
      simpa only [X, Equiv.apply_symm_apply] using (ei B u hu (u.symm i)).symm
    have ec (j : C.map (intervalModuleBar k)) : G (v.symm j) ≅ Y j := by
      simpa only [Y, Equiv.apply_symm_apply] using (ei C v hv (v.symm j)).symm
    exact matching_transport (F := F) (G := G) (F' := X) (G' := Y) u.symm v.symm eb ec

theorem signedModuleBottleneck_interval (B C : SignedIntervalBarcode n) :
    SignedModuleBarcode.bottleneck (B.toModuleBarcode k) (C.toModuleBarcode k) = B.bottleneck k C := by
  simp only [SignedModuleBarcode.bottleneck, SignedIntervalBarcode.toModuleBarcode,
    SignedIntervalBarcode.bottleneck, ← Multiset.map_add, ModuleBarcode.bottleneck, intervalBottleneck,
    matching_map_interval]

abbrev RankDissimilarity (n : ℕ) (k : Type) [Field k] := SignedModuleBarcode n k → SignedModuleBarcode n k → ℝ≥0∞

/-- Definition 6.4, p. 25. Moving summands across the sign restores the same cross-unions. -/
def RankBalanced (d : RankDissimilarity n k) : Prop :=
  ∀ (B C : SignedModuleBarcode n k) (A : ModuleBarcode n k),
    d ⟨B.positive, B.negative + A⟩ C = d B ⟨C.positive + A, C.negative⟩

/-- Definition 6.5, p. 25. Stability is required only on rank exact decompositions. -/
def RankStable (d : RankDissimilarity n k) : Prop :=
  ∀ {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N),
    d ((rankExactBarcode hM).toModuleBarcode k) ((rankExactBarcode hN).toModuleBarcode k) ≤ interleavingDist M N

def RankAdmissible (d : RankDissimilarity n k) : Prop :=
  IsDissimilarity d ∧ RankBalanced d ∧ RankStable d

def maximalRankDissimilarity (B C : SignedModuleBarcode n k) : ℝ≥0∞ :=
  ⨆ d : {d : RankDissimilarity n k // RankAdmissible d}, d.val B C

/-- Proposition 6.6, pp. 25–26. The supremum is the largest admissible dissimilarity. -/
theorem proposition6_6 : RankAdmissible (maximalRankDissimilarity (n := n) (k := k)) ∧
    ∀ d : RankDissimilarity n k, RankAdmissible d → ∀ B C, d B C ≤ maximalRankDissimilarity B C := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro B
    exact le_antisymm (iSup_le fun d => (d.property.1.1 B).le) bot_le
  · intro B C
    exact iSup_congr fun d => d.property.1.2 B C
  · intro B C A
    exact iSup_congr fun d => d.property.2.1 B C A
  · intro M N hM hN
    exact iSup_le fun d => d.property.2.2 hM hN
  · intro d hd B C
    exact le_iSup (fun e : {d : RankDissimilarity n k // RankAdmissible d} => e.val B C) ⟨d, hd⟩

private theorem moduleBottleneck_refl (B : ModuleBarcode n k) : B.bottleneck B = 0 := by
  apply le_antisymm ?_ bot_le
  have h : B.MatchingWithin B 0 := by
    refine ⟨Set.univ, Set.univ, Equiv.refl _, fun _ => interleaving_refl _ _, ?_, ?_⟩
    all_goals exact fun i hi => (hi (Set.mem_univ i)).elim
  exact iInf_le_of_le 0 (iInf_le_of_le h le_rfl)

private theorem moduleBottleneck_symm (B C : ModuleBarcode n k) : B.bottleneck C = C.bottleneck B := by
  have swap {A D : ModuleBarcode n k} {ε : ℝ≥0} (h : A.MatchingWithin D ε) :
      D.MatchingWithin A ε := by
    obtain ⟨S, T, e, h, hS, hT⟩ := h
    refine ⟨T, S, e.symm, ?_, hT, hS⟩
    intro j
    simpa only [Equiv.apply_symm_apply] using interleaving_symm (h (e.symm j))
  simp only [ModuleBarcode.bottleneck, show ∀ ε, B.MatchingWithin C ε = C.MatchingWithin B ε from
    fun _ => propext ⟨swap, swap⟩]

private theorem rank_cross {d : RankDissimilarity n k} (hd : RankAdmissible d) (B C : SignedModuleBarcode n k) :
    d B C = d ⟨B.positive + C.negative, 0⟩ ⟨C.positive + B.negative, 0⟩ := by
  rcases B with ⟨p, q⟩
  rcases C with ⟨r, s⟩
  simpa using calc
    d (⟨p, 0 + q⟩ : SignedModuleBarcode n k) ⟨r, s⟩ = d ⟨p, 0⟩ ⟨r + q, s⟩ :=
      hd.2.1 ⟨p, 0⟩ ⟨r, s⟩ q
    _ = d ⟨r + q, s⟩ ⟨p, 0⟩ := hd.1.2 _ _
    _ = d ⟨r + q, 0⟩ ⟨p + s, 0⟩ := by simpa using hd.2.1 ⟨r + q, 0⟩ ⟨p, 0⟩ s
    _ = d ⟨p + s, 0⟩ ⟨r + q, 0⟩ := hd.1.2 _ _

private theorem projective_rankBarcode {M : PM n k} (hP : (rankStructure n k).Projective M)
    {A : IntervalBarcode n} (hA : IsIntervalBarcode M A) : rankExactBarcode hP.1 = ⟨A, 0⟩ := by
  have hz : (rankStructure n k).Projective (0 : PM n k) := by
    apply (theorem2_7_real_projectives (0 : PM n k)).mpr
    have h : IsZero (ofIntervalBarcode k (0 : IntervalBarcode n)) := by
      apply (IsZero.iff_id_eq_zero _).2
      apply biproduct.hom_ext
      intro i
      exact (Multiset.notMem_zero _ (Multiset.coe_mem (x := i))).elim
    exact ⟨0, ⟨(isZero_zero _).iso h⟩, fun I hI => (Multiset.notMem_zero I hI).elim⟩
  let T : ℕ → PM n k := fun j => j.rec M (fun _ _ => 0)
  let q (j : ℕ) : T j ⟶ T j := 𝟙 _
  let f (j : ℕ) : T (j + 1) ⟶ T j :=
    @Zero.zero _ (@HasZeroMorphisms.zero (PM n k) _ inferInstance (T (j + 1)) (T j))
  have hf (j : ℕ) : f j ≫ q j = f j := by exact Category.comp_id _
  have hp (j : ℕ) : (rankStructure n k).Projective (T j) := by
    cases j with
    | zero => exact hP
    | succ j => exact hz
  have hex (j : ℕ) : (rankStructure n k).exact (ShortComplex.mk (f j) (q j) (hf j)) := by
    let S := ShortComplex.mk (f j) (q j) (hf j)
    have hg₁ : Mono S.g := ⟨fun _ _ h => by simpa only [S, q, Category.comp_id] using h⟩
    have hg₂ : Epi S.g := ⟨fun _ _ h => by simpa only [S, q, Category.id_comp] using h⟩
    have hg₃ : IsSplitEpi S.g := IsSplitEpi.mk' ⟨𝟙 (T j), Category.id_comp _⟩
    have hf' : Mono S.f := ⟨fun _ _ _ => (isZero_zero (C := PM n k)).eq_of_tgt _ _⟩
    exact (rankStructure n k).split S ⟨hz.1, (hp j).1, (hp j).1⟩
      (ShortComplex.ShortExact.mk' ((S.exact_iff_mono rfl).2 hg₁) hf' hg₂) hg₃
  let R : RelativeResolution (rankStructure n k) M := ⟨T, T, Iso.refl _, f, q, hf, hex, hp⟩
  have hR : CoverMinimal R := by
    intro j g hg
    have he : g = 𝟙 _ := by simpa [R, q] using hg
    rw [he]
    exact IsIso.id _
  have hl : R.LengthLE 0 := by
    intro j hj
    cases j with
    | zero => omega
    | succ j => exact isZero_zero _
  let B : Fin (0 + 1) → IntervalBarcode n := fun _ => A
  have hB : IsRankResolutionBarcode R B := by
    intro j
    have he : j = 0 := by apply Fin.ext; exact Nat.lt_one_iff.mp j.isLt
    subst j
    exact hA
  have hBar : IsRankExactBarcode M ⟨A, 0⟩ := ⟨0, R, B, hR, hl, hB, by simp [relativeBarcode, B]⟩
  exact ((rankExactBarcode_existsUnique hP.1).choose_spec.2 _ hBar).symm

private theorem moduleBarcode_lift (B : ModuleBarcode n k)
    (hB : ∀ b ∈ B, ∃ H : Hook (Grade n), intervalModuleBar k H.interval = b) :
    ∃ A : IntervalBarcode n, A.map (intervalModuleBar k) = B ∧
      ∀ I ∈ A, ∃ H : Hook (Grade n), H.interval = I := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨0, rfl, fun I h => (Multiset.notMem_zero I h).elim⟩
  | cons b B ih =>
    obtain ⟨H, hH⟩ := hB b (Multiset.mem_cons_self _ _)
    obtain ⟨A, rfl, hA⟩ := ih (fun a ha => hB a (Multiset.mem_cons_of_mem ha))
    refine ⟨H.interval ::ₘ A, by simp [hH], ?_⟩
    intro I hI
    rcases Multiset.mem_cons.mp hI with rfl | hI
    · exact ⟨H, rfl⟩
    · exact hA I hI

private theorem hook_positive_rankBarcode (B : ModuleBarcode n k)
    (hB : ∀ b ∈ B, ∃ H : Hook (Grade n), intervalModuleBar k H.interval = b) :
    ∃ h : FinitelyPresented B.module, (rankExactBarcode h).toModuleBarcode k = ⟨B, 0⟩ := by
  obtain ⟨A, rfl, hA⟩ := moduleBarcode_lift B hB
  let u := A.mapEquiv (intervalModuleBar k)
  have e (i : A) : (Multiset.coeEmbedding _ (u i)).1.representative ≅ intervalModule k (intervalGrade i) := by
    change ((u i : A.map (intervalModuleBar k)) : ModuleBar n k).representative ≅ _
    rw [show (u i : ModuleBar n k) = intervalModuleBar k (intervalGrade i) from Multiset.mapEquiv_apply _ _ _]
    exact (intervalBar_rep_iso _).some
  have hX : IsIntervalBarcode (ModuleBarcode.module (A.map (intervalModuleBar k))) A :=
    ⟨(biproduct.isoCoproduct _).symm ≪≫ (biproduct.whiskerEquiv u e).symm⟩
  have hP := (theorem2_7_real_projectives _).mpr ⟨A, hX, hA⟩
  exact ⟨hP.1, by rw [projective_rankBarcode hP hX]; rfl⟩

private theorem rank_cross_bound {d : RankDissimilarity n k} (hd : RankAdmissible d)
    (B C : SignedModuleBarcode n k) (hB : B.IsHook) (hC : C.IsHook) :
    d B C ≤ SignedModuleBarcode.bottleneck B C := by
  let A := B.positive + C.negative
  let D := C.positive + B.negative
  obtain ⟨ha, ea⟩ := hook_positive_rankBarcode A (fun b hb => by
    rcases Multiset.mem_add.mp hb with h | h
    · exact hB b (Multiset.mem_add.mpr (Or.inl h))
    · exact hC b (Multiset.mem_add.mpr (Or.inr h)))
  obtain ⟨hd', ed⟩ := hook_positive_rankBarcode D (fun b hb => by
    rcases Multiset.mem_add.mp hb with h | h
    · exact hC b (Multiset.mem_add.mpr (Or.inl h))
    · exact hB b (Multiset.mem_add.mpr (Or.inr h)))
  rw [rank_cross hd B C]
  change d ⟨A, 0⟩ ⟨D, 0⟩ ≤ A.bottleneck D
  rw [← ea, ← ed]
  exact (hd.2.2 ha hd').trans (interleavingDist_le_moduleBottleneck A D)

/-- Proposition 6.7, p. 26. The lower comparison holds on the full barcode domain.
The upper comparison only holds on hook barcodes. -/
theorem proposition6_7 (hn : 1 ≤ n) (B C : SignedModuleBarcode n k) :
    SignedModuleBarcode.bottleneck B C / (((2 * n - 1 : ℕ) : ℝ≥0∞) ^ 2) ≤ maximalRankDissimilarity B C ∧
      (B.IsHook → C.IsHook → maximalRankDissimilarity B C ≤ SignedModuleBarcode.bottleneck B C) := by
  let q : ℝ≥0∞ := (((2 * n - 1 : ℕ) : ℝ≥0∞) ^ 2)
  let d : RankDissimilarity n k := fun A D => SignedModuleBarcode.bottleneck A D / q
  have hd : RankAdmissible d := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro A
      simp [d, SignedModuleBarcode.bottleneck, moduleBottleneck_refl]
    · intro A D
      exact congrArg (fun x : ℝ≥0∞ => x / q) (moduleBottleneck_symm _ _)
    · intro A D X
      simp [d, SignedModuleBarcode.bottleneck, add_comm, add_left_comm]
    · intro M N hM hN
      change SignedModuleBarcode.bottleneck ((rankExactBarcode hM).toModuleBarcode k)
        ((rankExactBarcode hN).toModuleBarcode k) / q ≤ _
      rw [signedModuleBottleneck_interval]
      apply ENNReal.div_le_of_le_mul
      rw [mul_comm]
      exact theorem6_1 hn hM hN
  exact ⟨proposition6_6.2 d hd B C, rank_cross_bound proposition6_6.1 B C⟩

private theorem add_occurrences {α : Type*} (A C : Multiset α) :
    ∃ e : (A + C).ToType ≃ A.ToType ⊕ C.ToType,
      ∀ i, Sum.elim (fun a : A => (a : α)) (fun c : C => (c : α)) (e i) = (i : α) := by
  let u : (A + C).ToType ≃ (x : α) × (Fin (A.count x) ⊕ Fin (C.count x)) :=
    Equiv.sigmaCongrRight fun x => (finCongr (Multiset.count_add x A C)).trans finSumFinEquiv.symm
  let v := Equiv.sigmaSumDistrib (fun x : α => Fin (A.count x)) (fun x : α => Fin (C.count x))
  refine ⟨u.trans v, ?_⟩
  rintro ⟨x, i⟩
  change Sum.elim (fun a : A => a.1) (fun c : C => c.1)
    ((finSumFinEquiv.symm (Fin.cast (Multiset.count_add x A C) i)).map
      (Sigma.mk x) (Sigma.mk x)) = x
  cases finSumFinEquiv.symm (Fin.cast (Multiset.count_add x A C) i) <;> rfl

private theorem matching_interval_add {A B C D : IntervalBarcode n} {ε : ℝ≥0}
    (h₁ : IntervalMatchingWithin k A B ε) (h₂ : IntervalMatchingWithin k C D ε) :
    IntervalMatchingWithin k (A + C) (B + D) ε := by
  obtain ⟨S₁, T₁, e₁, hm₁, hS₁, hT₁⟩ := h₁
  obtain ⟨S₂, T₂, e₂, hm₂, hS₂, hT₂⟩ := h₂
  let F : A.ToType ⊕ C.ToType → PM n k := Sum.elim
    (fun a => intervalModule k (intervalGrade a)) (fun c => intervalModule k (intervalGrade c))
  let G : B.ToType ⊕ D.ToType → PM n k := Sum.elim
    (fun b => intervalModule k (intervalGrade b)) (fun d => intervalModule k (intervalGrade d))
  let S : Set (A.ToType ⊕ C.ToType) := {i | Sum.elim (· ∈ S₁) (· ∈ S₂) i}
  let T : Set (B.ToType ⊕ D.ToType) := {j | Sum.elim (· ∈ T₁) (· ∈ T₂) j}
  let es : S ≃ S₁ ⊕ S₂ := Equiv.subtypeSum
  let et : T ≃ T₁ ⊕ T₂ := Equiv.subtypeSum
  let e : S ≃ T := es.trans ((Equiv.sumCongr e₁ e₂).trans et.symm)
  have hm : ∃ (S : Set (A.ToType ⊕ C.ToType)) (T : Set (B.ToType ⊕ D.ToType)) (e : S ≃ T),
      (∀ i : S, Interleaved (F i) (G (e i)) ε) ∧
      (∀ i ∉ S, Interleaved (F i) 0 ε) ∧ (∀ j ∉ T, Interleaved (G j) 0 ε) := by
    refine ⟨S, T, e, ?_, ?_, ?_⟩
    · rintro ⟨i | i, h⟩
      · exact hm₁ ⟨i, h⟩
      · exact hm₂ ⟨i, h⟩
    · rintro (i | i) hi
      · exact hS₁ i hi
      · exact hS₂ i hi
    · rintro (i | i) hi
      · exact hT₁ i hi
      · exact hT₂ i hi
  obtain ⟨u, hu⟩ := add_occurrences A C
  obtain ⟨v, hv⟩ := add_occurrences B D
  have hF (i : A + C) : F (u i) ≅ intervalModule k (intervalGrade i) := by
    have h := hu i
    generalize u i = t at h ⊢
    cases t <;> exact eqToIso (congrArg (intervalModule k) h)
  have hG (j : B + D) : G (v j) ≅ intervalModule k (intervalGrade j) := by
    have h := hv j
    generalize v j = t at h ⊢
    cases t <;> exact eqToIso (congrArg (intervalModule k) h)
  exact matching_transport (F := F) (G := G) (F' := fun i => intervalModule k (intervalGrade i))
    (G' := fun j => intervalModule k (intervalGrade j)) u v hF hG hm

private theorem hooked_chain_bound {d : RankDissimilarity n k} (hd : RankAdmissible d) (ht : HasTriangle d)
    {m : ℕ} (u : Fin (m + 1) → IntervalBarcode n)
    (hH : ∀ i, ∀ I ∈ u i, ∃ H : Hook (Grade n), H.interval = I) (ε : ℝ≥0)
    (h : ∀ i : Fin m, IntervalMatchingWithin k (u i.castSucc) (u i.succ) ε) :
    d ⟨(u 0).map (intervalModuleBar k), 0⟩ ⟨(u (Fin.last m)).map (intervalModuleBar k), 0⟩ ≤ (ε : ℝ≥0∞) := by
  let L := ∑ i : Fin m, u i.castSucc
  let R := ∑ i : Fin m, u i.succ
  have he : L + u (Fin.last m) = u 0 + R :=
    (Fin.sum_univ_castSucc u).symm.trans (Fin.sum_univ_succ u)
  have hhook (f : Fin m → Fin (m + 1)) (I : GradeInterval n) (hI : I ∈ ∑ i : Fin m, u (f i)) :
      ∃ H : Hook (Grade n), H.interval = I := by
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hI
    exact hH (f i) I hi
  have hmatch (s : Finset (Fin m)) :
      IntervalMatchingWithin k (∑ i ∈ s, u i.castSucc) (∑ i ∈ s, u i.succ) ε := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨Set.univ, Set.univ, Equiv.refl _, fun _ => interleaving_refl _ _,
        fun i hi => (hi (Set.mem_univ i)).elim, fun i hi => (hi (Set.mem_univ i)).elim⟩
    | insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using matching_interval_add (h i) ih
  let f := intervalModuleBar (n := n) k
  let Z : SignedModuleBarcode n k := ⟨0, 0⟩
  let X : SignedModuleBarcode n k := ⟨R.map f, L.map f⟩
  let Y : SignedModuleBarcode n k := ⟨(u (Fin.last m)).map f, (u 0).map f⟩
  have hX : X.IsHook := by
    intro b hb
    change b ∈ R.map f + L.map f at hb
    rw [← Multiset.map_add] at hb
    obtain ⟨I, hI, rfl⟩ := Multiset.mem_map.mp hb
    obtain hI | hI := Multiset.mem_add.mp hI
    · obtain ⟨H, rfl⟩ := hhook Fin.succ I hI
      exact ⟨H, rfl⟩
    · obtain ⟨H, rfl⟩ := hhook Fin.castSucc I hI
      exact ⟨H, rfl⟩
  have hZ : Z.IsHook := by simp [Z, SignedModuleBarcode.IsHook]
  have hZX : d Z X ≤ (ε : ℝ≥0∞) := by
    apply (rank_cross_bound hd Z X hZ hX).trans
    change ModuleBarcode.bottleneck (0 + L.map f) (R.map f + 0) ≤ _
    rw [zero_add, add_zero]
    refine iInf_le_of_le ε (iInf_le_of_le ?_ le_rfl)
    exact (matching_map_interval L R ε).2 (hmatch Finset.univ)
  have hXY : d X Y = 0 := by
    rw [rank_cross hd X Y]
    change d ⟨R.map f + (u 0).map f, 0⟩ ⟨(u (Fin.last m)).map f + L.map f, 0⟩ = 0
    rw [← Multiset.map_add, ← Multiset.map_add, add_comm R, add_comm (u (Fin.last m)), he]
    exact hd.1.1 _
  have hZY : d Z Y ≤ (ε : ℝ≥0∞) := (ht Z X Y).trans (by rw [hXY, add_zero]; exact hZX)
  rw [rank_cross hd Z Y] at hZY
  simpa [Z, Y] using hZY

private theorem grade_endpoint_subdivision (x y : Grade n) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ (m : ℕ) (u : Fin (m + 1) → Grade n), 0 < m ∧ u 0 = x ∧ u (Fin.last m) = y ∧
      (∀ i : Fin m, edist (u i.castSucc) (u i.succ) ≤ (ε : ℝ≥0∞)) ∧
      (x < y → ∀ i : Fin m, x < u i.succ) := by
  have hεr : (0 : ℝ) < ε := hε
  obtain ⟨m, hm⟩ := exists_nat_gt (dist x y / (ε : ℝ) + 1)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hmε : dist x y < (m : ℝ) * ε := (div_lt_iff₀ hεr).mp (by linarith)
  let u (i : Fin (m + 1)) : Grade n := fun j => x j + ((i.val : ℝ) / m) * (y j - x j)
  refine ⟨m, u, by exact_mod_cast hm0, ?_, ?_, ?_, ?_⟩
  · funext j
    simp [u]
  · funext j
    simp [u, hm0.ne']
  · intro i
    apply edist_le_coe.mpr
    apply nndist_pi_le_iff.mpr
    intro j
    have hstep : u i.succ j - u i.castSucc j = (y j - x j) / m := by
      simp only [u, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [← NNReal.coe_le_coe, coe_nndist, Real.dist_eq, abs_sub_comm, hstep, abs_div, abs_of_pos hm0]
    refine (div_le_iff₀ hm0).mpr ?_
    rw [mul_comm]
    have hj := dist_le_pi_dist x y j
    rw [Real.dist_eq, abs_sub_comm] at hj
    exact hj.trans hmε.le
  · intro hxy i
    have hi : (0 : ℝ) < (i.succ.val : ℝ) / m := by
      rw [Fin.val_succ]
      exact div_pos (by positivity) hm0
    apply lt_of_le_not_ge
    · intro j
      exact le_add_of_nonneg_right (mul_nonneg hi.le (sub_nonneg.mpr (hxy.le j)))
    · intro h
      apply hxy.not_ge
      intro j
      have hj := h j
      change x j + ((i.succ.val : ℝ) / m) * (y j - x j) ≤ x j at hj
      by_contra! hj'
      have hp := mul_pos hi (sub_pos.mpr hj')
      linarith

private theorem interval_matching_refl (A : IntervalBarcode n) (ε : ℝ≥0) :
    IntervalMatchingWithin k A A ε :=
  ⟨Set.univ, Set.univ, Equiv.refl _, fun _ => interleaving_refl _ _,
    fun i hi => (hi (Set.mem_univ i)).elim, fun i hi => (hi (Set.mem_univ i)).elim⟩

private theorem singleton_grade (I : GradeInterval n) (i : ({I} : IntervalBarcode n)) : intervalGrade i = I :=
  Multiset.mem_singleton.mp (Multiset.coe_mem (x := i))

private theorem singleton_matching (I J : GradeInterval n) {ε : ℝ≥0}
    (h : Interleaved (intervalModule k I) (intervalModule k J) ε) :
    IntervalMatchingWithin k {I} {J} ε := by
  have ha : Fintype.card (↥(Set.univ : Set (({I} : IntervalBarcode n).ToType))) = 1 := by simp
  have hb : Fintype.card (↥(Set.univ : Set (({J} : IntervalBarcode n).ToType))) = 1 := by simp
  refine ⟨Set.univ, Set.univ, (Fintype.equivOfCardEq (ha.trans hb.symm)), ?_, ?_, ?_⟩
  · intro i
    simp only [singleton_grade]
    exact h
  all_goals exact fun i hi => (hi (Set.mem_univ i)).elim

private theorem empty_singleton_matching (I : GradeInterval n) {ε : ℝ≥0}
    (h : Interleaved (intervalModule k I) 0 ε) : IntervalMatchingWithin k 0 {I} ε := by
  refine ⟨∅, ∅, Equiv.equivOfIsEmpty _ _, fun i => i.property.elim, ?_, ?_⟩
  · intro i
    exact isEmptyElim i
  · intro i _
    simpa only [singleton_grade] using h

private theorem rank_zero_of_small_paths {d : RankDissimilarity n k} (hd : RankAdmissible d)
    (ht : HasTriangle d) (A B K : IntervalBarcode n)
    (hK : ∀ I ∈ K, ∃ H : Hook (Grade n), H.interval = I)
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ (m : ℕ) (u : Fin (m + 1) → IntervalBarcode n),
      u 0 = A ∧ u (Fin.last m) = B ∧
      (∀ i, ∀ I ∈ u i, ∃ H : Hook (Grade n), H.interval = I) ∧
      ∀ i : Fin m, IntervalMatchingWithin k (u i.castSucc) (u i.succ) ε) :
    d ⟨(A + K).map (intervalModuleBar k), 0⟩ ⟨(B + K).map (intervalModuleBar k), 0⟩ = 0 := by
  apply le_antisymm ?_ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨m, u, hx, hy, hH, hm⟩ := h ε hε
  have hHK (i : Fin (m + 1)) (I : GradeInterval n) (hI : I ∈ u i + K) :
      ∃ H : Hook (Grade n), H.interval = I :=
    (Multiset.mem_add.mp hI).elim (hH i I) (hK I)
  have hu := hooked_chain_bound hd ht (fun i => u i + K) hHK ε
    (fun i => matching_interval_add (hm i) (interval_matching_refl K ε))
  simpa only [hx, hy, ENNReal.bot_eq_zero, zero_add] using hu

private theorem ray_path (x y : Grade n) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ (m : ℕ) (u : Fin (m + 1) → IntervalBarcode n),
      u 0 = {((⟨x, ⊤, WithTop.coe_lt_top x⟩ : Hook (Grade n)).interval)} ∧
      u (Fin.last m) = {((⟨y, ⊤, WithTop.coe_lt_top y⟩ : Hook (Grade n)).interval)} ∧
      (∀ i, ∀ I ∈ u i, ∃ H : Hook (Grade n), H.interval = I) ∧
      ∀ i : Fin m, IntervalMatchingWithin k (u i.castSucc) (u i.succ) ε := by
  obtain ⟨m, v, _, hx, hy, hv, _⟩ := grade_endpoint_subdivision x y ε hε
  let H (i : Fin (m + 1)) : Hook (Grade n) := ⟨v i, ⊤, WithTop.coe_lt_top _⟩
  refine ⟨m, fun i => { (H i).interval }, by simp [H, hx], by simp [H, hy], ?_, ?_⟩
  · intro i I hI
    exact ⟨H i, Multiset.mem_singleton.mp hI |>.symm⟩
  · intro i
    apply singleton_matching
    let Q : OpenRectangle n := ⟨0, fun _ => ⊤, fun _ => WithTop.coe_lt_top _⟩
    apply (lemma4_4_attainment (k := k) Q Q (H i.castSucc) (H i.succ)).2.2.2
    rw [lemma4_4_hook]
    apply min_le_of_left_le
    simpa [H, hookEndpointDist, hookDeathDist] using hv i

private theorem finite_hook_path (x y : Grade n) (hxy : x < y) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ (m : ℕ) (u : Fin (m + 1) → IntervalBarcode n), u 0 = 0 ∧
      u (Fin.last m) = {((⟨x, y, WithTop.coe_lt_coe.mpr hxy⟩ : Hook (Grade n)).interval)} ∧
      (∀ i, ∀ I ∈ u i, ∃ H : Hook (Grade n), H.interval = I) ∧
      ∀ i : Fin m, IntervalMatchingWithin k (u i.castSucc) (u i.succ) ε := by
  obtain ⟨m, v, hm, hx, hy, hv, hs⟩ := grade_endpoint_subdivision x y ε hε
  cases m with
  | zero => omega
  | succ m =>
    let H (i : Fin (m + 1)) : Hook (Grade n) := ⟨x, v i.succ, WithTop.coe_lt_coe.mpr (hs hxy i)⟩
    let u : Fin (m + 1 + 1) → IntervalBarcode n := Fin.cases 0 (fun i => {(H i).interval})
    let Q : OpenRectangle n := ⟨0, fun _ => ⊤, fun _ => WithTop.coe_lt_top _⟩
    refine ⟨m + 1, u, rfl, ?_, ?_, ?_⟩
    · rw [← Fin.succ_last]
      change {(H (Fin.last m)).interval} = _
      simp [H, Fin.succ_last, hy]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro I hI
        exact (Multiset.notMem_zero I hI).elim
      · intro I hI
        exact ⟨H j, (Multiset.mem_singleton.mp hI).symm⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change IntervalMatchingWithin k 0 {(H 0).interval} ε
        apply empty_singleton_matching
        apply (lemma4_4_attainment (k := k) Q Q (H 0) (H 0)).2.2.1
        rw [lemma4_4_hook_zero]
        change edist x (v (0 : Fin (m + 1)).succ) / 2 ≤ _
        apply ENNReal.half_le_self.trans
        simpa only [Fin.castSucc_zero, hx] using hv 0
      · rw [← Fin.succ_castSucc]
        change IntervalMatchingWithin k {(H j.castSucc).interval} {(H j.succ).interval} ε
        apply singleton_matching
        apply (lemma4_4_attainment (k := k) Q Q (H j.castSucc) (H j.succ)).2.2.2
        rw [lemma4_4_hook]
        apply min_le_of_left_le
        simpa only [H, hookEndpointDist, hookDeathDist, edist_self, zero_max, Fin.succ_castSucc] using hv j.succ

private theorem hook_zero_in_context {d : RankDissimilarity n k} (hd : RankAdmissible d)
    (ht : HasTriangle d) (H : Hook (Grade n)) (K : IntervalBarcode n)
    (hK : ∀ I ∈ K, ∃ J : Hook (Grade n), J.interval = I) (h : H.death ≠ ⊤) :
    d ⟨K.map (intervalModuleBar k), 0⟩ ⟨(({H.interval} : IntervalBarcode n) + K).map (intervalModuleBar k), 0⟩ = 0 := by
  rcases H with ⟨x, y, hxy⟩
  cases y using WithTop.recTopCoe with
  | top => exact (h rfl).elim
  | coe y =>
    simpa only [zero_add] using rank_zero_of_small_paths hd ht 0 { (⟨x, y, hxy⟩ : Hook (Grade n)).interval }
      K hK (finite_hook_path x y (WithTop.coe_lt_coe.mp hxy))

private theorem hook_death_ne_top {H : Hook (Grade n)} {ε : ℝ≥0} (h : Interleaved (H.module k) 0 ε) :
    H.death ≠ ⊤ := by
  have hdist : interleavingDist (H.module k) 0 ≤ (ε : ℝ≥0∞) := iInf_le_of_le ε (iInf_le_of_le h le_rfl)
  rw [lemma4_4_hook_zero] at hdist
  intro htop
  have hw : H.halfWidth = ⊤ := by
    simp [Hook.halfWidth, htop, hookDeathDist, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]
  rw [hw] at hdist
  exact (ENNReal.coe_lt_top.not_ge hdist)

private theorem matched_hooks_zero_in_context {d : RankDissimilarity n k} (hd : RankAdmissible d)
    (ht : HasTriangle d) (H J : Hook (Grade n)) (K : IntervalBarcode n)
    (hK : ∀ I ∈ K, ∃ H : Hook (Grade n), H.interval = I) {ε : ℝ≥0}
    (h : Interleaved (H.module k) (J.module k) ε) :
    d ⟨(({H.interval} : IntervalBarcode n) + K).map (intervalModuleBar k), 0⟩
      ⟨(({J.interval} : IntervalBarcode n) + K).map (intervalModuleBar k), 0⟩ = 0 := by
  have hdist : interleavingDist (H.module k) (J.module k) ≤ (ε : ℝ≥0∞) :=
    iInf_le_of_le ε (iInf_le_of_le h le_rfl)
  rw [lemma4_4_hook] at hdist
  rcases H with ⟨x, a, ha⟩
  rcases J with ⟨y, b, hb⟩
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe
  · exact rank_zero_of_small_paths hd ht _ _ K hK (ray_path x y)
  · simp [hookEndpointDist, Hook.halfWidth, hookDeathDist,
      ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top] at hdist
  · simp [hookEndpointDist, Hook.halfWidth, hookDeathDist,
      ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top] at hdist
  · apply le_antisymm ?_ bot_le
    have h₁ := hook_zero_in_context hd ht ⟨x, _, ha⟩ K hK WithTop.coe_ne_top
    have h₂ := hook_zero_in_context hd ht ⟨y, _, hb⟩ K hK WithTop.coe_ne_top
    exact (ht _ ⟨K.map (intervalModuleBar k), 0⟩ _).trans
      (by rw [hd.1.2 _ ⟨K.map (intervalModuleBar k), 0⟩, h₁, h₂, add_zero]; rfl)

private theorem interval_occurrence_sum (A : IntervalBarcode n) :
    (∑ i : A.ToType, ({intervalGrade i} : IntervalBarcode n)) = A := by
  change (((Finset.univ : Finset A.ToType).val.map (fun i => ({intervalGrade i} : IntervalBarcode n))).sum) = A
  rw [show (fun i : A.ToType => ({intervalGrade i} : IntervalBarcode n)) =
      (fun I : GradeInterval n => ({I} : IntervalBarcode n)) ∘ (fun i : A.ToType => (i : GradeInterval n)) from rfl,
    ← Multiset.map_map, Multiset.map_univ_coe, Multiset.sum_map_singleton]

private theorem rank_zero_sum {d : RankDissimilarity n k} (ht : HasTriangle d) (hd : RankAdmissible d)
    {ι : Type} (s : Finset ι) (A B : ι → IntervalBarcode n)
    (hA : ∀ i, ∀ I ∈ A i, ∃ H : Hook (Grade n), H.interval = I)
    (hB : ∀ i, ∀ I ∈ B i, ∃ H : Hook (Grade n), H.interval = I)
    (h : ∀ i, ∀ K : IntervalBarcode n, (∀ I ∈ K, ∃ H : Hook (Grade n), H.interval = I) →
      d ⟨(A i + K).map (intervalModuleBar k), 0⟩ ⟨(B i + K).map (intervalModuleBar k), 0⟩ = 0)
    (K : IntervalBarcode n) (hK : ∀ I ∈ K, ∃ H : Hook (Grade n), H.interval = I) :
    d ⟨((∑ i ∈ s, A i) + K).map (intervalModuleBar k), 0⟩
      ⟨((∑ i ∈ s, B i) + K).map (intervalModuleBar k), 0⟩ = 0 := by
  induction s using Finset.induction_on generalizing K with
  | empty => simpa only [Finset.sum_empty] using hd.1.1 (⟨(0 + K).map (intervalModuleBar k), 0⟩ : SignedModuleBarcode n k)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    let L := ∑ j ∈ s, A j
    let R := ∑ j ∈ s, B j
    have hAK : ∀ I ∈ A i + K, ∃ H : Hook (Grade n), H.interval = I :=
      fun I hI => (Multiset.mem_add.mp hI).elim (hA i I) (hK I)
    have hR : ∀ I ∈ R, ∃ H : Hook (Grade n), H.interval = I := by
      intro I hI
      obtain ⟨j, hj, hjI⟩ := Multiset.mem_sum.mp hI
      exact hB j I hjI
    apply le_antisymm ?_ bot_le
    have h₁ := ih (A i + K) hAK
    have h₂ := h i (R + K) (fun I hI => (Multiset.mem_add.mp hI).elim (hR I) (hK I))
    have h₁' : d ⟨((A i + L) + K).map (intervalModuleBar k), 0⟩
        ⟨((A i + R) + K).map (intervalModuleBar k), 0⟩ = 0 := by
      simpa only [add_assoc, add_comm (A i)] using h₁
    exact (ht _ ⟨((A i + R) + K).map (intervalModuleBar k), 0⟩ _).trans
      (by rw [h₁', add_assoc (A i), add_assoc (B i), h₂, add_zero]; rfl)

private theorem rank_zero_of_finite_matching {d : RankDissimilarity n k} (hd : RankAdmissible d)
    (ht : HasTriangle d) (A B : IntervalBarcode n)
    (hA : ∀ I ∈ A, ∃ H : Hook (Grade n), H.interval = I)
    (hB : ∀ I ∈ B, ∃ H : Hook (Grade n), H.interval = I) {ε : ℝ≥0}
    (hAB : IntervalMatchingWithin k A B ε) :
    d ⟨A.map (intervalModuleBar k), 0⟩ ⟨B.map (intervalModuleBar k), 0⟩ = 0 := by
  obtain ⟨S, T, e, hm, hS, hT⟩ := hAB
  let U := (Sᶜ : Set A)
  let V := (Tᶜ : Set B)
  let F (i : A) : IntervalBarcode n := {intervalGrade i}
  let G (j : B) : IntervalBarcode n := {intervalGrade j}
  let a : (S ⊕ U) ⊕ V → IntervalBarcode n := Sum.elim (F ∘ Equiv.Set.sumCompl S) (fun _ => 0)
  let b : (S ⊕ U) ⊕ V → IntervalBarcode n := Sum.elim (Sum.elim (fun i : S => G (e i)) (fun _ => 0)) (fun j : V => G j)
  have hF (i : A) (I : GradeInterval n) (hi : I ∈ F i) : ∃ H : Hook (Grade n), H.interval = I := by
    rw [Multiset.mem_singleton.mp hi]
    exact hA _ (Multiset.coe_mem (x := i))
  have hG (i : B) (I : GradeInterval n) (hi : I ∈ G i) : ∃ H : Hook (Grade n), H.interval = I := by
    rw [Multiset.mem_singleton.mp hi]
    exact hB _ (Multiset.coe_mem (x := i))
  have hz (I : GradeInterval n) (hI : I ∈ (0 : IntervalBarcode n)) : ∃ H : Hook (Grade n), H.interval = I :=
    (Multiset.notMem_zero I hI).elim
  have hsum_a : (∑ i, a i) = A := by
    rw [Fintype.sum_sum_type]
    change (∑ i : S ⊕ U, F (Equiv.Set.sumCompl S i)) + (∑ _ : V, 0) = A
    rw [Finset.sum_const_zero, add_zero]
    exact (Fintype.sum_equiv (Equiv.Set.sumCompl S) _ F (fun _ => rfl)).trans (interval_occurrence_sum A)
  have hsum_b : (∑ i, b i) = B := by
    rw [Fintype.sum_sum_type]
    change (∑ i : S ⊕ U, Sum.elim (fun i : S => G (e i)) (fun _ => 0) i) + (∑ i : V, G i) = B
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_equiv e (fun i : S => G (e i)) (fun j : T => G j) (fun _ => rfl)]
    calc
      _ = ∑ i : T ⊕ V, G (Equiv.Set.sumCompl T i) := (Fintype.sum_sum_type _).symm
      _ = ∑ j : B.ToType, G j := Fintype.sum_equiv (Equiv.Set.sumCompl T) _ G (fun _ => rfl)
      _ = B := interval_occurrence_sum B
  have hs : ∀ i, ∀ K : IntervalBarcode n, (∀ I ∈ K, ∃ H : Hook (Grade n), H.interval = I) →
      d ⟨(a i + K).map (intervalModuleBar k), 0⟩ ⟨(b i + K).map (intervalModuleBar k), 0⟩ = 0 := by
    rintro ((i | i) | j) K hK
    · obtain ⟨H, hH⟩ := hA (intervalGrade i.val) (Multiset.coe_mem (x := i.val))
      obtain ⟨J, hJ⟩ := hB (intervalGrade (e i).val) (Multiset.coe_mem (x := (e i).val))
      change d ⟨(F i.val + K).map (intervalModuleBar k), 0⟩
        ⟨(G (e i).val + K).map (intervalModuleBar k), 0⟩ = 0
      simpa only [F, G, hH, hJ] using
        matched_hooks_zero_in_context hd ht H J K hK (by simpa only [Hook.module, hH, hJ] using hm i)
    · obtain ⟨H, hH⟩ := hA (intervalGrade i.val) (Multiset.coe_mem (x := i.val))
      have h0 : Interleaved (H.module k) 0 ε := by simpa only [Hook.module, hH] using hS i i.property
      change d ⟨(F i.val + K).map (intervalModuleBar k), 0⟩ ⟨(0 + K).map (intervalModuleBar k), 0⟩ = 0
      simpa only [F, zero_add, hH] using
        (hd.1.2 _ _).trans (hook_zero_in_context hd ht H K hK (hook_death_ne_top h0))
    · obtain ⟨J, hJ⟩ := hB (intervalGrade j.val) (Multiset.coe_mem (x := j.val))
      have h0 : Interleaved (J.module k) 0 ε := by simpa only [Hook.module, hJ] using hT j j.property
      simpa only [a, b, G, Sum.elim_inr, zero_add, hJ] using hook_zero_in_context hd ht J K hK (hook_death_ne_top h0)
  have hhA : ∀ i, ∀ I ∈ a i, ∃ H : Hook (Grade n), H.interval = I := by
    rintro (i | j)
    · exact hF (Equiv.Set.sumCompl S i)
    · exact hz
  have hhB : ∀ i, ∀ I ∈ b i, ∃ H : Hook (Grade n), H.interval = I := by
    rintro ((i | i) | j)
    · exact hG (e i)
    · exact hz
    · exact hG j
  simpa only [hsum_a, hsum_b, add_zero] using rank_zero_sum ht hd Finset.univ a b hhA hhB hs 0 hz

/-- Proposition 6.8, p. 26. Adding the triangle inequality forces collapse at finite
interleaving distance. Intermediate barcodes need not arise from resolutions. -/
theorem proposition6_8 (hn : 1 ≤ n) (d : RankDissimilarity n k) (hd : RankAdmissible d)
    (ht : HasTriangle d) {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N)
    (h : interleavingDist M N < ⊤) :
    d ((rankExactBarcode hM).toModuleBarcode k) ((rankExactBarcode hN).toModuleBarcode k) = 0 := by
  let B := rankExactBarcode hM
  let C := rankExactBarcode hN
  let A := B.positive + C.negative
  let D := C.positive + B.negative
  have hf : intervalBottleneck k A D < ⊤ :=
    (theorem6_1 hn hM hN).trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.natCast_lt_top _)) h)
  have hm : ∃ ε : ℝ≥0, IntervalMatchingWithin k A D ε := by
    by_contra! hnone
    exact hf.not_ge (by simp [intervalBottleneck, hnone])
  have hA : ∀ I ∈ A, ∃ H : Hook (Grade n), H.interval = I := by
    intro I hI
    rcases Multiset.mem_add.mp hI with hI | hI
    · exact (rankExactBarcode_decomposesRank hM).1 I (Multiset.mem_add.mpr (Or.inl hI))
    · exact (rankExactBarcode_decomposesRank hN).1 I (Multiset.mem_add.mpr (Or.inr hI))
  have hD : ∀ I ∈ D, ∃ H : Hook (Grade n), H.interval = I := by
    intro I hI
    rcases Multiset.mem_add.mp hI with hI | hI
    · exact (rankExactBarcode_decomposesRank hN).1 I (Multiset.mem_add.mpr (Or.inl hI))
    · exact (rankExactBarcode_decomposesRank hM).1 I (Multiset.mem_add.mpr (Or.inr hI))
  rw [rank_cross hd]
  change d ⟨B.positive.map (intervalModuleBar k) + C.negative.map (intervalModuleBar k), 0⟩
    ⟨C.positive.map (intervalModuleBar k) + B.negative.map (intervalModuleBar k), 0⟩ = 0
  rw [← Multiset.map_add, ← Multiset.map_add]
  change d ⟨A.map (intervalModuleBar k), 0⟩ ⟨D.map (intervalModuleBar k), 0⟩ = 0
  obtain ⟨ε, hm⟩ := hm
  exact rank_zero_of_finite_matching hd ht A D hA hD hm

end P2208_00300
