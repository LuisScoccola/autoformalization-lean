import P2112_11901.Basic

open CategoryTheory P2410_22242

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

def FreeLengthAtMost {P : Type} [PartialOrder P] {M : PMod P k} (C : Resolution M)
    (L : ℕ) : Prop := (∀ i, C.IsRes i) ∧ ∀ i, L < i → IsEmpty (C.I i)

def MinimalResolution {P : Type} [PartialOrder P] {M : PMod P k} (C : Resolution M) : Prop :=
  ∀ i, C.IsMinRes i

def GridGrade (m : Fin n → ℕ) := ∀ j, Fin (m j + 1)

instance {m : Fin n → ℕ} : PartialOrder (GridGrade m) :=
  inferInstanceAs (PartialOrder (∀ j, Fin (m j + 1)))

instance {m : Fin n → ℕ} : Fintype (GridGrade m) :=
  inferInstanceAs (Fintype (∀ j, Fin (m j + 1)))

private theorem grid_has_finite_cover {P k : Type} [PartialOrder P] [Finite P] [Field k]
    (M : PMod P k) (hM : ∀ r, Module.Finite k (M.obj r)) :
    ∃ (I : Type) (g : I → P) (f : free k I g ⟶ M), IsCover f := by
  classical
  let I := Σ r : P, Fin (Module.finrank k (M.obj r))
  let g : I → P := Sigma.fst
  let v : (i : I) → M.obj (g i) := fun i =>
    letI := hM i.1
    Module.finBasis k (M.obj i.1) i.2
  refine exists_isMinCover (fun _ => ⊤) (freeDesc M g v) (fun r => ?_)
  let := hM r
  rw [eq_top_iff, ← (Module.finBasis k (M.obj r)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact ⟨gen I g ⟨r, i⟩, freeDesc_gen M g v ⟨r, i⟩⟩

private theorem grid_epi_iff_surj {P k : Type} [PartialOrder P] [Field k]
    {M N : PMod P k} (f : M ⟶ N) : Epi f ↔ IsSurj f := by
  rw [NatTrans.epi_iff_epi_app]
  exact forall_congr' (fun r => ModuleCat.epi_iff_surjective (f.app r))

private theorem grid_free_projective {P k I : Type} [PartialOrder P] [Field k] (g : I → P) :
    Projective (free k I g) := by
  constructor
  intro M N f h _
  exact lemma2_4 h ((grid_epi_iff_surj h).mp inferInstance) g f

private theorem grid_projective_cover_iso {P k I : Type} [PartialOrder P] [Field k]
    {M : PMod P k} [Projective M] {g : I → P} (f : free k I g ⟶ M) (hf : IsCover f) :
    IsIso f := by
  have : Epi f := (grid_epi_iff_surj f).mpr (fun r => LinearMap.range_eq_top.mp (hf.2.1 r))
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 M) f
  have he : (f ≫ s) ≫ f = f := by simp [hs]
  have : IsIso (f ≫ s) := isIso_of_comp_eq hf (f ≫ s) he
  refine ⟨s, ?_, hs⟩
  apply (cancel_mono (f ≫ s)).mp
  simpa only [Category.id_comp, Category.assoc] using
    congrArg (fun a : free k I g ⟶ M => a ≫ s) he

open CategoryTheory.Limits in
private theorem grid_kernel_data {P k : Type} [PartialOrder P] [Field k]
    {M N : PMod P k} (f : M ⟶ N) :
    ∀ r, ∃ e : (kernel f).obj r ≅ ModuleCat.of k (LinearMap.ker (f.app r).hom),
      e.hom ≫ ModuleCat.ofHom (LinearMap.ker (f.app r).hom).subtype = (kernel.ι f).app r := by
  intro r
  let E := (evaluation P (ModuleCat.{0} k)).obj r
  refine ⟨PreservesKernel.iso E f ≪≫ ModuleCat.kernelIsoKer (f.app r), ?_⟩
  change ((PreservesKernel.iso E f).hom ≫ (ModuleCat.kernelIsoKer (f.app r)).hom) ≫
      ModuleCat.ofHom (LinearMap.ker (f.app r).hom).subtype = _
  rw [Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype, PreservesKernel.iso_hom]
  exact kernelComparison_comp_ι f E

open CategoryTheory.Limits in
private theorem grid_pd_to_length {P k : Type} [PartialOrder P] [Finite P] [Field k]
    (L : ℕ) (M : PMod P k) (hM : ∀ r, Module.Finite k (M.obj r))
    (hpd : HasProjectiveDimensionLE M L) : ∃ R : Resolution M, FreeLengthAtMost R L := by
  classical
  induction L generalizing M with
  | zero =>
    obtain ⟨I, g, f, hf⟩ := grid_has_finite_cover M hM
    have : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).mpr hpd
    have : IsIso f := grid_projective_cover_iso f hf
    let R : Resolution M := {
      I := fun i => match i with | 0 => I | _ + 1 => Empty
      g := fun i => match i with | 0 => g | _ + 1 => Empty.elim
      ε := f
      d := fun _ => 0 }
    refine ⟨R, fun j => ⟨?_, fun r => LinearMap.range_eq_top.mp (hf.2.1 r), ?_⟩, ?_⟩
    · rintro (_ | i) _
      · exact hf.1
      · exact inferInstanceAs (Finite Empty)
    · rintro (_ | i) _ r
      · have : IsIso (f.app r) := inferInstance
        change LinearMap.range (0 : (free k Empty Empty.elim).obj r →ₗ[k]
          (free k I g).obj r) = LinearMap.ker (f.app r).hom
        rw [LinearMap.range_zero, LinearMap.ker_eq_bot.mpr]
        exact (ModuleCat.mono_iff_injective (f.app r)).mp inferInstance
      · change LinearMap.range (0 : (free k Empty Empty.elim).obj r →ₗ[k]
          (free k Empty Empty.elim).obj r) = LinearMap.ker 0
        rw [LinearMap.range_zero, LinearMap.ker_zero]
        have : Subsingleton ((free k Empty Empty.elim).obj r) := by
          change Subsingleton (Finsupp.supported k k {e : Empty | Empty.elim e ≤ r})
          exact Subtype.val_injective.subsingleton
        exact Subsingleton.elim _ _
    · rintro (_ | i) hi
      · omega
      · exact inferInstanceAs (IsEmpty Empty)
  | succ L ih =>
    obtain ⟨I, g, f, hf⟩ := grid_has_finite_cover M hM
    have hsurj : IsSurj f := fun r => LinearMap.range_eq_top.mp (hf.2.1 r)
    have : Epi f := (grid_epi_iff_surj f).mpr hsurj
    have hpd' : HasProjectiveDimensionLE (kernel f) L :=
      (ShortComplex.ShortExact.hasProjectiveDimensionLT_X₃_iff
        (S := ShortComplex.mk _ _ (kernel.condition f))
        ⟨ShortComplex.exact_kernel f⟩ L (grid_free_projective g)).mp hpd
    have hrange : ∀ r, LinearMap.range ((kernel.ι f).app r).hom = LinearMap.ker (f.app r).hom := by
      intro r
      obtain ⟨e, he⟩ := grid_kernel_data f r
      rw [← he, ModuleCat.hom_comp, LinearMap.range_comp,
        LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective e.hom).mp inferInstance),
        Submodule.map_top, ModuleCat.hom_ofHom, Submodule.range_subtype]
    have hfin : ∀ r, Module.Finite k ((kernel f).obj r) := by
      intro r
      let := hf.1
      have : Module.Finite k ((free k I g).obj r) :=
        inferInstanceAs (Module.Finite k (Finsupp.supported k k {i | g i ≤ r}))
      have : Mono ((kernel.ι f).app r) := inferInstance
      exact Module.Finite.of_injective ((kernel.ι f).app r).hom
        ((ModuleCat.mono_iff_injective _).mp inferInstance)
    obtain ⟨R, hR, hlen⟩ := ih (kernel f) hfin hpd'
    let S : Resolution M := {
      I := fun i => match i with | 0 => I | i + 1 => R.I i
      g := fun i => match i with | 0 => g | i + 1 => R.g i
      ε := f
      d := fun i => match i with | 0 => R.ε ≫ kernel.ι f | i + 1 => R.d i }
    refine ⟨S, fun j => ⟨?_, hsurj, ?_⟩, ?_⟩
    · rintro (_ | i) _
      · exact hf.1
      · exact (hR i).1 i le_rfl
    · rintro (_ | _ | i) _ r
      · change LinearMap.range ((R.ε ≫ kernel.ι f).app r).hom = _
        rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.range_comp,
          LinearMap.range_eq_top.mpr ((hR 0).2.1 r), Submodule.map_top, hrange]
        rfl
      · rw [show S.d 1 = R.d 0 from rfl, (hR 1).2.2 0 (by omega) r]
        change LinearMap.ker (R.ε.app r).hom = LinearMap.ker ((R.ε ≫ kernel.ι f).app r).hom
        rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.ker_comp_of_ker_eq_bot]
        exact LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective
          ((kernel.ι f).app r)).mp inferInstance)
      · exact (hR (i + 2)).2.2 (i + 1) (by omega) r
    · rintro (_ | i) hi
      · omega
      · exact hlen i (by omega)

open CategoryTheory.Limits in
private theorem grid_shortExact_of_app {P k : Type} [PartialOrder P] [Field k]
    (S : ShortComplex (PMod P k))
    (hinj : ∀ r, Function.Injective (S.f.app r).hom)
    (hsurj : ∀ r, Function.Surjective (S.g.app r).hom)
    (hexact : ∀ r, LinearMap.range (S.f.app r).hom = LinearMap.ker (S.g.app r).hom) :
    S.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ((NatTrans.mono_iff_mono_app _).mpr
    (fun r => (ModuleCat.mono_iff_injective _).mpr (hinj r)))
    ((NatTrans.epi_iff_epi_app _).mpr (fun r => (ModuleCat.epi_iff_surjective _).mpr (hsurj r)))
  rw [S.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  refine NatTrans.ext (funext fun r => ?_)
  let E := (evaluation P (ModuleCat.{0} k)).obj r
  have he : (S.map E).Exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr (hexact r)
  have hz : IsZero (E.obj S.homology) :=
    ((S.map E).exact_iff_isZero_homology.mp he).of_iso (S.mapHomologyIso E).symm
  exact hz.eq_of_src _ _

open CategoryTheory.Limits in
private theorem grid_convex_cuts {P k : Type} [PartialOrder P] [Field k] (M : PMod P k) :
    ∃ C : (s : Set P) → s.OrdConnected → PMod P k,
      (∀ s (h : s.OrdConnected) r, r ∈ s → Nonempty ((C s h).obj r ≅ M.obj r)) ∧
      (∀ s (h : s.OrdConnected) r, r ∉ s → Subsingleton ((C s h).obj r)) ∧
      (∀ s (h : s.OrdConnected) {r t} (hrt : r ≤ t), r ∈ s → t ∈ s →
        IsIso (M.map (homOfLE hrt)) → IsIso ((C s h).map (homOfLE hrt))) ∧
      (∀ s (h : s.OrdConnected), (∀ r, r ∉ s → Subsingleton (M.obj r)) →
        (∀ {r t}, r ∈ s → r ≤ t → t ∈ s) → Nonempty (C s h ≅ M)) ∧
      ∀ s a b (hs : s.OrdConnected) (ha : a.OrdConnected) (hb : b.OrdConnected),
        s = a ∪ b → Disjoint a b → (∀ {r t}, r ≤ t → r ∈ a → t ∈ s → t ∈ a) →
        ∃ (f : C a ha ⟶ C s hs) (g : C s hs ⟶ C b hb) (w : f ≫ g = 0),
          (ShortComplex.mk f g w).ShortExact := by
  classical
  let O (s : Set P) (r : P) : Submodule k (M.obj r) := if r ∈ s then ⊤ else ⊥
  have zero_of_out (s : Set P) (r : P) (hr : r ∉ s) (x : O s r) : x.val = 0 := by
    have hx := x.property
    simpa [O, hr] using hx
  let L (s : Set P) {r t : P} (f : r ⟶ t) : O s r →ₗ[k] O s t :=
    if ht : t ∈ s then
      ((M.map f).hom.comp (O s r).subtype).codRestrict _ (fun _ => by simp [O, ht])
    else 0
  have L_app (s : Set P) {r t : P} (f : r ⟶ t) (x : O s r) :
      (L s f x).val = if t ∈ s then (M.map f).hom x.val else 0 := by
    by_cases ht : t ∈ s
    · dsimp only [L]
      rw [dite_eq_left ht, ite_eq_left ht]
      rfl
    · simp [L, ht]
  let C (s : Set P) (h : s.OrdConnected) : PMod P k := {
    obj r := ModuleCat.of k (O s r)
    map f := ModuleCat.ofHom (L s f)
    map_id r := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (L s (𝟙 r) x).val = x.val
      rw [L_app]
      by_cases hr : r ∈ s
      · simp [hr]
      · simp [hr, zero_of_out _ _ hr x]
    map_comp := by
      intro r t u f g
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (L s (f ≫ g) x).val = (L s g (L s f x)).val
      rw [L_app, L_app, L_app]
      by_cases hu : u ∈ s
      · by_cases ht : t ∈ s
        · simp [hu, ht]
        · have hr : r ∉ s := fun hr => ht (h.out hr hu ⟨leOfHom f, leOfHom g⟩)
          simp [hu, ht, zero_of_out _ _ hr x]
      · simp [hu] }
  let e (s : Set P) (h : s.OrdConnected) (r : P) (hr : r ∈ s) :
      (C s h).obj r ≅ M.obj r := (LinearEquiv.ofTop (O s r) (by simp [O, hr])).toModuleIso
  have z (s : Set P) (h : s.OrdConnected) (r : P) (hr : r ∉ s) :
      Subsingleton ((C s h).obj r) := ⟨fun x y => Subtype.ext
        ((zero_of_out s r hr x).trans (zero_of_out s r hr y).symm)⟩
  refine ⟨C, fun s h r hr => ⟨e s h r hr⟩, z, ?_, ?_, ?_⟩
  · intro s h r t hrt hr ht hi
    have he : (C s h).map (homOfLE hrt) ≫ (e s h t ht).hom =
        (e s h r hr).hom ≫ M.map (homOfLE hrt) := by
      apply ModuleCat.hom_ext
      ext x
      change (L s (homOfLE hrt) x).val = (M.map (homOfLE hrt)).hom x.val
      rw [L_app, ite_eq_left ht]
    have : IsIso ((C s h).map (homOfLE hrt) ≫ (e s h t ht).hom) := by
      rw [he]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (e s h t ht).hom
  · intro s h hM hu
    let f : C s h ⟶ M := {
      app r := ModuleCat.ofHom (O s r).subtype
      naturality r t g := by
        apply ModuleCat.hom_ext
        ext x
        change (L s g x).val = (M.map g).hom x.val
        rw [L_app]
        by_cases ht : t ∈ s
        · rw [ite_eq_left ht]
        · have hr : r ∉ s := fun hr => ht (hu hr (leOfHom g))
          simp [ht, zero_of_out s r hr x] }
    have hf : ∀ r, IsIso (f.app r) := by
      intro r
      by_cases hr : r ∈ s
      · change IsIso (e s h r hr).hom
        infer_instance
      · apply (ConcreteCategory.isIso_iff_bijective _).mpr
        exact ⟨Subtype.val_injective, fun x => ⟨0, (hM r hr).elim _ _⟩⟩
    let := NatIso.isIso_of_isIso_app f
    exact ⟨asIso f⟩
  · intro s a b hs ha hb he hd hup
    have haS : a ⊆ s := fun _ hx => he ▸ Or.inl hx
    have hbS : b ⊆ s := fun _ hx => he ▸ Or.inr hx
    have hab {r : P} : r ∈ a → r ∉ b := fun hx hy => Set.disjoint_left.mp hd hx hy
    have hsAB {r : P} (hr : r ∈ s) : r ∈ a ∨ r ∈ b :=
      (show r ∈ a ∪ b from he ▸ hr)
    let f : C a ha ⟶ C s hs := {
      app r := ModuleCat.ofHom (Submodule.inclusion (by
        by_cases hr : r ∈ a
        · simp [O, hr, haS hr]
        · simp [O, hr]))
      naturality r t g := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change (L a g x).val = (L s g _).val
        rw [L_app, L_app]
        change (if t ∈ a then (M.map g).hom x.val else 0) =
          (if t ∈ s then (M.map g).hom x.val else 0)
        by_cases hr : r ∈ a
        · by_cases ht : t ∈ s
          · rw [ite_eq_left ht, ite_eq_left (hup (leOfHom g) hr ht)]
          · rw [ite_eq_right ht, ite_eq_right (fun h => ht (haS h))]
        · simp [zero_of_out a r hr x] }
    let g : C s hs ⟶ C b hb := {
      app r := ModuleCat.ofHom (if hr : r ∈ b then
        (O s r).subtype.codRestrict (O b r) (fun _ => by simp [O, hr]) else 0)
      naturality r t u := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        by_cases ht : t ∈ b
        · change ((if h : t ∈ b then _ else 0 : O s t →ₗ[k] O b t) (L s u x)).val =
            (L b u ((if h : r ∈ b then _ else 0 : O s r →ₗ[k] O b r) x)).val
          rw [dite_eq_left ht, L_app, ite_eq_left ht]
          change (L s u x).val = _
          rw [L_app, ite_eq_left (hbS ht)]
          by_cases hr : r ∈ b
          · rw [dite_eq_left hr]
            rfl
          · rw [dite_eq_right hr]
            have hr' : r ∉ s := fun hr' =>
              (hsAB hr').elim
                (fun hra => hab (hup (leOfHom u) hra (hbS ht)) ht) hr
            simp [zero_of_out s r hr' x]
        · exact (z b hb t ht).elim _ _ |> congrArg Subtype.val }
    have fg : f ≫ g = 0 := by
      refine NatTrans.ext (funext fun r => ?_)
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      by_cases hb' : r ∈ b
      · have ha' : r ∉ a := fun h => hab h hb'
        change ((if h : r ∈ b then _ else 0 : O s r →ₗ[k] O b r) _).val = 0
        rw [dite_eq_left hb']
        exact zero_of_out a r ha' x
      · exact (z b hb r hb').elim _ _ |> congrArg Subtype.val
    refine ⟨f, g, fg, grid_shortExact_of_app _ ?_ ?_ ?_⟩
    · intro r x y hxy
      exact Subtype.ext (congrArg (fun z : O s r => z.val) hxy)
    · intro r y
      by_cases hb' : r ∈ b
      · refine ⟨⟨y.val, by simp [O, hbS hb']⟩, ?_⟩
        apply Subtype.ext
        change ((if h : r ∈ b then _ else 0 : O s r →ₗ[k] O b r) _).val = y.val
        rw [dite_eq_left hb']
        rfl
      · exact ⟨0, (z b hb r hb').elim _ _⟩
    · intro r
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        simp only [LinearMap.mem_ker]
        exact congrArg (fun a : C a ha ⟶ C b hb => (a.app r).hom y) fg
      · intro hx
        by_cases ha' : r ∈ a
        · exact ⟨⟨x.val, by simp [O, ha']⟩, Subtype.ext rfl⟩
        · by_cases hs' : r ∈ s
          · have hb' : r ∈ b := (hsAB hs').resolve_left ha'
            change (if h : r ∈ b then _ else 0 : O s r →ₗ[k] O b r) x = 0 at hx
            rw [dite_eq_left hb'] at hx
            exact ⟨0, Subtype.ext (congrArg Subtype.val hx).symm⟩
          · exact ⟨0, (z s hs r hs').elim _ _⟩

private theorem grid_principal_projective {P k : Type} [PartialOrder P] [Field k]
    (X : PMod P k) (b : P) (hz : ∀ r, ¬ b ≤ r → Subsingleton (X.obj r))
    (hi : ∀ r (h : b ≤ r), IsIso (X.map (homOfLE h))) : Projective X := by
  classical
  let I := Module.Free.ChooseBasisIndex k (X.obj b)
  let B := Module.Free.chooseBasis k (X.obj b)
  let g : I → P := fun _ => b
  let f := freeDesc X g (fun i => B i)
  have hf : ∀ r, IsIso (f.app r) := by
    intro r
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    by_cases h : b ≤ r
    · have htop : Finsupp.supported k k {i : I | g i ≤ r} = ⊤ := by
        rw [show {i : I | g i ≤ r} = Set.univ by simp [g, h], Finsupp.supported_univ]
      let e := LinearEquiv.ofTop _ htop
      have hval (v : (free k I g).obj r) :
          (f.app r).hom v = (X.map (homOfLE h)).hom (B.repr.symm (e v)) := by
        change Finsupp.linearCombination k (descFamily X g (fun i => B i) r) v.val = _
        rw [B.repr_symm_apply]
        simp only [Finsupp.linearCombination_apply]
        have hh (i : I) : descFamily X g (fun i => B i) r i = (X.map (homOfLE h)).hom (B i) :=
          dite_eq_left h
        simp only [hh, Finsupp.sum, map_sum, map_smul]
        rfl
      rw [funext hval]
      exact ((ConcreteCategory.isIso_iff_bijective _).mp (hi r h)).comp
        (B.repr.symm.bijective.comp e.bijective)
    · have hv (v : (free k I g).obj r) : v.val = 0 := by
        ext i
        exact (Finsupp.mem_supported' k v.val).mp v.2 i h
      exact ⟨fun u v _ => Subtype.ext ((hv u).trans (hv v).symm), fun x => ⟨0, (hz r h).elim _ _⟩⟩
  have := NatIso.isIso_of_isIso_app f
  exact Projective.of_iso (asIso f) (grid_free_projective g)

private theorem grid_iso_of_single_support {P k : Type} [PartialOrder P] [Field k]
    (X Y : PMod P k) (b : P) (hx : ∀ r, r ≠ b → Subsingleton (X.obj r))
    (hy : ∀ r, r ≠ b → Subsingleton (Y.obj r)) (e : X.obj b ≅ Y.obj b) :
    Nonempty (X ≅ Y) := by
  classical
  let mapAt (r : P) : X.obj r ⟶ Y.obj r := if h : r = b then
    eqToHom (congrArg X.obj h) ≫ e.hom ≫ eqToHom (congrArg Y.obj h.symm) else 0
  have hb : mapAt b = e.hom := by simp [mapAt]
  let f : X ⟶ Y := {
    app := mapAt
    naturality r t u := by
      by_cases hr : r = b
      · subst r
        by_cases ht : t = b
        · subst t
          have he : u = 𝟙 b := Subsingleton.elim _ _
          simp [he]
        · let := hy t ht
          exact (ModuleCat.isZero_of_subsingleton (Y.obj t)).eq_of_tgt _ _
      · let := hx r hr
        exact (ModuleCat.isZero_of_subsingleton (X.obj r)).eq_of_src _ _ }
  have hf : ∀ r, IsIso (f.app r) := by
    intro r
    by_cases hr : r = b
    · subst r
      simpa only [f, hb] using (inferInstance : IsIso e.hom)
    · apply (ConcreteCategory.isIso_iff_bijective _).mpr
      exact ⟨fun x y _ => (hx r hr).elim x y, fun y => ⟨0, (hy r hr).elim _ _⟩⟩
  let := NatIso.isIso_of_isIso_app f
  exact ⟨asIso f⟩

open CategoryTheory.Limits in
private theorem grid_single_support_pd {n : ℕ} {k : Type} [Field k] (m : Fin n → ℕ)
    (X : PMod (GridGrade m) k) (b : GridGrade m)
    (hz : ∀ r, r ≠ b → Subsingleton (X.obj r)) : HasProjectiveDimensionLE X n := by
  classical
  let G := GridGrade m
  let M : PMod G k := (Functor.const G).obj (X.obj b)
  obtain ⟨C, ev, zero, step, _, seq⟩ := grid_convex_cuts M
  let S (J : Finset (Fin n)) (p : G) : Set G := {x | p ≤ x ∧ ∀ j ∈ J, x j = p j}
  have hc (J : Finset (Fin n)) (p : G) : (S J p).OrdConnected := by
    constructor
    intro x hx y hy z hz
    refine ⟨hx.1.trans hz.1, fun j hj => ?_⟩
    exact le_antisymm ((hz.2 j).trans (le_of_eq (hy.2 j hj)))
      ((le_of_eq (hx.2 j hj).symm).trans (hz.1 j))
  have hpd (J : Finset (Fin n)) : ∀ p : G, HasProjectiveDimensionLE (C (S J p) (hc J p)) J.card := by
    induction J using Finset.induction_on with
    | empty =>
      intro p
      have hproj : Projective (C (S ∅ p) (hc ∅ p)) := grid_principal_projective _ p
        (fun r hr => zero _ _ r (fun hs => hr hs.1))
        (fun r h => step _ _ h ⟨le_rfl, by simp⟩ ⟨h, by simp⟩ (by
          change IsIso (𝟙 (X.obj b))
          infer_instance))
      exact (projective_iff_hasProjectiveDimensionLE_zero _).mp hproj
    | insert j J hj ih =>
      intro p
      rw [Finset.card_insert_of_notMem hj]
      let s := S J p
      let a : Set G := {x | x ∈ s ∧ p j < x j}
      let t := S (insert j J) p
      have hts : t ⊆ s := fun x hx => ⟨hx.1, fun i hi => hx.2 i (Finset.mem_insert_of_mem hi)⟩
      have h_union : s = a ∪ t := by
        ext x
        constructor
        · intro hx
          by_cases he : x j = p j
          · exact Or.inr ⟨hx.1, fun i hi => by
              rcases Finset.mem_insert.mp hi with rfl | hi
              · exact he
              · exact hx.2 i hi⟩
          · exact Or.inl ⟨hx, lt_of_le_of_ne (hx.1 j) (Ne.symm he)⟩
        · exact fun hx => hx.elim (fun h => h.1) (fun h => hts h)
      have h_disj : Disjoint a t := Set.disjoint_left.mpr fun {x} hx hy =>
        (ne_of_lt hx.2) (hy.2 j (Finset.mem_insert_self j J)).symm
      have h_up : ∀ {x y}, x ≤ y → x ∈ a → y ∈ s → y ∈ a :=
        fun h hx hy => ⟨hy, hx.2.trans_le (h j)⟩
      have ha : a.OrdConnected := by
        constructor
        intro x hx y hy z hz
        exact h_up hz.1 hx ((hc J p).out hx.1 hy.1 hz)
      have hA : HasProjectiveDimensionLE (C a ha) J.card := by
        by_cases hlt : (p j).val + 1 < m j + 1
        · let next : Fin (m j + 1) := ⟨(p j).val + 1, hlt⟩
          let p' (i : Fin n) : Fin (m i + 1) := if h : i = j then h.symm ▸ next else p i
          have hp'j : p' j = next := by simp [p']
          have hp'i (i : Fin n) (hi : i ≠ j) : p' i = p i := by simp [p', hi]
          have haeq : a = S J p' := by
            ext x
            change (p ≤ x ∧ (∀ i ∈ J, x i = p i)) ∧ p j < x j ↔
              p' ≤ x ∧ ∀ i ∈ J, x i = p' i
            constructor
            · rintro ⟨⟨h, hJ⟩, hjx⟩
              refine ⟨fun i => ?_, fun i hi => ?_⟩
              · change p' i ≤ x i
                by_cases he : i = j
                · subst i
                  rw [hp'j]
                  exact hjx
                · rw [hp'i i he]
                  exact h i
              · rw [hp'i i (fun he => hj (he ▸ hi))]
                exact hJ i hi
            · rintro ⟨h, hJ⟩
              have hjx : p' j ≤ x j := h j
              rw [hp'j] at hjx
              have hjx' : p j < x j := hjx
              refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, hjx'⟩
              · by_cases he : i = j
                · subst i
                  exact le_of_lt hjx'
                · have hx : p' i ≤ x i := h i
                  rwa [hp'i i he] at hx
              · have hx := hJ i hi
                rwa [hp'i i (fun he => hj (he ▸ hi))] at hx
          have hC (u v : Set G) (hu : u.OrdConnected) (hv : v.OrdConnected) (h : u = v) :
              C u hu = C v hv := by subst v; rfl
          rw [hC _ _ ha (hc J p') haeq]
          exact ih p'
        · have ho : ∀ r, r ∉ a := fun r hr => hlt (Nat.lt_of_le_of_lt hr.2 (r j).isLt)
          have hzA : IsZero (C a ha) := by
            rw [IsZero.iff_id_eq_zero]
            exact NatTrans.ext (funext fun r =>
              (ModuleCat.isZero_iff_subsingleton.mpr (zero _ _ r (ho r))).eq_of_src _ _)
          let := hzA.hasProjectiveDimensionLT_zero
          exact hasProjectiveDimensionLT_of_ge _ 0 _ (Nat.zero_le _)
      obtain ⟨f, g, w, hseq⟩ := seq s a t (hc J p) ha (hc _ p) h_union h_disj h_up
      have := ih p
      exact hseq.hasProjectiveDimensionLT_X₃ (J.card + 1) hA
        (hasProjectiveDimensionLT_of_ge (C (S J p) (hc J p)) (J.card + 1) _ (Nat.le_succ _))
  let Y := C (S Finset.univ b) (hc Finset.univ b)
  have hy : ∀ r, r ≠ b → Subsingleton (Y.obj r) := fun r hr => zero _ _ r (fun h =>
    hr (funext (fun i => h.2 i (Finset.mem_univ i))))
  obtain ⟨e⟩ := ev (S Finset.univ b) (hc Finset.univ b) b ⟨le_rfl, by simp⟩
  obtain ⟨E⟩ := grid_iso_of_single_support Y X b hy hz e
  have hY : HasProjectiveDimensionLE Y n := by
    simpa [Y] using hpd Finset.univ b
  exact hasProjectiveDimensionLT_of_iso E (n + 1)

open CategoryTheory.Limits in
private theorem grid_pd {n : ℕ} {k : Type} [Field k] (m : Fin n → ℕ)
    (M : PMod (GridGrade m) k) : HasProjectiveDimensionLE M n := by
  classical
  have h (s : Finset (GridGrade m)) : ∀ X : PMod (GridGrade m) k,
      (∀ r, r ∉ s → Subsingleton (X.obj r)) → HasProjectiveDimensionLE X n := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro X hx
      by_cases hs : s.Nonempty
      · obtain ⟨b, hb, hbmin⟩ := Finset.exists_minimal hs
        obtain ⟨C, ev, zero, _, iso, seq⟩ := grid_convex_cuts X
        let a : Set (GridGrade m) := {r | ¬ r ≤ b}
        let c : Set (GridGrade m) := {r | r ≤ b}
        have ha : a.OrdConnected := by
          constructor
          intro x hx y _ z hz hzb
          exact hx (hz.1.trans hzb)
        have hc : c.OrdConnected := by
          constructor
          intro x _ y hy z hz
          exact hz.2.trans hy
        have he : Set.univ = a ∪ c := by
          ext r
          exact ⟨fun _ => em' (r ≤ b), fun _ => Set.mem_univ r⟩
        have hd : Disjoint a c := Set.disjoint_left.mpr fun {_} h₁ h₂ => h₁ h₂
        obtain ⟨f, g, w, hseq⟩ := seq Set.univ a c Set.ordConnected_univ ha hc he hd
          (fun h h₁ _ h₂ => h₁ (h.trans h₂))
        have hA : HasProjectiveDimensionLE (C a ha) n := ih (s.erase b)
          (Finset.erase_ssubset hb) _ (fun r hr => by
            by_cases hrs : r ∈ s
            · have he : r = b := by simpa [Finset.mem_erase, hrs] using hr
              subst r
              exact zero _ _ b (by simp [a])
            · by_cases hra : r ∈ a
              · obtain ⟨e⟩ := ev a ha r hra
                have := hx r hrs
                exact ((ConcreteCategory.isIso_iff_bijective _).mp (by infer_instance : IsIso e.hom)).1.subsingleton
              · exact zero _ _ r hra)
        have hB : HasProjectiveDimensionLE (C c hc) n := grid_single_support_pd m _ b
          (fun r hr => by
            by_cases hrc : r ∈ c
            · have hnot : r ∉ s := fun hrs => hr (le_antisymm hrc (hbmin hrs hrc))
              obtain ⟨e⟩ := ev c hc r hrc
              have := hx r hnot
              exact ((ConcreteCategory.isIso_iff_bijective _).mp (by infer_instance : IsIso e.hom)).1.subsingleton
            · exact zero _ _ r hrc)
        obtain ⟨e⟩ := iso Set.univ Set.ordConnected_univ (by simp) (by simp)
        let := hseq.hasProjectiveDimensionLT_X₂ (n + 1) hA hB
        exact hasProjectiveDimensionLT_of_iso e (n + 1)
      · have hz : IsZero X := by
          rw [IsZero.iff_id_eq_zero]
          exact NatTrans.ext (funext fun r =>
            (ModuleCat.isZero_iff_subsingleton.mpr (hx r (fun hr => hs ⟨r, hr⟩))).eq_of_src _ _)
        let := hz.hasProjectiveDimensionLT_zero
        exact hasProjectiveDimensionLT_of_ge _ 0 _ (Nat.zero_le _)
  exact h Finset.univ M (by simp)

/-- Theorem 2.1, p. 7, finite-grid form of the dimension bound. Source: see also
arXiv:2209.05923, Theorem 3.8. Results used: induction on the dimension, the short exact
sequence of shifted slices, and the dimension bound for the third term of that sequence. -/
theorem grid_free_resolution (m : Fin n → ℕ) (M : PMod (GridGrade m) k)
    (hM : ∀ r, Module.Finite k (M.obj r)) :
    ∃ R : Resolution M, FreeLengthAtMost R n := by
  exact grid_pd_to_length n M hM (grid_pd m M)

end P2112_11901
