import P2112_11901.Interleaving

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped Classical NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

/-- Section 2, pp. 6–7. Projectivity is the lifting property in the category of pointwise
finite-dimensional modules. -/
def IsProjective (P : PM n k) : Prop := PointwiseFinite P ∧
  ∀ {X Y : PM n k}, PointwiseFinite X → PointwiseFinite Y →
    ∀ (f : X ⟶ Y), IsSurj f → ∀ g : P ⟶ Y, ∃ g' : P ⟶ X, g' ≫ f = g

structure ProjectiveStep (M : PM n k) where
  relation : PM n k
  projective : PM n k
  inclusion : relation ⟶ projective
  quotient : projective ⟶ M
  isProjective : IsProjective projective
  injective : IsInj inclusion
  surjective : IsSurj quotient
  exact : ExactAt inclusion quotient

private theorem mono_of_pointwise_injective {A B : PM n k} {i : A ⟶ B}
    (hi : IsInj i) : Mono i := by
  exact (NatTrans.mono_iff_mono_app i).2 fun r => (ModuleCat.mono_iff_injective _).2 (hi r)

private theorem finite_of_pointwise_surjective {A B : PM n k} {p : A ⟶ B}
    (hf : PointwiseFinite A) (hp : IsSurj p) : PointwiseFinite B := by
  intro r
  have := hf r
  exact Module.Finite.of_surjective (p.app r).hom (hp r)

private theorem exact_zero {K A B : PM n k} {i : K ⟶ A} {p : A ⟶ B}
    (hex : ExactAt i p) : i ≫ p = 0 := by
  ext r x
  change (p.app r).hom ((i.app r).hom x) = 0
  exact LinearMap.mem_ker.mp (hex r ▸ LinearMap.mem_range_self (i.app r).hom x)

private theorem exact_factor {K A B X : PM n k} {i : K ⟶ A} {p : A ⟶ B}
    (hi : IsInj i) (hex : ExactAt i p) (c : X ⟶ A) (hc : c ≫ p = 0) :
    ∃ d : X ⟶ K, d ≫ i = c := by
  let e (r : Grade n) := LinearEquiv.ofInjective (i.app r).hom (hi r)
  have hm (r : Grade n) (x : X.obj r) : (c.app r).hom x ∈ LinearMap.range (i.app r).hom := by
    rw [hex r, LinearMap.mem_ker]
    exact comp_eq_apply hc r x
  let f (r : Grade n) : X.obj r ⟶ K.obj r := ModuleCat.ofHom
    ((e r).symm.toLinearMap.comp ((c.app r).hom.codRestrict _ (hm r)))
  have hf (r : Grade n) : f r ≫ i.app r = c.app r := by
    ext x
    exact congrArg Subtype.val ((e r).apply_symm_apply ⟨(c.app r).hom x, hm r x⟩)
  have (r : Grade n) : Mono (i.app r) := (ModuleCat.mono_iff_injective _).2 (hi r)
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro r s m
    rw [← cancel_mono (i.app s), Category.assoc, hf s, Category.assoc, i.naturality,
      ← Category.assoc, hf r, c.naturality]
  · ext1
    funext r
    exact hf r

private theorem split_pullback {K A B C X : PM n k} {i : K ⟶ B} {p : B ⟶ C}
    {f : A ⟶ C} {x₁ : X ⟶ A} {x₂ : X ⟶ B} (H : IsPullback x₁ x₂ f p)
    (hi : IsInj i) (hex : ExactAt i p) (t : A ⟶ B) (ht : t ≫ p = f) :
    Nonempty (X ≅ A ⊞ K) := by
  have := mono_of_pointwise_injective hi
  have hz := exact_zero hex
  obtain ⟨d, hd⟩ := exact_factor hi hex (x₂ - x₁ ≫ t) (by
    rw [Preadditive.sub_comp, Category.assoc, ht, H.w, sub_self])
  let u : X ⟶ A ⊞ K := biprod.lift x₁ d
  let v : A ⊞ K ⟶ X := H.lift biprod.fst (biprod.fst ≫ t + biprod.snd ≫ i) (by
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, ht, hz, comp_zero, add_zero])
  have hv₁ : v ≫ x₁ = biprod.fst := H.lift_fst _ _ _
  have hv₂ : v ≫ x₂ = biprod.fst ≫ t + biprod.snd ≫ i := H.lift_snd _ _ _
  have hu₁ : u ≫ biprod.fst = x₁ := biprod.lift_fst _ _
  have hu₂ : u ≫ biprod.snd = d := biprod.lift_snd _ _
  refine ⟨⟨u, v, ?_, ?_⟩⟩
  · apply H.hom_ext
    · rw [Category.assoc, hv₁, hu₁, Category.id_comp]
    · rw [Category.assoc, hv₂, Preadditive.comp_add, ← Category.assoc, hu₁,
        ← Category.assoc, hu₂, hd, add_sub_cancel]
      simp
  · apply biprod.hom_ext
    · rw [Category.assoc, hu₁, hv₁, Category.id_comp]
    · rw [Category.assoc, hu₂, Category.id_comp, ← cancel_mono i,
        Category.assoc, hd, Preadditive.comp_sub, ← Category.assoc, hv₂,
        hv₁, add_sub_cancel_left]

private theorem shiftMap_comp (a : Grade n) {A B C : PM n k} (f : A ⟶ B) (g : B ⟶ C) :
    shiftMap a (f ≫ g) = shiftMap a f ≫ shiftMap a g := rfl

private theorem double_step_natural {A B : PM n k} (p : A ⟶ B) {a : Grade n} (ha : 0 ≤ a) :
    (shiftUnit A ha ≫ shiftMap a (shiftUnit A ha)) ≫ shiftMap a (shiftMap a p) =
      p ≫ shiftUnit B ha ≫ shiftMap a (shiftUnit B ha) := by
  ext1
  funext r
  let f : r ⟶ r + a := homOfLE (le_add_of_nonneg_right ha)
  let g : r + a ⟶ r + a + a := homOfLE (le_add_of_nonneg_right ha)
  change (A.map f ≫ A.map g) ≫ p.app (r + a + a) = p.app r ≫ B.map f ≫ B.map g
  rw [← A.map_comp, ← B.map_comp]
  exact p.naturality _

private theorem double_step_app (A : PM n k) {a : Grade n} (ha : 0 ≤ a) (r : Grade n) :
    (shiftUnit A ha ≫ shiftMap a (shiftUnit A ha)).app r =
      step A (show r ≤ r + a + a from
        (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right ha)) := by
  change A.map _ ≫ A.map _ = A.map _
  rw [← A.map_comp]
  exact congrArg A.map (Subsingleton.elim _ _)

private theorem pullbacks_interleave {M N A B : PM n k} (p : A ⟶ M) (q : B ⟶ N)
    {ε : ℝ≥0} (h : Interleaving M N ε) :
    Interleaved (pullback (p ≫ h.forward) (shiftMap (diagonal n ε) q))
      (pullback (shiftMap (diagonal n ε) p) (q ≫ h.backward)) ε := by
  let a := diagonal n ε
  let S : PM n k ⥤ PM n k := (Functor.whiskeringLeft _ _ _).obj (translate a)
  let X := pullback (p ≫ h.forward) (shiftMap a q)
  let Y := pullback (shiftMap a p) (q ≫ h.backward)
  let x₁ : X ⟶ A := pullback.fst _ _
  let x₂ : X ⟶ shift a B := pullback.snd _ _
  let y₁ : Y ⟶ shift a A := pullback.fst _ _
  let y₂ : Y ⟶ B := pullback.snd _ _
  have HX : IsPullback x₁ x₂ (p ≫ h.forward) (shiftMap a q) := IsPullback.of_hasPullback _ _
  have HY : IsPullback y₁ y₂ (shiftMap a p) (q ≫ h.backward) := IsPullback.of_hasPullback _ _
  have HX' : IsPullback (shiftMap a x₁) (shiftMap a x₂)
      (shiftMap a (p ≫ h.forward)) (shiftMap a (shiftMap a q)) := HX.map S
  have HY' : IsPullback (shiftMap a y₁) (shiftMap a y₂)
      (shiftMap a (shiftMap a p)) (shiftMap a (q ≫ h.backward)) := HY.map S
  let D (C : PM n k) : C ⟶ shift a (shift a C) :=
    shiftUnit C h.nonnegLeft ≫ shiftMap a (shiftUnit C h.nonnegLeft)
  have hD {C E : PM n k} (f : C ⟶ E) :
      D C ≫ shiftMap a (shiftMap a f) = f ≫ D E := double_step_natural f h.nonnegLeft
  have hDS (C : PM n k) : D (shift a C) = shiftMap a (D C) := rfl
  have hf : h.forward ≫ shiftMap a h.backward = D M := by
    ext1
    funext r
    exact (h.forward_backward r).trans (double_step_app M h.nonnegLeft r).symm
  have hg : h.backward ≫ shiftMap a h.forward = D N := by
    ext1
    funext r
    exact (h.backward_forward r).trans (double_step_app N h.nonnegLeft r).symm
  let u : X ⟶ shift a Y := HY'.lift (x₁ ≫ D A) x₂ (by
    have hw := congrArg (fun m => m ≫ shiftMap a h.backward) HX.w
    simp only [Category.assoc] at hw
    rw [Category.assoc, hD, shiftMap_comp, ← hw, hf])
  let v : Y ⟶ shift a X := HX'.lift y₁ (y₂ ≫ D B) (by
    have hw := congrArg (fun m => m ≫ shiftMap a h.forward) HY.w
    simp only [Category.assoc] at hw
    rw [Category.assoc, hD, shiftMap_comp, hw, hg])
  have hu₁ : u ≫ shiftMap a y₁ = x₁ ≫ D A := HY'.lift_fst _ _ _
  have hu₂ : u ≫ shiftMap a y₂ = x₂ := HY'.lift_snd _ _ _
  have hv₁ : v ≫ shiftMap a x₁ = y₁ := HX'.lift_fst _ _ _
  have hv₂ : v ≫ shiftMap a x₂ = y₂ ≫ D B := HX'.lift_snd _ _ _
  have hX : u ≫ shiftMap a v = D X := by
    apply (HX'.map S).hom_ext
    · change (u ≫ shiftMap a v) ≫ shiftMap a (shiftMap a x₁) = D X ≫ shiftMap a (shiftMap a x₁)
      rw [Category.assoc, ← shiftMap_comp, hv₁, hu₁, hD]
    · change (u ≫ shiftMap a v) ≫ shiftMap a (shiftMap a x₂) = D X ≫ shiftMap a (shiftMap a x₂)
      rw [Category.assoc, ← shiftMap_comp, hv₂, shiftMap_comp, ← Category.assoc, hu₂, hD, hDS]
  have hY : v ≫ shiftMap a u = D Y := by
    apply (HY'.map S).hom_ext
    · change (v ≫ shiftMap a u) ≫ shiftMap a (shiftMap a y₁) = D Y ≫ shiftMap a (shiftMap a y₁)
      rw [Category.assoc, ← shiftMap_comp, hu₁, shiftMap_comp, ← Category.assoc, hv₁, hD, hDS]
    · change (v ≫ shiftMap a u) ≫ shiftMap a (shiftMap a y₂) = D Y ≫ shiftMap a (shiftMap a y₂)
      rw [Category.assoc, ← shiftMap_comp, hu₂, hv₂, hD]
  refine ⟨⟨h.nonnegLeft, h.nonnegRight, u, v, ?_, ?_⟩⟩
  · intro r
    exact (congrArg (fun f : X ⟶ shift a (shift a X) => f.app r) hX).trans
      (double_step_app X h.nonnegLeft r)
  · intro r
    exact (congrArg (fun f : Y ⟶ shift a (shift a Y) => f.app r) hY).trans
      (double_step_app Y h.nonnegLeft r)

/-- Lemma 3.1, p. 8. Persistent Schanuel for two projective short exact sequences.
Results used: projective lifting, pointwise pullbacks and split exact sequences. -/
theorem lemma3_1 {M N : PM n k} (P : ProjectiveStep M) (Q : ProjectiveStep N)
    {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved (P.projective ⊞ shift (diagonal n ε) Q.relation)
      (shift (diagonal n ε) P.relation ⊞ Q.projective) ε := by
  obtain ⟨h⟩ := h
  let a := diagonal n ε
  obtain ⟨p, hp⟩ := P.isProjective.2 (X := shift a Q.projective) (Y := shift a N)
    (fun r => Q.isProjective.1 (r + a))
    (fun r => finite_of_pointwise_surjective Q.isProjective.1 Q.surjective (r + a))
    (shiftMap a Q.quotient) (fun r => Q.surjective (r + a)) (P.quotient ≫ h.forward)
  obtain ⟨q, hq⟩ := Q.isProjective.2 (X := shift a P.projective) (Y := shift a M)
    (fun r => P.isProjective.1 (r + a))
    (fun r => finite_of_pointwise_surjective P.isProjective.1 P.surjective (r + a))
    (shiftMap a P.quotient) (fun r => P.surjective (r + a)) (Q.quotient ≫ h.backward)
  obtain ⟨e⟩ := split_pullback (i := shiftMap a Q.inclusion)
    (IsPullback.of_hasPullback (P.quotient ≫ h.forward) (shiftMap a Q.quotient))
    (fun r => Q.injective (r + a)) (fun r => Q.exact (r + a)) p hp
  obtain ⟨e'⟩ := split_pullback (i := shiftMap a P.inclusion)
    (IsPullback.of_hasPullback (shiftMap a P.quotient) (Q.quotient ≫ h.backward)).flip
    (fun r => P.injective (r + a)) (fun r => P.exact (r + a)) q hq
  exact interleaved_of_iso e (e' ≪≫ biprod.braiding _ _) (pullbacks_interleave P.quotient Q.quotient h)

/-- Section 2, p. 7. A projective resolution of length at most `L` has zero terms above `L`.
Exactness includes the terminal term. -/
structure ProjectiveResolution (M : PM n k) (L : ℕ) where
  term : ℕ → PM n k
  augmentation : term 0 ⟶ M
  differential : ∀ i, term (i + 1) ⟶ term i
  projective : ∀ i, IsProjective (term i)
  surjective : IsSurj augmentation
  exactAugmentation : ExactAt (differential 0) augmentation
  exactDifferential : ∀ i, ExactAt (differential (i + 1)) (differential i)
  terminal : ∀ i, L < i → IsZero (term i)

def ProjectiveResolution.pad {M : PM n k} {L L' : ℕ} (P : ProjectiveResolution M L)
    (h : L ≤ L') : ProjectiveResolution M L' where
  term := P.term
  augmentation := P.augmentation
  differential := P.differential
  projective := P.projective
  surjective := P.surjective
  exactAugmentation := P.exactAugmentation
  exactDifferential := P.exactDifferential
  terminal i hi := P.terminal i (h.trans_lt hi)

private theorem epi_of_pointwise_surjective {A B : PM n k} {f : A ⟶ B} (h : IsSurj f) :
    Epi f := (NatTrans.epi_iff_epi_app f).2 fun r => (ModuleCat.epi_iff_surjective _).2 (h r)

private theorem pointwise_surjective_of_epi {A B : PM n k} (f : A ⟶ B) [Epi f] : IsSurj f :=
  fun r => (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app f).1 inferInstance r)

private theorem projective_shift {A : PM n k} (h : IsProjective A) (a : Grade n) :
    IsProjective (shift a A) := by
  let e : Grade n ≃o Grade n :=
    { toFun := fun r => r + -a
      invFun := fun r => r + a
      left_inv := fun r => by change r + -a + a = r; rw [add_assoc, neg_add_cancel, add_zero]
      right_inv := fun r => by change r + a + -a = r; rw [add_assoc, add_neg_cancel, add_zero]
      map_rel_iff' := fun {r s} => add_le_add_iff_right (-a) }
  let E : PM n k ≌ PM n k := (e.equivalence).congrLeft
  refine ⟨fun r => h.1 (r + a), ?_⟩
  intro X Y hX hY f hf g
  let ex : E.functor.obj (shift (-a) X) ≅ X := E.counitIso.app X
  let ey : E.functor.obj (shift (-a) Y) ≅ Y := E.counitIso.app Y
  let f' : shift (-a) X ⟶ shift (-a) Y := E.functor.preimage (ex.hom ≫ f ≫ ey.inv)
  let g₀ : E.functor.obj A ⟶ Y := g
  let g' : A ⟶ shift (-a) Y := E.functor.preimage (g₀ ≫ ey.inv)
  have hf' : E.functor.map f' = ex.hom ≫ f ≫ ey.inv := E.functor.map_preimage _
  have hg' : E.functor.map g' = g₀ ≫ ey.inv := E.functor.map_preimage _
  have : Epi f := epi_of_pointwise_surjective hf
  have he : Epi (E.functor.map f') := hf'.symm ▸ inferInstance
  have : Epi f' := E.functor.epi_of_epi_map he
  obtain ⟨t, ht⟩ := h.2 (fun r => hX (r + -a)) (fun r => hY (r + -a)) f'
    (pointwise_surjective_of_epi f') g'
  refine ⟨E.functor.map t ≫ ex.hom, ?_⟩
  change (E.functor.map t ≫ ex.hom) ≫ f = g₀
  calc
    (E.functor.map t ≫ ex.hom) ≫ f = (E.functor.map t ≫ E.functor.map f') ≫ ey.hom := by
      rw [hf']
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = g₀ := by rw [← E.functor.map_comp, ht, hg', Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem biprod_apply_total (A B : PM n k) (r : Grade n) (x : (A ⊞ B).obj r) :
    (biprod.inl : A ⟶ A ⊞ B).app r ((biprod.fst : A ⊞ B ⟶ A).app r x) +
    (biprod.inr : B ⟶ A ⊞ B).app r ((biprod.snd : A ⊞ B ⟶ B).app r x) = x :=
  congrArg (fun w : A ⊞ B ⟶ A ⊞ B => (w.app r).hom x) biprod.total

private theorem projective_biprod {A B : PM n k} (hA : IsProjective A) (hB : IsProjective B) :
    IsProjective (A ⊞ B) := by
  constructor
  · intro r
    have := hA.1 r
    have := hB.1 r
    let f := ((biprod.fst : A ⊞ B ⟶ A).app r).hom
    let g := ((biprod.snd : A ⊞ B ⟶ B).app r).hom
    apply Module.Finite.of_injective (f.prod g)
    intro x y hxy
    have hx : f x = f y := congrArg Prod.fst hxy
    have hy : g x = g y := congrArg Prod.snd hxy
    calc
      x = (biprod.inl : A ⟶ A ⊞ B).app r (f x) +
          (biprod.inr : B ⟶ A ⊞ B).app r (g x) := (biprod_apply_total A B r x).symm
      _ = y := by rw [hx, hy]; exact biprod_apply_total A B r y
  · intro X Y hX hY f hf g
    obtain ⟨t, ht⟩ := hA.2 hX hY f hf (biprod.inl ≫ g)
    obtain ⟨s, hs⟩ := hB.2 hX hY f hf (biprod.inr ≫ g)
    refine ⟨biprod.desc t s, ?_⟩
    apply biprod.hom_ext'
    · simpa using ht
    · simpa using hs

private theorem kernel_pointwise {A B : PM n k} (p : A ⟶ B) :
    IsInj (kernel.ι p) ∧ ExactAt (kernel.ι p) p := by
  constructor
  · intro r
    exact (ModuleCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance r)
  · intro r
    let E := (evaluation (Grade n) (ModuleCat k)).obj r
    let e := PreservesKernel.iso E p ≪≫ ModuleCat.kernelIsoKer (p.app r)
    have he : e.inv ≫ (kernel.ι p).app r = ModuleCat.ofHom (LinearMap.ker (p.app r).hom).subtype := by
      change e.inv ≫ E.map (kernel.ι p) = _
      simp only [e, Iso.trans_inv, Category.assoc, PreservesKernel.iso_inv_ι]
      exact ModuleCat.kernelIsoKer_inv_kernel_ι (p.app r)
    apply le_antisymm
    · rintro x ⟨y, rfl⟩
      exact LinearMap.mem_ker.mpr (comp_eq_apply (kernel.condition p) r y)
    · intro x hx
      exact ⟨e.inv ⟨x, hx⟩, congrArg (fun f : ModuleCat.of k _ ⟶ A.obj r => f ⟨x, hx⟩) he⟩

private theorem exact_prepend {A B C D : PM n k} {f : A ⟶ B} {p : B ⟶ C}
    (h : ExactAt f p) : ExactAt (f ≫ (biprod.inr : B ⟶ D ⊞ B)) (biprod.map (𝟙 D) p) := by
  intro r
  have hf (x : A.obj r) : ((f ≫ biprod.inr : A ⟶ D ⊞ B).app r).hom x =
      (biprod.inr : B ⟶ D ⊞ B).app r ((f.app r).hom x) := rfl
  have hz : (f ≫ biprod.inr) ≫ biprod.map (𝟙 D) p = 0 := by
    rw [Category.assoc, biprod.inr_map, ← Category.assoc, exact_zero h, zero_comp]
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    exact LinearMap.mem_ker.mpr (comp_eq_apply hz r y)
  · intro x hx
    let π₁ : (D ⊞ B) ⟶ D := biprod.fst
    let π₂ : (D ⊞ B) ⟶ B := biprod.snd
    have hx' := LinearMap.mem_ker.mp hx
    have hx₁ : (π₁.app r).hom x = 0 := by
      have hh : biprod.map (𝟙 D) p ≫ biprod.fst = π₁ := by simp [π₁]
      simpa only [hx', map_zero] using (comp_eq_apply hh r x).symm
    have hx₂ : (π₂.app r).hom x ∈ LinearMap.range (f.app r).hom := by
      rw [h r, LinearMap.mem_ker]
      have hh : biprod.map (𝟙 D) p ≫ biprod.snd = π₂ ≫ p := biprod.map_snd _ _
      have he := comp_eq_apply hh r x
      change (biprod.snd : D ⊞ C ⟶ C).app r (((biprod.map (𝟙 D) p).app r).hom x) =
        (p.app r).hom ((π₂.app r).hom x) at he
      simpa only [hx', map_zero] using he.symm
    obtain ⟨y, hy⟩ := hx₂
    refine ⟨y, ?_⟩
    rw [hf, hy]
    have ht : (biprod.inl : D ⟶ D ⊞ B).app r ((π₁.app r).hom x) +
        (biprod.inr : B ⟶ D ⊞ B).app r ((π₂.app r).hom x) = x := biprod_apply_total D B r x
    simpa only [hx₁, map_zero, zero_add] using ht

private theorem exact_before_mono {A B C D : PM n k} {f : A ⟶ B} {g : B ⟶ C} {i : C ⟶ D}
    (hi : IsInj i) (h : ExactAt f (g ≫ i)) : ExactAt f g := by
  intro r
  rw [h r]
  ext x
  change (i.app r).hom ((g.app r).hom x) = 0 ↔ (g.app r).hom x = 0
  rw [← map_zero (i.app r).hom, (hi r).eq_iff]

private theorem augmented_tail {M A : PM n k} (hA : IsProjective A) {L : ℕ}
    (P : ProjectiveResolution M (L + 1)) (a : Grade n) :
    ∃ R : ProjectiveResolution (A ⊞ shift a (kernel P.augmentation)) L,
      R.term 0 = (A ⊞ shift a (P.term 1)) ∧ ∀ i, R.term (i + 1) = shift a (P.term (i + 2)) := by
  let p := kernel.lift P.augmentation (P.differential 0) (exact_zero P.exactAugmentation)
  have hp : p ≫ kernel.ι P.augmentation = P.differential 0 := kernel.lift_ι _ _ _
  have hk := kernel_pointwise P.augmentation
  have hs : IsSurj p := by
    intro r x
    have hx : ((kernel.ι P.augmentation).app r).hom x ∈ LinearMap.range ((P.differential 0).app r).hom := by
      rw [P.exactAugmentation r, ← hk.2 r]
      exact LinearMap.mem_range_self _ x
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hk.1 r ((comp_eq_apply hp r y).trans hy)⟩
  have hx : ExactAt (P.differential 1) p :=
    exact_before_mono hk.1 (hp ▸ P.exactDifferential 0)
  let T : ℕ → PM n k
    | 0 => A ⊞ shift a (P.term 1)
    | i + 1 => shift a (P.term (i + 2))
  let d : ∀ i, T (i + 1) ⟶ T i
    | 0 => shiftMap a (P.differential 1) ≫ biprod.inr
    | i + 1 => shiftMap a (P.differential (i + 2))
  refine ⟨⟨T, biprod.map (𝟙 A) (shiftMap a p), d, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun _ => rfl⟩
  · intro i
    cases i with
    | zero => exact projective_biprod hA (projective_shift (P.projective 1) a)
    | succ i => exact projective_shift (P.projective (i + 2)) a
  · have : Epi (shiftMap a p) := epi_of_pointwise_surjective fun r => hs (r + a)
    exact pointwise_surjective_of_epi _
  · exact exact_prepend (fun r => hx (r + a))
  · intro i
    cases i with
    | zero =>
      intro r
      change LinearMap.range ((shiftMap a (P.differential 2)).app r).hom =
        LinearMap.ker ((shiftMap a (P.differential 1) ≫ (biprod.inr : _ ⟶ T 0)).app r).hom
      rw [show LinearMap.range ((shiftMap a (P.differential 2)).app r).hom =
          LinearMap.ker ((shiftMap a (P.differential 1)).app r).hom from P.exactDifferential 1 (r + a)]
      have hi : Function.Injective ((biprod.inr : _ ⟶ T 0).app r).hom :=
        (ModuleCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance r)
      ext x
      change _ = 0 ↔ ((biprod.inr : _ ⟶ T 0).app r).hom
        (((shiftMap a (P.differential 1)).app r).hom x) = 0
      rw [← map_zero ((biprod.inr : _ ⟶ T 0).app r).hom, hi.eq_iff]
    | succ i => exact fun r => P.exactDifferential (i + 2) (r + a)
  · intro i hi
    cases i with
    | zero => omega
    | succ i =>
      have hz := P.terminal (i + 2) (by omega)
      change IsZero (shift a (P.term (i + 2)))
      rw [IsZero.iff_id_eq_zero]
      exact congrArg (fun f => shiftMap a f) ((IsZero.iff_id_eq_zero _).mp hz)

def alternatingTerm {M N : PM n k} {L : ℕ} (P : ProjectiveResolution M L)
    (Q : ProjectiveResolution N L) (ε : ℝ≥0) (i : Fin (L + 1)) : PM n k :=
  shift (diagonal n ((i.val : ℝ≥0) * ε)) (if i.val % 2 = 0 then P.term i else Q.term i)

def alternatingSum {M N : PM n k} {L : ℕ} (P : ProjectiveResolution M L)
    (Q : ProjectiveResolution N L) (ε : ℝ≥0) : PM n k :=
  ⨁ alternatingTerm P Q ε

private theorem shift_zero_iso (M : PM n k) : Nonempty (shift 0 M ≅ M) := by
  let e : translate (0 : Grade n) ≅ 𝟭 (Grade n) :=
    NatIso.ofComponents (fun r => eqToIso (add_zero r)) (fun _ => Subsingleton.elim _ _)
  exact ⟨Functor.isoWhiskerRight e M⟩

private theorem shift_add_iso (a b : Grade n) (M : PM n k) :
    Nonempty (shift a (shift b M) ≅ shift (a + b) M) := by
  let e : translate a ⋙ translate b ≅ translate (a + b) :=
    NatIso.ofComponents (fun r => eqToIso (add_assoc r a b)) (fun _ => Subsingleton.elim _ _)
  exact ⟨Functor.isoWhiskerRight e M⟩

private theorem biproduct_fin_succ {L : ℕ} (F : Fin (L + 1) → PM n k) :
    Nonempty ((⨁ F) ≅ F 0 ⊞ (⨁ fun i : Fin L => F i.succ)) := by
  let G (i : Fin L) := F i.succ
  let u : (⨁ F) ⟶ F 0 ⊞ (⨁ G) := biprod.lift (biproduct.π F 0)
    (biproduct.lift fun i => biproduct.π F i.succ)
  let v : F 0 ⊞ (⨁ G) ⟶ (⨁ F) := biproduct.lift
    (Fin.cases biprod.fst fun i => biprod.snd ≫ biproduct.π G i)
  have hv₀ : v ≫ biproduct.π F 0 = biprod.fst := by simp [v]
  have hv (i : Fin L) : v ≫ biproduct.π F i.succ = biprod.snd ≫ biproduct.π G i := by simp [v]
  have hu₀ : u ≫ biprod.fst = biproduct.π F 0 := biprod.lift_fst _ _
  have hu₁ : u ≫ biprod.snd = biproduct.lift (fun i : Fin L => biproduct.π F i.succ) :=
    biprod.lift_snd _ _
  refine ⟨⟨u, v, ?_, ?_⟩⟩
  · apply biproduct.hom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Category.assoc, hv₀, Category.id_comp]
      simp [u]
    · rw [Category.assoc, hv j, ← Category.assoc, Category.id_comp]
      simp [u]
  · apply biprod.hom_ext
    · rw [Category.assoc, hu₀, hv₀, Category.id_comp]
    · apply biproduct.hom_ext
      intro i
      change ((v ≫ u) ≫ (biprod.snd : F 0 ⊞ (⨁ G) ⟶ ⨁ G)) ≫ biproduct.π G i =
        (𝟙 _ ≫ biprod.snd) ≫ biproduct.π G i
      have hl : biproduct.lift (fun j : Fin L => biproduct.π F j.succ) ≫ biproduct.π G i =
          biproduct.π F i.succ := biproduct.lift_π _ _
      rw [Category.assoc v u, hu₁, Category.id_comp, Category.assoc, hl, hv i]

private theorem augmentation_iso_of_length_zero {M : PM n k} (P : ProjectiveResolution M 0) :
    IsIso P.augmentation := by
  have hd : P.differential 0 = 0 := (P.terminal 1 (by omega)).eq_of_src _ _
  have ha (r : Grade n) : IsIso (P.augmentation.app r) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    refine ⟨LinearMap.ker_eq_bot.mp ?_, P.surjective r⟩
    rw [← P.exactAugmentation r, hd]
    change LinearMap.range 0 = ⊥
    exact LinearMap.range_zero
  exact NatIso.isIso_of_isIso_app P.augmentation

private theorem alternating_head {M N : PM n k} {L : ℕ} (P : ProjectiveResolution M L)
    (Q : ProjectiveResolution N L) (ε : ℝ≥0) :
    Nonempty (alternatingTerm P Q ε 0 ≅ P.term 0) := by
  have ht : alternatingTerm P Q ε 0 = shift 0 (P.term 0) := by
    simp only [alternatingTerm, Fin.val_zero, Nat.cast_zero, zero_mul, Nat.zero_mod]
    rfl
  rw [ht]
  exact shift_zero_iso _

private theorem alternating_tail_iso {M N U V : PM n k} {L : ℕ}
    (P : ProjectiveResolution M (L + 1)) (Q : ProjectiveResolution N (L + 1))
    (R : ProjectiveResolution U L) (S : ProjectiveResolution V L) (ε : ℝ≥0)
    (hR : R.term 0 = (P.term 0 ⊞ shift (diagonal n ε) (Q.term 1)))
    (hRt : ∀ i, R.term (i + 1) = shift (diagonal n ε) (Q.term (i + 2)))
    (hSt : ∀ i, S.term (i + 1) = shift (diagonal n ε) (P.term (i + 2))) :
    Nonempty (alternatingSum R S ε ≅ alternatingSum P Q ε) := by
  obtain ⟨e₁⟩ := biproduct_fin_succ (alternatingTerm R S ε)
  obtain ⟨e₂⟩ := biproduct_fin_succ (alternatingTerm P Q ε)
  obtain ⟨e₃⟩ := biproduct_fin_succ (fun i : Fin (L + 1) => alternatingTerm P Q ε i.succ)
  obtain ⟨eh₁⟩ := alternating_head R S ε
  obtain ⟨eh₂⟩ := alternating_head P Q ε
  have h1 : alternatingTerm P Q ε (Fin.succ (0 : Fin (L + 1))) =
      shift (diagonal n ε) (Q.term 1) := by
    simp [alternatingTerm]
  have hi (i : Fin L) : Nonempty (alternatingTerm R S ε i.succ ≅
      alternatingTerm P Q ε i.succ.succ) := by
    have hd : diagonal n (((i.val + 1 : ℕ) : ℝ≥0) * ε) + diagonal n ε =
        diagonal n (((i.val + 2 : ℕ) : ℝ≥0) * ε) := by
      rw [show i.val + 2 = (i.val + 1) + 1 from rfl]
      simp only [Nat.cast_add, add_mul, Nat.cast_one, one_mul]
      rfl
    change Nonempty (shift (diagonal n (((i.val + 1 : ℕ) : ℝ≥0) * ε))
        (if (i.val + 1) % 2 = 0 then R.term (i.val + 1) else S.term (i.val + 1)) ≅
      shift (diagonal n (((i.val + 2 : ℕ) : ℝ≥0) * ε))
        (if (i.val + 2) % 2 = 0 then P.term (i.val + 2) else Q.term (i.val + 2)))
    by_cases hp : (i.val + 1) % 2 = 0
    · have hq : (i.val + 2) % 2 ≠ 0 := by omega
      rw [ite_eq_left hp, ite_eq_right hq, hRt, ← hd]
      exact shift_add_iso _ _ _
    · have hq : (i.val + 2) % 2 = 0 := by omega
      rw [ite_eq_right hp, ite_eq_left hq, hSt, ← hd]
      exact shift_add_iso _ _ _
  let B := shift (diagonal n ε) (Q.term 1)
  let T := ⨁ fun i : Fin L => alternatingTerm P Q ε i.succ.succ
  let et := biproduct.mapIso (fun i => Classical.choice (hi i))
  let e₀ : alternatingTerm R S ε 0 ≅ P.term 0 ⊞ B := eh₁ ≪≫ eqToIso hR
  let eS : (P.term 0 ⊞ B) ⊞ T ≅ P.term 0 ⊞ (B ⊞ T) := biprod.associator _ _ _
  exact ⟨e₁ ≪≫ biprod.mapIso e₀ et ≪≫ eS ≪≫
    biprod.mapIso eh₂.symm ((biprod.mapIso (eqToIso h1.symm) (Iso.refl _)) ≪≫ e₃.symm) ≪≫ e₂.symm⟩

private theorem alternating_length_zero {M N : PM n k} (P : ProjectiveResolution M 0)
    (Q : ProjectiveResolution N 0) (ε : ℝ≥0) : Nonempty (alternatingSum P Q ε ≅ M) := by
  have := augmentation_iso_of_length_zero P
  obtain ⟨e⟩ := alternating_head P Q ε
  let : Unique (Fin (0 + 1)) := ⟨⟨0⟩, Fin.eq_zero⟩
  exact ⟨biproductUniqueIso (alternatingTerm P Q ε) ≪≫ e ≪≫ asIso P.augmentation⟩

/-- Proposition 1.2, pp. 3 and 8. Alternating projective sums with increasing shifts are
`ε`-interleaved. Results used: Lemma 3.1 and induction on the common length bound. -/
theorem proposition1_2 {M N : PM n k} {L : ℕ} (P : ProjectiveResolution M L)
    (Q : ProjectiveResolution N L) {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved (alternatingSum P Q ε) (alternatingSum Q P ε) ε := by
  induction L generalizing M N with
  | zero =>
    obtain ⟨p⟩ := alternating_length_zero P Q ε
    obtain ⟨q⟩ := alternating_length_zero Q P ε
    exact interleaved_of_iso p.symm q.symm h
  | succ L ih =>
    let a := diagonal n ε
    have hp := kernel_pointwise P.augmentation
    have hq := kernel_pointwise Q.augmentation
    let P₀ : ProjectiveStep M :=
      ⟨kernel P.augmentation, P.term 0, kernel.ι _, P.augmentation, P.projective 0,
        hp.1, P.surjective, hp.2⟩
    let Q₀ : ProjectiveStep N :=
      ⟨kernel Q.augmentation, Q.term 0, kernel.ι _, Q.augmentation, Q.projective 0,
        hq.1, Q.surjective, hq.2⟩
    have hi := lemma3_1 P₀ Q₀ h
    obtain ⟨R, hR, hRt⟩ := augmented_tail (P.projective 0) Q a
    obtain ⟨S, hS, hSt⟩ := augmented_tail (Q.projective 0) P a
    have hRS : Interleaved (P.term 0 ⊞ shift a (kernel Q.augmentation))
        (Q.term 0 ⊞ shift a (kernel P.augmentation)) ε :=
      interleaved_of_iso (Iso.refl _) (biprod.braiding _ _) hi
    obtain ⟨eR⟩ := alternating_tail_iso P Q R S ε hR hRt hSt
    obtain ⟨eS⟩ := alternating_tail_iso Q P S R ε hS hSt hRt
    exact interleaved_of_iso eR eS (ih R S hRS)

theorem proposition1_2_independent_bounds {M N : PM n k} {L K : ℕ}
    (P : ProjectiveResolution M L) (Q : ProjectiveResolution N K)
    {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved
      (alternatingSum (P.pad (le_max_left L K)) (Q.pad (le_max_right L K)) ε)
      (alternatingSum (Q.pad (le_max_right L K)) (P.pad (le_max_left L K)) ε) ε :=
  proposition1_2 (P.pad (le_max_left L K)) (Q.pad (le_max_right L K)) h

private theorem zero_shift_interleaves (M : PM n k) {a b : Grade n} (ha : 0 ≤ a) (hab : a ≤ b) :
    Nonempty (AsymInterleaving (shift 0 M) (shift a M) 0 b) := by
  have hf (r : Grade n) : r + 0 ≤ r + 0 + a := le_add_of_nonneg_right ha
  have hg (r : Grade n) : r + a ≤ r + b + 0 := by
    rw [add_zero]
    exact add_le_add_right hab r
  let f : shift 0 M ⟶ shift 0 (shift a M) :=
    ⟨fun r => M.map (homOfLE (hf r)), fun _ _ _ => by
      exact (M.map_comp _ _).symm.trans ((congrArg M.map (Subsingleton.elim _ _)).trans (M.map_comp _ _))⟩
  let g : shift a M ⟶ shift b (shift 0 M) :=
    ⟨fun r => M.map (homOfLE (hg r)), fun _ _ _ => by
      exact (M.map_comp _ _).symm.trans ((congrArg M.map (Subsingleton.elim _ _)).trans (M.map_comp _ _))⟩
  refine ⟨⟨le_rfl, ha.trans hab, f, g, ?_, ?_⟩⟩ <;> intro r
  · exact (M.map_comp _ _).symm.trans (congrArg M.map (Subsingleton.elim _ _))
  · exact (M.map_comp _ _).symm.trans (congrArg M.map (Subsingleton.elim _ _))

private theorem alternatingSum_shift_interleaving {M N : PM n k} {L : ℕ}
    (P : ProjectiveResolution M L) (Q : ProjectiveResolution N L) (ε : ℝ≥0) :
    Nonempty (AsymInterleaving (alternatingSum P Q 0) (alternatingSum P Q ε)
      0 (diagonal n ((L : ℝ≥0) * ε))) := by
  have hdiag {x y : ℝ≥0} (hle : x ≤ y) : diagonal n x ≤ diagonal n y := fun _ => hle
  apply asymInterleaving_biproduct _ _ _ _ le_rfl
    (show 0 ≤ diagonal n ((L : ℝ≥0) * ε) from fun _ => NNReal.coe_nonneg _)
  intro i
  let A := if i.val % 2 = 0 then P.term i else Q.term i
  have h₀ : alternatingTerm P Q 0 i = shift 0 A := by
    simp only [alternatingTerm, mul_zero]
    rfl
  have hε : alternatingTerm P Q ε i = shift (diagonal n ((i.val : ℝ≥0) * ε)) A := rfl
  rw [h₀, hε]
  have hle : (i.val : ℝ≥0) ≤ (L : ℝ≥0) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  exact zero_shift_interleaves A (a := diagonal n ((i.val : ℝ≥0) * ε))
    (fun _ => NNReal.coe_nonneg _) (hdiag (mul_le_mul_of_nonneg_right hle zero_le))

/-- Corollary 3.2, p. 9. The alternating sums without shifts are `(L+1)ε`-interleaved.
Results used: Proposition 1.2 and composition of asymmetric interleavings. -/
theorem corollary3_2 {M N : PM n k} {L : ℕ} (P : ProjectiveResolution M L)
    (Q : ProjectiveResolution N L) {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved (alternatingSum P Q 0) (alternatingSum Q P 0) ((L + 1 : ℕ) * ε) := by
  obtain ⟨hp⟩ := alternatingSum_shift_interleaving P Q ε
  obtain ⟨hq⟩ := alternatingSum_shift_interleaving Q P ε
  obtain ⟨hi⟩ := proposition1_2 P Q h
  obtain ⟨hj⟩ := asymInterleaving_trans hp hi
  let hq' : AsymInterleaving (alternatingSum Q P ε) (alternatingSum Q P 0)
      (diagonal n ((L : ℝ≥0) * ε)) 0 :=
    ⟨hq.nonnegRight, hq.nonnegLeft, hq.backward, hq.forward, hq.backward_forward, hq.forward_backward⟩
  have he : diagonal n ε + diagonal n ((L : ℝ≥0) * ε) =
      diagonal n (((L + 1 : ℕ) : ℝ≥0) * ε) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((L : ℝ≥0) * ε) ε]
    rfl
  unfold Interleaved Interleaving
  rw [← he]
  simpa only [zero_add, add_zero, add_comm (diagonal n ((L : ℝ≥0) * ε)) (diagonal n ε)]
    using asymInterleaving_trans hj hq'

end P2112_11901
