import P2208_00300.FiniteExact

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def ExactClass.ShiftExact (E : ExactClass (Grade n) k) : Prop :=
  ∀ (ε : ℝ≥0) S, E S → E (PMShort.shift (diagonal n ε) S)

private theorem pfdShift_isEquiv (a : Grade n) :
    ((Functor.whiskeringLeft (Grade n) (Grade n) (ModuleCat k)).obj (translate a)).IsEquivalence :=
  let e : Grade n ≃o Grade n :=
    { toFun := fun r => r + -a
      invFun := fun r => r + a
      left_inv := fun r => by change r + -a + a = r; rw [add_assoc, neg_add_cancel, add_zero]
      right_inv := fun r => by change r + a + -a = r; rw [add_assoc, add_neg_cancel, add_zero]
      map_rel_iff' := fun {r s} => add_le_add_iff_right (-a) }
  (e.equivalence.congrLeft (E := ModuleCat k)).isEquivalence_functor

private theorem pfdSplitPullback {S : PMShort n k} (hS : S.ShortExact)
    {A X : PM n k} {f : A ⟶ S.X₃} {x₁ : X ⟶ A} {x₂ : X ⟶ S.X₂}
    (H : IsPullback x₁ x₂ f S.g) (t : A ⟶ S.X₂) (ht : t ≫ S.g = f) :
    Nonempty (X ≅ A ⊞ S.X₁) := by
  let _ := hS.mono_f
  obtain ⟨d, hd⟩ := KernelFork.IsLimit.lift' hS.fIsKernel (x₂ - x₁ ≫ t) (by
    rw [Preadditive.sub_comp, Category.assoc, ht, H.w, sub_self])
  change d ≫ S.f = x₂ - x₁ ≫ t at hd
  let u : X ⟶ A ⊞ S.X₁ := biprod.lift x₁ d
  let v : A ⊞ S.X₁ ⟶ X := H.lift biprod.fst (biprod.fst ≫ t + biprod.snd ≫ S.f) (by
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, ht, S.zero, comp_zero, add_zero])
  have hv₁ : v ≫ x₁ = biprod.fst := H.lift_fst _ _ _
  have hv₂ : v ≫ x₂ = biprod.fst ≫ t + biprod.snd ≫ S.f := H.lift_snd _ _ _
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
    · rw [Category.assoc, hu₂, Category.id_comp, ← cancel_mono S.f,
        Category.assoc, hd, Preadditive.comp_sub, ← Category.assoc, hv₂,
        hv₁, add_sub_cancel_left]

private theorem pfdShiftMap_comp (a : Grade n) {A B C : PM n k} (f : A ⟶ B) (g : B ⟶ C) :
    shiftMap a (f ≫ g) = shiftMap a f ≫ shiftMap a g := rfl

private theorem pfdDoubleStep_natural {A B : PM n k} (p : A ⟶ B) {a : Grade n} (ha : 0 ≤ a) :
    (shiftUnit A ha ≫ shiftMap a (shiftUnit A ha)) ≫ shiftMap a (shiftMap a p) =
      p ≫ shiftUnit B ha ≫ shiftMap a (shiftUnit B ha) := by
  ext1
  funext r
  let f : r ⟶ r + a := homOfLE (le_add_of_nonneg_right ha)
  let g : r + a ⟶ r + a + a := homOfLE (le_add_of_nonneg_right ha)
  change (A.map f ≫ A.map g) ≫ p.app (r + a + a) = p.app r ≫ B.map f ≫ B.map g
  rw [← A.map_comp, ← B.map_comp]
  exact p.naturality _

private theorem pfdDoubleStep_app (A : PM n k) {a : Grade n} (ha : 0 ≤ a) (r : Grade n) :
    (shiftUnit A ha ≫ shiftMap a (shiftUnit A ha)).app r =
      step A (show r ≤ r + a + a from
        (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right ha)) := by
  change A.map _ ≫ A.map _ = A.map _
  rw [← A.map_comp]
  exact congrArg A.map (Subsingleton.elim _ _)

private theorem pfdPullbacksInterleave {M N A B : PM n k} (p : A ⟶ M) (q : B ⟶ N)
    {ε : ℝ≥0} (h : Interleaving M N ε) :
    Interleaved (pullback (p ≫ h.forward) (shiftMap (diagonal n ε) q))
      (pullback (shiftMap (diagonal n ε) p) (q ≫ h.backward)) ε := by
  let a := diagonal n ε
  let S : PM n k ⥤ PM n k := (Functor.whiskeringLeft _ _ _).obj (translate a)
  let _ : S.IsEquivalence := pfdShift_isEquiv a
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
      D C ≫ shiftMap a (shiftMap a f) = f ≫ D E := pfdDoubleStep_natural f h.nonnegLeft
  have hDS (C : PM n k) : D (shift a C) = shiftMap a (D C) := rfl
  have hf : h.forward ≫ shiftMap a h.backward = D M := by
    ext1
    funext r
    exact (h.forward_backward r).trans (pfdDoubleStep_app M h.nonnegLeft r).symm
  have hg : h.backward ≫ shiftMap a h.forward = D N := by
    ext1
    funext r
    exact (h.backward_forward r).trans (pfdDoubleStep_app N h.nonnegLeft r).symm
  let u : X ⟶ shift a Y := HY'.lift (x₁ ≫ D A) x₂ (by
    have hw := congrArg (fun m => m ≫ shiftMap a h.backward) HX.w
    simp only [Category.assoc] at hw
    rw [Category.assoc, hD, pfdShiftMap_comp, ← hw, hf])
  let v : Y ⟶ shift a X := HX'.lift y₁ (y₂ ≫ D B) (by
    have hw := congrArg (fun m => m ≫ shiftMap a h.forward) HY.w
    simp only [Category.assoc] at hw
    rw [Category.assoc, hD, pfdShiftMap_comp, hw, hg])
  have hu₁ : u ≫ shiftMap a y₁ = x₁ ≫ D A := HY'.lift_fst _ _ _
  have hu₂ : u ≫ shiftMap a y₂ = x₂ := HY'.lift_snd _ _ _
  have hv₁ : v ≫ shiftMap a x₁ = y₁ := HX'.lift_fst _ _ _
  have hv₂ : v ≫ shiftMap a x₂ = y₂ ≫ D B := HX'.lift_snd _ _ _
  have hX : u ≫ shiftMap a v = D X := by
    apply (HX'.map S).hom_ext
    · change (u ≫ shiftMap a v) ≫ shiftMap a (shiftMap a x₁) = D X ≫ shiftMap a (shiftMap a x₁)
      rw [Category.assoc, ← pfdShiftMap_comp, hv₁, hu₁, hD]
    · change (u ≫ shiftMap a v) ≫ shiftMap a (shiftMap a x₂) = D X ≫ shiftMap a (shiftMap a x₂)
      rw [Category.assoc, ← pfdShiftMap_comp, hv₂, pfdShiftMap_comp, ← Category.assoc, hu₂, hD, hDS]
  have hY : v ≫ shiftMap a u = D Y := by
    apply (HY'.map S).hom_ext
    · change (v ≫ shiftMap a u) ≫ shiftMap a (shiftMap a y₁) = D Y ≫ shiftMap a (shiftMap a y₁)
      rw [Category.assoc, ← pfdShiftMap_comp, hu₁, pfdShiftMap_comp, ← Category.assoc, hv₁, hD, hDS]
    · change (v ≫ shiftMap a u) ≫ shiftMap a (shiftMap a y₂) = D Y ≫ shiftMap a (shiftMap a y₂)
      rw [Category.assoc, ← pfdShiftMap_comp, hu₂, hv₂, hD]
  refine ⟨⟨h.nonnegLeft, h.nonnegRight, u, v, ?_, ?_⟩⟩
  · intro r
    exact (congrArg (fun f : X ⟶ shift a (shift a X) => f.app r) hX).trans
      (pfdDoubleStep_app X h.nonnegLeft r)
  · intro r
    exact (congrArg (fun f : Y ⟶ shift a (shift a Y) => f.app r) hY).trans
      (pfdDoubleStep_app Y h.nonnegLeft r)

/-- Appendix A, pp. 30–31. **Gap (missing hypothesis).** Admissibility of the two
shifted deflations follows from shift exactness. The lifts use unshifted projectives. -/
theorem lemmaA_1 {E : ExactClass (Grade n) k} (hE : IsExactStructure E) (hshift : E.ShiftExact)
    (P Q : PMShort n k) (hP : E P) (hQ : E Q) (hp : E.Projective P.X₂) (hq : E.Projective Q.X₂)
    {ε : ℝ≥0} (h : Interleaved P.X₃ Q.X₃ ε) :
    Interleaved (P.X₂ ⊞ shift (diagonal n ε) Q.X₁) (shift (diagonal n ε) P.X₁ ⊞ Q.X₂) ε := by
  obtain ⟨h⟩ := h
  let a := diagonal n ε
  have hPs := hshift ε P hP
  have hQs := hshift ε Q hQ
  obtain ⟨p, hp'⟩ := hp.2 _ hQs (P.g ≫ h.forward)
  obtain ⟨q, hq'⟩ := hq.2 _ hPs (Q.g ≫ h.backward)
  obtain ⟨e⟩ := pfdSplitPullback (hE.shortExact _ hQs).2.2.2
    (IsPullback.of_hasPullback (P.g ≫ h.forward) (shiftMap a Q.g)) p hp'
  obtain ⟨e'⟩ := pfdSplitPullback (hE.shortExact _ hPs).2.2.2
    (IsPullback.of_hasPullback (shiftMap a P.g) (Q.g ≫ h.backward)).flip q hq'
  exact interleaved_of_iso e (e' ≪≫ biprod.braiding _ _) (pfdPullbacksInterleave P.g Q.g h)

private theorem pfdZero_exact {E : ExactClass (Grade n) k} (hE : IsExactStructure E)
    {Z : PM n k} (hZ : IsZero Z) : E (ShortComplex.mk (0 : Z ⟶ Z) (𝟙 Z) (by simp)) := by
  obtain ⟨K, i, hz, hi⟩ := hE.zero
  have hK : IsZero K := ((hE.shortExact _ hi).2.2.2.isIso_g_iff).1
    (show IsIso (𝟙 (0 : PM n k)) from inferInstance)
  let e := (isZero_zero (PM n k)).iso hZ
  refine hE.iso (ShortComplex.isoMk (hK.iso hZ) e e (hK.eq_of_src _ _) ?_) hi
  change e.hom ≫ 𝟙 Z = 𝟙 (0 : PM n k) ≫ e.hom
  rw [Category.comp_id, Category.id_comp]

private theorem pfdSplit_exact {E : ExactClass (Grade n) k} (hE : IsExactStructure E)
    {A B : PM n k} (hA : E.object A) (hB : E.object B) :
    E (ShortComplex.mk (biprod.inr : B ⟶ A ⊞ B) biprod.fst (by simp)) := by
  let Z : PMShort n k := ShortComplex.mk (0 : (0 : PM n k) ⟶ 0) (𝟙 _) (by simp)
  let T : PMShort n k := ShortComplex.mk (0 : (0 : PM n k) ⟶ A) (𝟙 A) (by simp)
  let S : PMShort n k := ShortComplex.mk (biprod.inr : B ⟶ A ⊞ B) biprod.fst (by simp)
  let f : T ⟶ Z := ShortComplex.homMk (𝟙 _) 0 0 (by simp [T, Z]) (by simp [T, Z])
  let g : T ⟶ S := ShortComplex.homMk 0 biprod.inl (𝟙 A) (by simp [T, S]) (by simp [T, S])
  have hT : E T := hE.pullback f (pfdZero_exact hE (isZero_zero _)) hA
    (show IsIso (𝟙 _) from inferInstance) (IsPullback.of_id_fst (f := (0 : A ⟶ (0 : PM n k))))
  exact hE.pushout g hT hB (show IsIso (𝟙 A) from inferInstance) (IsPushout.of_has_biproduct A B)

private theorem pfdWhiskerIso {U V : Grade n ⥤ Grade n} (e : U ≅ V) :
    Nonempty ((Functor.whiskeringLeft _ _ (ModuleCat k)).obj U ≅
      (Functor.whiskeringLeft _ _ (ModuleCat k)).obj V) :=
  ⟨(Functor.whiskeringLeft _ _ _).mapIso e⟩

private theorem pfdShiftAddIso (a b : Grade n) (M : PM n k) :
    Nonempty (shift b (shift a M) ≅ shift (b + a) M) := by
  let e : translate b ⋙ translate a ≅ translate (b + a) :=
    NatIso.ofComponents (fun r => eqToIso (add_assoc r b a)) (fun _ => Subsingleton.elim _ _)
  exact ⟨Functor.isoWhiskerRight e M⟩

private theorem pfdShiftZeroIso (M : PM n k) : Nonempty (shift 0 M ≅ M) := by
  let e : P2112_11901.translate (0 : Grade n) ≅ 𝟭 (Grade n) :=
    NatIso.ofComponents (fun r => eqToIso (add_zero r)) (fun _ => Subsingleton.elim _ _)
  exact ⟨Functor.isoWhiskerRight e M⟩

private theorem pfdShortShiftAddIso (a b : Grade n) (S : PMShort n k) :
    Nonempty ((S.shift a).shift b ≅ S.shift (b + a)) := by
  let e : translate b ⋙ translate a ≅ translate (b + a) :=
    NatIso.ofComponents (fun r => eqToIso (add_assoc r b a)) (fun _ => Subsingleton.elim _ _)
  obtain ⟨f⟩ := pfdWhiskerIso (k := k) e
  exact ⟨S.mapNatIso f⟩

private theorem pfdShortShiftCancelIso (a : Grade n) (S : PMShort n k) :
    Nonempty ((S.shift a).shift (-a) ≅ S) := by
  obtain ⟨h⟩ := pfdShortShiftAddIso a (-a) S
  let e : P2112_11901.translate (0 : Grade n) ≅ 𝟭 (Grade n) :=
    NatIso.ofComponents (fun r => eqToIso (add_zero r)) (fun _ => Subsingleton.elim _ _)
  obtain ⟨f⟩ := pfdWhiskerIso (k := k) e
  have h₀ : S.shift (-a + a) = S.shift 0 := by rw [neg_add_cancel]
  exact ⟨h ≪≫ eqToIso h₀ ≪≫ S.mapNatIso f⟩

private theorem pfdIso {A B : PM n k} (e : A ≅ B) (hA : PFD A) : PFD B := by
  intro r
  let _ := hA r
  exact Module.Finite.of_surjective (e.hom.app r).hom
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).2

private theorem pfdDeflates_transport {E F : ExactClass (Grade n) k} (hE : IsExactStructure E)
    (V : PM n k ⥤ PM n k) [V.IsEquivalence] [V.PreservesZeroMorphisms]
    (hF : ∀ S, F S ↔ E (S.map V)) {M N : PM n k} (f : M ⟶ N) :
    F.Deflates f ↔ E.Deflates (V.map f) := by
  constructor
  · rintro ⟨K, i, hz, hi⟩
    exact ⟨V.obj K, V.map i, (ShortComplex.mk i f hz |>.map V).zero, (hF _).1 hi⟩
  · rintro ⟨K, i, hz, hi⟩
    let e := V.objObjPreimageIso K
    let j := V.preimage (e.hom ≫ i)
    have hj : V.map j = e.hom ≫ i := V.map_preimage _
    have hjz : j ≫ f = 0 := by
      apply V.map_injective
      rw [V.map_comp, hj, Category.assoc, hz, comp_zero, V.map_zero]
    refine ⟨_, j, hjz, (hF _).2 (hE.iso ?_ hi)⟩
    refine ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _) ?_ ?_
    · change e.inv ≫ V.map j = i ≫ 𝟙 _
      rw [hj, Iso.inv_hom_id_assoc, Category.comp_id]
    · simp

private theorem pfdShift_structure {E : ExactClass (Grade n) k} (hE : IsExactStructure E)
    (hshift : E.ShiftExact) (hObj : E.object = PFD) (ε : ℝ≥0) :
    ∃ F : ExactClass (Grade n) k, IsExactStructure F ∧ F.ShiftExact ∧ F.object = PFD ∧
      (∀ S : PMShort n k, F S ↔ E (S.shift (-diagonal n ε))) ∧ (∀ S, F S → E S) := by
  let a := diagonal n ε
  let U : PM n k ⥤ PM n k := (Functor.whiskeringLeft _ _ _).obj (translate a)
  let V : PM n k ⥤ PM n k := (Functor.whiskeringLeft _ _ _).obj (translate (-a))
  let _ : U.IsEquivalence := pfdShift_isEquiv a
  let _ : V.IsEquivalence := pfdShift_isEquiv (-a)
  let F : ExactClass (Grade n) k := ⟨PFD, fun S => E (PMShort.shift (-a) S)⟩
  have hF (S : PMShort n k) : F S ↔ E (S.map V) := Iff.rfl
  have hCancel (S : PMShort n k) : Nonempty ((S.shift (-a)).shift a ≅ S) := by
    simpa only [neg_neg] using pfdShortShiftCancelIso (-a) S
  refine ⟨F, ?_, ?_, rfl, hF, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro S hS
      obtain ⟨hx, hy, hz, hse⟩ := hE.shortExact _ ((hF _).1 hS)
      rw [hObj] at hx hy hz
      obtain ⟨e⟩ := hCancel S
      exact ⟨pfdIso (ShortComplex.π₁.mapIso e) (fun r => hx (r + a)),
        pfdIso (ShortComplex.π₂.mapIso e) (fun r => hy (r + a)),
        pfdIso (ShortComplex.π₃.mapIso e) (fun r => hz (r + a)),
        ShortComplex.shortExact_of_iso e (hse.map_of_exact U)⟩
    · intro S T e hS
      exact (hF _).2 (hE.iso (V.mapShortComplex.mapIso e) ((hF _).1 hS))
    · apply (pfdDeflates_transport hE V hF _).2
      rw [V.map_id]
      exact ⟨_, 0, by simp, pfdZero_exact hE (V.map_isZero (isZero_zero _))⟩
    · intro L M N f g hf hg
      apply (pfdDeflates_transport hE V hF _).2
      rw [V.map_comp]
      exact hE.comp _ _ ((pfdDeflates_transport hE V hF _).1 hf)
        ((pfdDeflates_transport hE V hF _).1 hg)
    · intro S T f hT hS hi hp
      let _ := hi
      refine (hF _).2 (hE.pullback (V.mapShortComplex.map f) ((hF _).1 hT) ?_
        (show IsIso (V.map f.τ₁) from inferInstance) (hp.map V))
      rw [hObj]
      exact fun r => hS (r + -a)
    · intro S T f hS hT hi hp
      let _ := hi
      refine (hF _).2 (hE.pushout (V.mapShortComplex.map f) ((hF _).1 hS) ?_
        (show IsIso (V.map f.τ₃) from inferInstance) (hp.map V))
      rw [hObj]
      exact fun r => hT (r + -a)
  · intro δ S hS
    let b := diagonal n δ
    obtain ⟨e⟩ := pfdShortShiftAddIso (-a) b S
    obtain ⟨f⟩ := pfdShortShiftAddIso b (-a) S
    exact hE.iso (e ≪≫ eqToIso (by rw [add_comm b (-a)]) ≪≫ f.symm) (hshift δ _ hS)
  · intro S hS
    obtain ⟨e⟩ := hCancel S
    exact hE.iso e (hshift ε _ hS)

def pfdRelativeAlternatingSum {E : ExactClass (Grade n) k} {M N : PM n k}
    (P : FiniteRelativeResolution E M) (Q : FiniteRelativeResolution E N)
    (d : ℕ) (ε : ℝ≥0) : PM n k :=
  ⨁ fun i : Fin (d + 1) =>
    shift (diagonal n ((i.val : ℝ≥0) * ε)) (if i.val % 2 = 0 then P.term i else Q.term i)

private theorem pfdProjective_biprod {E : ExactClass (Grade n) k} (hE : IsExactStructure E)
    {A B : PM n k} (hA : E.Projective A) (hB : E.Projective B) : E.Projective (A ⊞ B) := by
  refine ⟨(hE.shortExact _ (pfdSplit_exact hE hA.1 hB.1)).2.1, ?_⟩
  intro S h g
  obtain ⟨u, hu⟩ := hA.2 S h (biprod.inl ≫ g)
  obtain ⟨v, hv⟩ := hB.2 S h (biprod.inr ≫ g)
  refine ⟨biprod.desc u v, ?_⟩
  apply biprod.hom_ext'
  · simpa using hu
  · simpa using hv

private theorem pfdProjective_shift {E F : ExactClass (Grade n) k} {A : PM n k}
    (a : Grade n) (hF : ∀ S : PMShort n k, F S ↔ E (S.shift (-a))) (hEObj : E.object = PFD)
    (hFObj : F.object = PFD) (hA : E.Projective A) : F.Projective (shift a A) := by
  refine ⟨?_, ?_⟩
  · have h := hA.1
    rw [hEObj] at h
    rw [hFObj]
    exact fun r => h (r + a)
  · intro S hS f
    let V : PM n k ⥤ PM n k := (Functor.whiskeringLeft _ _ _).obj (translate (-a))
    let _ : V.IsEquivalence := pfdShift_isEquiv (-a)
    obtain ⟨e₁⟩ := pfdShiftAddIso a (-a) A
    obtain ⟨e₂⟩ := pfdShiftZeroIso A
    have he : shift (-a + a) A = shift 0 A := by rw [neg_add_cancel]
    let e : A ≅ V.obj (shift a A) := (e₁ ≪≫ eqToIso he ≪≫ e₂).symm
    obtain ⟨g, hg⟩ := hA.2 _ ((hF S).1 hS) (e.hom ≫ V.map f)
    let g' : A ⟶ V.obj S.X₂ := g
    have hg' : g' ≫ V.map S.g = e.hom ≫ V.map f := hg
    refine ⟨V.preimage (e.inv ≫ g'), V.map_injective ?_⟩
    rw [V.map_comp, V.map_preimage, Category.assoc, hg', Iso.inv_hom_id_assoc]

private theorem pfdIsZero_shift {A : PM n k} (a : Grade n) (h : IsZero A) : IsZero (shift a A) := by
  rw [IsZero.iff_id_eq_zero]
  exact congrArg (fun f => shiftMap a f) ((IsZero.iff_id_eq_zero _).mp h)

private theorem pfdBiprodStep_zero (A : PM n k) (S : PMShort n k) :
    (S.f ≫ biprod.inr) ≫ biprod.map (𝟙 A) S.g = 0 := by
  rw [Category.assoc, biprod.inr_map, ← Category.assoc, S.zero, zero_comp]

private theorem pfdBiprodStep_exact {E : ExactClass (Grade n) k} (hE : IsExactStructure E)
    {A : PM n k} {S : PMShort n k} (hA : E.object A) (hS : E S) :
    E (ShortComplex.mk (S.f ≫ biprod.inr) (biprod.map (𝟙 A) S.g) (pfdBiprodStep_zero A S)) := by
  let T : PMShort n k := ShortComplex.mk (S.f ≫ biprod.inr) (biprod.map (𝟙 A) S.g) (pfdBiprodStep_zero A S)
  let f : T ⟶ S :=
    ShortComplex.homMk (𝟙 _) biprod.snd biprod.snd (by simp [T]) (by simp [T])
  have hT : E.object (A ⊞ S.X₃) :=
    (hE.shortExact _ (pfdSplit_exact hE hA (hE.shortExact _ hS).2.2.1)).2.1
  refine hE.pullback f hS hT (show IsIso (𝟙 _) from inferInstance) ?_
  change IsPullback (biprod.map (𝟙 A) S.g) biprod.snd biprod.snd S.g
  refine IsPullback.of_isLimit' ⟨biprod.map_snd _ _⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s => biprod.lift (s.fst ≫ biprod.fst) s.snd) ?_ ?_ ?_
  · intro s
    apply biprod.hom_ext
    · simp
    · simpa using s.condition.symm
  · intro s
    simp
  · intro s m h₁ h₂
    apply biprod.hom_ext
    · simpa using congrArg (fun q => q ≫ biprod.fst) h₁
    · simpa using h₂

private theorem pfdAugmentedTail {E F : ExactClass (Grade n) k} {A N : PM n k}
    (hE : IsExactStructure E) (hFs : IsExactStructure F) (hEObj : E.object = PFD) (hFObj : F.object = PFD)
    (P : FiniteRelativeResolution E N) (a : Grade n)
    (hF : ∀ S : PMShort n k, F S ↔ E (S.shift (-a))) (hA : F.Projective A) :
    ∃ R : FiniteRelativeResolution F (A ⊞ shift a (P.syzygy 1)),
      R.term 0 = (A ⊞ shift a (P.term 1)) ∧
      (∀ i, R.term (i + 1) = shift a (P.term (i + 2))) ∧
      (∀ d, P.LengthLE (d + 1) → R.LengthLE d) := by
  let U (i : ℕ) : PMShort n k := ShortComplex.mk (P.inclusion (i + 1)) (P.quotient (i + 1)) (P.zero (i + 1))
  let T (i : ℕ) : PMShort n k := (U i).shift a
  have hT (i : ℕ) : F (T i) := by
    obtain ⟨e⟩ := pfdShortShiftCancelIso a (U i)
    exact (hF _).2 (hE.iso e.symm (P.exact (i + 1)))
  let S : PMShort n k := ShortComplex.mk ((T 0).f ≫ biprod.inr) (biprod.map (𝟙 A) (T 0).g)
    (pfdBiprodStep_zero A (T 0))
  let syzygy : ℕ → PM n k
    | 0 => S.X₃
    | i + 1 => (T i).X₁
  let term : ℕ → PM n k
    | 0 => S.X₂
    | i + 1 => (T (i + 1)).X₂
  let inclusion : ∀ i, syzygy (i + 1) ⟶ term i
    | 0 => S.f
    | i + 1 => (T (i + 1)).f
  let quotient : ∀ i, term i ⟶ syzygy i
    | 0 => S.g
    | i + 1 => (T (i + 1)).g
  let zero : ∀ i, inclusion i ≫ quotient i = 0
    | 0 => S.zero
    | i + 1 => (T (i + 1)).zero
  refine ⟨⟨term, syzygy, Iso.refl _, inclusion, quotient, zero, ?_, ?_⟩, rfl, fun _ => rfl, ?_⟩
  · intro i
    cases i with
    | zero => exact pfdBiprodStep_exact hFs hA.1 (hT 0)
    | succ i => exact hT (i + 1)
  · intro i
    cases i with
    | zero => exact pfdProjective_biprod hFs hA (pfdProjective_shift a hF hEObj hFObj (P.projective 1))
    | succ i => exact pfdProjective_shift a hF hEObj hFObj (P.projective (i + 2))
  · intro d hd j hj
    cases j with
    | zero => omega
    | succ j => exact pfdIsZero_shift a (hd (j + 2) (by omega))

private theorem pfdHead_quotient_iso {E : ExactClass (Grade n) k} (hE : IsExactStructure E)
    {M : PM n k} (P : FiniteRelativeResolution E M) (hP : P.LengthLE 0) : IsIso (P.quotient 0) := by
  have : Epi (P.quotient 1) := (hE.shortExact _ (P.exact 1)).2.2.2.epi_g
  have hz : IsZero (P.syzygy 1) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (P.quotient 1)]
    exact (hP 1 (by omega)).eq_of_src _ _
  exact ((hE.shortExact _ (P.exact 0)).2.2.2.isIso_g_iff).2 hz

private theorem pfdBiproduct_fin_succ {d : ℕ} (F : Fin (d + 1) → PM n k) :
    Nonempty ((⨁ F) ≅ F 0 ⊞ (⨁ fun i : Fin d => F i.succ)) := by
  let G (i : Fin d) := F i.succ
  let u : (⨁ F) ⟶ F 0 ⊞ (⨁ G) := biprod.lift (biproduct.π F 0)
    (biproduct.lift fun i => biproduct.π F i.succ)
  let v : F 0 ⊞ (⨁ G) ⟶ (⨁ F) := biproduct.lift
    (Fin.cases biprod.fst fun i => biprod.snd ≫ biproduct.π G i)
  have hv₀ : v ≫ biproduct.π F 0 = biprod.fst := by simp [v]
  have hv (i : Fin d) : v ≫ biproduct.π F i.succ = biprod.snd ≫ biproduct.π G i := by simp [v]
  have hu₀ : u ≫ biprod.fst = biproduct.π F 0 := biprod.lift_fst _ _
  have hu₁ : u ≫ biprod.snd = biproduct.lift (fun i : Fin d => biproduct.π F i.succ) :=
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
      have hl : biproduct.lift (fun j : Fin d => biproduct.π F j.succ) ≫ biproduct.π G i =
          biproduct.π F i.succ := biproduct.lift_π _ _
      rw [Category.assoc v u, hu₁, Category.id_comp, Category.assoc, hl, hv i]

private theorem pfdAltTailIso {E F : ExactClass (Grade n) k} {M N U V : PM n k} {d : ℕ}
    (P : FiniteRelativeResolution E M) (Q : FiniteRelativeResolution E N)
    (R : FiniteRelativeResolution F U) (S : FiniteRelativeResolution F V) (ε : ℝ≥0)
    (hR : R.term 0 = (P.term 0 ⊞ shift (diagonal n ε) (Q.term 1)))
    (hRt : ∀ i, R.term (i + 1) = shift (diagonal n ε) (Q.term (i + 2)))
    (hSt : ∀ i, S.term (i + 1) = shift (diagonal n ε) (P.term (i + 2))) :
    Nonempty (pfdRelativeAlternatingSum R S d ε ≅ pfdRelativeAlternatingSum P Q (d + 1) ε) := by
  let X (i : Fin (d + 1)) :=
    shift (diagonal n ((i.val : ℝ≥0) * ε)) (if i.val % 2 = 0 then R.term i else S.term i)
  let Y (i : Fin (d + 1 + 1)) :=
    shift (diagonal n ((i.val : ℝ≥0) * ε)) (if i.val % 2 = 0 then P.term i else Q.term i)
  obtain ⟨e₁⟩ := pfdBiproduct_fin_succ X
  obtain ⟨e₂⟩ := pfdBiproduct_fin_succ Y
  obtain ⟨e₃⟩ := pfdBiproduct_fin_succ (fun i : Fin (d + 1) => Y i.succ)
  obtain ⟨eh₁⟩ : Nonempty (X 0 ≅ R.term 0) := by
    simp only [X, Fin.val_zero, Nat.cast_zero, zero_mul, Nat.zero_mod, ite_true]
    exact pfdShiftZeroIso (R.term 0)
  obtain ⟨eh₂⟩ : Nonempty (Y 0 ≅ P.term 0) := by
    simp only [Y, Fin.val_zero, Nat.cast_zero, zero_mul, Nat.zero_mod, ite_true]
    exact pfdShiftZeroIso (P.term 0)
  have h1 : Y (Fin.succ (0 : Fin (d + 1))) = shift (diagonal n ε) (Q.term 1) := by simp [Y]
  have hi (i : Fin d) : Nonempty (X i.succ ≅ Y i.succ.succ) := by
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
      exact pfdShiftAddIso _ _ _
    · have hq : (i.val + 2) % 2 = 0 := by omega
      rw [ite_eq_right hp, ite_eq_left hq, hSt, ← hd]
      exact pfdShiftAddIso _ _ _
  let B := shift (diagonal n ε) (Q.term 1)
  let T := ⨁ fun i : Fin d => Y i.succ.succ
  let et := biproduct.mapIso (fun i => Classical.choice (hi i))
  let e₀ : X 0 ≅ P.term 0 ⊞ B := eh₁ ≪≫ eqToIso hR
  let eS : (P.term 0 ⊞ B) ⊞ T ≅ P.term 0 ⊞ (B ⊞ T) := biprod.associator _ _ _
  exact ⟨e₁ ≪≫ biprod.mapIso e₀ et ≪≫ eS ≪≫
    biprod.mapIso eh₂.symm ((biprod.mapIso (eqToIso h1.symm) (Iso.refl _)) ≪≫ e₃.symm) ≪≫ e₂.symm⟩

private theorem pfdAltLengthZero {E : ExactClass (Grade n) k} (hE : IsExactStructure E) {M N : PM n k}
    (P : FiniteRelativeResolution E M) (Q : FiniteRelativeResolution E N) (ε : ℝ≥0) (hP : P.LengthLE 0) :
    Nonempty (pfdRelativeAlternatingSum P Q 0 ε ≅ M) := by
  let _ := pfdHead_quotient_iso hE P hP
  let : Unique (Fin (0 + 1)) := ⟨⟨0⟩, Fin.eq_zero⟩
  let X (i : Fin (0 + 1)) :=
    shift (diagonal n ((i.val : ℝ≥0) * ε)) (if i.val % 2 = 0 then P.term i else Q.term i)
  obtain ⟨e⟩ : Nonempty (X default ≅ P.term 0) := by
    rw [Fin.eq_zero (default : Fin (0 + 1))]
    simp only [X, Fin.val_zero, Nat.cast_zero, zero_mul, Nat.zero_mod, ite_true]
    exact pfdShiftZeroIso (P.term 0)
  exact ⟨biproductUniqueIso X ≪≫ e ≪≫ asIso (P.quotient 0) ≪≫ P.start⟩

/-- Proposition 2.9, p. 11. The full statement applies to pointwise finite-dimensional
modules. Transport exact structures during induction to avoid assuming that a positive
shift preserves the projectives of the original structure. -/
theorem proposition2_9_pfd {E : ExactClass (Grade n) k} (hE : IsExactStructure E) (hshift : E.ShiftExact)
    (hObj : E.object = PFD) {M N : PM n k} (P : FiniteRelativeResolution E M) (Q : FiniteRelativeResolution E N)
    {d : ℕ} (hP : P.LengthLE d) (hQ : Q.LengthLE d) {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved (pfdRelativeAlternatingSum P Q d ε) (pfdRelativeAlternatingSum Q P d ε) ε := by
  induction d generalizing E M N with
  | zero =>
    obtain ⟨e⟩ := pfdAltLengthZero hE P Q ε hP
    obtain ⟨f⟩ := pfdAltLengthZero hE Q P ε hQ
    exact interleaved_of_iso e.symm f.symm h
  | succ d ih =>
    let a := diagonal n ε
    obtain ⟨F, hFs, hFshift, hFObj, hF, hFE⟩ := pfdShift_structure hE hshift hObj ε
    have hmem (A : PM n k) (hA : E.object A) : F.object A := by
      rw [hFObj, ← hObj]
      exact hA
    have hPF : F.Projective (P.term 0) :=
      ⟨hmem _ (P.projective 0).1, fun S hS => (P.projective 0).2 S (hFE S hS)⟩
    have hQF : F.Projective (Q.term 0) :=
      ⟨hmem _ (Q.projective 0).1, fun S hS => (Q.projective 0).2 S (hFE S hS)⟩
    obtain ⟨R, hr, hrt, hrl⟩ := pfdAugmentedTail hE hFs hObj hFObj Q a hF hPF
    obtain ⟨S, hs, hst, hsl⟩ := pfdAugmentedTail hE hFs hObj hFObj P a hF hQF
    have hhead : Interleaved (P.term 0 ⊞ shift a (Q.syzygy 1)) (shift a (P.syzygy 1) ⊞ Q.term 0) ε :=
      lemmaA_1 hE hshift _ _ (P.exact 0) (Q.exact 0) (P.projective 0) (Q.projective 0)
        (interleaved_of_iso P.start.symm Q.start.symm h)
    have hRS := interleaved_of_iso (Iso.refl _) (biprod.braiding _ _) hhead
    obtain ⟨e⟩ := pfdAltTailIso P Q R S (d := d) ε hr hrt hst
    obtain ⟨f⟩ := pfdAltTailIso Q P S R (d := d) ε hs hst hrt
    exact interleaved_of_iso e f (ih hFs hFshift hFObj R S (hrl d hQ) (hsl d hP) hRS)

end P2208_00300
