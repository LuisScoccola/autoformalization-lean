import P2506_01828.FiniteSpread

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300
open scoped Classical ZeroObject

noncomputable section

namespace P2506_01828

structure GridFactors (n : ℕ) where
  coordinate : Fin n → Type
  order : ∀ i, LinearOrder (coordinate i)

instance {n : ℕ} (T : GridFactors n) (i : Fin n) : LinearOrder (T.coordinate i) := T.order i

abbrev GridProduct {n : ℕ} (T : GridFactors n) := ∀ i, T.coordinate i

def gridProductCongrRight (A : Type) [LE A] {B C : Type} [LE B] [LE C] (a : B ≃o C) :
    A × B ≃o A × C where
  toEquiv := Equiv.prodCongr (Equiv.refl A) a.toEquiv
  map_rel_iff' := and_congr Iff.rfl a.le_iff_le

def IsGrid (P : Type) [PartialOrder P] : Prop :=
  ∃ (n : ℕ) (T : GridFactors n), Nonempty (P ≃o GridProduct T)

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {k : Type} [Field k]

def Aligned (e : Q ↪o P) : Prop :=
  ∃ (n : ℕ) (T U : GridFactors n) (a : P ≃o GridProduct T) (b : Q ≃o GridProduct U)
    (f : ∀ i, U.coordinate i ↪o T.coordinate i), ∀ q i, a (e q) i = f i (b q i)

def PreservesSup {P Q : Type} [SemilatticeSup P] [SemilatticeSup Q] (e : Q → P) : Prop :=
  ∀ x y, e (x ⊔ y) = e x ⊔ e y

def BelowEvery (e : Q ↪o P) : Prop := ∀ p, ∃ q, e q ≤ p

abbrev inclusionFunctor (e : Q ↪o P) : Q ⥤ P := e.monotone.functor

abbrev restrict (k : Type) [Field k] (e : Q ↪o P) : PMod P k ⥤ PMod Q k :=
  (Functor.whiskeringLeft Q P (ModuleCat.{0} k)).obj (inclusionFunctor e)

abbrev extend (k : Type) [Field k] (e : Q ↪o P) : PMod Q k ⥤ PMod P k :=
  (inclusionFunctor e).lan (H := ModuleCat.{0} k)

def FinitePresentationPreserving {A B : Type} [PartialOrder A] [PartialOrder B]
    (L : PMod A k ⥤ PMod B k) : Prop :=
  ∀ M, finitelyPresentedOver M → finitelyPresentedOver (L.obj M)

def SpreadApproximationPreserving {A B : Type} [PartialOrder A] [PartialOrder B]
    (L : PMod A k ⥤ PMod B k) : Prop :=
  ∀ {M N : PMod A k} (f : M ⟶ N), SpreadApproximation f → SpreadApproximation (L.map f)

/-- Lemma 2.7. An aligned inclusion preserves binary joins. -/
theorem lemma2_7 {P Q : Type} [SemilatticeSup P] [SemilatticeSup Q] (e : Q ↪o P) (h : Aligned e) :
    PreservesSup e := by
  obtain ⟨n, T, U, a, b, g, hg⟩ := h
  intro x y
  apply a.injective
  rw [a.map_sup]
  funext i
  rw [hg, b.map_sup]
  change g i (b x i ⊔ b y i) = a (e x) i ⊔ a (e y) i
  rw [hg, hg]
  rcases le_total (b x i) (b y i) with hxy | hyx
  · rw [sup_eq_right.mpr hxy, sup_eq_right.mpr ((g i).monotone hxy)]
  · rw [sup_eq_left.mpr hyx, sup_eq_left.mpr ((g i).monotone hyx)]

/-- Lemma 3.1. The finite join of lower preimages gives the right adjoint and retraction. -/
theorem lemma3_1 {P Q : Type} [SemilatticeSup P] [SemilatticeSup Q] [Finite Q]
    (e : Q ↪o P) (hjoin : PreservesSup e) (hcover : BelowEvery e) :
    ∃ f : P →o Q, GaloisConnection e f ∧ ∀ q, f (e q) = q := by
  letI : Fintype Q := Fintype.ofFinite Q
  let S (p : P) := Finset.univ.filter (fun q => e q ≤ p)
  have hm (p : P) (q : Q) : q ∈ S p ↔ e q ≤ p := by simp [S]
  have hn (p : P) : (S p).Nonempty := by
    obtain ⟨q, hq⟩ := hcover p
    exact ⟨q, (hm p q).2 hq⟩
  let g (p : P) := (S p).sup' (hn p) id
  have hg (p : P) : e (g p) ≤ p := by
    apply Finset.sup'_induction (p := fun q => e q ≤ p)
    · intro x hx y hy
      rw [hjoin]
      exact sup_le hx hy
    · intro q hq
      exact (hm p q).1 hq
  have hh (q : Q) (p : P) : e q ≤ p ↔ q ≤ g p := by
    refine ⟨fun h => Finset.le_sup' id ((hm p q).2 h), fun h => ?_⟩
    exact (e.monotone h).trans (hg p)
  refine ⟨⟨g, fun p p' h => (hh (g p) p').1 ((hg p).trans h)⟩, hh, fun q => le_antisymm ?_ ?_⟩
  · exact e.map_rel_iff.mp (hg (e q))
  · exact (hh q (e q)).1 le_rfl

private theorem lanFreeIso {A B : Type} [PartialOrder A] [PartialOrder B] (F : A ⥤ B)
    (I : Type) (g : I → A) :
    Nonempty ((F.lan (H := ModuleCat.{0} k)).obj (free k I g) ≅ free k I (F.obj ∘ g)) := by
  let X := free k I g
  let Y := free k I (F.obj ∘ g)
  let u : X ⟶ F ⋙ Y := freeDesc (F ⋙ Y) g (gen I (F.obj ∘ g))
  letI : Y.IsLeftKanExtension u := by
    refine ⟨⟨IsInitial.ofUniqueHom (fun W => ?_) (fun W m => ?_)⟩⟩
    · let d := freeDesc W.right (F.obj ∘ g) (fun i => (W.hom.app (g i)).hom (gen I g i))
      refine StructuredArrow.homMk d ?_
      apply free_hom_ext
      intro i
      change (d.app (F.obj (g i))).hom ((u.app (g i)).hom (gen I g i)) = _
      rw [show (u.app (g i)).hom (gen I g i) = gen I (F.obj ∘ g) i from freeDesc_gen _ _ _ _]
      exact freeDesc_gen _ _ _ _
    · apply StructuredArrow.hom_ext
      apply free_hom_ext
      intro i
      have h := congrArg (fun a : X ⟶ F ⋙ W.right => (a.app (g i)).hom (gen I g i)) m.w
      change (m.right.app (F.obj (g i))).hom ((u.app (g i)).hom (gen I g i)) = _ at h
      rw [show (u.app (g i)).hom (gen I g i) = gen I (F.obj ∘ g) i from freeDesc_gen _ _ _ _] at h
      exact h.trans (freeDesc_gen W.right (F.obj ∘ g)
        (fun i => (W.hom.app (g i)).hom (gen I g i)) i).symm
  exact ⟨Functor.leftKanExtensionUnique _ (F.lanUnit.app X) Y u⟩

private theorem lanFinitePresentation {A B : Type} [PartialOrder A] [PartialOrder B] (F : A ⥤ B) :
    FinitePresentationPreserving (F.lan (H := ModuleCat.{0} k)) := by
  intro M hM
  obtain ⟨g, r, a, b, f, p, hz, he, hp⟩ := hM
  let E := F.lan (H := ModuleCat.{0} k)
  let S := ShortComplex.mk f p hz
  let T := S.map E
  obtain ⟨eg⟩ := lanFreeIso (k := k) F (Fin g) a
  obtain ⟨er⟩ := lanFreeIso (k := k) F (Fin r) b
  let f' := er.inv ≫ T.f ≫ eg.hom
  let p' := eg.inv ≫ T.g
  have hz' : f' ≫ p' = 0 := by simp [f', p', T.zero]
  let U := ShortComplex.mk f' p' hz'
  have eu : T ≅ U := ShortComplex.isoMk er eg (Iso.refl _) (by simp [U, f']) (by simp [U, p'])
  letI : Epi S.g := hp
  letI : Epi T.g := E.map_epi S.g
  exact ⟨g, r, F.obj ∘ a, F.obj ∘ b, f', p', hz',
    ShortComplex.exact_of_iso eu (ShortComplex.Exact.map_of_epi_of_preservesCokernel he E hp inferInstance),
    inferInstanceAs (Epi (eg.inv ≫ T.g))⟩

private theorem fpOfIso {A : Type} [PartialOrder A] {M N : PMod A k} (i : M ≅ N)
    (hM : finitelyPresentedOver M) : finitelyPresentedOver N := by
  obtain ⟨g, r, a, b, f, p, hz, he, hp⟩ := hM
  have z : f ≫ (p ≫ i.hom) = 0 := by rw [← Category.assoc, hz, zero_comp]
  let G := ShortComplex.mk f p hz
  let H := ShortComplex.mk f (p ≫ i.hom) z
  have j : G ≅ H := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) i (by simp [G, H]) (by simp [G, H])
  letI : Epi p := hp
  exact ⟨g, r, a, b, f, p ≫ i.hom, z, ShortComplex.exact_of_iso j he, inferInstance⟩

private theorem presentationPointwiseFinite {A : Type} [PartialOrder A] {M : PMod A k}
    (hM : finitelyPresentedOver M) : PFD M := by
  obtain ⟨g, _, a, _, _, p, _, _, hp⟩ := hM
  intro x
  letI : Module.Finite k ((free k (Fin g) a).obj x) := by
    change Module.Finite k (Finsupp.supported k k {i | a i ≤ x})
    infer_instance
  exact Module.Finite.of_surjective (p.app x).hom
    ((ModuleCat.epi_iff_surjective _).mp ((NatTrans.epi_iff_epi_app p).mp hp x))

private theorem restrictFinitePresentation [Finite Q] (e : Q ↪o P) :
    FinitePresentationPreserving (restrict k e) := by
  intro M hM
  exact (finite_fp_iff_pfd _).mpr (fun q => presentationPointwiseFinite hM (e q))

private theorem extendFullyFaithful (e : Q ↪o P) : Nonempty (extend k e).FullyFaithful := by
  let F := inclusionFunctor e
  let hF : F.FullyFaithful :=
    { preimage := fun f => homOfLE (e.map_rel_iff.mp (leOfHom f))
      map_preimage := fun _ => Subsingleton.elim _ _
      preimage_map := fun _ => Subsingleton.elim _ _ }
  letI : F.Full := hF.full
  letI : F.Faithful := hF.faithful
  exact ⟨(F.lanAdjunction (ModuleCat k)).fullyFaithfulLOfIsIsoUnit⟩

abbrev pullbackBy (k : Type) [Field k] (f : P →o Q) : PMod Q k ⥤ PMod P k :=
  (Functor.whiskeringLeft P Q (ModuleCat.{0} k)).obj f.monotone.functor

abbrev contract (k : Type) [Field k] (f : P →o Q) : PMod P k ⥤ PMod Q k :=
  f.monotone.functor.lan (H := ModuleCat.{0} k)

/-- Lemma 3.2. The left extension is pullback by the right adjoint. -/
theorem lemma3_2 [Finite Q] (e : Q ↪o P) (f : P →o Q) (h : GaloisConnection e f) :
    Nonempty (extend k e ≅ pullbackBy k f) ∧ Nonempty (extend k e).FullyFaithful ∧
    PreservesFiniteLimits (extend k e) ∧ FinitePresentationPreserving (extend k e) := by
  let adj : pullbackBy k f ⊣ restrict k e := h.adjunction.whiskerLeft (ModuleCat k)
  let adj' := (inclusionFunctor e).lanAdjunction (ModuleCat.{0} k)
  let i := adj'.leftAdjointUniq adj
  letI : (pullbackBy k f).IsRightAdjoint := (f.monotone.functor.lanAdjunction (ModuleCat k)).isRightAdjoint
  exact ⟨⟨i⟩, extendFullyFaithful e, preservesFiniteLimits_of_natIso i.symm,
    lanFinitePresentation (inclusionFunctor e)⟩

private theorem kanAtFloor {A B : Type} [PartialOrder A] [PartialOrder B] (F : A ⥤ B)
    (X : PMod A k) {a : A} {b : B} (h : F.obj a ≤ b) (ha : ∀ x, F.obj x ≤ b → x ≤ a) :
    IsIso ((F.lanUnit.app X).app a ≫ (F.lan.obj X).map (homOfLE h)) := by
  let t : CostructuredArrow F b := CostructuredArrow.mk (Y := a) (homOfLE h)
  let u (j : CostructuredArrow F b) : j ⟶ t :=
    CostructuredArrow.homMk (homOfLE (ha j.left (leOfHom j.hom))) (Subsingleton.elim _ _)
  let ht := IsTerminal.ofUniqueHom u
    (fun _ f => CostructuredArrow.hom_ext f _ (Subsingleton.elim _ _))
  exact (F.isPointwiseLeftKanExtensionLeftKanExtensionUnit X b).isIso_ι_app_of_isTerminal t ht

private theorem kanAtEmpty {A B : Type} [PartialOrder A] [PartialOrder B] (F : A ⥤ B)
    (X : PMod A k) (b : B) (h : ¬ ∃ a, F.obj a ≤ b) :
    IsZero ((F.lan.obj X).obj b) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (F.isPointwiseLeftKanExtensionLeftKanExtensionUnit X b).hom_ext
  intro j
  exact (h ⟨j.left, leOfHom j.hom⟩).elim

private theorem finiteGreatestFiber {A B : Type} [SemilatticeSup A] [SemilatticeSup B] [Finite A]
    (f : A →o B) (hf : PreservesSup f) (b : B) (hn : ∃ a, f a ≤ b) :
    ∃ a, f a ≤ b ∧ ∀ x, f x ≤ b → x ≤ a := by
  letI : Fintype A := Fintype.ofFinite A
  let S := Finset.univ.filter (fun a => f a ≤ b)
  have hs (a : A) : a ∈ S ↔ f a ≤ b := by simp [S]
  obtain ⟨a₀, ha₀⟩ := hn
  let hS : S.Nonempty := ⟨a₀, (hs a₀).2 ha₀⟩
  refine ⟨S.sup' hS id, ?_, fun a ha => Finset.le_sup' id ((hs a).2 ha)⟩
  apply Finset.sup'_induction (p := fun a => f a ≤ b)
  · intro x hx y hy
    rw [hf]
    exact sup_le hx hy
  · intro a ha
    exact (hs a).1 ha

private theorem lanUpDifference {A B : Type} [SemilatticeSup A] [SemilatticeSup B] [Finite A]
    (f : A →o B) (hf : PreservesSup f) (S T : Set A) :
    Nonempty (f.monotone.functor.lan.obj ((UpDifference S T).module k) ≅
      (UpDifference (f '' S) (f '' T)).module k) := by
  let F := f.monotone.functor
  let C := UpDifference S T
  let D := UpDifference (f '' S) (f '' T)
  let X := C.module k
  let Y := D.module k
  have hImage {W : Set A} {x : A} (hx : x ∈ upward W) : f x ∈ upward (f '' W) := by
    obtain ⟨w, hw, hwx⟩ := hx
    exact ⟨f w, ⟨w, hw, rfl⟩, f.monotone hwx⟩
  have hPull {a : A} {b : B} (ha : ∀ x, f x ≤ b → x ≤ a) {W : Set A}
      (hb : b ∈ upward (f '' W)) : a ∈ upward W := by
    obtain ⟨_, ⟨w, hw, rfl⟩, hwb⟩ := hb
    exact ⟨w, hw, ha w hwb⟩
  have hVal (a : A) (b : B) (hab : f a ≤ b) (hb : b ∈ D.set) (x : C.value k a) :
      (x : k) ∈ D.value k b := by simp [ConvexSupport.value, hb]
  let uApp (a : A) : ModuleCat.of k (C.value k a) ⟶ ModuleCat.of k (D.value k (f a)) :=
    if h : f a ∈ D.set then ModuleCat.ofHom
      ((C.value k a).subtype.codRestrict _ (hVal a (f a) le_rfl h)) else 0
  have hU (a : A) (x : C.value k a) : ((uApp a).hom x : k) =
      if f a ∈ D.set then (x : k) else 0 := by
    by_cases ha : f a ∈ D.set <;> simp [uApp, ha, ModuleCat.ofHom] <;> rfl
  let u : X ⟶ F ⋙ Y :=
    { app := uApp
      naturality := by
        intro a b g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change C.value k a at x
        apply Subtype.ext
        change ((uApp b).hom ((C.map g).hom x) : k) = ((D.map (F.map g)).hom ((uApp a).hom x) : k)
        rw [hU, D.map_coe, C.map_coe, hU]
        change (if f b ∈ D.set then if b ∈ C.set then (x : k) else 0 else 0) =
          if f b ∈ D.set then if f a ∈ D.set then (x : k) else 0 else 0
        by_cases hDb : f b ∈ D.set
        · simp only [hDb, if_true]
          by_cases hCa : a ∈ C.set
          · have hCb : b ∈ C.set := ⟨by
                obtain ⟨s, hs, hsa⟩ := hCa.1
                exact ⟨s, hs, hsa.trans (leOfHom g)⟩,
              fun h => hDb.2 (hImage h)⟩
            have hDa : f a ∈ D.set := ⟨hImage hCa.1, by
              rintro ⟨t, ht, hta⟩
              exact hDb.2 ⟨t, ht, hta.trans (f.monotone (leOfHom g))⟩⟩
            simp [hCb, hDa]
          · simp [C.value_coe_eq_zero hCa x]
        · simp [hDb] }
  let c := (F.lan.obj X).descOfIsLeftKanExtension (F.lanUnit.app X) Y u
  have hc : IsIso c := by
    apply (NatTrans.isIso_iff_isIso_app c).mpr
    intro b
    by_cases hb : ∃ a, f a ≤ b
    · obtain ⟨a, hab, ha⟩ := finiteGreatestFiber f hf b hb
      let j := homOfLE hab
      have hC : a ∈ C.set ↔ b ∈ D.set := by
        have hEq (W : Set A) : a ∈ upward W ↔ b ∈ upward (f '' W) := by
          refine ⟨?_, hPull ha⟩
          rintro ⟨w, hw, hwa⟩
          exact ⟨f w, ⟨w, hw, rfl⟩, (f.monotone hwa).trans hab⟩
        exact and_congr (hEq S) (not_congr (hEq T))
      have hV : C.value k a = D.value k b := by
        simp only [ConvexSupport.value, hC]
      let i : ModuleCat.of k (C.value k a) ≅ ModuleCat.of k (D.value k b) :=
        (LinearEquiv.ofEq _ _ hV).toModuleIso
      have heq : u.app a ≫ Y.map j = i.hom := by
        have hEq' (x : C.value k a) : (i.hom.hom x : k) = (x : k) :=
          LinearEquiv.coe_ofEq_apply hV x
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change C.value k a at x
        apply Subtype.ext
        change ((D.map j).hom ((uApp a).hom x) : k) = (i.hom.hom x : k)
        rw [D.map_coe, hU, hEq']
        by_cases hDb : b ∈ D.set
        · have hCa := hC.mpr hDb
          have hDa : f a ∈ D.set := ⟨hImage hCa.1, by
            rintro ⟨t, ht, hta⟩
            exact hDb.2 ⟨t, ht, hta.trans hab⟩⟩
          simp [hDb, hDa]
        · simp [hDb, C.value_coe_eq_zero (fun h => hDb (hC.mp h)) x]
      have heqc : ((F.lanUnit.app X).app a ≫ (F.lan.obj X).map j) ≫ c.app b =
          u.app a ≫ Y.map j := by
        rw [Category.assoc, c.naturality, ← Category.assoc]
        rw [Functor.descOfIsLeftKanExtension_fac_app]
      letI := kanAtFloor F X hab ha
      haveI : IsIso (((F.lanUnit.app X).app a ≫ (F.lan.obj X).map j) ≫ c.app b) := by
        rw [heqc, heq]
        exact i.isIso_hom
      exact IsIso.of_isIso_comp_left ((F.lanUnit.app X).app a ≫ (F.lan.obj X).map j) (c.app b)
    · have hX := kanAtEmpty F X b hb
      have hDb : b ∉ D.set := by
        rintro ⟨⟨_, ⟨s, hs, rfl⟩, hsb⟩, _⟩
        exact hb ⟨s, hsb⟩
      have hY : IsZero (Y.obj b) := by
        apply ModuleCat.isZero_iff_subsingleton.mpr
        exact ⟨fun x y => Subtype.ext ((D.value_coe_eq_zero hDb x).trans
          (D.value_coe_eq_zero hDb y).symm)⟩
      exact ⟨⟨0, hX.eq_of_src _ _, hY.eq_of_src _ _⟩⟩
  exact ⟨asIso c⟩

/-- Lemma 3.3. The extension of a difference of upsets is the corresponding image difference. -/
theorem lemma3_3 {P Q : Type} [Finite Q] [SemilatticeSup P] [SemilatticeSup Q]
    (e : Q ↪o P) (he : PreservesSup e) (A B : Set Q) :
    Nonempty ((extend k e).obj ((UpDifference A B).module k) ≅
      (UpDifference (e '' A) (e '' B)).module k) := by
  exact lanUpDifference ⟨e, e.monotone⟩ he A B

private theorem convexExt {A : Type} [PartialOrder A] {S T : ConvexSupport A}
    (h : S.set = T.set) : S = T := by
  cases S
  cases T
  cases h
  rfl

/-- Lemma 3.3. Extension along a finite join embedding preserves spread-decomposability. -/
theorem extend_spread_preserves_sup {P Q : Type} [SemilatticeSup P] [SemilatticeSup Q] [Finite Q]
    (e : Q ↪o P) (he : PreservesSup e) (M : PMod Q k) (hM : SpreadDecomposable M) :
    SpreadDecomposable ((extend k e).obj M) := by
  obtain ⟨m, S, ⟨i⟩⟩ := (spreadDecomposable_iff_spreadSum M).mp hM
  let E := extend k e
  have aux (R : FPSpread Q k) : ∃ T : FPSpread P k,
      Nonempty (E.obj (R.toSpread.module k) ≅ T.toSpread.module k) := by
    let U := R.toSpread.toConvexSupport
    let A := minima U.set
    let B := covers U.set
    let V := UpDifference (e '' A) (e '' B)
    have hU : U = UpDifference A B := by
      apply convexExt
      exact (lemma2_5 U R.presented).2.2
    obtain ⟨j⟩ := lemma3_3 (k := k) e he A B
    have j' : E.obj (U.module k) ≅ V.module k := by rw [hU]; exact j
    have hMem (x : Q) : x ∈ U.set ↔ e x ∈ V.set := by
      have hW (W : Set Q) : x ∈ upward W ↔ e x ∈ upward (e '' W) := by
        refine ⟨?_, ?_⟩
        · rintro ⟨w, hw, hwx⟩
          exact ⟨e w, ⟨w, hw, rfl⟩, e.monotone hwx⟩
        · rintro ⟨_, ⟨w, hw, rfl⟩, hwx⟩
          exact ⟨w, hw, e.map_rel_iff.mp hwx⟩
      conv_lhs => rw [hU]
      exact and_congr (hW A) (not_congr (hW B))
    let w (x : U.set) : V.set := ⟨e x.val, (hMem x.val).1 x.property⟩
    have hBelow (p : V.set) : ∃ x : U.set, (w x).val ≤ p.val := by
      obtain ⟨_, ⟨x₀, hx₀, rfl⟩, h₀⟩ := p.property.1
      obtain ⟨x, hx, hmax⟩ := finiteGreatestFiber ⟨e, e.monotone⟩ he p.val ⟨x₀, h₀⟩
      have hx' : x ∈ U.set := by
        conv_lhs => rw [hU]
        refine ⟨⟨x₀, hx₀, hmax x₀ h₀⟩, ?_⟩
        rintro ⟨b, hb, hbx⟩
        exact p.property.2 ⟨e b, ⟨b, hb, rfl⟩, (e.monotone hbx).trans hx⟩
      exact ⟨⟨x, hx'⟩, hx⟩
    have hConn : ConnectedSupport V.set := by
      refine ⟨?_, ?_⟩
      · obtain ⟨x, hx⟩ := R.connected.1
        exact ⟨(w ⟨x, hx⟩).val, (w ⟨x, hx⟩).property⟩
      · intro p q
        obtain ⟨x, hx⟩ := hBelow p
        obtain ⟨y, hy⟩ := hBelow q
        have hp : Relation.ReflTransGen (fun x y : V.set => x.val ≤ y.val ∨ y.val ≤ x.val) p (w x) :=
          Relation.ReflTransGen.single (Or.inr hx)
        have hq : Relation.ReflTransGen (fun x y : V.set => x.val ≤ y.val ∨ y.val ≤ x.val) (w y) q :=
          Relation.ReflTransGen.single (Or.inl hy)
        exact hp.trans ((Relation.ReflTransGen.lift
          (r := fun x y : U.set => x.val ≤ y.val ∨ y.val ≤ x.val)
          (p := fun x y : V.set => x.val ≤ y.val ∨ y.val ≤ x.val)
          w (fun _ _ h => h.imp (fun h => e.monotone h) (fun h => e.monotone h))
          x y (R.connected.2 x y)).trans hq)
    exact ⟨⟨⟨V, hConn⟩, fpOfIso j' (lanFinitePresentation (inclusionFunctor e) _ R.presented)⟩, ⟨j'⟩⟩
  choose T j using fun s => aux (S s)
  refine (spreadDecomposable_iff_spreadSum _).mpr ⟨m, T, ⟨E.mapIso i ≪≫
    PreservesCoproduct.iso E _ ≪≫ ?_⟩⟩
  exact HasColimit.isoOfNatIso (Discrete.natIso fun s => (j s.as).some)

private theorem gridJoins {A : Type} [PartialOrder A] (hA : IsGrid A) :
    ∃ s : A → A → A, (∀ x y, x ≤ s x y) ∧ (∀ x y, y ≤ s x y) ∧
      ∀ x y z, x ≤ z → y ≤ z → s x y ≤ z := by
  obtain ⟨n, T, ⟨a⟩⟩ := hA
  refine ⟨fun x y => a.symm (a x ⊔ a y), ?_, ?_, ?_⟩
  · intro x y
    exact (a.le_iff_le (x := x) (y := a.symm (a x ⊔ a y))).mp (by simp)
  · intro x y
    exact (a.le_iff_le (x := y) (y := a.symm (a x ⊔ a y))).mp (by simp)
  · intro x y z hx hy
    exact (a.le_iff_le (x := a.symm (a x ⊔ a y)) (y := z)).mp (by
      rw [a.apply_symm_apply]; exact sup_le (a.monotone hx) (a.monotone hy))

/-- Lemmas 3.3 and 3.11. Extension preserves spread-decomposability. -/
theorem extend_spread [Finite Q] (e : Q ↪o P) (h : Aligned e) (M : PMod Q k)
    (hM : SpreadDecomposable M) : SpreadDecomposable ((extend k e).obj M) := by
  have ⟨n, T, U, a, b, _, _⟩ := h
  obtain ⟨sP, lP, rP, mP⟩ := gridJoins (show IsGrid P from ⟨n, T, ⟨a⟩⟩)
  obtain ⟨sQ, lQ, rQ, mQ⟩ := gridJoins (show IsGrid Q from ⟨n, U, ⟨b⟩⟩)
  letI : SemilatticeSup P :=
    { toPartialOrder := ‹PartialOrder P›
      sup := sP
      le_sup_left := lP
      le_sup_right := rP
      sup_le := mP }
  letI : SemilatticeSup Q :=
    { toPartialOrder := ‹PartialOrder Q›
      sup := sQ
      le_sup_left := lQ
      le_sup_right := rQ
      sup_le := mQ }
  exact extend_spread_preserves_sup e (lemma2_7 e h) M hM

/-- Lemma 3.4. Under the adjoint-floor condition, contraction is left adjoint to extension. -/
theorem lemma3_4 [Finite P] [Finite Q] (e : Q ↪o P) (f : P →o Q) (h : GaloisConnection e f) :
    Nonempty (contract k f ⊣ extend k e) ∧ FinitePresentationPreserving (contract k f) := by
  obtain ⟨⟨i⟩, _⟩ := lemma3_2 (k := k) e f h
  exact ⟨⟨(f.monotone.functor.lanAdjunction (ModuleCat k)).ofNatIsoRight i.symm⟩,
    lanFinitePresentation f.monotone.functor⟩

/-- Lemma 3.5. The floor of an aligned inclusion preserves joins on its domain. -/
theorem lemma3_5 {P Q : Type} [SemilatticeSup P] [SemilatticeSup Q] [Finite Q]
    (e : Q ↪o P) (he : Aligned e) (f : P →o Q) (h : GaloisConnection e f) :
    PreservesSup f := by
  obtain ⟨n, T, U, a, b, g, hg⟩ := he
  intro x y
  apply le_antisymm _ (sup_le (f.monotone le_sup_left) (f.monotone le_sup_right))
  apply b.le_iff_le.mp
  intro i
  rw [b.map_sup]
  change b (f (x ⊔ y)) i ≤ b (f x) i ⊔ b (f y) i
  have aux (p : P) (hp : a (x ⊔ y) i ≤ a p i) : b (f (x ⊔ y)) i ≤ b (f p) i := by
    let v := Function.update (b (f p)) i (b (f (x ⊔ y)) i)
    have hl : e (b.symm v) ≤ p := by
      apply a.le_iff_le.mp
      intro j
      rw [hg, OrderIso.apply_symm_apply]
      by_cases hij : j = i
      · subst j
        rw [show v i = b (f (x ⊔ y)) i by simp [v]]
        rw [← hg]
        exact ((a.monotone (h.l_u_le (x ⊔ y))) i).trans hp
      · rw [show v j = b (f p) j by simp [v, Function.update_of_ne hij], ← hg]
        exact (a.monotone (h.l_u_le p)) j
    have hr := b.monotone ((h _ _).1 hl) i
    rw [OrderIso.apply_symm_apply] at hr
    simpa [v] using hr
  have hxy : a (x ⊔ y) i = a x i ⊔ a y i := by rw [a.map_sup]; rfl
  rcases le_total (a x i) (a y i) with hl | hr
  · exact (aux y (by rw [hxy, sup_eq_right.mpr hl])).trans le_sup_right
  · exact (aux x (by rw [hxy, sup_eq_left.mpr hr])).trans le_sup_left

def floorOnUpset (f : P →o Q) (A : Set P) : upward A →o upward (f '' A) where
  toFun x := ⟨f x, by
    obtain ⟨a, ha, hax⟩ := x.property
    exact ⟨f a, ⟨a, ha, rfl⟩, f.monotone hax⟩⟩
  monotone' _ _ h := f.monotone h

/-- Lemma 3.6. Initiality of the floor on generated upsets gives the natural limit comparison. -/
theorem lemma3_6 {P Q : Type} [SemilatticeSup P] [SemilatticeSup Q] (f : P →o Q)
    (h : PreservesSup f) (A : Set P) : (floorOnUpset f A).monotone.functor.Initial := by
  let F := (floorOnUpset f A).monotone.functor
  refine ⟨fun q => ?_⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, haq⟩ := q.property
  let a' : upward A := ⟨a, a, ha, le_rfl⟩
  let u : CostructuredArrow F q := CostructuredArrow.mk (Y := a')
    (homOfLE (show F.obj a' ≤ q from haq))
  letI : Nonempty (CostructuredArrow F q) := ⟨u⟩
  apply zigzag_isConnected
  intro x y
  let z : upward A := ⟨x.left.val ⊔ y.left.val, by
    obtain ⟨a', ha', hax⟩ := x.left.property
    exact ⟨a', ha', hax.trans le_sup_left⟩⟩
  have hz : f z.val ≤ q.val := by
    change f (x.left.val ⊔ y.left.val) ≤ q.val
    rw [h]
    exact sup_le (show f x.left.val ≤ q.val from leOfHom x.hom)
      (show f y.left.val ≤ q.val from leOfHom y.hom)
  let w : CostructuredArrow F q := CostructuredArrow.mk (Y := z)
    (homOfLE (show F.obj z ≤ q from hz))
  let α : x ⟶ w := CostructuredArrow.homMk (homOfLE (show x.left ≤ z from le_sup_left)) (Subsingleton.elim _ _)
  let β : y ⟶ w := CostructuredArrow.homMk (homOfLE (show y.left ≤ z from le_sup_right)) (Subsingleton.elim _ _)
  exact (Zigzag.of_hom α).trans (Zigzag.of_hom β).symm

/-- Lemma 3.7. Limits over a poset are the maps from its constant unit representation. -/
theorem lemma3_7 :
    ∃ e : ∀ M : PMod P k, (limit M : ModuleCat.{0} k) ≃ₗ[k]
      ((Functor.const P).obj (ModuleCat.of k k) ⟶ M),
      ∀ {M N : PMod P k} (f : M ⟶ N) (x : (limit M : ModuleCat.{0} k)),
        e N ((lim.map f).hom x) = e M x ≫ f := by
  let adj : (Functor.const P : ModuleCat.{0} k ⥤ PMod P k) ⊣ lim := constLimAdj
  let u (M : PMod P k) := ModuleCat.homLinearEquiv (R := k) (S := k)
      (M := ModuleCat.of k k) (N := limit M)
  let v (M : PMod P k) := LinearMap.ringLmapEquivSelf k k (limit M : ModuleCat.{0} k)
  let e (M : PMod P k) : (limit M : ModuleCat.{0} k) ≃ₗ[k]
      ((Functor.const P).obj (ModuleCat.of k k) ⟶ M) :=
    { toEquiv := (v M).symm.toEquiv.trans ((u M).symm.toEquiv.trans (adj.homEquiv _ M).symm)
      map_add' := by
        intro x y
        apply NatTrans.ext
        funext p
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro t
        change k at t
        change (limit.π M p).hom (t • (x + y)) =
          (limit.π M p).hom (t • x) + (limit.π M p).hom (t • y)
        rw [smul_add, map_add]
      map_smul' := by
        intro r x
        apply NatTrans.ext
        funext p
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro t
        change k at t
        change (limit.π M p).hom (t • (r • x)) = r • (limit.π M p).hom (t • x)
        rw [smul_comm t r, map_smul] }
  refine ⟨e, fun {M N} f x => ?_⟩
  apply NatTrans.ext
  funext p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change k at t
  change (limit.π N p).hom (t • (lim.map f).hom x) =
    (f.app p).hom ((limit.π M p).hom (t • x))
  rw [← map_smul (lim.map f).hom]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (limMap_π f p)) (t • x)

/-- Lemma 3.8. Contraction along a join-preserving aligned floor sends upset differences to upset differences. -/
theorem lemma3_8 {P Q : Type} [Finite P] [Finite Q] [SemilatticeSup P] [SemilatticeSup Q]
    (f : P →o Q) (hf : PreservesSup f) (A B : Set P) :
    Nonempty ((contract k f).obj ((UpDifference A B).module k) ≅
      (UpDifference (f '' A) (f '' B)).module k) := by
  exact lanUpDifference f hf A B

private theorem supportArrow {A : Type} [PartialOrder A] (S T : ConvexSupport A)
    (hST : ∀ {x y}, x ≤ y → x ∈ S.set → y ∈ T.set → (y ∈ S.set ↔ x ∈ T.set)) :
    ∃ f : S.module k ⟶ T.module k, ∀ x (t : S.value k x),
      ((f.app x).hom t : T.value k x).val = if x ∈ T.set then (t : k) else 0 := by
  let a (x : A) : ModuleCat.of k (S.value k x) ⟶ ModuleCat.of k (T.value k x) :=
    if h : x ∈ T.set then ModuleCat.ofHom ((S.value k x).subtype.codRestrict _
      (fun t => by simp [ConvexSupport.value, h])) else 0
  have ha (x : A) (t : S.value k x) : ((a x).hom t : T.value k x).val =
      if x ∈ T.set then (t : k) else 0 := by
    by_cases h : x ∈ T.set <;> simp [a, h, ModuleCat.ofHom] <;> rfl
  refine ⟨⟨a, ?_⟩, ha⟩
  intro x y g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change S.value k x at t
  apply Subtype.ext
  change ((a y).hom ((S.map g).hom t) : k) = ((T.map g).hom ((a x).hom t) : k)
  rw [ha, S.map_coe, T.map_coe, ha]
  by_cases hy : y ∈ T.set
  · by_cases hx : x ∈ S.set
    · simp only [hy, if_true, hST (leOfHom g) hx hy]
    · simp [hy, S.value_coe_eq_zero hx t]
  · simp [hy]

private theorem finiteConvexDecomposable {A : Type} [PartialOrder A] [Finite A]
    (C : ConvexSupport A) : SpreadDecomposable (C.module k) := by
  let r (x y : C.set) := x.val ≤ y.val ∨ y.val ≤ x.val
  let s : Setoid C.set :=
    { r := Relation.ReflTransGen r
      iseqv := ⟨fun _ => Relation.ReflTransGen.refl,
        fun {x y} h => Relation.ReflTransGen.mono (fun _ _ hr => hr.symm) y x
          (Relation.ReflTransGen.swap y x h),
        fun h₁ h₂ => h₁.trans h₂⟩ }
  let J := Quotient s
  letI : Fintype J := Fintype.ofFinite J
  let n := Fintype.card J
  let e := (Fintype.equivFin J).symm
  let q (x : C.set) : J := Quotient.mk s x
  have hRel {x y : C.set} (h : r x y) : q x = q y :=
    Quotient.sound (Relation.ReflTransGen.single h)
  let D (i : Fin n) : ConvexSupport A :=
    { set := {p | ∃ hp : p ∈ C.set, q ⟨p, hp⟩ = e i}
      convex := by
        rintro x y z ⟨hx, he⟩ ⟨hz, _⟩ hxy hyz
        have hy := C.convex hx hz hxy hyz
        exact ⟨hy, (hRel (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (Or.inl hxy)).symm.trans he⟩ }
  have hD (i : Fin n) : ConnectedSupport (D i).set := by
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := Quotient.exists_rep (e i)
      exact ⟨x.val, x.property, hx⟩
    · rintro ⟨x, hx, he⟩ ⟨y, hy, he'⟩
      have h : Relation.ReflTransGen r (⟨x, hx⟩ : C.set) ⟨y, hy⟩ := Quotient.exact (he.trans he'.symm)
      have aux {v w : C.set} (h : Relation.ReflTransGen r v w) (hv : q v = e i) :
          ∃ hw : q w = e i, Relation.ReflTransGen
            (fun a b : (D i).set => a.val ≤ b.val ∨ b.val ≤ a.val)
            ⟨v.val, v.property, hv⟩ ⟨w.val, w.property, hw⟩ := by
        induction h with
        | refl => exact ⟨hv, .refl⟩
        | tail _ hab ih =>
          obtain ⟨h₁, h₂⟩ := ih
          exact ⟨(hRel hab).symm.trans h₁, h₂.tail hab⟩
      exact (aux h he).choose_spec
  have hFP (i : Fin n) : ConvexFP k (D i) := by
    apply (finite_fp_iff_pfd _).2
    intro p
    change Module.Finite k ((D i).value k p)
    infer_instance
  let S (i : Fin n) : FPSpread A k := ⟨⟨D i, hD i⟩, hFP i⟩
  let M := C.module k
  let N (i : Fin n) := (S i).toSpread.module k
  have hProj (i : Fin n) := supportArrow (k := k) C (D i) (by
    rintro x y hxy hx ⟨hy, he⟩
    exact ⟨fun _ => ⟨hx, (hRel (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (Or.inl hxy)).trans he⟩,
      fun _ => hy⟩)
  have hInj (i : Fin n) := supportArrow (k := k) (D i) C (by
    rintro x y hxy ⟨hx, he⟩ hy
    exact ⟨fun _ => hx, fun _ => ⟨hy,
      (hRel (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (Or.inl hxy)).symm.trans he⟩⟩)
  choose p hp using hProj
  choose j hj using hInj
  let i : M ⟶ ∐ N := ∑ a, p a ≫ Sigma.ι N a
  let π : ∐ N ⟶ M := Sigma.desc j
  refine ⟨∐ N, i, π, ⟨n, S, ⟨Iso.refl _⟩⟩, ?_⟩
  have heq : i ≫ π = ∑ a, p a ≫ j a := by
    simp [i, π, Preadditive.sum_comp, Category.assoc]
  rw [heq]
  apply NatTrans.ext
  funext x
  let V := (evaluation A (ModuleCat.{0} k)).obj x
  change V.map (∑ a, p a ≫ j a) = V.map (𝟙 M)
  rw [Functor.map_sum, CategoryTheory.Functor.map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change C.value k x at t
  apply Subtype.ext
  have hpoint (a : Fin n) : ((V.map (p a ≫ j a)).hom t : C.value k x).val =
      if x ∈ (D a).set then (t : k) else 0 := by
    change (((j a).app x).hom (((p a).app x).hom t)).val = _
    erw [hj a x, hp a x]
    by_cases hx : x ∈ C.set
    · simp [hx]
    · simp [hx, C.value_coe_eq_zero hx t]
  change (((∑ a, V.map (p a ≫ j a)).hom t : C.value k x).val) = (t : k)
  erw [ModuleCat.hom_sum, LinearMap.sum_apply, Submodule.coe_sum]
  simp_rw [hpoint]
  by_cases hx : x ∈ C.set
  · let a := e.symm (q ⟨x, hx⟩)
    rw [Finset.sum_eq_single a]
    · simp [D, hx, a]
    · intro b _ hb
      have hh : x ∉ (D b).set := by
        rintro ⟨hx', hbx⟩
        exact hb ((e.symm_apply_apply b).symm.trans (congrArg e.symm hbx).symm)
      simp [hh]
    · simp
  · simp [D, hx, C.value_coe_eq_zero hx t]

/-- Lemma 3.8. Contraction along a finite join-preserving floor preserves spread-decomposability. -/
theorem contract_spread {P Q : Type} [Finite P] [Finite Q] [SemilatticeSup P] [SemilatticeSup Q]
    (f : P →o Q) (hf : PreservesSup f) (M : PMod P k) (hM : SpreadDecomposable M) :
    SpreadDecomposable ((contract k f).obj M) := by
  obtain ⟨m, S, ⟨i⟩⟩ := (spreadDecomposable_iff_spreadSum M).mp hM
  let E := contract k f
  have aux (a : Fin m) : SpreadDecomposable (E.obj ((S a).toSpread.module k)) := by
    let C := (S a).toSpread.toConvexSupport
    let A := minima C.set
    let B := covers C.set
    let D := UpDifference (f '' A) (f '' B)
    have hC : C = UpDifference A B := by
      apply convexExt
      exact (lemma2_5 C (S a).presented).2.2
    obtain ⟨j⟩ := lemma3_8 (k := k) f hf A B
    have j' : E.obj (C.module k) ≅ D.module k := by rw [hC]; exact j
    obtain ⟨N, u, v, hN, hv⟩ := finiteConvexDecomposable (k := k) D
    refine ⟨N, j'.hom ≫ u, v ≫ j'.inv, hN, ?_⟩
    rw [Category.assoc, ← Category.assoc u, hv, Category.id_comp, j'.hom_inv_id]
  choose n T j using fun a => (spreadDecomposable_iff_spreadSum _).1 (aux a)
  let I := Σ a, Fin (n a)
  letI : Fintype I := Fintype.ofFinite I
  let d := (Fintype.equivFin I).symm
  let U (x : I) := T x.1 x.2
  let V (x : I) := (U x).toSpread.module k
  refine (spreadDecomposable_iff_spreadSum _).2 ⟨Fintype.card I, U ∘ d, ⟨E.mapIso i ≪≫
    PreservesCoproduct.iso E _ ≪≫ HasColimit.isoOfNatIso
      (Discrete.natIso (F := Discrete.functor (fun a => E.obj ((S a).toSpread.module k)))
        (G := Discrete.functor (fun a => ∐ fun b => (T a b).toSpread.module k))
        (fun a => (j a.as).some)) ≪≫
    sigmaSigmaIso (fun a => Fin (n a)) (fun a b => (T a b).toSpread.module k) ≪≫
    (Sigma.reindex d V).symm⟩⟩

/-- Proposition 3.9. Extension preserves spread approximations on finite grids covered by the image. -/
theorem proposition3_9 [Finite P] [Finite Q] (e : Q ↪o P) (he : Aligned e)
    (hcover : BelowEvery e) : SpreadApproximationPreserving (extend k e) := by
  have ⟨n, T, U, a, b, _, _⟩ := he
  obtain ⟨sP, lP, rP, mP⟩ := gridJoins (show IsGrid P from ⟨n, T, ⟨a⟩⟩)
  obtain ⟨sQ, lQ, rQ, mQ⟩ := gridJoins (show IsGrid Q from ⟨n, U, ⟨b⟩⟩)
  letI : SemilatticeSup P :=
    { toPartialOrder := ‹PartialOrder P›
      sup := sP
      le_sup_left := lP
      le_sup_right := rP
      sup_le := mP }
  letI : SemilatticeSup Q :=
    { toPartialOrder := ‹PartialOrder Q›
      sup := sQ
      le_sup_left := lQ
      le_sup_right := rQ
      sup_le := mQ }
  obtain ⟨f, h, _⟩ := lemma3_1 e (lemma2_7 e he) hcover
  have hf := lemma3_5 e he f h
  obtain ⟨⟨adj⟩, _⟩ := lemma3_4 (k := k) e f h
  intro M N g hg
  refine ⟨extend_spread e he M hg.1, lanFinitePresentation (inclusionFunctor e) N hg.2.1, ?_⟩
  intro R hR u
  obtain ⟨v, hv⟩ := hg.2.2 ((contract k f).obj R) (contract_spread f hf R hR)
    ((adj.homEquiv R N).symm u)
  refine ⟨adj.homEquiv R M v, ?_⟩
  rw [← adj.homEquiv_naturality_right, hv, Equiv.apply_symm_apply]

abbrev upsetInclusion (A : Set P) : A ↪o P where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

abbrev padding (k : Type) [Field k] (A : Set P) : PMod A k ⥤ PMod P k :=
  extend k (upsetInclusion A)

def inclusionInUpperImage (e : Q ↪o P) : Q ↪o upward (Set.range e) where
  toFun q := ⟨e q, ⟨e q, ⟨q, rfl⟩, le_rfl⟩⟩
  inj' := fun {_ _} h => e.injective (congrArg Subtype.val h)
  map_rel_iff' := e.map_rel_iff

private theorem upperGenerated (S : Set P) : IsUpperSet (upward S) := by
  rintro x y hxy ⟨s, hs, hsx⟩
  exact ⟨s, hs, hsx.trans hxy⟩

private theorem alignedUpperFloor [Finite Q] (e : Q ↪o P) (he : Aligned e) :
    ∃ f : upward (Set.range e) →o Q, GaloisConnection (inclusionInUpperImage e) f := by
  obtain ⟨n, T, U, a, b, g, hg⟩ := he
  let G : GridProduct U ↪o GridProduct T :=
    { toFun := fun x i => g i (x i)
      inj' := fun x y h => funext fun i => (g i).injective (congrFun h i)
      map_rel_iff' := ⟨fun h i => (g i).map_rel_iff.mp (h i),
        fun h i => (g i).monotone (h i)⟩ }
  have hG : PreservesSup G := lemma2_7 G ⟨n, T, U, OrderIso.refl _, OrderIso.refl _, g, fun _ _ => rfl⟩
  letI : Finite (GridProduct U) := Finite.of_equiv Q b.toEquiv
  have hRel (q : Q) (p : P) : G (b q) ≤ a p ↔ e q ≤ p := by
    have hEq : G (b q) = a (e q) := funext fun i => (hg q i).symm
    rw [hEq, a.le_iff_le]
  have hFloor (p : upward (Set.range e)) : ∃ q, e q ≤ p.val ∧ ∀ x, e x ≤ p.val → x ≤ q := by
    obtain ⟨_, ⟨q₀, rfl⟩, hq₀⟩ := p.property
    obtain ⟨v, hv, hv'⟩ := finiteGreatestFiber ⟨G, G.monotone⟩ hG (a p.val) ⟨b q₀, (hRel _ _).2 hq₀⟩
    refine ⟨b.symm v, (hRel _ _).1 (by simpa using hv), fun x hx => b.le_iff_le.mp ?_⟩
    simpa using hv' (b x) ((hRel _ _).2 hx)
  choose f hf hmax using hFloor
  exact ⟨⟨f, fun p p' h => hmax p' (f p) ((hf p).trans h)⟩,
    fun q p => ⟨hmax p q, fun h => (e.monotone h).trans (hf p)⟩⟩

private theorem paddingEvaluation (A : Set P) (hA : IsUpperSet A) (p : P) :
    PreservesFiniteLimits (padding k A ⋙ (evaluation P (ModuleCat.{0} k)).obj p) := by
  let F := inclusionFunctor (upsetInclusion A)
  let E := padding k A
  let V := (evaluation P (ModuleCat.{0} k)).obj p
  by_cases hp : p ∈ A
  · let q : A := ⟨p, hp⟩
    let W := (evaluation A (ModuleCat.{0} k)).obj q
    let u : W ⟶ E ⋙ V :=
      { app := fun X => (F.lanUnit.app X).app q
        naturality := fun X Y f => NatTrans.congr_app (F.lanUnit.naturality f) q }
    haveI : IsIso u := (NatTrans.isIso_iff_isIso_app u).mpr fun X => by
      have h := kanAtFloor F X (a := q) (b := p) le_rfl (fun x hx => hx)
      have he : (F.lan.obj X).map (homOfLE (show F.obj q ≤ p from le_rfl)) = 𝟙 _ := by
        exact (F.lan.obj X).map_id p
      rw [he] at h
      exact (congrArg IsIso (Category.comp_id ((F.lanUnit.app X).app q))).mp h
    exact preservesFiniteLimits_of_natIso (asIso u)
  · have hz (X : PMod A k) : IsZero ((E ⋙ V).obj X) := by
      apply kanAtEmpty F X p
      rintro ⟨q, hq⟩
      exact hp (hA hq q.property)
    constructor
    intro J _ _
    constructor
    intro K
    constructor
    intro c hc
    exact ⟨{ lift := fun _ => 0
             fac := fun _ j => (hz (K.obj j)).eq_of_tgt _ _
             uniq := fun _ _ _ => (hz c.pt).eq_of_tgt _ _ }⟩

/-- Lemma 3.11. Padding on an upset is fully faithful, exact, and preserves finite presentations. -/
theorem lemma3_11 (A : Set P) (hA : IsUpperSet A) :
    Nonempty (padding k A).FullyFaithful ∧ PreservesFiniteLimits (padding k A) ∧
    FinitePresentationPreserving (padding k A) ∧
    (∀ (M : PMod A k) (p : P), (∀ hp : p ∈ A, Nonempty (((padding k A).obj M).obj p ≅
      M.obj ⟨p, hp⟩)) ∧ (p ∉ A → IsZero (((padding k A).obj M).obj p))) ∧
    (∀ S : FPSpread A k, ∃ T : FPSpread P k,
      Nonempty ((padding k A).obj (S.toSpread.module k) ≅ T.toSpread.module k)) := by
  let F := inclusionFunctor (upsetInclusion A)
  let E := padding k A
  have hp (p : P) (h : p ∈ A) (X : PMod A k) : IsIso ((F.lanUnit.app X).app ⟨p, h⟩) := by
    have h' := kanAtFloor F X (a := ⟨p, h⟩) (b := p) le_rfl (fun _ hx => hx)
    have he : (F.lan.obj X).map (homOfLE (show F.obj ⟨p, h⟩ ≤ p from le_rfl)) = 𝟙 _ := by
      exact (F.lan.obj X).map_id p
    rw [he] at h'
    exact (congrArg IsIso (Category.comp_id ((F.lanUnit.app X).app ⟨p, h⟩))).mp h'
  have hz (p : P) (h : p ∉ A) (X : PMod A k) : IsZero ((E.obj X).obj p) := by
    apply kanAtEmpty F X p
    rintro ⟨q, hq⟩
    exact h (hA hq q.property)
  refine ⟨extendFullyFaithful _, preservesFiniteLimits_of_evaluation E (paddingEvaluation A hA),
    lanFinitePresentation F, fun X p => ⟨fun h => by
      haveI := hp p h X
      exact ⟨(asIso ((F.lanUnit.app X).app ⟨p, h⟩)).symm⟩, fun h => hz p h X⟩, ?_⟩
  intro S
  let C := S.toSpread.toConvexSupport
  let D : ConvexSupport P :=
    { set := Subtype.val '' C.set
      convex := by
        rintro _ y _ ⟨x, hx, rfl⟩ ⟨z, hz', rfl⟩ hxy hyz
        exact ⟨⟨y, hA hxy x.property⟩, C.convex hx hz' hxy hyz, rfl⟩ }
  have hD (q : A) : q ∈ C.set ↔ q.val ∈ D.set := by
    constructor
    · intro h
      exact ⟨q, h, rfl⟩
    · rintro ⟨r, hr, he⟩
      exact (Subtype.ext he : r = q) ▸ hr
  have hConn : ConnectedSupport D.set := by
    let v (q : C.set) : D.set := ⟨q.val.val, ⟨q.val, q.property, rfl⟩⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := S.connected.1
      exact ⟨(v ⟨x, hx⟩).val, (v ⟨x, hx⟩).property⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩⟩ ⟨_, ⟨y, hy, rfl⟩⟩
      exact Relation.ReflTransGen.lift (p := fun x y : D.set => x.val ≤ y.val ∨ y.val ≤ x.val)
        v (fun _ _ h => h) ⟨x, hx⟩ ⟨y, hy⟩ (S.connected.2 ⟨x, hx⟩ ⟨y, hy⟩)
  let X := C.module k
  let Y := D.module k
  have hV (q : A) : C.value k q = D.value k q.val := by
    simp only [ConvexSupport.value, hD q]
  let a (q : A) : X.obj q ≅ Y.obj (F.obj q) := (LinearEquiv.ofEq _ _ (hV q)).toModuleIso
  let u : X ≅ F ⋙ Y := NatIso.ofComponents a (by
    intro x y g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change C.value k x at t
    apply Subtype.ext
    change ((LinearEquiv.ofEq _ _ (hV y) ((C.map g).hom t)) : k) =
      ((D.map (F.map g)).hom (LinearEquiv.ofEq _ _ (hV x) t) : k)
    rw [LinearEquiv.coe_ofEq_apply, C.map_coe, D.map_coe, LinearEquiv.coe_ofEq_apply]
    change (if y ∈ C.set then (t : k) else 0) = if y.val ∈ D.set then (t : k) else 0
    rw [← hD y])
  let c := (E.obj X).descOfIsLeftKanExtension (F.lanUnit.app X) Y u.hom
  haveI : IsIso c := by
    apply (NatTrans.isIso_iff_isIso_app c).mpr
    intro p
    by_cases h : p ∈ A
    · haveI := hp p h X
      haveI : IsIso ((F.lanUnit.app X).app ⟨p, h⟩ ≫ c.app p) := by
        rw [show (F.lanUnit.app X).app ⟨p, h⟩ ≫ c.app p = u.hom.app ⟨p, h⟩ from
          Functor.descOfIsLeftKanExtension_fac_app _ _ _ _ _]
        infer_instance
      exact IsIso.of_isIso_comp_left ((F.lanUnit.app X).app ⟨p, h⟩) (c.app p)
    · have h' : p ∉ D.set := by rintro ⟨q, _, rfl⟩; exact h q.property
      have hY : IsZero (Y.obj p) := ModuleCat.isZero_iff_subsingleton.mpr
        ⟨fun x y => Subtype.ext ((D.value_coe_eq_zero h' x).trans (D.value_coe_eq_zero h' y).symm)⟩
      let iso := (hz p h X).iso hY
      have he : c.app p = iso.hom := (hz p h X).eq_of_src _ _
      rw [he]
      infer_instance
  let i := asIso c
  exact ⟨⟨⟨D, hConn⟩, fpOfIso i (lanFinitePresentation F X S.presented)⟩, ⟨i⟩⟩

/-- Lemma 3.12. Extension along an aligned inclusion is floor extension followed by padding. -/
theorem lemma3_12 [Finite Q] (e : Q ↪o P) (he : Aligned e) :
    Nonempty (extend k e ≅ extend k (inclusionInUpperImage e) ⋙ padding k (upward (Set.range e))) ∧
    Nonempty (extend k e).FullyFaithful ∧ PreservesFiniteLimits (extend k e) ∧
    FinitePresentationPreserving (extend k e) := by
  let A := upward (Set.range e)
  let E := inclusionInUpperImage e
  have hA : IsUpperSet A := upperGenerated _
  obtain ⟨f, hf⟩ := alignedUpperFloor e he
  have hL := (lemma3_2 (k := k) E f hf).2.2.1
  have hR := (lemma3_11 (k := k) A hA).2.1
  let adj := (inclusionFunctor e).lanAdjunction (ModuleCat.{0} k)
  let adj₁ := (inclusionFunctor E).lanAdjunction (ModuleCat.{0} k)
  let adj₂ := (inclusionFunctor (upsetInclusion A)).lanAdjunction (ModuleCat.{0} k)
  let i : extend k e ≅ extend k E ⋙ padding k A := adj.leftAdjointUniq (adj₁.comp adj₂)
  exact ⟨⟨i⟩, extendFullyFaithful e, preservesFiniteLimits_of_natIso i.symm,
    lanFinitePresentation (inclusionFunctor e)⟩

private theorem counitOnFree (e : Q ↪o P) (I : Type) (g : I → P)
    (hg : ∀ i, g i ∈ Set.range e) :
    IsIso (((inclusionFunctor e).lanAdjunction (ModuleCat.{0} k)).counit.app (free k I g)) := by
  choose g' hg' using hg
  let F := inclusionFunctor e
  have hgg : F.obj ∘ g' = g := funext hg'
  obtain ⟨i⟩ := lanFreeIso (k := k) F I g'
  rw [hgg] at i
  let ff := (extendFullyFaithful (k := k) e).some
  letI : (extend k e).Full := ff.full
  letI : (extend k e).Faithful := ff.faithful
  exact (F.lanAdjunction (ModuleCat k)).isIso_counit_app_of_iso i.symm

private theorem presentationGrades (M : PMod P k) (hM : finitelyPresentedOver M) :
    ∃ S : Set P, S.Finite ∧ ∀ {Q : Type} [PartialOrder Q] (e : Q ↪o P), S ⊆ Set.range e →
      IsIso (((inclusionFunctor e).lanAdjunction (ModuleCat.{0} k)).counit.app M) := by
  obtain ⟨g, r, a, b, f, p, hz, he, hp⟩ := hM
  refine ⟨Set.range a ∪ Set.range b, (Set.finite_range a).union (Set.finite_range b), ?_⟩
  intro Q _ e hS
  let adj := (inclusionFunctor e).lanAdjunction (ModuleCat.{0} k)
  have ha : IsIso (adj.counit.app (free k (Fin g) a)) :=
    counitOnFree e _ a (fun i => hS (Or.inl ⟨i, rfl⟩))
  have hb : IsIso (adj.counit.app (free k (Fin r) b)) :=
    counitOnFree e _ b (fun i => hS (Or.inr ⟨i, rfl⟩))
  let S := ShortComplex.mk f p hz
  letI : Epi S.g := hp
  let c := CokernelCofork.ofπ S.g S.zero
  let K := parallelPair S.f 0
  haveI : IsIso (Functor.whiskerLeft K adj.counit) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro j
    cases j
    · exact hb
    · exact ha
  exact isIso_app_coconePt_of_preservesColimit K adj.counit c he.gIsCokernel

private theorem diagramGrades {I : Type} [Category I] [Finite I] (D : I ⥤ PMod P k)
    (hD : ∀ i, finitelyPresentedOver (D.obj i)) :
    ∃ S : Set P, S.Finite ∧ ∀ {Q : Type} [PartialOrder Q] (e : Q ↪o P), S ⊆ Set.range e →
      IsIso (Functor.whiskerLeft D ((inclusionFunctor e).lanAdjunction (ModuleCat.{0} k)).counit) := by
  choose S hfin hS using fun i => presentationGrades (D.obj i) (hD i)
  refine ⟨⋃ i, S i, Set.finite_iUnion hfin, ?_⟩
  intro Q _ e h
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro i
  exact hS i e ((Set.subset_iUnion S i).trans h)

/-- Lemma 3.13. A finite diagram of finitely presented modules descends to a finite join subposet. -/
theorem lemma3_13 {P : Type} [SemilatticeSup P] {I : Type} [Category I] [Finite I]
    (D : I ⥤ PMod P k) (hD : ∀ i, finitelyPresentedOver (D.obj i)) :
    ∃ (S : Set P) (_ : Finite S), (∀ ⦃x y⦄, x ∈ S → y ∈ S → x ⊔ y ∈ S) ∧
      IsIso (Functor.whiskerLeft D ((inclusionFunctor (upsetInclusion S)).lanAdjunction
        (ModuleCat.{0} k)).counit) := by
  obtain ⟨S, hS, h⟩ := diagramGrades D hD
  refine ⟨supClosure S, hS.supClosure, fun _ _ hx hy => supClosed_supClosure hx hy,
    h (upsetInclusion (supClosure S)) ?_⟩
  intro x hx
  exact ⟨⟨x, subset_supClosure hx⟩, rfl⟩

/-- Lemma 3.13, grid case. The finite controlling inclusion can be chosen aligned. -/
theorem lemma3_13_grid {I : Type} [Category I] [Finite I] (hP : IsGrid P)
    (D : I ⥤ PMod P k) (hD : ∀ i, finitelyPresentedOver (D.obj i)) :
    ∃ (S : Set P) (_ : Finite S), Aligned (upsetInclusion S) ∧
      IsIso (Functor.whiskerLeft D ((inclusionFunctor (upsetInclusion S)).lanAdjunction
        (ModuleCat.{0} k)).counit) := by
  obtain ⟨n, T, ⟨a⟩⟩ := hP
  obtain ⟨G, hG, h⟩ := diagramGrades D hD
  let V (i : Fin n) : Set (T.coordinate i) := (fun p => a p i) '' G
  let S : Set P := {p | ∀ i, a p i ∈ V i}
  let U : GridFactors n := ⟨fun i => V i, fun i => inferInstance⟩
  let b : S ≃o GridProduct U :=
    { toFun := fun p i => ⟨a p.val i, p.property i⟩
      invFun := fun q => ⟨a.symm (fun i => (q i).val), by
        intro i
        simpa only [OrderIso.apply_symm_apply] using (q i).property⟩
      left_inv := fun p => Subtype.ext (a.symm_apply_apply p.val)
      right_inv := by
        intro q
        funext i
        exact Subtype.ext (congrFun (a.apply_symm_apply (fun j => (q j).val)) i)
      map_rel_iff' := a.le_iff_le }
  letI (i : Fin n) : Finite (U.coordinate i) := hG.image (fun p => a p i)
  refine ⟨S, Finite.of_injective b b.injective,
    ⟨n, T, U, a, b, fun i => upsetInclusion (V i), fun _ _ => rfl⟩,
    h (upsetInclusion S) ?_⟩
  intro x hx
  exact ⟨⟨x, fun i => ⟨x, hx, rfl⟩⟩, rfl⟩

/-- Lemma 3.13, product case. For Corollary F one can retain the whole finite second factor. -/
theorem lemma3_13_chain_factor {T G : Type} [LinearOrder T] [PartialOrder G] [Finite G]
    (hG : IsGrid G) (M : PMod (T × G) k) (hM : finitelyPresentedOver M) :
    ∃ (m : ℕ) (e : Fin m × G ↪o T × G) (M' : PMod (Fin m × G) k),
      Aligned e ∧ finitelyPresentedOver M' ∧ Nonempty ((extend k e).obj M' ≅ M) := by
  obtain ⟨S, hS, h⟩ := presentationGrades M hM
  obtain ⟨n, U, ⟨a⟩⟩ := hG
  let A := (hS.image Prod.fst).toFinset
  let m := A.card
  let d : Fin m ↪o T := A.orderEmbOfFin rfl
  let e : Fin m × G ↪o T × G :=
    { toFun := fun p => (d p.1, p.2)
      inj' := fun x y he => Prod.ext (d.injective (congrArg Prod.fst he))
        (congrArg (fun p : T × G => p.2) he)
      map_rel_iff' := and_congr d.map_rel_iff Iff.rfl }
  let V₁ : GridFactors (n + 1) := ⟨Fin.cons T U.coordinate, by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change LinearOrder T
      infer_instance
    · exact U.order j⟩
  let V₂ : GridFactors (n + 1) := ⟨Fin.cons (Fin m) U.coordinate, by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change LinearOrder (Fin m)
      infer_instance
    · exact U.order j⟩
  letI (i : Fin (n + 1)) : LinearOrder (V₁.coordinate i) := V₁.order i
  letI (i : Fin (n + 1)) : LinearOrder (V₂.coordinate i) := V₂.order i
  let c₁ : T × GridProduct U ≃o GridProduct V₁ := Fin.consOrderIso V₁.coordinate
  let c₂ : Fin m × GridProduct U ≃o GridProduct V₂ := Fin.consOrderIso V₂.coordinate
  let a₁ : T × G ≃o GridProduct V₁ := (gridProductCongrRight T a).trans c₁
  let a₂ : Fin m × G ≃o GridProduct V₂ := (gridProductCongrRight (Fin m) a).trans c₂
  let g : ∀ i, V₂.coordinate i ↪o V₁.coordinate i :=
    Fin.cases d (fun i => (OrderIso.refl (U.coordinate i)).toOrderEmbedding)
  have he : Aligned e := ⟨n + 1, V₁, V₂, a₁, a₂, g, fun p i => by
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl⟩
  have hSe : S ⊆ Set.range e := by
    intro p hp
    have ha : p.1 ∈ A := (hS.image Prod.fst).mem_toFinset.mpr ⟨p, hp, rfl⟩
    refine ⟨⟨(A.orderIsoOfFin rfl).symm ⟨p.1, ha⟩, p.2⟩, Prod.ext ?_ rfl⟩
    exact congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply ⟨p.1, ha⟩)
  letI : Category (Fin m × G) := Preorder.smallCategory _
  letI : Category (T × G) := Preorder.smallCategory _
  let adj : extend k e ⊣ restrict k e := (inclusionFunctor e).lanAdjunction (ModuleCat.{0} k)
  haveI : IsIso (adj.counit.app M) := h e hSe
  exact ⟨m, e, (restrict k e).obj M, he, restrictFinitePresentation e M hM, ⟨asIso (adj.counit.app M)⟩⟩

private theorem upperAlignment (e : Q ↪o P) (h : Aligned e) : Aligned (inclusionInUpperImage e) := by
  obtain ⟨n, T, U, a, b, g, hg⟩ := h
  let A := upward (Set.range e)
  let V : GridFactors n := ⟨fun i => upward (Set.range (g i)), fun i => inferInstance⟩
  have hA (p : P) : p ∈ A ↔ ∀ i, a p i ∈ upward (Set.range (g i)) := by
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, hq⟩ i
      exact ⟨g i (b q i), ⟨b q i, rfl⟩, (hg q i).symm ▸ a.monotone hq i⟩
    · intro hp
      choose z hz using fun i => (show ∃ z, g i z ≤ a p i from by
        obtain ⟨_, ⟨z, rfl⟩, h⟩ := hp i
        exact ⟨z, h⟩)
      refine ⟨e (b.symm z), ⟨_, rfl⟩, a.le_iff_le.mp (fun i => ?_)⟩
      rw [hg, OrderIso.apply_symm_apply]
      exact hz i
  let c : A ≃o GridProduct V :=
    { toFun := fun p i => ⟨a p.val i, (hA p.val).1 p.property i⟩
      invFun := fun v => ⟨a.symm (fun i => (v i).val), (hA _).2 (fun i => by
        simpa only [OrderIso.apply_symm_apply] using (v i).property)⟩
      left_inv := fun p => Subtype.ext (a.symm_apply_apply p.val)
      right_inv := fun v => funext fun i => Subtype.ext (congrFun (a.apply_symm_apply (fun j => (v j).val)) i)
      map_rel_iff' := a.le_iff_le }
  let g' (i : Fin n) : U.coordinate i ↪o V.coordinate i :=
    { toFun := fun x => ⟨g i x, ⟨g i x, ⟨x, rfl⟩, le_rfl⟩⟩
      inj' := fun _ _ h => (g i).injective (congrArg Subtype.val h)
      map_rel_iff' := (g i).map_rel_iff }
  exact ⟨n, V, U, c, b, g', fun q i => Subtype.ext (hg q i)⟩

private theorem finitePaddingLift [Finite P] (A : Set P) (hA : IsUpperSet A)
    (T : FPSpread P k) {M N : PMod A k} (f : M ⟶ N) (hf : SpreadApproximation f)
    (u : T.toSpread.module k ⟶ (padding k A).obj N) :
    ∃ v : T.toSpread.module k ⟶ (padding k A).obj M, v ≫ (padding k A).map f = u := by
  let C := T.toSpread.toConvexSupport
  let S := C.set \ upward (C.set \ A)
  have hA' : S ⊆ A := by
    intro p hp
    by_contra h
    exact hp.2 ⟨p, ⟨hp.1, h⟩, le_rfl⟩
  let D : ConvexSupport A :=
    { set := Subtype.val ⁻¹' S
      convex := fun x y z hx hz hxy hyz =>
        ⟨C.convex hx.1 hz.1 hxy hyz, fun ⟨p, hp, hpy⟩ => hz.2 ⟨p, hp, hpy.trans hyz⟩⟩ }
  let F := inclusionFunctor (upsetInclusion A)
  let E := padding k A
  have hE := (lemma3_11 (k := k) A hA).2.2.2.1
  have hkill (p : P) (hp : p ∉ S) : u.app p = 0 := by
    by_cases hC : p ∈ C.set
    · have hh : p ∈ upward (C.set \ A) := by exact not_not.mp (fun h => hp ⟨hC, h⟩)
      obtain ⟨q, ⟨hq, hqA⟩, hqp⟩ := hh
      let j : q ⟶ p := homOfLE hqp
      have hhq : u.app q = 0 := ((hE N q).2 hqA).eq_of_tgt _ _
      haveI : Epi ((C.module k).map j) := (ModuleCat.epi_iff_surjective _).2 (by
        intro t
        refine ⟨⟨t.val, by simp [ConvexSupport.value, hq]⟩, ?_⟩
        apply Subtype.ext
        change ((C.map j).hom ⟨t.val, by simp [ConvexSupport.value, hq]⟩ : k) = t.val
        rw [C.map_coe]
        simp [hC])
      apply (cancel_epi ((C.module k).map j)).mp
      rw [u.naturality j, hhq, zero_comp, comp_zero]
    · exact (ModuleCat.isZero_iff_subsingleton.mpr
        ⟨fun x y => Subtype.ext ((C.value_coe_eq_zero hC x).trans (C.value_coe_eq_zero hC y).symm)⟩).eq_of_src _ _
  let C' : ConvexSupport P :=
    { set := S
      convex := fun x y z hx hz hxy hyz =>
        ⟨C.convex hx.1 hz.1 hxy hyz, fun ⟨p, hp, hpy⟩ => hz.2 ⟨p, hp, hpy.trans hyz⟩⟩ }
  obtain ⟨q, hq⟩ := supportArrow (k := k) C C' (by
    intro x y hxy hx hy
    change y ∈ S at hy
    have hx' : x ∈ S := ⟨hx, fun ⟨p, hp, hpx⟩ => hy.2 ⟨p, hp, hpx.trans hxy⟩⟩
    exact ⟨fun _ => hx', fun _ => hy.1⟩)
  let Y := C'.module k
  have hY0 (p : P) (hp : p ∉ S) : IsZero (Y.obj p) := ModuleCat.isZero_iff_subsingleton.mpr
    ⟨fun a b => Subtype.ext ((C'.value_coe_eq_zero hp a).trans (C'.value_coe_eq_zero hp b).symm)⟩
  have hVC (p : P) : C'.value k p ≤ C.value k p := by
    unfold ConvexSupport.value
    split_ifs with hS hC
    · exact le_rfl
    · exact (hC (show p ∈ S from hS).1).elim
    · exact bot_le
    · exact le_rfl
  let j (p : P) : Y.obj p ⟶ (C.module k).obj p := ModuleCat.ofHom (Submodule.inclusion (hVC p))
  have hqj (p : P) (hp : p ∈ S) : q.app p ≫ j p = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change C.value k p at t
    apply Subtype.ext
    exact (hq p t).trans (if_pos (show p ∈ C'.set from hp))
  have hjq (p : P) (hp : p ∈ S) : j p ≫ q.app p = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change C'.value k p at t
    apply Subtype.ext
    exact (hq p (Submodule.inclusion (hVC p) t)).trans (if_pos (show p ∈ C'.set from hp))
  have hqepi (p : P) : Epi (q.app p) := by
    by_cases hp : p ∈ S
    · constructor
      intro Z a b h
      have e (w : Y.obj p ⟶ Z) : j p ≫ q.app p ≫ w = w := by rw [← Category.assoc, hjq p hp, Category.id_comp]
      exact (e a).symm.trans ((congrArg (fun v => j p ≫ v) h).trans (e b))
    · exact ⟨fun _ _ _ => (hY0 p hp).eq_of_src _ _⟩
  let vApp (p : P) : Y.obj p ⟶ (E.obj N).obj p := j p ≫ u.app p
  have hvApp (p : P) : q.app p ≫ vApp p = u.app p := by
    change q.app p ≫ j p ≫ u.app p = u.app p
    by_cases hp : p ∈ S
    · rw [← Category.assoc, hqj p hp, Category.id_comp]
    · rw [hkill p hp, comp_zero, comp_zero]
  let v : Y ⟶ E.obj N := ⟨vApp, by
    intro x y g
    letI := hqepi x
    change Y.map g ≫ vApp y = vApp x ≫ (E.obj N).map g
    apply (cancel_epi (q.app x)).mp
    change q.app x ≫ Y.map g ≫ vApp y = q.app x ≫ vApp x ≫ (E.obj N).map g
    have eq₁ : (C.module k).map g ≫ q.app y = q.app x ≫ Y.map g := q.naturality g
    have eq₂ : (C.module k).map g ≫ u.app y = u.app x ≫ (E.obj N).map g := u.naturality g
    rw [← Category.assoc, ← eq₁, Category.assoc, hvApp y, eq₂,
      ← Category.assoc, hvApp x]⟩
  have hv : q ≫ v = u := NatTrans.ext (funext hvApp)
  let X := D.module k
  have hVal (x : A) : D.value k x = C'.value k x.val := rfl
  let a (x : A) : X.obj x ≅ Y.obj (F.obj x) := (LinearEquiv.ofEq _ _ (hVal x)).toModuleIso
  let i₀ : X ≅ F ⋙ Y := NatIso.ofComponents a (by
    intro x y g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change D.value k x at t
    apply Subtype.ext
    change ((LinearEquiv.ofEq _ _ (hVal y) ((D.map g).hom t)) : k) =
      ((C'.map (F.map g)).hom (LinearEquiv.ofEq _ _ (hVal x) t) : k)
    rw [LinearEquiv.coe_ofEq_apply, D.map_coe, C'.map_coe, LinearEquiv.coe_ofEq_apply]
    rfl)
  let c := (E.obj X).descOfIsLeftKanExtension (F.lanUnit.app X) Y i₀.hom
  haveI : IsIso c := by
    apply (NatTrans.isIso_iff_isIso_app c).mpr
    intro p
    by_cases hp : p ∈ A
    · let x : A := ⟨p, hp⟩
      have h' := kanAtFloor F X (a := x) (b := p) le_rfl (fun _ hx => hx)
      have he : (F.lan.obj X).map (homOfLE (show F.obj x ≤ p from le_rfl)) = 𝟙 _ :=
        (F.lan.obj X).map_id p
      rw [he] at h'
      haveI := (congrArg IsIso (Category.comp_id ((F.lanUnit.app X).app x))).mp h'
      haveI : IsIso ((F.lanUnit.app X).app x ≫ c.app p) := by
        rw [show (F.lanUnit.app X).app x ≫ c.app p = i₀.hom.app x from
          Functor.descOfIsLeftKanExtension_fac_app _ _ _ _ _]
        infer_instance
      exact IsIso.of_isIso_comp_left ((F.lanUnit.app X).app x) (c.app p)
    · let i := ((hE X p).2 hp).iso (hY0 p (fun h => hp (hA' h)))
      have e : c.app p = i.hom := ((hE X p).2 hp).eq_of_src _ _
      rw [e]
      exact i.isIso_hom
  let i := asIso c
  let ff := (extendFullyFaithful (k := k) (upsetInclusion A)).some
  let ρ := ff.preimage (i.hom ≫ v)
  have hρ : E.map ρ = i.hom ≫ v := ff.map_preimage _
  obtain ⟨σ, hσ⟩ := hf.2.2 _ (finiteConvexDecomposable (k := k) D) ρ
  refine ⟨q ≫ i.inv ≫ E.map σ, ?_⟩
  rw [Category.assoc, Category.assoc, ← E.map_comp, hσ, hρ]
  simpa only [Iso.inv_hom_id_assoc] using hv

private theorem extendCompose {A B C : Type} [PartialOrder A] [PartialOrder B] [PartialOrder C]
    (e : A ↪o B) (j : B ↪o C) : Nonempty (extend k (e.trans j) ≅ extend k e ⋙ extend k j) := by
  let adj := (inclusionFunctor (e.trans j)).lanAdjunction (ModuleCat.{0} k)
  let adj₁ := (inclusionFunctor e).lanAdjunction (ModuleCat.{0} k)
  let adj₂ := (inclusionFunctor j).lanAdjunction (ModuleCat.{0} k)
  exact ⟨adj.leftAdjointUniq (adj₁.comp adj₂)⟩

private theorem finiteAlignedLift [Finite P] [Finite Q] (e : Q ↪o P) (he : Aligned e)
    (T : FPSpread P k) {M N : PMod Q k} (f : M ⟶ N) (hf : SpreadApproximation f)
    (u : T.toSpread.module k ⟶ (extend k e).obj N) :
    ∃ v : T.toSpread.module k ⟶ (extend k e).obj M, v ≫ (extend k e).map f = u := by
  let A := upward (Set.range e)
  let e' := inclusionInUpperImage e
  let E := extend k (upsetInclusion A)
  have hv : BelowEvery e' := by
    rintro ⟨x, y, ⟨q, rfl⟩, hy⟩
    exact ⟨q, hy⟩
  have ha := proposition3_9 (k := k) e' (upperAlignment e he) hv f hf
  obtain ⟨i⟩ := (lemma3_12 (k := k) e he).1
  obtain ⟨v, h⟩ := finitePaddingLift A (upperGenerated _) T ((extend k e').map f) ha (u ≫ i.hom.app N)
  refine ⟨v ≫ i.inv.app M, ?_⟩
  rw [Category.assoc, ← i.inv.naturality f]
  change v ≫ (E.map ((extend k e').map f) ≫ i.inv.app N) = u
  rw [← Category.assoc, h, Category.assoc, i.hom_inv_id_app, Category.comp_id]

private theorem alignedIntermediate [Finite Q] [Nonempty Q] (e : Q ↪o P) (he : Aligned e)
    (G : Set P) (hG : G.Finite) :
    ∃ (H : Set P) (_ : Finite H) (d : Q ↪o H), G ⊆ H ∧ d.trans (upsetInclusion H) = e ∧
      Aligned d ∧ Aligned (upsetInclusion H) := by
  obtain ⟨n, T, U, a, b, g, hg⟩ := he
  let V (i : Fin n) : Set (T.coordinate i) := (fun p => a p i) '' (G ∪ Set.range e)
  let H : Set P := {p | ∀ i, a p i ∈ V i}
  let W : GridFactors n := ⟨fun i => V i, fun i => inferInstance⟩
  have hH (p : P) (hp : p ∈ G ∪ Set.range e) : p ∈ H := fun i => ⟨p, hp, rfl⟩
  let c : H ≃o GridProduct W :=
    { toFun := fun p i => ⟨a p.val i, p.property i⟩
      invFun := fun q => ⟨a.symm (fun i => (q i).val), by
        intro i
        simpa only [OrderIso.apply_symm_apply] using (q i).property⟩
      left_inv := fun p => Subtype.ext (a.symm_apply_apply p.val)
      right_inv := fun q => funext fun i => Subtype.ext (congrFun (a.apply_symm_apply (fun j => (q j).val)) i)
      map_rel_iff' := a.le_iff_le }
  letI (i : Fin n) : Finite (W.coordinate i) := (hG.union (Set.finite_range e)).image (fun p => a p i)
  let d : Q ↪o H :=
    { toFun := fun q => ⟨e q, hH _ (Or.inr ⟨q, rfl⟩)⟩
      inj' := fun _ _ h => e.injective (congrArg Subtype.val h)
      map_rel_iff' := e.map_rel_iff }
  let j (i : Fin n) : U.coordinate i ↪o W.coordinate i :=
    { toFun := fun x => ⟨g i x, by
        let q := b.symm (Function.update (b (Classical.choice ‹Nonempty Q›)) i x)
        exact ⟨e q, Or.inr ⟨q, rfl⟩, by simp [hg, q]⟩⟩
      inj' := fun _ _ h => (g i).injective (congrArg Subtype.val h)
      map_rel_iff' := (g i).map_rel_iff }
  refine ⟨H, Finite.of_injective c c.injective, d, fun p hp => hH p (Or.inl hp), by ext; rfl,
    ⟨n, W, U, c, b, j, fun q i => Subtype.ext (hg q i)⟩,
    ⟨n, T, W, a, c, fun _ => upsetInclusion _, fun _ _ => rfl⟩⟩

/-- Proposition B. Finite aligned extension is exact, fully faithful, and preserves spread approximations. -/
theorem propositionB [Finite Q] (e : Q ↪o P) (he : Aligned e) :
    Nonempty (extend k e ⊣ restrict k e) ∧ Nonempty (extend k e).FullyFaithful ∧
    PreservesFiniteLimits (extend k e) ∧ FinitePresentationPreserving (extend k e) ∧
    FinitePresentationPreserving (restrict k e) ∧ SpreadApproximationPreserving (extend k e) := by
  let E := extend k e
  obtain ⟨_, hff, hlim, hfp⟩ := lemma3_12 (k := k) e he
  refine ⟨⟨(inclusionFunctor e).lanAdjunction (ModuleCat.{0} k)⟩, hff, hlim, hfp,
    restrictFinitePresentation e, ?_⟩
  intro M N f hf
  refine ⟨extend_spread _ he _ hf.1, hfp _ hf.2.1, ?_⟩
  have aux (T : FPSpread P k) (g : T.toSpread.module k ⟶ E.obj N) :
      ∃ v : T.toSpread.module k ⟶ E.obj M, v ≫ E.map f = g := by
    cases isEmpty_or_nonempty Q with
    | inl hQ =>
      refine ⟨0, NatTrans.ext (funext fun p => ?_)⟩
      exact (kanAtEmpty (inclusionFunctor e) N p (fun z => hQ.false z.choose)).eq_of_tgt _ _
    | inr hQ =>
      let C := T.toSpread.toConvexSupport
      let A := minima C.set
      let B := covers C.set
      have hC := lemma2_5 C T.presented
      obtain ⟨H, hH, d, hAB, hd, hAl, hAl'⟩ := alignedIntermediate e he (A ∪ B) (hC.1.union hC.2.1)
      letI : Finite H := hH
      let j := upsetInclusion H
      obtain ⟨sP, lP, rP, mP⟩ := gridJoins (show IsGrid P from by
        obtain ⟨n, V, _, a, _, _, _⟩ := he; exact ⟨n, V, ⟨a⟩⟩)
      obtain ⟨sH, lH, rH, mH⟩ := gridJoins (show IsGrid H from by
        obtain ⟨n, _, V, _, a, _, _⟩ := hAl'; exact ⟨n, V, ⟨a⟩⟩)
      letI : SemilatticeSup P :=
        { toPartialOrder := ‹PartialOrder P›
          sup := sP
          le_sup_left := lP
          le_sup_right := rP
          sup_le := mP }
      letI : SemilatticeSup H :=
        { toPartialOrder := inferInstance
          sup := sH
          le_sup_left := lH
          le_sup_right := rH
          sup_le := mH }
      let A' := j ⁻¹' A
      let B' := j ⁻¹' B
      let D := UpDifference A' B'
      have hA' : j '' A' = A := by
        ext p
        exact ⟨fun ⟨x, hx, he⟩ => he ▸ hx, fun hp => ⟨⟨p, hAB (Or.inl hp)⟩, hp, rfl⟩⟩
      have hB' : j '' B' = B := by
        ext p
        exact ⟨fun ⟨x, hx, he⟩ => he ▸ hx, fun hp => ⟨⟨p, hAB (Or.inr hp)⟩, hp, rfl⟩⟩
      obtain ⟨s⟩ := lemma3_3 (k := k) j (lemma2_7 j hAl') A' B'
      have hEq : C = UpDifference (j '' A') (j '' B') := by
        apply convexExt
        rw [hA', hB']
        exact hC.2.2
      let i : (extend k j).obj (D.module k) ≅ C.module k := s ≪≫ eqToIso (congrArg (fun X => X.module k) hEq.symm)
      obtain ⟨c⟩ : Nonempty (E ≅ extend k d ⋙ extend k j) := by
        change Nonempty (extend k e ≅ extend k d ⋙ extend k j)
        rw [← hd]
        exact extendCompose d j
      let K := extend k j
      let L := extend k d
      let ff := (extendFullyFaithful (k := k) j).some
      let a := ff.preimage (i.hom ≫ g ≫ c.hom.app N)
      have ha : K.map a = i.hom ≫ g ≫ c.hom.app N := ff.map_preimage _
      obtain ⟨m, S, ⟨r⟩⟩ := (spreadDecomposable_iff_spreadSum _).1 (finiteConvexDecomposable (k := k) D)
      let X (x : Fin m) := (S x).toSpread.module k
      choose w hw using fun x => finiteAlignedLift d hAl (S x) f hf (Sigma.ι X x ≫ r.inv ≫ a)
      let b := r.hom ≫ Sigma.desc w
      have hb : b ≫ L.map f = a := by
        apply (cancel_epi r.inv).mp
        simp only [b, Category.assoc, Iso.inv_hom_id_assoc]
        apply Sigma.hom_ext
        intro x
        rw [Sigma.ι_comp_desc_assoc, hw]
      refine ⟨i.inv ≫ K.map b ≫ c.inv.app M, ?_⟩
      rw [Category.assoc, Category.assoc, ← c.inv.naturality f]
      change i.inv ≫ K.map b ≫ K.map (L.map f) ≫ c.inv.app N = g
      rw [← Category.assoc (K.map b), ← K.map_comp, hb, ha]
      simp
  intro T hT g
  obtain ⟨m, S, ⟨r⟩⟩ := (spreadDecomposable_iff_spreadSum T).1 hT
  let X (x : Fin m) := (S x).toSpread.module k
  choose w hw using fun x => aux (S x) (Sigma.ι X x ≫ r.inv ≫ g)
  refine ⟨r.hom ≫ Sigma.desc w, ?_⟩
  apply (cancel_epi r.inv).mp
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  apply Sigma.hom_ext
  intro x
  rw [Sigma.ι_comp_desc_assoc, hw]

private theorem finiteSpreadApproximation {A : Type} [PartialOrder A] [Finite A]
    (M : PMod A k) (hM : finitelyPresentedOver M) :
    ∃ (N : PMod A k) (f : N ⟶ M), SpreadApproximation f := by
  obtain ⟨X, ⟨i⟩⟩ := (finiteRepresentation_ambient (P := A) (k := k)).2.2.2 M |>.1 hM
  obtain ⟨B, _, _, hB, _⟩ := finiteSpread_class (P := A) (k := k)
  obtain ⟨Y, f, hf, _⟩ := corollary2_19 B.generator X B.finiteHom
  have ha := (finiteSpread_approximation_dim B hB).1 Y X f |>.1 hf
  refine ⟨_, (toAmbient A k).map f ≫ i.hom, ha.1, hM, ?_⟩
  intro R hR g
  obtain ⟨v, hv⟩ := ha.2.2 R hR (g ≫ i.inv)
  exact ⟨v, by rw [← Category.assoc, hv, Category.assoc, i.inv_hom_id, Category.comp_id]⟩

private theorem decomposableProjective {A : Type} [PartialOrder A] {M : PMod A k}
    (hM : finitelyPresentedOver M) (h : SpreadDecomposable M) : (spreadExact A k).Projective M := by
  obtain ⟨n, D, ⟨e⟩⟩ := (spreadDecomposable_iff_spreadSum M).1 h
  refine ⟨hM, ?_⟩
  intro S hS g
  let N (a : Fin n) := (D a).toSpread.module k
  choose v hv using fun a => hS.2.2.2.2 (D a) (Sigma.ι N a ≫ e.inv ≫ g)
  refine ⟨e.hom ≫ Sigma.desc v, ?_⟩
  apply (cancel_epi e.inv).mp
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  apply Sigma.hom_ext
  intro a
  rw [Sigma.ι_desc_assoc, hv]

private theorem projectiveOfApproximation {A : Type} [SemilatticeSup A] {M : PMod A k}
    (hM : (spreadExact A k).Projective M)
    (h : ∃ (N : PMod A k) (f : N ⟶ M), SpreadApproximation f) :
    SpreadDecomposable M := by
  obtain ⟨N, f, hf⟩ := h
  obtain ⟨K, i, z, hex⟩ := ((spreadApproximation_iff_deflates f).1 hf).2
  obtain ⟨s, hs⟩ := hM.2 (ShortComplex.mk i f z) hex (𝟙 M)
  obtain ⟨D, u, v, hD, huv⟩ := hf.1
  exact ⟨D, s ≫ u, v ≫ f, hD, by rw [Category.assoc, ← Category.assoc u, huv, Category.id_comp]; exact hs⟩

/-- Proposition B and Lemma 2.16. Aligned extension preserves spread resolutions and their length bounds. -/
theorem extend_spread_resolution [Finite Q] (e : Q ↪o P) (he : Aligned e)
    {M : PMod Q k} (R : FiniteRelativeResolution (spreadExact Q k) M) (d : ℕ) (hd : R.LengthLE d) :
    ∃ (R' : FiniteRelativeResolution (spreadExact P k) ((extend k e).obj M))
      (t : ∀ j, (extend k e).obj (R.term j) ≅ R'.term j)
      (s : ∀ j, (extend k e).obj (R.syzygy j) ≅ R'.syzygy j),
      R'.LengthLE d ∧ (R.Minimal → R'.Minimal) ∧
      (s 0).hom ≫ R'.start.hom = (extend k e).map R.start.hom ∧
      (∀ j, (s (j + 1)).hom ≫ R'.inclusion j = (extend k e).map (R.inclusion j) ≫ (t j).hom) ∧
      (∀ j, (t j).hom ≫ R'.quotient j = (extend k e).map (R.quotient j) ≫ (s j).hom) := by
  have ⟨n, T, U, a, b, _, _⟩ := he
  obtain ⟨sP, lP, rP, mP⟩ := gridJoins (show IsGrid P from ⟨n, T, ⟨a⟩⟩)
  obtain ⟨sQ, lQ, rQ, mQ⟩ := gridJoins (show IsGrid Q from ⟨n, U, ⟨b⟩⟩)
  letI : SemilatticeSup P :=
    { toPartialOrder := ‹PartialOrder P›
      sup := sP
      le_sup_left := lP
      le_sup_right := rP
      sup_le := mP }
  letI : SemilatticeSup Q :=
    { toPartialOrder := ‹PartialOrder Q›
      sup := sQ
      le_sup_left := lQ
      le_sup_right := rQ
      sup_le := mQ }
  let E := extend k e
  obtain ⟨_, ⟨ff⟩, hL, hFP, _, hA⟩ := propositionB (k := k) e he
  letI : PreservesFiniteLimits E := hL
  letI : E.IsLeftAdjoint := ⟨_, ⟨(inclusionFunctor e).lanAdjunction (ModuleCat.{0} k)⟩⟩
  let S (j : ℕ) := ShortComplex.mk (R.inclusion j) (R.quotient j) (R.zero j)
  have hS (j : ℕ) : spreadExact Q k (S j) := R.exact j
  have hshort (j : ℕ) : ((S j).map E).ShortExact := (hS j).2.2.2.1.map_of_exact E
  have hproj (j : ℕ) : SpreadDecomposable (R.term j) :=
    projectiveOfApproximation (R.projective j) (finiteSpreadApproximation _ (R.projective j).1)
  have hApp (j : ℕ) : SpreadApproximation (E.map (R.quotient j)) := hA (R.quotient j)
    ((spreadApproximation_iff_deflates _).2 ⟨hproj j, _, _, _, R.exact j⟩)
  have hExact (j : ℕ) : spreadExact P k ((S j).map E) := by
    refine ⟨hFP _ (hS j).1, hFP _ (hS j).2.1, hFP _ (hS j).2.2.1, hshort j, ?_⟩
    intro D g
    refine (hApp j).2.2 _ ?_ g
    exact (spreadDecomposable_iff_spreadSum _).2
      ⟨1, fun _ => D, ⟨(coproductUniqueIso (fun _ : Fin 1 => D.toSpread.module k)).symm⟩⟩
  let R' : FiniteRelativeResolution (spreadExact P k) (E.obj M) :=
    { term := fun j => E.obj (R.term j)
      syzygy := fun j => E.obj (R.syzygy j)
      start := E.mapIso R.start
      inclusion := fun j => ((S j).map E).f
      quotient := fun j => ((S j).map E).g
      zero := fun j => ((S j).map E).zero
      exact := hExact
      projective := fun j => decomposableProjective (hFP _ (R.projective j).1) (hApp j).1 }
  refine ⟨R', fun _ => Iso.refl _, fun _ => Iso.refl _, fun j hj => E.map_isZero (hd j hj),
    ?_, by simp [R', E], fun j => by simp [R', S, E], fun j => by simp [R', S, E]⟩
  intro hm j
  refine ⟨R'.projective j, ((spreadApproximation_iff_deflates _).1 (hApp j)).2, ?_⟩
  intro g hg
  let u := ff.preimage g
  have hu : E.map u = g := ff.map_preimage g
  have hf : u ≫ R.quotient j = R.quotient j := by
    apply ff.map_injective
    rw [E.map_comp, hu]
    exact hg
  haveI : IsIso u := (hm j).2.2 u hf
  rw [← hu]
  infer_instance

private theorem fpSpreadSumGrid (hP : IsGrid P) {M : PMod P k} (hM : SpreadSum M) :
    finitelyPresentedOver M := by
  obtain ⟨n, T, ⟨i⟩⟩ := hM
  let N (a : Fin n) := (T a).toSpread.module k
  let D := Discrete.functor N
  obtain ⟨S, hS, _, hIso⟩ := lemma3_13_grid hP D (fun a => (T a.as).presented)
  letI : Finite S := hS
  let e := upsetInclusion S
  let E := extend k e
  let R := restrict k e
  let c := ((inclusionFunctor e).lanAdjunction (ModuleCat.{0} k)).counit
  haveI := hIso
  have h (a : Fin n) : IsIso (c.app (N a)) := by
    exact NatIso.isIso_app_of_isIso (Functor.whiskerLeft D c) (Discrete.mk a)
  let H := toAmbient S k
  have hH := finiteRepresentation_ambient (P := S) (k := k)
  haveI : PreservesFiniteColimits H := hH.2.2.1
  have aux (a : Fin n) := (hH.2.2.2 (R.obj (N a))).1
    (restrictFinitePresentation e (N a) (T a).presented)
  choose X iX using aux
  let u : E.obj (∐ (fun a => H.obj (X a))) ≅ ∐ N := PreservesCoproduct.iso E _ ≪≫
    HasColimit.isoOfNatIso (Discrete.natIso
      (F := Discrete.functor (fun a => E.obj (H.obj (X a)))) (G := D) (fun a => by
        letI := h a.as
        exact E.mapIso (iX a.as).some ≪≫ asIso (c.app (N a.as))))
  have fp : finitelyPresentedOver (H.obj (∐ X)) := (hH.2.2.2 _).2 ⟨∐ X, ⟨Iso.refl _⟩⟩
  exact fpOfIso (E.mapIso (PreservesCoproduct.iso H X) ≪≫ u ≪≫ i.symm)
    (lanFinitePresentation (inclusionFunctor e) _ fp)

/-- Theorem A. On a grid, the spread projectives are exactly the spread-decomposables, with finite resolutions. -/
theorem theoremA (hP : IsGrid P) :
    IsExactStructure (spreadExact P k) ∧ (∀ M : PMod P k,
      (spreadExact P k).Projective M ↔ SpreadDecomposable M) ∧
    (∀ M : PMod P k, finitelyPresentedOver M →
      ∃ (d : ℕ) (R : FiniteRelativeResolution (spreadExact P k) M), R.LengthLE d) := by
  obtain ⟨sP, lP, rP, mP⟩ := gridJoins hP
  letI : SemilatticeSup P :=
    { toPartialOrder := ‹PartialOrder P›
      sup := sP
      le_sup_left := lP
      le_sup_right := rP
      sup_le := mP }
  have hDesc (M : PMod P k) (hM : finitelyPresentedOver M) :
      ∃ (S : Set P) (_ : Finite S) (L : PMod S k) (e : (extend k (upsetInclusion S)).obj L ≅ M),
        Aligned (upsetInclusion S) ∧ finitelyPresentedOver L := by
    let D := (Functor.const (Discrete (Fin 1))).obj M
    obtain ⟨S, hS, hE, hI⟩ := lemma3_13_grid hP D (fun _ => hM)
    letI : Finite S := hS
    let e := upsetInclusion S
    let c := ((inclusionFunctor e).lanAdjunction (ModuleCat.{0} k)).counit
    haveI := hI
    have h := NatIso.isIso_app_of_isIso (Functor.whiskerLeft D c) (Discrete.mk (0 : Fin 1))
    haveI : IsIso (c.app M) := h
    exact ⟨S, hS, (restrict k e).obj M, asIso (c.app M), hE, restrictFinitePresentation e M hM⟩
  have hRes (M : PMod P k) (hM : finitelyPresentedOver M) :
      ∃ (d : ℕ) (R : FiniteRelativeResolution (spreadExact P k) M), R.LengthLE d := by
    obtain ⟨S, hS, L, i, hE, hL⟩ := hDesc M hM
    letI : Finite S := hS
    obtain ⟨d, R, hd⟩ := finite_spread_resolution L hL
    obtain ⟨R', _, _, hd', _⟩ := extend_spread_resolution (upsetInclusion S) hE R d hd
    exact ⟨d, { R' with start := R'.start ≪≫ i }, hd'⟩
  exact ⟨spreadExact_isExact, fun M => ⟨fun hM => by
    obtain ⟨S, hS, L, i, he, hL⟩ := hDesc M hM.1
    letI : Finite S := hS
    obtain ⟨N, f, hf⟩ := finiteSpreadApproximation L hL
    let E := extend k (upsetInclusion S)
    have ha := (propositionB (k := k) (upsetInclusion S) he).2.2.2.2.2 f hf
    apply projectiveOfApproximation hM
    refine ⟨_, E.map f ≫ i.hom, ha.1, hM.1, ?_⟩
    intro T hT g
    obtain ⟨v, hv⟩ := ha.2.2 T hT (g ≫ i.inv)
    exact ⟨v, by rw [← Category.assoc, hv, Category.assoc, i.inv_hom_id, Category.comp_id]⟩,
    fun hM => decomposableProjective
      (fpSpreadSumGrid hP ((spreadDecomposable_iff_spreadSum M).1 hM)) hM⟩, hRes⟩

end P2506_01828
