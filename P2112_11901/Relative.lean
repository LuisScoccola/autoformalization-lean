import P2112_11901.Intervals
import P2112_11901.Schanuel

open CategoryTheory CategoryTheory.Limits
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

abbrev PMShort (n : ℕ) (k : Type) [Field k] := ShortComplex (PM n k)

def PMShort.finitelyPresented (S : PMShort n k) : Prop :=
  FinitelyPresented S.X₁ ∧ FinitelyPresented S.X₂ ∧ FinitelyPresented S.X₃

/-- Section 8.3, p. 21. The class used in the source's description of an exact structure. -/
structure RelativeStructure (n : ℕ) (k : Type) [Field k] where
  exact : PMShort n k → Prop
  shortExact : ∀ S, exact S → S.finitelyPresented ∧ S.ShortExact
  split : ∀ S : PMShort n k, S.finitelyPresented → S.ShortExact → IsSplitEpi S.g → exact S
  iso : ∀ {S T : PMShort n k}, (S ≅ T) → exact S → exact T
  pullback : ∀ {S T : PMShort n k} (f : S ⟶ T), T.finitelyPresented → S.finitelyPresented →
    IsIso f.τ₁ → IsPullback S.g f.τ₂ f.τ₃ T.g → exact T → exact S
  pushout : ∀ {S T : PMShort n k} (f : S ⟶ T), S.finitelyPresented → T.finitelyPresented →
    IsIso f.τ₃ → IsPushout S.f f.τ₁ f.τ₂ T.f → exact S → exact T

theorem shiftMap_comp_eq_zero (a : Grade n) {X Y Z : PM n k}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : f ≫ g = 0) : shiftMap a f ≫ shiftMap a g = 0 := by
  apply NatTrans.ext
  first | funext r | intro r
  exact congrArg (fun q : X ⟶ Z => q.app (r + a)) h

def PMShort.shift (a : Grade n) (S : PMShort n k) : PMShort n k :=
  ShortComplex.mk (shiftMap a S.f) (shiftMap a S.g) (shiftMap_comp_eq_zero a S.f S.g S.zero)

def RelativeStructure.ShiftExact (E : RelativeStructure n k) : Prop :=
  ∀ (ε : ℝ≥0) S, E.exact S → E.exact (S.shift (diagonal n ε))

def RelativeStructure.Projective (E : RelativeStructure n k) (P : PM n k) : Prop :=
  FinitelyPresented P ∧
  ∀ S, E.exact S → ∀ f : P ⟶ S.X₃, ∃ g : P ⟶ S.X₂, g ≫ S.g = f

private theorem relShift_isEquiv (a : Grade n) :
    ((Functor.whiskeringLeft (Grade n) (Grade n) (ModuleCat k)).obj (translate a)).IsEquivalence :=
  let e : Grade n ≃o Grade n :=
    { toFun := fun r => r + -a
      invFun := fun r => r + a
      left_inv := fun r => by change r + -a + a = r; rw [add_assoc, neg_add_cancel, add_zero]
      right_inv := fun r => by change r + a + -a = r; rw [add_assoc, add_neg_cancel, add_zero]
      map_rel_iff' := fun {r s} => add_le_add_iff_right (-a) }
  (e.equivalence.congrLeft (E := ModuleCat k)).isEquivalence_functor

private theorem relShiftFreeIso (a : Grade n) {I : Type} (g : I → Grade n) :
    Nonempty (P2410_22242.free k I (fun i => g i - a) ≅ shift a (P2410_22242.free k I g)) := by
  let h (r : Grade n) : {i | g i - a ≤ r} = {i | g i ≤ r + a} :=
    Set.ext fun i => show g i - a ≤ r ↔ g i ≤ r + a from sub_le_iff_le_add
  refine ⟨NatIso.ofComponents (fun r => ?_) ?_⟩
  · let A := Finsupp.supported k k {i | g i - a ≤ r}
    let B := Finsupp.supported k k {i | g i ≤ r + a}
    have he : A = B := congrArg (Finsupp.supported k k) (h r)
    refine ⟨ModuleCat.ofHom (Submodule.inclusion he.le),
      ModuleCat.ofHom (Submodule.inclusion he.ge), ?_, ?_⟩ <;> ext x <;> rfl
  · intro r s f
    ext x
    rfl

private theorem relFP_shift (a : Grade n) {M : PM n k} (h : FinitelyPresented M) :
    FinitelyPresented (shift a M) := by
  obtain ⟨P⟩ := h
  obtain ⟨e⟩ := relShiftFreeIso (k := k) a P.genGrade
  obtain ⟨f⟩ := relShiftFreeIso (k := k) a P.relGrade
  refine ⟨⟨P.generators, P.relations, _, _, f.hom ≫ shiftMap a P.relation ≫ e.inv,
    e.hom ≫ shiftMap a P.quotient, ?_, ?_⟩⟩
  · intro r
    exact (P.surjective (r + a)).comp ((ConcreteCategory.isIso_iff_bijective (e.hom.app r)).mp inferInstance).2
  · intro r
    let u : _ →ₗ[k] (P2410_22242.free k (Fin P.relations) P.relGrade).obj (r + a) := (f.hom.app r).hom
    let v : _ →ₗ[k] (P2410_22242.free k (Fin P.generators) P.genGrade).obj (r + a) := (e.hom.app r).hom
    let w : (P2410_22242.free k (Fin P.generators) P.genGrade).obj (r + a) →ₗ[k] _ := (e.inv.app r).hom
    have hu : Function.Surjective u := ((ConcreteCategory.isIso_iff_bijective (f.hom.app r)).mp inferInstance).2
    have hv : Function.Injective v := ((ConcreteCategory.isIso_iff_bijective (e.hom.app r)).mp inferInstance).1
    have hw (x : _) : v (w x) = x := P2410_22242.comp_eq_apply e.inv_hom_id r x
    ext x
    constructor
    · rintro ⟨y, hy⟩
      have hy' : w ((P.relation.app (r + a)).hom (u y)) = x := hy
      have hmem : v x ∈ LinearMap.range (P.relation.app (r + a)).hom :=
        ⟨u y, by rw [← hy', hw]⟩
      rw [P.exact (r + a)] at hmem
      exact hmem
    · intro hx
      have hm : v x ∈ LinearMap.ker (P.quotient.app (r + a)).hom := hx
      rw [← P.exact (r + a)] at hm
      obtain ⟨y, hy⟩ := hm
      obtain ⟨z, hz⟩ := hu y
      refine ⟨z, hv ?_⟩
      change v (w ((P.relation.app (r + a)).hom (u z))) = v x
      rw [hw, hz, hy]

private theorem relFP_iso {M N : PM n k} (e : M ≅ N) (h : FinitelyPresented M) :
    FinitelyPresented N := by
  obtain ⟨P⟩ := h
  refine ⟨⟨P.generators, P.relations, P.genGrade, P.relGrade, P.relation,
    P.quotient ≫ e.hom, ?_, ?_⟩⟩
  · intro r
    exact ((ConcreteCategory.isIso_iff_bijective (e.hom.app r)).mp inferInstance).2.comp (P.surjective r)
  · intro r
    rw [P.exact r]
    have hi := ((ConcreteCategory.isIso_iff_bijective (e.hom.app r)).mp inferInstance).1
    ext x
    change _ = 0 ↔ (e.hom.app r).hom ((P.quotient.app r).hom x) = 0
    rw [← map_zero (e.hom.app r).hom, hi.eq_iff]

private theorem relWhiskerIso {U V : Grade n ⥤ Grade n} (e : U ≅ V) :
    Nonempty ((Functor.whiskeringLeft _ _ (ModuleCat k)).obj U ≅
      (Functor.whiskeringLeft _ _ (ModuleCat k)).obj V) :=
  ⟨(Functor.whiskeringLeft _ _ _).mapIso e⟩

private theorem relShiftAddIso (a b : Grade n) (M : PM n k) :
    Nonempty (shift b (shift a M) ≅ shift (b + a) M) := by
  let e : translate b ⋙ translate a ≅ translate (b + a) :=
    NatIso.ofComponents (fun r => eqToIso (add_assoc r b a)) (fun _ => Subsingleton.elim _ _)
  exact ⟨Functor.isoWhiskerRight e M⟩

private theorem relShiftZeroIso (M : PM n k) : Nonempty (shift 0 M ≅ M) := by
  let e : translate (0 : Grade n) ≅ 𝟭 (Grade n) :=
    NatIso.ofComponents (fun r => eqToIso (add_zero r)) (fun _ => Subsingleton.elim _ _)
  exact ⟨Functor.isoWhiskerRight e M⟩

private theorem relShortShiftAddIso (a b : Grade n) (S : PMShort n k) :
    Nonempty ((S.shift a).shift b ≅ S.shift (b + a)) := by
  let e : translate b ⋙ translate a ≅ translate (b + a) :=
    NatIso.ofComponents (fun r => eqToIso (add_assoc r b a)) (fun _ => Subsingleton.elim _ _)
  obtain ⟨f⟩ := relWhiskerIso (k := k) e
  exact ⟨S.mapNatIso f⟩

private theorem relShortShiftCancelIso (a : Grade n) (S : PMShort n k) :
    Nonempty ((S.shift a).shift (-a) ≅ S) := by
  obtain ⟨h⟩ := relShortShiftAddIso a (-a) S
  let e : translate (0 : Grade n) ≅ 𝟭 (Grade n) :=
    NatIso.ofComponents (fun r => eqToIso (add_zero r)) (fun _ => Subsingleton.elim _ _)
  obtain ⟨f⟩ := relWhiskerIso (k := k) e
  have h₀ : S.shift (-a + a) = S.shift 0 := by rw [neg_add_cancel]
  exact ⟨h ≪≫ eqToIso h₀ ≪≫ S.mapNatIso f⟩

private theorem relShortFP_shift (a : Grade n) {S : PMShort n k} (h : S.finitelyPresented) :
    (S.shift a).finitelyPresented :=
  ⟨relFP_shift a h.1, relFP_shift a h.2.1, relFP_shift a h.2.2⟩

private theorem relShortFP_iso {S T : PMShort n k} (e : S ≅ T) (h : S.finitelyPresented) :
    T.finitelyPresented :=
  ⟨relFP_iso (ShortComplex.π₁.mapIso e) h.1, relFP_iso (ShortComplex.π₂.mapIso e) h.2.1,
    relFP_iso (ShortComplex.π₃.mapIso e) h.2.2⟩

/-- Theorem 8.4, p. 21. Transport admissibility along the shift equivalence before
applying the induction. Positive-shift exactness makes the transported class a subclass. -/
theorem relative_shift_structure (E : RelativeStructure n k) (hE : E.ShiftExact) (ε : ℝ≥0) :
    ∃ F : RelativeStructure n k, F.ShiftExact ∧
      (∀ S, F.exact S ↔ E.exact (S.shift (-diagonal n ε))) ∧
      (∀ S, F.exact S → E.exact S) := by
  let a := diagonal n ε
  let U : PM n k ⥤ PM n k := (Functor.whiskeringLeft _ _ _).obj (translate a)
  let V : PM n k ⥤ PM n k := (Functor.whiskeringLeft _ _ _).obj (translate (-a))
  let _ : U.IsEquivalence := relShift_isEquiv a
  let _ : V.IsEquivalence := relShift_isEquiv (-a)
  let F : RelativeStructure n k :=
    { exact := fun S => E.exact (S.shift (-a))
      shortExact := fun S h => by
        obtain ⟨hf, hs⟩ := E.shortExact _ h
        obtain ⟨e⟩ : Nonempty ((S.shift (-a)).shift a ≅ S) := by
          simpa only [neg_neg] using relShortShiftCancelIso (-a) S
        exact ⟨relShortFP_iso e (relShortFP_shift a hf),
          ShortComplex.shortExact_of_iso e (hs.map_of_exact U)⟩
      split := fun S hf hs hh => by
        let _ := hh
        exact E.split _ (relShortFP_shift (-a) hf) (hs.map_of_exact V)
          (show IsSplitEpi (V.map S.g) from inferInstance)
      iso := fun e h => E.iso (V.mapShortComplex.mapIso e) h
      pullback := fun f ht hf hi hp he => by
        let _ := hi
        exact E.pullback (V.mapShortComplex.map f) (relShortFP_shift (-a) ht)
          (relShortFP_shift (-a) hf) (show IsIso (V.map f.τ₁) from inferInstance) (hp.map V) he
      pushout := fun f hf ht hi hp he => by
        let _ := hi
        exact E.pushout (V.mapShortComplex.map f) (relShortFP_shift (-a) hf)
          (relShortFP_shift (-a) ht) (show IsIso (V.map f.τ₃) from inferInstance) (hp.map V) he }
  refine ⟨F, ?_, fun _ => Iff.rfl, ?_⟩
  · intro δ S h
    let b := diagonal n δ
    obtain ⟨e⟩ := relShortShiftAddIso (-a) b S
    obtain ⟨f⟩ := relShortShiftAddIso b (-a) S
    exact E.iso (e ≪≫ eqToIso (by rw [add_comm b (-a)]) ≪≫ f.symm) (hE δ _ h)
  · intro S h
    obtain ⟨e⟩ : Nonempty ((S.shift (-a)).shift a ≅ S) := by
      simpa only [neg_neg] using relShortShiftCancelIso (-a) S
    exact E.iso e (hE ε _ h)

/-- Section 8.3, p. 21. Successive admissible short exact sequences splice to a resolution. -/
structure RelativeResolution (E : RelativeStructure n k) (M : PM n k) where
  syzygy : ℕ → PM n k
  term : ℕ → PM n k
  start : syzygy 0 ≅ M
  inclusion : ∀ j, syzygy (j + 1) ⟶ term j
  quotient : ∀ j, term j ⟶ syzygy j
  zero : ∀ j, inclusion j ≫ quotient j = 0
  exact : ∀ j, E.exact (ShortComplex.mk (inclusion j) (quotient j) (zero j))
  projective : ∀ j, E.Projective (term j)

def RelativeResolution.augmentation {E : RelativeStructure n k} {M : PM n k}
    (P : RelativeResolution E M) : P.term 0 ⟶ M := P.quotient 0 ≫ P.start.hom

def RelativeResolution.differential {E : RelativeStructure n k} {M : PM n k}
    (P : RelativeResolution E M) (i : ℕ) : P.term (i + 1) ⟶ P.term i :=
  P.quotient (i + 1) ≫ P.inclusion i

structure RelativeResolution.Hom {E : RelativeStructure n k} {M : PM n k}
    (P Q : RelativeResolution E M) where
  app : ∀ j, P.term j ⟶ Q.term j
  augmentation : app 0 ≫ Q.augmentation = P.augmentation
  differential : ∀ j, app (j + 1) ≫ Q.differential j = P.differential j ≫ app j

def RelativeResolution.Minimal {E : RelativeStructure n k} {M : PM n k}
    (P : RelativeResolution E M) : Prop :=
  ∀ Q : RelativeResolution E M, ∃ (i : P.Hom Q) (r : Q.Hom P), ∀ j, i.app j ≫ r.app j = 𝟙 _

def RelativeResolution.LengthLE {E : RelativeStructure n k} {M : PM n k}
    (P : RelativeResolution E M) (d : ℕ) : Prop := ∀ j, d < j → IsZero (P.term j)

def RelativeStructure.GlobalDimensionLE (E : RelativeStructure n k) (d : ℕ) : Prop :=
  ∀ M, FinitelyPresented M → ∃ P : RelativeResolution E M, P.Minimal ∧ P.LengthLE d

def RelativeStructure.IntervalDecomposable (E : RelativeStructure n k) : Prop :=
  ∀ P, E.Projective P → ∃ B : IntervalBarcode n, IsIntervalBarcode P B

def RelativeStructure.ProjectiveStability (E : RelativeStructure n k) (c : ℝ≥0) : Prop :=
  ∀ P Q, E.Projective P → E.Projective Q → ∀ B C : IntervalBarcode n,
    IsIntervalBarcode P B → IsIntervalBarcode Q C →
      intervalBottleneck k B C ≤ (c : ℝ≥0∞) * interleavingDist P Q

def relativeBarcode {E : RelativeStructure n k} {M : PM n k} {d : ℕ}
    {P : RelativeResolution E M} (B : ∀ i : Fin (d + 1), IntervalBarcode n) (parity : ℕ) :
    IntervalBarcode n :=
  ∑ i, if i.val % 2 = parity then B i else 0

def RelativeStabilityBound (E : RelativeStructure n k) (d : ℕ) (c : ℝ≥0) : Prop :=
  ∀ {M N} (P : RelativeResolution E M) (Q : RelativeResolution E N),
  P.Minimal → Q.Minimal → P.LengthLE d → Q.LengthLE d →
  ∀ B C : Fin (d + 1) → IntervalBarcode n,
    (∀ i : Fin (d + 1), IsIntervalBarcode (P.term i) (B i)) →
    (∀ i : Fin (d + 1), IsIntervalBarcode (Q.term i) (C i)) →
    intervalBottleneck k (relativeBarcode (P := P) B 0 + relativeBarcode (P := Q) C 1)
      (relativeBarcode (P := Q) C 0 + relativeBarcode (P := P) B 1) ≤
        (c : ℝ≥0∞) * (d + 1 : ℕ) * interleavingDist M N

private theorem relHead_zero {E : RelativeStructure n k} {M : PM n k} (P : RelativeResolution E M) :
    P.inclusion 0 ≫ P.augmentation = 0 := by
  rw [RelativeResolution.augmentation, ← Category.assoc, P.zero, zero_comp]

private theorem relHead_exact {E : RelativeStructure n k} {M : PM n k} (P : RelativeResolution E M) :
    E.exact (ShortComplex.mk (P.inclusion 0) P.augmentation (relHead_zero P)) := by
  apply E.iso (S := ShortComplex.mk (P.inclusion 0) (P.quotient 0) (P.zero 0))
    (T := ShortComplex.mk (P.inclusion 0) P.augmentation (relHead_zero P))
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) P.start ?_ ?_) (P.exact 0)
  · simp
  · simp [RelativeResolution.augmentation]

private theorem relSplitPullback {S : PMShort n k} (hS : S.ShortExact)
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

private theorem relShiftMap_comp (a : Grade n) {A B C : PM n k} (f : A ⟶ B) (g : B ⟶ C) :
    shiftMap a (f ≫ g) = shiftMap a f ≫ shiftMap a g := rfl

private theorem relDoubleStep_natural {A B : PM n k} (p : A ⟶ B) {a : Grade n} (ha : 0 ≤ a) :
    (shiftUnit A ha ≫ shiftMap a (shiftUnit A ha)) ≫ shiftMap a (shiftMap a p) =
      p ≫ shiftUnit B ha ≫ shiftMap a (shiftUnit B ha) := by
  ext1
  funext r
  let f : r ⟶ r + a := homOfLE (le_add_of_nonneg_right ha)
  let g : r + a ⟶ r + a + a := homOfLE (le_add_of_nonneg_right ha)
  change (A.map f ≫ A.map g) ≫ p.app (r + a + a) = p.app r ≫ B.map f ≫ B.map g
  rw [← A.map_comp, ← B.map_comp]
  exact p.naturality _

private theorem relDoubleStep_app (A : PM n k) {a : Grade n} (ha : 0 ≤ a) (r : Grade n) :
    (shiftUnit A ha ≫ shiftMap a (shiftUnit A ha)).app r =
      step A (show r ≤ r + a + a from
        (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right ha)) := by
  change A.map _ ≫ A.map _ = A.map _
  rw [← A.map_comp]
  exact congrArg A.map (Subsingleton.elim _ _)

private theorem relPullbacksInterleave {M N A B : PM n k} (p : A ⟶ M) (q : B ⟶ N)
    {ε : ℝ≥0} (h : Interleaving M N ε) :
    Interleaved (pullback (p ≫ h.forward) (shiftMap (diagonal n ε) q))
      (pullback (shiftMap (diagonal n ε) p) (q ≫ h.backward)) ε := by
  let a := diagonal n ε
  let S : PM n k ⥤ PM n k := (Functor.whiskeringLeft _ _ _).obj (translate a)
  let _ : S.IsEquivalence := relShift_isEquiv a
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
      D C ≫ shiftMap a (shiftMap a f) = f ≫ D E := relDoubleStep_natural f h.nonnegLeft
  have hDS (C : PM n k) : D (shift a C) = shiftMap a (D C) := rfl
  have hf : h.forward ≫ shiftMap a h.backward = D M := by
    ext1
    funext r
    exact (h.forward_backward r).trans (relDoubleStep_app M h.nonnegLeft r).symm
  have hg : h.backward ≫ shiftMap a h.forward = D N := by
    ext1
    funext r
    exact (h.backward_forward r).trans (relDoubleStep_app N h.nonnegLeft r).symm
  let u : X ⟶ shift a Y := HY'.lift (x₁ ≫ D A) x₂ (by
    have hw := congrArg (fun m => m ≫ shiftMap a h.backward) HX.w
    simp only [Category.assoc] at hw
    rw [Category.assoc, hD, relShiftMap_comp, ← hw, hf])
  let v : Y ⟶ shift a X := HX'.lift y₁ (y₂ ≫ D B) (by
    have hw := congrArg (fun m => m ≫ shiftMap a h.forward) HY.w
    simp only [Category.assoc] at hw
    rw [Category.assoc, hD, relShiftMap_comp, hw, hg])
  have hu₁ : u ≫ shiftMap a y₁ = x₁ ≫ D A := HY'.lift_fst _ _ _
  have hu₂ : u ≫ shiftMap a y₂ = x₂ := HY'.lift_snd _ _ _
  have hv₁ : v ≫ shiftMap a x₁ = y₁ := HX'.lift_fst _ _ _
  have hv₂ : v ≫ shiftMap a x₂ = y₂ ≫ D B := HX'.lift_snd _ _ _
  have hX : u ≫ shiftMap a v = D X := by
    apply (HX'.map S).hom_ext
    · change (u ≫ shiftMap a v) ≫ shiftMap a (shiftMap a x₁) = D X ≫ shiftMap a (shiftMap a x₁)
      rw [Category.assoc, ← relShiftMap_comp, hv₁, hu₁, hD]
    · change (u ≫ shiftMap a v) ≫ shiftMap a (shiftMap a x₂) = D X ≫ shiftMap a (shiftMap a x₂)
      rw [Category.assoc, ← relShiftMap_comp, hv₂, relShiftMap_comp, ← Category.assoc, hu₂, hD, hDS]
  have hY : v ≫ shiftMap a u = D Y := by
    apply (HY'.map S).hom_ext
    · change (v ≫ shiftMap a u) ≫ shiftMap a (shiftMap a y₁) = D Y ≫ shiftMap a (shiftMap a y₁)
      rw [Category.assoc, ← relShiftMap_comp, hu₁, relShiftMap_comp, ← Category.assoc, hv₁, hD, hDS]
    · change (v ≫ shiftMap a u) ≫ shiftMap a (shiftMap a y₂) = D Y ≫ shiftMap a (shiftMap a y₂)
      rw [Category.assoc, ← relShiftMap_comp, hu₂, hv₂, hD]
  refine ⟨⟨h.nonnegLeft, h.nonnegRight, u, v, ?_, ?_⟩⟩
  · intro r
    exact (congrArg (fun f : X ⟶ shift a (shift a X) => f.app r) hX).trans
      (relDoubleStep_app X h.nonnegLeft r)
  · intro r
    exact (congrArg (fun f : Y ⟶ shift a (shift a Y) => f.app r) hY).trans
      (relDoubleStep_app Y h.nonnegLeft r)

/-- Theorem 8.4, p. 21. Relative version of Lemma 3.1. Results used: admissible
pullbacks and the lifting property of the original, unshifted projectives. -/
theorem relative_lemma3_1 {E : RelativeStructure n k} (hE : E.ShiftExact)
    {M N : PM n k} (P : RelativeResolution E M) (Q : RelativeResolution E N)
    {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved
      (P.term 0 ⊞ shift (diagonal n ε) (Q.syzygy 1))
      (shift (diagonal n ε) (P.syzygy 1) ⊞ Q.term 0) ε := by
  obtain ⟨h⟩ := h
  let a := diagonal n ε
  have hP := hE ε _ (relHead_exact P)
  have hQ := hE ε _ (relHead_exact Q)
  obtain ⟨p, hp⟩ := (P.projective 0).2 _ hQ (P.augmentation ≫ h.forward)
  obtain ⟨q, hq⟩ := (Q.projective 0).2 _ hP (Q.augmentation ≫ h.backward)
  obtain ⟨e⟩ := relSplitPullback (E.shortExact _ hQ).2
    (IsPullback.of_hasPullback (P.augmentation ≫ h.forward) (shiftMap a Q.augmentation)) p hp
  obtain ⟨e'⟩ := relSplitPullback (E.shortExact _ hP).2
    (IsPullback.of_hasPullback (shiftMap a P.augmentation) (Q.augmentation ≫ h.backward)).flip q hq
  exact interleaved_of_iso e (e' ≪≫ biprod.braiding _ _) (relPullbacksInterleave P.augmentation Q.augmentation h)

private theorem relBiprod_app_ext {A B : PM n k} (r : Grade n) (x y : (A ⊞ B).obj r)
    (h₁ : ((biprod.fst : (A) ⊞ (B) ⟶ A).app r).hom x = ((biprod.fst : (A) ⊞ (B) ⟶ A).app r).hom y)
    (h₂ : ((biprod.snd : (A) ⊞ (B) ⟶ B).app r).hom x = ((biprod.snd : (A) ⊞ (B) ⟶ B).app r).hom y) : x = y := by
  have h (z : (A ⊞ B).obj r) :
      ((biprod.inl : A ⟶ (A) ⊞ (B)).app r).hom (((biprod.fst : (A) ⊞ (B) ⟶ A).app r).hom z) +
      ((biprod.inr : B ⟶ (A) ⊞ (B)).app r).hom (((biprod.snd : (A) ⊞ (B) ⟶ B).app r).hom z) = z :=
    congrArg (fun w : A ⊞ B ⟶ A ⊞ B => (w.app r).hom z) biprod.total
  rw [← h x, ← h y, h₁, h₂]

private theorem relFreeSumIso {I J : Type} (g : I → Grade n) (h : J → Grade n) :
    Nonempty (P2410_22242.free k (I ⊕ J) (Sum.elim g h) ≅
      P2410_22242.free k I g ⊞ P2410_22242.free k J h) := by
  let L : P2410_22242.free k (I ⊕ J) (Sum.elim g h) ⟶ P2410_22242.free k I g :=
    { app := fun r => ModuleCat.ofHom
        { toFun := fun x => ⟨Finsupp.lcomapDomain (R := k) Sum.inl Sum.inl_injective x.1,
            fun i hi => x.2 (by simpa using hi)⟩
          map_add' := by intro x y; apply Subtype.ext; ext i; rfl
          map_smul' := by intro a x; apply Subtype.ext; ext i; rfl }
      naturality := by intro r s hrs; ext x; rfl }
  let R : P2410_22242.free k (I ⊕ J) (Sum.elim g h) ⟶ P2410_22242.free k J h :=
    { app := fun r => ModuleCat.ofHom
        { toFun := fun x => ⟨Finsupp.lcomapDomain (R := k) Sum.inr Sum.inr_injective x.1,
            fun j hj => x.2 (by simpa using hj)⟩
          map_add' := by intro x y; apply Subtype.ext; ext j; rfl
          map_smul' := by intro a x; apply Subtype.ext; ext j; rfl }
      naturality := by intro r s hrs; ext x; rfl }
  let e := biprod.lift L R
  have hL : e ≫ biprod.fst = L := biprod.lift_fst _ _
  have hR : e ≫ biprod.snd = R := biprod.lift_snd _ _
  have (r : Grade n) : IsIso (e.app r) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply Finsupp.ext
      intro i
      cases i with
      | inl i =>
        exact congrArg (fun z => z.1 i)
          ((P2410_22242.comp_eq_apply hL r x).symm.trans
            ((congrArg (fun z => ((biprod.fst : (P2410_22242.free k I g) ⊞ (P2410_22242.free k J h) ⟶ P2410_22242.free k I g).app r).hom z) hxy).trans (P2410_22242.comp_eq_apply hL r y)))
      | inr j =>
        exact congrArg (fun z => z.1 j)
          ((P2410_22242.comp_eq_apply hR r x).symm.trans
            ((congrArg (fun z => ((biprod.snd : (P2410_22242.free k I g) ⊞ (P2410_22242.free k J h) ⟶ P2410_22242.free k J h).app r).hom z) hxy).trans (P2410_22242.comp_eq_apply hR r y)))
    · intro z
      let a := ((biprod.fst : (P2410_22242.free k I g) ⊞ (P2410_22242.free k J h) ⟶ P2410_22242.free k I g).app r).hom z
      let b := ((biprod.snd : (P2410_22242.free k I g) ⊞ (P2410_22242.free k J h) ⟶ P2410_22242.free k J h).app r).hom z
      let x : (P2410_22242.free k (I ⊕ J) (Sum.elim g h)).obj r :=
        ⟨Finsupp.sumElim a.1 b.1, by
          intro i hi
          cases i with
          | inl i => exact a.2 (by simpa using hi)
          | inr j => exact b.2 (by simpa using hi)⟩
      refine ⟨x, relBiprod_app_ext r _ _ ?_ ?_⟩
      · rw [P2410_22242.comp_eq_apply hL]
        apply Subtype.ext
        apply Finsupp.ext
        intro i
        rfl
      · rw [P2410_22242.comp_eq_apply hR]
        apply Subtype.ext
        apply Finsupp.ext
        intro j
        rfl
  let _ := NatIso.isIso_of_isIso_app e
  exact ⟨asIso e⟩

private theorem relFreeReindexIso {I J : Type} (e : I ≃ J) (g : J → Grade n) :
    Nonempty (P2410_22242.free k I (g ∘ e) ≅ P2410_22242.free k J g) := by
  let v (r : Grade n) : (P2410_22242.free k I (g ∘ e)).obj r ⟶ (P2410_22242.free k J g).obj r :=
    ModuleCat.ofHom
      { toFun := fun x => ⟨Finsupp.equivMapDomain e x.1, by
          intro i hi
          have h := Finsupp.mem_support_iff.mp hi
          rw [Finsupp.equivMapDomain_apply] at h
          simpa using x.2 (Finsupp.mem_support_iff.mpr h)⟩
        map_add' := by intro x y; apply Subtype.ext; ext j; simp [Finsupp.equivMapDomain_apply]
        map_smul' := by intro a x; apply Subtype.ext; ext j; simp [Finsupp.equivMapDomain_apply] }
  let f : P2410_22242.free k I (g ∘ e) ⟶ P2410_22242.free k J g :=
    ⟨v, fun _ _ _ => by ext x; rfl⟩
  have (r : Grade n) : IsIso (f.app r) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    constructor
    · intro x y hxy
      apply Subtype.ext
      ext i
      have hh := congrArg (fun z => z.1 (e i)) hxy
      change Finsupp.equivMapDomain e x.1 (e i) = Finsupp.equivMapDomain e y.1 (e i) at hh
      simpa only [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] using hh
    · intro y
      refine ⟨⟨Finsupp.equivMapDomain e.symm y.1, ?_⟩, ?_⟩
      · intro i hi
        have h := Finsupp.mem_support_iff.mp hi
        rw [Finsupp.equivMapDomain_apply] at h
        exact y.2 (Finsupp.mem_support_iff.mpr h)
      · apply Subtype.ext
        ext j
        change Finsupp.equivMapDomain e (Finsupp.equivMapDomain e.symm y.1) j = y.1 j
        simp only [Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  let _ := NatIso.isIso_of_isIso_app f
  exact ⟨asIso f⟩

private theorem relBiprod_map_app {A B C D : PM n k} (f : A ⟶ C) (g : B ⟶ D)
    (r : Grade n) (x : (A ⊞ B).obj r) :
    ((biprod.fst : (C) ⊞ (D) ⟶ C).app r).hom (((biprod.map f g).app r).hom x) = (f.app r).hom (((biprod.fst : (A) ⊞ (B) ⟶ A).app r).hom x) ∧
    ((biprod.snd : (C) ⊞ (D) ⟶ D).app r).hom (((biprod.map f g).app r).hom x) = (g.app r).hom (((biprod.snd : (A) ⊞ (B) ⟶ B).app r).hom x) :=
  ⟨P2410_22242.comp_eq_apply (biprod.map_fst f g) r x, P2410_22242.comp_eq_apply (biprod.map_snd f g) r x⟩

private theorem relBiprod_map_lift {A B : PM n k} (r : Grade n) (x : A.obj r) (y : B.obj r) :
    ∃ z : (A ⊞ B).obj r, ((biprod.fst : (A) ⊞ (B) ⟶ A).app r).hom z = x ∧ ((biprod.snd : (A) ⊞ (B) ⟶ B).app r).hom z = y := by
  refine ⟨((biprod.inl : A ⟶ (A) ⊞ (B)).app r).hom x + ((biprod.inr : B ⟶ (A) ⊞ (B)).app r).hom y, ?_, ?_⟩
  · rw [map_add, P2410_22242.comp_eq_apply biprod.inl_fst, P2410_22242.comp_eq_apply biprod.inr_fst]
    exact add_zero x
  · rw [map_add, P2410_22242.comp_eq_apply biprod.inl_snd, P2410_22242.comp_eq_apply biprod.inr_snd]
    exact zero_add y

private theorem relFP_biprod {A B : PM n k} (hA : FinitelyPresented A) (hB : FinitelyPresented B) :
    FinitelyPresented (A ⊞ B) := by
  obtain ⟨P⟩ := hA
  obtain ⟨Q⟩ := hB
  obtain ⟨e₁⟩ := relFreeReindexIso (k := k) finSumFinEquiv.symm (Sum.elim P.genGrade Q.genGrade)
  obtain ⟨e₂⟩ := relFreeSumIso (k := k) P.genGrade Q.genGrade
  obtain ⟨f₁⟩ := relFreeReindexIso (k := k) finSumFinEquiv.symm (Sum.elim P.relGrade Q.relGrade)
  obtain ⟨f₂⟩ := relFreeSumIso (k := k) P.relGrade Q.relGrade
  let e := e₁ ≪≫ e₂
  let f := f₁ ≪≫ f₂
  refine ⟨⟨P.generators + Q.generators, P.relations + Q.relations, _, _,
    f.hom ≫ biprod.map P.relation Q.relation ≫ e.inv, e.hom ≫ biprod.map P.quotient Q.quotient, ?_, ?_⟩⟩
  · intro r x
    obtain ⟨u, hu⟩ := P.surjective r (((biprod.fst : (A) ⊞ (B) ⟶ A).app r).hom x)
    obtain ⟨v, hv⟩ := Q.surjective r (((biprod.snd : (A) ⊞ (B) ⟶ B).app r).hom x)
    obtain ⟨z, hz, hz'⟩ := relBiprod_map_lift r u v
    refine ⟨(e.inv.app r).hom z, ?_⟩
    change ((biprod.map P.quotient Q.quotient).app r).hom ((e.hom.app r).hom ((e.inv.app r).hom z)) = x
    have hz0 : (e.hom.app r).hom ((e.inv.app r).hom z) = z :=
      P2410_22242.comp_eq_apply e.inv_hom_id r z
    rw [hz0]
    obtain ⟨h₁, h₂⟩ := relBiprod_map_app P.quotient Q.quotient r z
    exact relBiprod_app_ext r _ _ (by rw [h₁, hz, hu]) (by rw [h₂, hz', hv])
  · intro r
    let q := (biprod.map P.quotient Q.quotient).app r
    let p := (biprod.map P.relation Q.relation).app r
    have he (z : _) : (e.hom.app r).hom ((e.inv.app r).hom z) = z :=
      P2410_22242.comp_eq_apply e.inv_hom_id r z
    have he' (z : _) : (e.inv.app r).hom ((e.hom.app r).hom z) = z :=
      P2410_22242.comp_eq_apply e.hom_inv_id r z
    ext x
    constructor
    · rintro ⟨y, hy⟩
      change (e.inv.app r).hom (p.hom ((f.hom.app r).hom y)) = x at hy
      change q.hom ((e.hom.app r).hom x) = 0
      rw [← hy, he]
      let z := (f.hom.app r).hom y
      have h₁ : ((biprod.fst : (P2410_22242.free k (Fin P.generators) P.genGrade) ⊞ (P2410_22242.free k (Fin Q.generators) Q.genGrade) ⟶ P2410_22242.free k (Fin P.generators) P.genGrade).app r).hom (p.hom z) ∈ LinearMap.range (P.relation.app r).hom :=
        ⟨((biprod.fst : (P2410_22242.free k (Fin P.relations) P.relGrade) ⊞ (P2410_22242.free k (Fin Q.relations) Q.relGrade) ⟶ P2410_22242.free k (Fin P.relations) P.relGrade).app r).hom z, (relBiprod_map_app P.relation Q.relation r z).1.symm⟩
      have h₂ : ((biprod.snd : (P2410_22242.free k (Fin P.generators) P.genGrade) ⊞ (P2410_22242.free k (Fin Q.generators) Q.genGrade) ⟶ P2410_22242.free k (Fin Q.generators) Q.genGrade).app r).hom (p.hom z) ∈ LinearMap.range (Q.relation.app r).hom :=
        ⟨((biprod.snd : (P2410_22242.free k (Fin P.relations) P.relGrade) ⊞ (P2410_22242.free k (Fin Q.relations) Q.relGrade) ⟶ P2410_22242.free k (Fin Q.relations) Q.relGrade).app r).hom z, (relBiprod_map_app P.relation Q.relation r z).2.symm⟩
      rw [P.exact r] at h₁
      rw [Q.exact r] at h₂
      apply relBiprod_app_ext r
      · rw [(relBiprod_map_app P.quotient Q.quotient r (p.hom z)).1, map_zero]
        exact h₁
      · rw [(relBiprod_map_app P.quotient Q.quotient r (p.hom z)).2, map_zero]
        exact h₂
    · intro hx
      let z := (e.hom.app r).hom x
      change q.hom z = 0 at hx
      obtain ⟨h₁, h₂⟩ := relBiprod_map_app P.quotient Q.quotient r z
      have hu : ((biprod.fst : (P2410_22242.free k (Fin P.generators) P.genGrade) ⊞ (P2410_22242.free k (Fin Q.generators) Q.genGrade) ⟶ P2410_22242.free k (Fin P.generators) P.genGrade).app r).hom z ∈ LinearMap.ker (P.quotient.app r).hom := by
        rw [LinearMap.mem_ker, ← h₁, show ((biprod.map P.quotient Q.quotient).app r).hom z = 0 from hx, map_zero]
      have hv : ((biprod.snd : (P2410_22242.free k (Fin P.generators) P.genGrade) ⊞ (P2410_22242.free k (Fin Q.generators) Q.genGrade) ⟶ P2410_22242.free k (Fin Q.generators) Q.genGrade).app r).hom z ∈ LinearMap.ker (Q.quotient.app r).hom := by
        rw [LinearMap.mem_ker, ← h₂, show ((biprod.map P.quotient Q.quotient).app r).hom z = 0 from hx, map_zero]
      rw [← P.exact r] at hu
      rw [← Q.exact r] at hv
      obtain ⟨u, hu⟩ := hu
      obtain ⟨v, hv⟩ := hv
      obtain ⟨w, hw, hw'⟩ := relBiprod_map_lift r u v
      have h : p.hom w = z := relBiprod_app_ext r _ _
        ((relBiprod_map_app P.relation Q.relation r w).1.trans (by rw [hw, hu]))
        ((relBiprod_map_app P.relation Q.relation r w).2.trans (by rw [hw', hv]))
      refine ⟨(f.inv.app r).hom w, ?_⟩
      change (e.inv.app r).hom (p.hom ((f.hom.app r).hom ((f.inv.app r).hom w))) = x
      rw [P2410_22242.comp_eq_apply f.inv_hom_id r w]
      change (e.inv.app r).hom (p.hom w) = x
      rw [h, he' x]

def relativeAlternatingSum {E : RelativeStructure n k} {M N : PM n k}
    (P : RelativeResolution E M) (Q : RelativeResolution E N) (d : ℕ) (ε : ℝ≥0) : PM n k :=
  ⨁ fun i : Fin (d + 1) =>
    shift (diagonal n ((i.val : ℝ≥0) * ε)) (if i.val % 2 = 0 then P.term i else Q.term i)

private theorem relProjective_biprod {E : RelativeStructure n k} {A B : PM n k}
    (hA : E.Projective A) (hB : E.Projective B) : E.Projective (A ⊞ B) := by
  refine ⟨relFP_biprod hA.1 hB.1, ?_⟩
  intro S h g
  obtain ⟨u, hu⟩ := hA.2 S h (biprod.inl ≫ g)
  obtain ⟨v, hv⟩ := hB.2 S h (biprod.inr ≫ g)
  refine ⟨biprod.desc u v, ?_⟩
  apply biprod.hom_ext'
  · simpa using hu
  · simpa using hv

private theorem relProjective_shift {E F : RelativeStructure n k} {A : PM n k}
    (a : Grade n) (hF : ∀ S, F.exact S ↔ E.exact (S.shift (-a))) (hA : E.Projective A) :
    F.Projective (shift a A) := by
  refine ⟨relFP_shift a hA.1, ?_⟩
  intro S hS f
  let V : PM n k ⥤ PM n k := (Functor.whiskeringLeft _ _ _).obj (translate (-a))
  let _ : V.IsEquivalence := relShift_isEquiv (-a)
  obtain ⟨e₁⟩ := relShiftAddIso a (-a) A
  obtain ⟨e₂⟩ := relShiftZeroIso A
  have he : shift (-a + a) A = shift 0 A := by rw [neg_add_cancel]
  let e : A ≅ V.obj (shift a A) := (e₁ ≪≫ eqToIso he ≪≫ e₂).symm
  obtain ⟨g, hg⟩ := hA.2 _ ((hF S).1 hS) (e.hom ≫ V.map f)
  let g' : A ⟶ V.obj S.X₂ := g
  have hg' : g' ≫ V.map S.g = e.hom ≫ V.map f := hg
  refine ⟨V.preimage (e.inv ≫ g'), V.map_injective ?_⟩
  rw [V.map_comp, V.map_preimage, Category.assoc, hg', Iso.inv_hom_id_assoc]

private theorem relIsZero_shift {A : PM n k} (a : Grade n) (h : IsZero A) : IsZero (shift a A) := by
  rw [IsZero.iff_id_eq_zero]
  exact congrArg (fun f => shiftMap a f) ((IsZero.iff_id_eq_zero _).mp h)

private theorem relBiprodStep_zero (A : PM n k) (S : PMShort n k) :
    (S.f ≫ biprod.inr) ≫ biprod.map (𝟙 A) S.g = 0 := by
  rw [Category.assoc, biprod.inr_map, ← Category.assoc, S.zero, zero_comp]

private theorem relBiprodStep_exact {E : RelativeStructure n k} {A : PM n k} {S : PMShort n k}
    (hA : FinitelyPresented A) (hS : E.exact S) :
    E.exact (ShortComplex.mk (S.f ≫ biprod.inr) (biprod.map (𝟙 A) S.g) (relBiprodStep_zero A S)) := by
  have hfp := (E.shortExact S hS).1
  let T : PMShort n k := ShortComplex.mk (S.f ≫ biprod.inr) (biprod.map (𝟙 A) S.g) (relBiprodStep_zero A S)
  let f : T ⟶ S :=
    ShortComplex.homMk (𝟙 _) biprod.snd biprod.snd (by simp [T]) (by simp [T])
  refine E.pullback f hfp ⟨hfp.1, relFP_biprod hA hfp.2.1, relFP_biprod hA hfp.2.2⟩
    (show IsIso (𝟙 _) from inferInstance) ?_ hS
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

private theorem relAugmentedTail {E F : RelativeStructure n k} {A N : PM n k}
    (P : RelativeResolution E N) (a : Grade n)
    (hF : ∀ S, F.exact S ↔ E.exact (S.shift (-a))) (hA : F.Projective A) :
    ∃ R : RelativeResolution F (A ⊞ shift a (P.syzygy 1)),
      R.term 0 = (A ⊞ shift a (P.term 1)) ∧
      (∀ i, R.term (i + 1) = shift a (P.term (i + 2))) ∧
      (∀ d, P.LengthLE (d + 1) → R.LengthLE d) := by
  let U (i : ℕ) : PMShort n k := ShortComplex.mk (P.inclusion (i + 1)) (P.quotient (i + 1)) (P.zero (i + 1))
  let T (i : ℕ) : PMShort n k := (U i).shift a
  have hT (i : ℕ) : F.exact (T i) := by
    obtain ⟨e⟩ := relShortShiftCancelIso a (U i)
    exact (hF _).2 (E.iso e.symm (P.exact (i + 1)))
  let S : PMShort n k := ShortComplex.mk ((T 0).f ≫ biprod.inr) (biprod.map (𝟙 A) (T 0).g)
    (relBiprodStep_zero A (T 0))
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
  refine ⟨⟨syzygy, term, Iso.refl _, inclusion, quotient, zero, ?_, ?_⟩, rfl, fun _ => rfl, ?_⟩
  · intro i
    cases i with
    | zero => exact relBiprodStep_exact hA.1 (hT 0)
    | succ i => exact hT (i + 1)
  · intro i
    cases i with
    | zero => exact relProjective_biprod hA (relProjective_shift a hF (P.projective 1))
    | succ i => exact relProjective_shift a hF (P.projective (i + 2))

  · intro d hd j hj
    cases j with
    | zero => omega
    | succ j => exact relIsZero_shift a (hd (j + 2) (by omega))

private theorem relAugmentation_iso {E : RelativeStructure n k} {M : PM n k}
    (P : RelativeResolution E M) (hP : P.LengthLE 0) : IsIso P.augmentation := by
  have : Epi (P.quotient 1) := (E.shortExact _ (P.exact 1)).2.epi_g
  have hz : IsZero (P.syzygy 1) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (P.quotient 1)]
    exact (hP 1 (by omega)).eq_of_src _ _
  exact ((E.shortExact _ (relHead_exact P)).2.isIso_g_iff).2 hz

private theorem relBiproduct_fin_succ {d : ℕ} (F : Fin (d + 1) → PM n k) :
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

private theorem relAltTailIso {E F : RelativeStructure n k} {M N U V : PM n k} {d : ℕ}
    (P : RelativeResolution E M) (Q : RelativeResolution E N)
    (R : RelativeResolution F U) (S : RelativeResolution F V) (ε : ℝ≥0)
    (hR : R.term 0 = (P.term 0 ⊞ shift (diagonal n ε) (Q.term 1)))
    (hRt : ∀ i, R.term (i + 1) = shift (diagonal n ε) (Q.term (i + 2)))
    (hSt : ∀ i, S.term (i + 1) = shift (diagonal n ε) (P.term (i + 2))) :
    Nonempty (relativeAlternatingSum R S d ε ≅ relativeAlternatingSum P Q (d + 1) ε) := by
  let X (i : Fin (d + 1)) :=
    shift (diagonal n ((i.val : ℝ≥0) * ε)) (if i.val % 2 = 0 then R.term i else S.term i)
  let Y (i : Fin (d + 1 + 1)) :=
    shift (diagonal n ((i.val : ℝ≥0) * ε)) (if i.val % 2 = 0 then P.term i else Q.term i)
  obtain ⟨e₁⟩ := relBiproduct_fin_succ X
  obtain ⟨e₂⟩ := relBiproduct_fin_succ Y
  obtain ⟨e₃⟩ := relBiproduct_fin_succ (fun i : Fin (d + 1) => Y i.succ)
  obtain ⟨eh₁⟩ : Nonempty (X 0 ≅ R.term 0) := by
    simp only [X, Fin.val_zero, Nat.cast_zero, zero_mul, Nat.zero_mod, ite_true]
    exact relShiftZeroIso (R.term 0)
  obtain ⟨eh₂⟩ : Nonempty (Y 0 ≅ P.term 0) := by
    simp only [Y, Fin.val_zero, Nat.cast_zero, zero_mul, Nat.zero_mod, ite_true]
    exact relShiftZeroIso (P.term 0)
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
      exact relShiftAddIso _ _ _
    · have hq : (i.val + 2) % 2 = 0 := by omega
      rw [ite_eq_right hp, ite_eq_left hq, hSt, ← hd]
      exact relShiftAddIso _ _ _
  let B := shift (diagonal n ε) (Q.term 1)
  let T := ⨁ fun i : Fin d => Y i.succ.succ
  let et := biproduct.mapIso (fun i => Classical.choice (hi i))
  let e₀ : X 0 ≅ P.term 0 ⊞ B := eh₁ ≪≫ eqToIso hR
  let eS : (P.term 0 ⊞ B) ⊞ T ≅ P.term 0 ⊞ (B ⊞ T) := biprod.associator _ _ _
  exact ⟨e₁ ≪≫ biprod.mapIso e₀ et ≪≫ eS ≪≫
    biprod.mapIso eh₂.symm ((biprod.mapIso (eqToIso h1.symm) (Iso.refl _)) ≪≫ e₃.symm) ≪≫ e₂.symm⟩

private theorem relAltLengthZero {E : RelativeStructure n k} {M N : PM n k}
    (P : RelativeResolution E M) (Q : RelativeResolution E N) (ε : ℝ≥0) (hP : P.LengthLE 0) :
    Nonempty (relativeAlternatingSum P Q 0 ε ≅ M) := by
  let _ := relAugmentation_iso P hP
  let : Unique (Fin (0 + 1)) := ⟨⟨0⟩, Fin.eq_zero⟩
  let X (i : Fin (0 + 1)) :=
    shift (diagonal n ((i.val : ℝ≥0) * ε)) (if i.val % 2 = 0 then P.term i else Q.term i)
  obtain ⟨e⟩ : Nonempty (X default ≅ P.term 0) := by
    rw [Fin.eq_zero (default : Fin (0 + 1))]
    simp only [X, Fin.val_zero, Nat.cast_zero, zero_mul, Nat.zero_mod, ite_true]
    exact relShiftZeroIso (P.term 0)
  exact ⟨biproductUniqueIso X ≪≫ e ≪≫ asIso P.augmentation⟩

/-- Theorem 8.4, p. 21. Relative version of Proposition 1.2. Induct over all shift-exact
structures. The shifted tails are projective for the transported structure, and the
unshifted terms remain projective there by inclusion of admissible classes. -/
theorem relative_proposition1_2 {E : RelativeStructure n k} (hE : E.ShiftExact)
    {M N : PM n k} (P : RelativeResolution E M) (Q : RelativeResolution E N)
    {d : ℕ} (hP : P.LengthLE d) (hQ : Q.LengthLE d) {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved (relativeAlternatingSum P Q d ε) (relativeAlternatingSum Q P d ε) ε := by
  induction d generalizing E M N with
  | zero =>
    obtain ⟨e⟩ := relAltLengthZero P Q ε hP
    obtain ⟨f⟩ := relAltLengthZero Q P ε hQ
    exact interleaved_of_iso e.symm f.symm h
  | succ d ih =>
    let a := diagonal n ε
    obtain ⟨F, hFs, hF, hFE⟩ := relative_shift_structure E hE ε
    have hPF : F.Projective (P.term 0) := ⟨(P.projective 0).1, fun S hS => (P.projective 0).2 S (hFE S hS)⟩
    have hQF : F.Projective (Q.term 0) := ⟨(Q.projective 0).1, fun S hS => (Q.projective 0).2 S (hFE S hS)⟩
    obtain ⟨R, hr, hrt, hrl⟩ := relAugmentedTail Q a hF hPF
    obtain ⟨S, hs, hst, hsl⟩ := relAugmentedTail P a hF hQF
    have hRS : Interleaved (P.term 0 ⊞ shift a (Q.syzygy 1)) (Q.term 0 ⊞ shift a (P.syzygy 1)) ε :=
      interleaved_of_iso (Iso.refl _) (biprod.braiding _ _) (relative_lemma3_1 hE P Q h)
    obtain ⟨e⟩ := relAltTailIso P Q R S (d := d) ε hr hrt hst
    obtain ⟨f⟩ := relAltTailIso Q P S R (d := d) ε hs hst hrt
    exact interleaved_of_iso e f (ih hFs R S (hrl d hQ) (hsl d hP) hRS)

private theorem relShiftInterleaving {E : RelativeStructure n k} {M N : PM n k}
    (P : RelativeResolution E M) (Q : RelativeResolution E N) (d : ℕ) (ε : ℝ≥0) :
    Nonempty (AsymInterleaving (⨁ fun i : Fin (d + 1) => if i.val % 2 = 0 then P.term i else Q.term i)
      (relativeAlternatingSum P Q d ε)
      0 (diagonal n ((d : ℝ≥0) * ε))) := by
  unfold relativeAlternatingSum
  apply asymInterleaving_biproduct _ _ _ _ le_rfl
    (show 0 ≤ diagonal n ((d : ℝ≥0) * ε) from fun _ => NNReal.coe_nonneg _)
  intro i
  have hle : (i.val : ℝ≥0) ≤ (d : ℝ≥0) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  exact asymInterleaving_shift _ (fun _ => NNReal.coe_nonneg _)
    (fun _ => NNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hle (show 0 ≤ ε from zero_le)))

private theorem relUnshiftedInterleaved {E : RelativeStructure n k} (hE : E.ShiftExact)
    {M N : PM n k} (P : RelativeResolution E M) (Q : RelativeResolution E N)
    {d : ℕ} (hP : P.LengthLE d) (hQ : Q.LengthLE d) {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved (⨁ fun i : Fin (d + 1) => if i.val % 2 = 0 then P.term i else Q.term i)
      (⨁ fun i : Fin (d + 1) => if i.val % 2 = 0 then Q.term i else P.term i) ((d + 1 : ℕ) * ε) := by
  obtain ⟨hp⟩ := relShiftInterleaving P Q d ε
  obtain ⟨hq⟩ := relShiftInterleaving Q P d ε
  obtain ⟨hi⟩ := relative_proposition1_2 hE P Q hP hQ h
  obtain ⟨hj⟩ := asymInterleaving_trans hp hi
  let hq' : AsymInterleaving (relativeAlternatingSum Q P d ε)
      (⨁ fun i : Fin (d + 1) => if i.val % 2 = 0 then Q.term i else P.term i)
      (diagonal n ((d : ℝ≥0) * ε)) 0 :=
    ⟨hq.nonnegRight, hq.nonnegLeft, hq.backward, hq.forward, hq.backward_forward, hq.forward_backward⟩
  have he : diagonal n ε + diagonal n ((d : ℝ≥0) * ε) =
      diagonal n (((d + 1 : ℕ) : ℝ≥0) * ε) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((d : ℝ≥0) * ε) ε]
    rfl
  unfold Interleaved Interleaving
  rw [← he]
  simpa only [zero_add, add_zero, add_comm (diagonal n ((d : ℝ≥0) * ε)) (diagonal n ε)]
    using asymInterleaving_trans hj hq'

private theorem relProjective_iso {E : RelativeStructure n k} {A B : PM n k}
    (e : A ≅ B) (h : E.Projective A) : E.Projective B := by
  refine ⟨relFP_iso e h.1, ?_⟩
  intro S hS f
  obtain ⟨g, hg⟩ := h.2 S hS (e.hom ≫ f)
  exact ⟨e.inv ≫ g, by rw [Category.assoc, hg, Iso.inv_hom_id_assoc]⟩

private theorem relProjective_fin {E : RelativeStructure n k} {d : ℕ}
    (F : Fin (d + 1) → PM n k) (h : ∀ i, E.Projective (F i)) : E.Projective (⨁ F) := by
  induction d with
  | zero =>
    let : Unique (Fin (0 + 1)) := ⟨⟨0⟩, Fin.eq_zero⟩
    exact relProjective_iso (biproductUniqueIso F).symm (h 0)
  | succ d ih =>
    obtain ⟨e⟩ := relBiproduct_fin_succ F
    exact relProjective_iso e.symm
      (relProjective_biprod (h 0) (ih (fun i => F i.succ) (fun i => h i.succ)))

private theorem relBarcodeSumIso {l : ℕ} (B : Fin l → IntervalBarcode n) :
    Nonempty ((⨁ fun i => ofIntervalBarcode k (B i)) ≅ ofIntervalBarcode k (∑ i, B i)) := by
  let e (x : GradeInterval n) : (Σ i : Fin l, Fin ((B i).count x)) ≃ Fin ((∑ i, B i).count x) :=
    finSigmaFinEquiv.trans (finCongr ((map_sum (Multiset.countAddMonoidHom x) B Finset.univ).symm))
  let f : (Σ i : Fin l, (B i : Type)) ≃ ((∑ i, B i : IntervalBarcode n) : Type) :=
    ⟨fun s => ⟨s.2.1, e s.2.1 ⟨s.1, s.2.2⟩⟩,
      fun s => ⟨((e s.1).symm s.2).1, ⟨s.1, ((e s.1).symm s.2).2⟩⟩,
      by
        rintro ⟨i, x, j⟩
        exact congrArg (fun y : Σ i : Fin l, Fin ((B i).count x) =>
          (⟨y.1, ⟨x, y.2⟩⟩ : Σ i : Fin l, (B i : Type))) ((e x).symm_apply_apply ⟨i, j⟩),
      by
        rintro ⟨x, j⟩
        exact congrArg (fun y => (⟨x, y⟩ : ((∑ i, B i : IntervalBarcode n) : Type)))
          ((e x).apply_symm_apply j)⟩
  let G (i : Fin l) (j : B i) := intervalModule k (intervalGrade j)
  let X (j : Σ i : Fin l, (B i : Type)) := G j.1 j.2
  let Y (j : ((∑ i, B i : IntervalBarcode n) : Type)) := intervalModule k (intervalGrade j)
  have h (j : Σ i : Fin l, (B i : Type)) : intervalGrade (f j) = intervalGrade j.2 := rfl
  let w (j : Σ i : Fin l, (B i : Type)) : Y (f j) ≅ X j := eqToIso (congrArg (intervalModule k) (h j))
  have ew : (⨁ X) ≅ ⨁ Y := biproduct.whiskerEquiv f w
  exact ⟨biproductBiproductIso (fun i => (B i : Type)) G ≪≫ ew⟩

private theorem relUnshiftedBarcode {E : RelativeStructure n k} {M N : PM n k} {d : ℕ}
    (P : RelativeResolution E M) (Q : RelativeResolution E N) (B C : Fin (d + 1) → IntervalBarcode n)
    (hB : ∀ i : Fin (d + 1), IsIntervalBarcode (P.term i) (B i))
    (hC : ∀ i : Fin (d + 1), IsIntervalBarcode (Q.term i) (C i)) :
    IsIntervalBarcode (⨁ fun i : Fin (d + 1) => if i.val % 2 = 0 then P.term i else Q.term i)
      (relativeBarcode (P := P) B 0 + relativeBarcode (P := Q) C 1) := by
  let D (i : Fin (d + 1)) := if i.val % 2 = 0 then B i else C i
  have hD (i : Fin (d + 1)) :
      IsIntervalBarcode (if i.val % 2 = 0 then P.term i else Q.term i) (D i) := by
    by_cases h : i.val % 2 = 0 <;> simp [D, h, hB i, hC i]
  have h : ∑ i, D i = relativeBarcode (P := P) B 0 + relativeBarcode (P := Q) C 1 := by
    unfold relativeBarcode
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val % 2 = 0
    · simp [D, h]
    · have h' : i.val % 2 = 1 := by omega
      simp [D, h']
  obtain ⟨e⟩ := relBarcodeSumIso (k := k) D
  exact ⟨biproduct.mapIso (fun i => Classical.choice (hD i)) ≪≫ e ≪≫
    eqToIso (congrArg (ofIntervalBarcode k) h)⟩

/-- Theorem 8.4, p. 21. **Gap (proof gap).** Shift-exactness need not preserve relative
projectives. The proof transports the exact structure in the induction instead.
Results used: relative persistent Schanuel, the relative version of Corollary 3.2,
and the assumed stability of projective barcodes. -/
theorem theorem8_4 (E : RelativeStructure n k) {d : ℕ} {c : ℝ≥0}
    (hc : 1 ≤ c) (hshift : E.ShiftExact) (hi : E.IntervalDecomposable)
    (hd : E.GlobalDimensionLE d) (hs : E.ProjectiveStability c) :
    RelativeStabilityBound E d c := by
  intro M N P Q _ _ hP hQ B C hB hC
  let A := (⨁ fun i : Fin (d + 1) => if i.val % 2 = 0 then P.term i else Q.term i)
  let D := (⨁ fun i : Fin (d + 1) => if i.val % 2 = 0 then Q.term i else P.term i)
  have hA : E.Projective A := relProjective_fin _ (fun i => by
    split <;> apply RelativeResolution.projective)
  have hD : E.Projective D := relProjective_fin _ (fun i => by
    split <;> apply RelativeResolution.projective)
  have hdist : interleavingDist A D ≤ (d + 1 : ℕ) * interleavingDist M N := by
    have hne : ((d + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    have htop : ((d + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    unfold interleavingDist
    rw [ENNReal.mul_iInf_of_ne hne htop]
    refine le_iInf fun ε => ?_
    rw [ENNReal.mul_iInf_of_ne hne htop]
    refine le_iInf fun h => ?_
    have hi := relUnshiftedInterleaved hshift P Q hP hQ h
    exact iInf_le_of_le _ (iInf_le_of_le hi (by push_cast; rfl))
  have hst := hs A D hA hD _ _ (relUnshiftedBarcode P Q B C hB hC) (relUnshiftedBarcode Q P C B hC hB)
  rw [mul_assoc]
  refine hst.trans ?_
  gcongr

end P2112_11901
