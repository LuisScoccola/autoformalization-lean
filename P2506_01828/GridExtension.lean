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
  sorry

/-- Lemma 3.1. The finite join of lower preimages gives the right adjoint and retraction. -/
theorem lemma3_1 {P Q : Type} [SemilatticeSup P] [SemilatticeSup Q] [Finite Q]
    (e : Q ↪o P) (hjoin : PreservesSup e) (hcover : BelowEvery e) :
    ∃ f : P →o Q, GaloisConnection e f ∧ ∀ q, f (e q) = q := by
  sorry

abbrev pullbackBy (k : Type) [Field k] (f : P →o Q) : PMod Q k ⥤ PMod P k :=
  (Functor.whiskeringLeft P Q (ModuleCat.{0} k)).obj f.monotone.functor

abbrev contract (k : Type) [Field k] (f : P →o Q) : PMod P k ⥤ PMod Q k :=
  f.monotone.functor.lan (H := ModuleCat.{0} k)

/-- Lemma 3.2. The left extension is pullback by the right adjoint. -/
theorem lemma3_2 [Finite Q] (e : Q ↪o P) (f : P →o Q) (h : GaloisConnection e f) :
    Nonempty (extend k e ≅ pullbackBy k f) ∧ Nonempty (extend k e).FullyFaithful ∧
    PreservesFiniteLimits (extend k e) ∧ FinitePresentationPreserving (extend k e) := by
  sorry

/-- Lemma 3.3. The extension of a difference of upsets is the corresponding image difference. -/
theorem lemma3_3 {P Q : Type} [Finite Q] [SemilatticeSup P] [SemilatticeSup Q]
    (e : Q ↪o P) (he : PreservesSup e) (A B : Set Q) :
    Nonempty ((extend k e).obj ((UpDifference A B).module k) ≅
      (UpDifference (e '' A) (e '' B)).module k) := by
  sorry

/-- Lemma 3.3. Extension along a finite join embedding preserves spread-decomposability. -/
theorem extend_spread_preserves_sup {P Q : Type} [SemilatticeSup P] [SemilatticeSup Q] [Finite Q]
    (e : Q ↪o P) (he : PreservesSup e) (M : PMod Q k) (hM : SpreadDecomposable M) :
    SpreadDecomposable ((extend k e).obj M) := by
  sorry

/-- Lemmas 3.3 and 3.11. Extension preserves spread-decomposability. -/
theorem extend_spread [Finite Q] (e : Q ↪o P) (h : Aligned e) (M : PMod Q k)
    (hM : SpreadDecomposable M) : SpreadDecomposable ((extend k e).obj M) := by
  sorry

/-- Lemma 3.4. Under the adjoint-floor condition, contraction is left adjoint to extension. -/
theorem lemma3_4 [Finite P] [Finite Q] (e : Q ↪o P) (f : P →o Q) (h : GaloisConnection e f) :
    Nonempty (contract k f ⊣ extend k e) ∧ FinitePresentationPreserving (contract k f) := by
  sorry

/-- Lemma 3.5. The floor of an aligned inclusion preserves joins on its domain. -/
theorem lemma3_5 {P Q : Type} [SemilatticeSup P] [SemilatticeSup Q] [Finite Q]
    (e : Q ↪o P) (he : Aligned e) (f : P →o Q) (h : GaloisConnection e f) :
    PreservesSup f := by
  sorry

def floorOnUpset (f : P →o Q) (A : Set P) : upward A →o upward (f '' A) where
  toFun x := ⟨f x, by
    obtain ⟨a, ha, hax⟩ := x.property
    exact ⟨f a, ⟨a, ha, rfl⟩, f.monotone hax⟩⟩
  monotone' _ _ h := f.monotone h

/-- Lemma 3.6. Initiality of the floor on generated upsets gives the natural limit comparison. -/
theorem lemma3_6 {P Q : Type} [SemilatticeSup P] [SemilatticeSup Q] (f : P →o Q)
    (h : PreservesSup f) (A : Set P) : (floorOnUpset f A).monotone.functor.Initial := by
  sorry

/-- Lemma 3.7. Limits over a poset are the maps from its constant unit representation. -/
theorem lemma3_7 :
    ∃ e : ∀ M : PMod P k, (limit M : ModuleCat.{0} k) ≃ₗ[k]
      ((Functor.const P).obj (ModuleCat.of k k) ⟶ M),
      ∀ {M N : PMod P k} (f : M ⟶ N) (x : (limit M : ModuleCat.{0} k)),
        e N ((lim.map f).hom x) = e M x ≫ f := by
  sorry

/-- Lemma 3.8. Contraction along a join-preserving aligned floor sends upset differences to upset differences. -/
theorem lemma3_8 {P Q : Type} [Finite P] [Finite Q] [SemilatticeSup P] [SemilatticeSup Q]
    (f : P →o Q) (hf : PreservesSup f) (A B : Set P) :
    Nonempty ((contract k f).obj ((UpDifference A B).module k) ≅
      (UpDifference (f '' A) (f '' B)).module k) := by
  sorry

/-- Lemma 3.8. Contraction along a finite join-preserving floor preserves spread-decomposability. -/
theorem contract_spread {P Q : Type} [Finite P] [Finite Q] [SemilatticeSup P] [SemilatticeSup Q]
    (f : P →o Q) (hf : PreservesSup f) (M : PMod P k) (hM : SpreadDecomposable M) :
    SpreadDecomposable ((contract k f).obj M) := by
  sorry

/-- Proposition 3.9. Extension preserves spread approximations on finite grids covered by the image. -/
theorem proposition3_9 [Finite P] [Finite Q] (e : Q ↪o P) (he : Aligned e)
    (hcover : BelowEvery e) : SpreadApproximationPreserving (extend k e) := by
  sorry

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

/-- Lemma 3.11. Padding on an upset is fully faithful, exact, and preserves finite presentations. -/
theorem lemma3_11 (A : Set P) (hA : IsUpperSet A) :
    Nonempty (padding k A).FullyFaithful ∧ PreservesFiniteLimits (padding k A) ∧
    FinitePresentationPreserving (padding k A) ∧
    (∀ (M : PMod A k) (p : P), (∀ hp : p ∈ A, Nonempty (((padding k A).obj M).obj p ≅
      M.obj ⟨p, hp⟩)) ∧ (p ∉ A → IsZero (((padding k A).obj M).obj p))) ∧
    (∀ S : FPSpread A k, ∃ T : FPSpread P k,
      Nonempty ((padding k A).obj (S.toSpread.module k) ≅ T.toSpread.module k)) := by
  sorry

/-- Lemma 3.12. Extension along an aligned inclusion is floor extension followed by padding. -/
theorem lemma3_12 [Finite Q] (e : Q ↪o P) (he : Aligned e) :
    Nonempty (extend k e ≅ extend k (inclusionInUpperImage e) ⋙ padding k (upward (Set.range e))) ∧
    Nonempty (extend k e).FullyFaithful ∧ PreservesFiniteLimits (extend k e) ∧
    FinitePresentationPreserving (extend k e) := by
  sorry

/-- Lemma 3.13. A finite diagram of finitely presented modules descends to a finite join subposet. -/
theorem lemma3_13 {P : Type} [SemilatticeSup P] {I : Type} [Category I] [Finite I]
    (D : I ⥤ PMod P k) (hD : ∀ i, finitelyPresentedOver (D.obj i)) :
    ∃ (S : Set P) (_ : Finite S), (∀ ⦃x y⦄, x ∈ S → y ∈ S → x ⊔ y ∈ S) ∧
      IsIso (Functor.whiskerLeft D ((inclusionFunctor (upsetInclusion S)).lanAdjunction
        (ModuleCat.{0} k)).counit) := by
  sorry

/-- Lemma 3.13, grid case. The finite controlling inclusion can be chosen aligned. -/
theorem lemma3_13_grid {I : Type} [Category I] [Finite I] (hP : IsGrid P)
    (D : I ⥤ PMod P k) (hD : ∀ i, finitelyPresentedOver (D.obj i)) :
    ∃ (S : Set P) (_ : Finite S), Aligned (upsetInclusion S) ∧
      IsIso (Functor.whiskerLeft D ((inclusionFunctor (upsetInclusion S)).lanAdjunction
        (ModuleCat.{0} k)).counit) := by
  sorry

/-- Lemma 3.13, product case. For Corollary F one can retain the whole finite second factor. -/
theorem lemma3_13_chain_factor {T G : Type} [LinearOrder T] [PartialOrder G] [Finite G]
    (hG : IsGrid G) (M : PMod (T × G) k) (hM : finitelyPresentedOver M) :
    ∃ (m : ℕ) (e : Fin m × G ↪o T × G) (M' : PMod (Fin m × G) k),
      Aligned e ∧ finitelyPresentedOver M' ∧ Nonempty ((extend k e).obj M' ≅ M) := by
  sorry

/-- Proposition B. Finite aligned extension is exact, fully faithful, and preserves spread approximations. -/
theorem propositionB [Finite Q] (e : Q ↪o P) (he : Aligned e) :
    Nonempty (extend k e ⊣ restrict k e) ∧ Nonempty (extend k e).FullyFaithful ∧
    PreservesFiniteLimits (extend k e) ∧ FinitePresentationPreserving (extend k e) ∧
    FinitePresentationPreserving (restrict k e) ∧ SpreadApproximationPreserving (extend k e) := by
  sorry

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
  sorry

/-- Theorem A. On a grid, the spread projectives are exactly the spread-decomposables, with finite resolutions. -/
theorem theoremA (hP : IsGrid P) :
    IsExactStructure (spreadExact P k) ∧ (∀ M : PMod P k,
      (spreadExact P k).Projective M ↔ SpreadDecomposable M) ∧
    (∀ M : PMod P k, finitelyPresentedOver M →
      ∃ (d : ℕ) (R : FiniteRelativeResolution (spreadExact P k) M), R.LengthLE d) := by
  sorry

end P2506_01828
