import P2506_01828.DimensionTransfer

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300
open scoped Classical ENat

noncomputable section

namespace P2506_01828

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {k : Type} [Field k]

abbrev allSpreadModules (P : Type) [PartialOrder P] (k : Type) [Field k] : PMod P k :=
  ∐ fun S : Spread P => S.module k

abbrev FiniteRepresentation (P : Type) [PartialOrder P] (k : Type) [Field k] :=
  P ⥤ FGModuleCat.{0} k

abbrev toAmbient (P : Type) [PartialOrder P] (k : Type) [Field k] :
    FiniteRepresentation P k ⥤ PMod P k :=
  (Functor.whiskeringRight P (FGModuleCat.{0} k) (ModuleCat.{0} k)).obj
    (forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k))

/-- The finite-dimensional representation category used in §§2.11 and 4. -/
theorem finiteRepresentation_ambient [Finite P] :
    Nonempty (toAmbient P k).FullyFaithful ∧ PreservesFiniteLimits (toAmbient P k) ∧
      PreservesFiniteColimits (toAmbient P k) ∧
      ∀ M : PMod P k, finitelyPresentedOver M ↔
        ∃ N : FiniteRepresentation P k, Nonempty ((toAmbient P k).obj N ≅ M) := by
  sorry

/-- The finite additive category whose indecomposable objects are exactly the spreads. -/
theorem finiteSpread_class [Finite P] :
    ∃ (A : FiniteAdditiveClass k (FiniteRepresentation P k)) (e : A.Index ≃ Spread P),
      (∀ i, Nonempty ((toAmbient P k).obj (A.indecomposable i) ≅ (e i).module k)) ∧
      (∀ M, A.objects M ↔ SpreadDecomposable ((toAmbient P k).obj M)) ∧
      containsInjectives A.objects := by
  sorry

/-- The ambient spread dimensions agree with the approximation dimensions of the finite additive category. -/
theorem finiteSpread_approximation_dim [Finite P] (A : FiniteAdditiveClass k (FiniteRepresentation P k))
    (hA : ∀ M, A.objects M ↔ SpreadDecomposable ((toAmbient P k).obj M)) :
    (∀ (M N : FiniteRepresentation P k) (f : M ⟶ N),
      Approximation A.objects f ↔ SpreadApproximation ((toAmbient P k).map f)) ∧
      (∀ M, approximationDim A.objects M = spreadDim ((toAmbient P k).obj M)) ∧
      approximationGlobalDim A.objects = spreadGlobalDim P k := by
  sorry

/-- Finite-dimensional finite-poset representations have enough injectives. -/
theorem finiteRepresentation_enoughInjectives [Finite P] : EnoughInjectives (FiniteRepresentation P k) := by
  sorry

/-- AENY23, Lemma 4.4. A submodule of a spread module over a finite poset is a sum of spread modules. -/
theorem spread_submodule [Finite P] (S : Spread P) {M : PMod P k} (f : M ⟶ S.module k) [Mono f] :
    SpreadDecomposable M := by
  sorry

/-- Sections 2.4 and 2.11. On a finite poset the projectives and injectives belong to the spread class. -/
theorem finite_ordinary_projectives_in_spreads [Finite P] (M : PMod P k) :
    (finiteOrdinaryExact.Projective M → SpreadDecomposable M) ∧
    (finiteOrdinaryExact.Injective M → SpreadDecomposable M) := by
  sorry

/-- Proposition 2.18 for spreads. Finite-poset spread resolutions projectivize to resolutions over the endomorphism algebra. -/
theorem spreadDim_projectivize [Finite P] (M : PMod P k) (hM : finitelyPresentedOver M) (d : ℕ) :
    spreadDim M ≤ d ↔ HasProjectiveDimensionLE ((projectivize (allSpreadModules P k)).obj M) d := by
  sorry

/-- AENY23, Proposition 4.5, citing Ringel (2010), Section 5. The all-spread endomorphism algebra has finite global dimension. -/
theorem finite_spread_end_globalDim [Finite P] : generatorGlobalDim (allSpreadModules P k) < ⊤ := by
  sorry

/-- Theorem A's finite-poset input, p. 15, citing AENY23 Proposition 4.5. -/
theorem finite_spread_resolution [Finite P] (M : PMod P k) (hM : finitelyPresentedOver M) :
    ∃ (d : ℕ) (R : FiniteRelativeResolution (spreadExact P k) M), R.LengthLE d := by
  sorry

/-- AENY23 Proposition 4.5. The spread-global dimension of a finite poset is finite. -/
theorem finite_spreadGlobalDim [Finite P] : spreadGlobalDim P k < ⊤ := by
  sorry

/-- Proposition 4.11. The domain of a minimal spread-radical approximation has exactly the specified spread summands. -/
theorem proposition4_11 [Finite P] (S : Spread P) {C : PMod P k} (ρ : C ⟶ S.module k)
    (hρ : MinimalRadicalApproximation SpreadDecomposable ρ) :
    Nonempty (C ≅ spreadRadicalSource k S) := by
  sorry

/-- Section 4.4, Proposition 4.10 specialized to all spreads of a finite poset. -/
theorem exists_spread_radical_approximation [Finite P] (S : Spread P) :
    ∃ ρ : spreadRadicalSource k S ⟶ S.module k,
      MinimalRadicalApproximation SpreadDecomposable ρ := by
  sorry

/-- AET25 Theorem 1.2. The spread-global dimension is monotone under full inclusions of finite posets. -/
theorem spreadGlobalDim_mono [Finite P] [Finite Q] (e : Q ↪o P) :
    spreadGlobalDim Q k ≤ spreadGlobalDim P k := by
  sorry

end P2506_01828
