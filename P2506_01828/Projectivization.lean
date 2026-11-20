import P2506_01828.Radical

open CategoryTheory CategoryTheory.Limits
open scoped Classical ENat

noncomputable section

namespace P2506_01828

variable {C : Type*} [Category.{0} C] [Abelian C]

def AddGenerator (G X : C) : Prop :=
  ∃ (m : ℕ) (i : X ⟶ ∐ (fun _ : Fin m => G)) (p : (∐ fun _ : Fin m => G) ⟶ X), i ≫ p = 𝟙 X

def Approximation (A : ObjectProperty C) {X Y : C} (f : X ⟶ Y) : Prop :=
  A X ∧ ∀ Z, A Z → ∀ g : Z ⟶ Y, ∃ h : Z ⟶ X, h ≫ f = g

structure ApproximationResolution (A : ObjectProperty C) (X : C) where
  term : ℕ → C
  syzygy : ℕ → C
  start : syzygy 0 ≅ X
  map : ∀ j, term j ⟶ syzygy j
  next : ∀ j, syzygy (j + 1) ≅ kernel (map j)
  approximation : ∀ j, Approximation A (map j)

def ApproximationResolution.LengthLE {A : ObjectProperty C} {X : C}
    (R : ApproximationResolution A X) (d : ℕ) : Prop := ∀ j, d < j → IsZero (R.term j)

def approximationDim (A : ObjectProperty C) (X : C) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ R : ApproximationResolution A X, R.LengthLE d), (d : ℕ∞)

def approximationGlobalDim (A : ObjectProperty C) : ℕ∞ := ⨆ X, approximationDim A X

def ordinaryGlobalDim (D : Type*) [Category D] [Abelian D] : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∀ X : D, HasProjectiveDimensionLE X d), (d : ℕ∞)

abbrev projectivize (G : C) : C ⥤ ModuleCat.{0} (End G)ᵐᵒᵖ := preadditiveCoyonedaObj G

abbrev generatorGlobalDim (G : C) : ℕ∞ := ordinaryGlobalDim (ModuleCat.{0} (End G)ᵐᵒᵖ)

def projectivizedRadical (G Y : C) : Submodule (End G)ᵐᵒᵖ ((projectivize G).obj Y) :=
  Submodule.span (End G)ᵐᵒᵖ {f | InRadical (show G ⟶ Y from f)}

abbrev relativeSimple (G Y : C) : ModuleCat.{0} (End G)ᵐᵒᵖ :=
  ModuleCat.of (End G)ᵐᵒᵖ (((projectivize G).obj Y) ⧸ projectivizedRadical G Y)

/-- Definition 2.20. The projectivized radical is precisely the set of radical maps out of the generator. -/
theorem mem_projectivizedRadical {G Y : C} (f : G ⟶ Y) :
    (show (projectivize G).obj Y from f) ∈ projectivizedRadical G Y ↔ InRadical f := by
  sorry

/-- Proposition 2.18(2), citing ARS95, Chapter II, Proposition 2.1. The source is in the additive closure. -/
theorem proposition2_18_hom (G X Y : C) (hX : AddGenerator G X) :
    Function.Bijective (fun f : X ⟶ Y => (projectivize G).map f) := by
  sorry

/-- Proposition 2.18(3). The projective modules of finite type are exactly the projectivized summands. -/
theorem proposition2_18_projective (G : C) :
    (∀ X, AddGenerator G X → Projective ((projectivize G).obj X) ∧
      Module.Finite (End G)ᵐᵒᵖ ((projectivize G).obj X)) ∧
    (∀ (Q : ModuleCat.{0} (End G)ᵐᵒᵖ), Projective Q → Module.Finite (End G)ᵐᵒᵖ Q →
      ∃ X, AddGenerator G X ∧ Nonempty ((projectivize G).obj X ≅ Q)) := by
  sorry

/-- Proposition 2.18(4). An approximation becomes an epimorphism under projectivization. -/
theorem proposition2_18_approximation (G : C) {X Y : C} (hX : AddGenerator G X) (f : X ⟶ Y) :
    Approximation (AddGenerator G) f ↔ Epi ((projectivize G).map f) := by
  sorry

/-- Proposition 2.18(5). Relative dimension agrees with ordinary dimension after projectivization. -/
theorem proposition2_18_dimension {k : Type} [Field k] [Linear k C]
    (G Y : C) (hfinite : ∀ X : C, Module.Finite k (G ⟶ X)) (d : ℕ) :
    approximationDim (AddGenerator G) Y ≤ d ↔ HasProjectiveDimensionLE ((projectivize G).obj Y) d := by
  sorry

/-- Corollary 2.19. Finite Hom spaces give a minimal approximation. -/
theorem corollary2_19 {k : Type} [Field k] [Linear k C] (G Y : C)
    (hfinite : ∀ X Z : C, Module.Finite k (X ⟶ Z)) :
    ∃ (X : C) (f : X ⟶ Y), Approximation (AddGenerator G) f ∧ RightMinimal f := by
  sorry

/-- Corollary 2.19. A minimal approximation is a retract over the target of any approximation. -/
theorem corollary2_19_retract (G : C) {X X' Y : C} (f : X ⟶ Y) (f' : X' ⟶ Y)
    (hf : Approximation (AddGenerator G) f) (hm : RightMinimal f)
    (hf' : Approximation (AddGenerator G) f') :
    ∃ (i : X ⟶ X') (p : X' ⟶ X), i ≫ f' = f ∧ p ≫ f = f' ∧ i ≫ p = 𝟙 X := by
  sorry

/-- Lemma 4.2. A radical approximation has projectivized image equal to the kernel of the simple quotient. -/
theorem lemma4_2 (G : C) {X Y : C} (hX : AddGenerator G X) (hY : AddGenerator G Y) (f : X ⟶ Y) :
    RadicalApproximation (AddGenerator G) f ↔
      LinearMap.range ((projectivize G).map f).hom = projectivizedRadical G Y := by
  sorry

/-- Lemma 4.2. A minimal radical approximation exists in the finite additive closure. -/
theorem exists_minimal_radical_approximation {k : Type} [Field k] [Linear k C]
    (G Y : C) (hfinite : ∀ X Z : C, Module.Finite k (X ⟶ Z)) (hY : AddGenerator G Y) :
    ∃ (X : C) (f : X ⟶ Y), MinimalRadicalApproximation (AddGenerator G) f := by
  sorry

end P2506_01828
