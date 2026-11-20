import P2506_01828.Spread

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300
open scoped Classical ZeroObject

noncomputable section

namespace P2506_01828

section CategoryRadical

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]

def InRadical {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ g : Y ⟶ X, IsIso (𝟙 X - f ≫ g)

def InRadicalSquared (A : ObjectProperty C) {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ (Z : C) (_ : A Z) (g : X ⟶ Z) (h : Z ⟶ Y), InRadical g ∧ InRadical h ∧ g ≫ h = f

def IrreducibleWithin (A : ObjectProperty C) {X Y : C} (f : X ⟶ Y) : Prop :=
  ¬ (∃ g : Y ⟶ X, f ≫ g = 𝟙 X) ∧ ¬ (∃ g : Y ⟶ X, g ≫ f = 𝟙 Y) ∧
    ∀ (Z : C), A Z → ∀ (g : X ⟶ Z) (h : Z ⟶ Y), g ≫ h = f →
      (∃ r : Z ⟶ X, g ≫ r = 𝟙 X) ∨ (∃ s : Y ⟶ Z, s ≫ h = 𝟙 Y)

def RadicalApproximation (A : ObjectProperty C) {X Y : C} (f : X ⟶ Y) : Prop :=
  A X ∧ A Y ∧ InRadical f ∧ ∀ (Z : C), A Z → ∀ g : Z ⟶ Y, InRadical g →
    ∃ h : Z ⟶ X, h ≫ f = g

def MinimalRadicalApproximation (A : ObjectProperty C) {X Y : C} (f : X ⟶ Y) : Prop :=
  RadicalApproximation A f ∧ RightMinimal f

/-- Lemma 2.14(2). The endomorphism radical agrees with the Jacobson radical. -/
theorem lemma2_14_end {X : C} (f : End X) :
    InRadical f.asHom ↔ f ∈ Ring.jacobson (End X) := by
  sorry

/-- Definition 2.13(1). Between objects with local endomorphism rings, radical maps are the nonisomorphisms. -/
theorem radical_iff_not_isIso {X Y : C} [IsLocalRing (End X)] [IsLocalRing (End Y)]
    (f : X ⟶ Y) : InRadical f ↔ ¬ IsIso f := by
  sorry

/-- Lemma 2.15. Between indecomposables, irreducibility is membership in the radical but not its square. -/
theorem lemma2_15 [HasFiniteBiproducts C] [IsIdempotentComplete C]
    (A : ObjectProperty C)
    (hA : ∀ {Z W : C} (i : Z ⟶ W) (p : W ⟶ Z), i ≫ p = 𝟙 Z → A W → A Z)
    {X Y : C} (_ : A X) (_ : A Y) [IsLocalRing (End X)] [IsLocalRing (End Y)]
    (f : X ⟶ Y) : IrreducibleWithin A f ↔ InRadical f ∧ ¬ InRadicalSquared A f := by
  sorry

/-- Lemma 2.16. A fully faithful functor preserves and reflects right minimality and the radical. -/
theorem lemma2_16 (F : C ⥤ D) [F.Additive] (hF : F.FullyFaithful) {X Y : C} (f : X ⟶ Y) :
    (RightMinimal (F.map f) ↔ RightMinimal f) ∧ (InRadical (F.map f) ↔ InRadical f) := by
  sorry

end CategoryRadical

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

def SpreadRadicalDomain (S T : Spread P) : Prop :=
  (∃ x ∈ covers S.set, T.set = S.set ∪ (Set.Iic x \ downward S.set)) ∨
  (∃ s ∈ cocovers T.set, S.set = T.set ∪ (Set.Ici s \ upward T.set))

abbrev SpreadRadicalIndex (S : Spread P) := {T : Spread P // SpreadRadicalDomain S T}

abbrev spreadRadicalSource (k : Type) [Field k] (S : Spread P) : PMod P k :=
  ∐ (fun T : SpreadRadicalIndex S => T.1.module k)

/-- Proposition 4.11's cited input. BBH25 Proposition 6.8 characterizes the nonzero irreducible spread maps. -/
theorem spread_irreducible_iff [Finite P] (S T : Spread P) (f : T.module k ⟶ S.module k) :
    IrreducibleWithin SpreadDecomposable f ↔ f ≠ 0 ∧ SpreadRadicalDomain S T := by
  sorry

/-- Proposition 4.11's cited input. The Hom space for an irreducible spread pair has dimension one. -/
theorem spread_irreducible_hom_dim [Finite P] (S T : Spread P)
    (f : T.module k ⟶ S.module k) (hf : IrreducibleWithin SpreadDecomposable f) :
    Module.finrank k (T.module k ⟶ S.module k) = 1 := by
  sorry

end P2506_01828
